import Target
import CornerKernel
import CornerTrace
import D5.S3.Analytic.Fourier.CauchyCornerRectangle

open MeasureTheory MeasureTheory.Measure Set Filter NullConeGravity
open D5.S3.Analytic.Fourier.CauchyCornerTrace D5.S3.Analytic.Fourier.CauchyCornerTail
open D5.S3.Analytic.Fourier.CauchyCornerRectangle
open scoped InnerProductSpace ENNReal Topology

noncomputable section

namespace HalfLine

private abbrev vol : Measure ℝ := volume
private abbrev volPair : Measure (ℝ × ℝ) := Measure.prod vol vol
private abbrev Op := CauchyCornerHilbert →L[ℂ] CauchyCornerHilbert

private theorem compression {a m N P : ℝ} (hNP : N ≤ P)
    (hP : MemLp (cornerKernel a m P) 2 volPair)
    (hN : MemLp (cornerKernel a m N) 2 volPair) :
    ∃ A : Op, ‖A‖ ≤ 1 ∧
      integralKernelOp vol (cornerKernel a m P) hP * A =
        integralKernelOp vol (cornerKernel a m N) hN := by
  let g : ℝ → ℂ := (Ioo 0 N).indicator (fun _ => 1)
  have hgb (y : ℝ) : ‖g y‖ ≤ 1 := by
    by_cases hy : y ∈ Ioo 0 N <;> simp [g, hy]
  have hg : MemLp g ∞ vol :=
    memLp_top_of_bound (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable
      1 (.of_forall hgb)
  refine ⟨mulOp vol g hg, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [mulOp_ae vol g hg f] with y hy
    rw [hy, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hgb y)
  · ext1 f
    apply Lp.ext
    filter_upwards [integralKernelOp_ae vol _ hP (mulOp vol g hg f),
      integralKernelOp_ae vol _ hN f] with x hx hx'
    change integralKernelOp vol _ hP (mulOp vol g hg f) x = _
    rw [hx, hx']
    apply integral_congr_ae
    filter_upwards [mulOp_ae vol g hg f] with y hy
    rw [hy, ← mul_assoc]
    congr 1
    by_cases hxm : x ∈ Ioo 0 m
    · by_cases hyn : y ∈ Ioo 0 N
      · have hyp : y ∈ Ioo 0 P := ⟨hyn.1, hyn.2.trans_le hNP⟩
        simp [g, cornerKernel, hxm, hyn, hyp]
      · simp [g, cornerKernel, hyn]
    · simp [cornerKernel, hxm]

private theorem compression_norm {T S A : Op}
    (hT : IsTraceClass T) (hS : IsTraceClass S) (hA : ‖A‖ ≤ 1) (he : T * A = S) :
    traceNorm S hS ≤ traceNorm T hT := by
  have he' : (1 : Op) * T * A = S := by simpa only [one_mul] using he
  have hProd : IsTraceClass ((1 : Op) * T * A) := he'.symm ▸ hS
  calc
    _ = traceNorm _ hProd := traceNorm_transport he'.symm hS
    _ ≤ ‖(1 : Op)‖ * traceNorm T hT * ‖A‖ := traceNorm_mul_mul_le hT hProd
    _ ≤ traceNorm T hT * ‖A‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (traceNorm_nonneg T hT) ContinuousLinearMap.norm_id_le)
        (norm_nonneg _)
    _ ≤ _ := mul_le_of_le_one_right (traceNorm_nonneg T hT) hA

def orient (o : Bool) (K : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ :=
  if o then K else K ∘ Prod.swap

theorem orient_memLp (o : Bool) {K : ℝ × ℝ → ℂ} (hK : MemLp K 2 volPair) :
    MemLp (orient o K) 2 volPair := by
  cases o with
  | true => exact hK
  | false => exact hK.comp_measurePreserving measurePreserving_swap

theorem kernel_eq (a m : ℝ) (L : Option ℝ) (o : Bool) :
    cauchyCornerKernel a m L o = fun x y => orient o
      (tailKernel a m (cauchyLongInterval L)) (x, y) := by
  funext x y
  cases o with
  | true =>
    by_cases hx : x ∈ Ioo (0 : ℝ) m <;> by_cases hy : y ∈ cauchyLongInterval L <;>
      simp [orient, cauchyCornerKernel, cauchyRectangleKernel, cauchyOnRectangle,
        tailKernel, denom, hx, hy]
  | false =>
    by_cases hx : x ∈ cauchyLongInterval L <;> by_cases hy : y ∈ Ioo (0 : ℝ) m <;>
      simp [orient, cauchyCornerKernel, cauchyRectangleKernel, cauchyOnRectangle,
        tailKernel, denom, hx, hy, add_comm]

def orientedOp (o : Bool) (K : ℝ × ℝ → ℂ) (hK : MemLp K 2 volPair) : Op :=
  integralKernelOp vol (orient o K) (orient_memLp o hK)

theorem represents (a m : ℝ) (L : Option ℝ) (o : Bool)
    (hK : MemLp (tailKernel a m (cauchyLongInterval L)) 2 volPair) :
    cauchyRepresents (cauchyCornerKernel a m L o)
      (orientedOp o (tailKernel a m (cauchyLongInterval L)) hK) := by
  rw [kernel_eq]
  exact CornerKernel.represents _ _

theorem orientation_norm (o : Bool) {K : ℝ × ℝ → ℂ} (hK : MemLp K 2 volPair)
    (hT : IsTraceClass (integralKernelOp vol K hK)) :
    cauchyIsTraceClass (orientedOp o K hK) ∧
      cauchyFullTraceNorm (orientedOp o K hK) = traceNorm _ hT := by
  obtain ⟨hc, hn⟩ := CornerTrace.norm_formula _ hT
  cases o with
  | true => exact ⟨hc, hn⟩
  | false =>
    have h := CornerKernel.trace_sums_eq_of_swap (CornerKernel.swap_pairing hK (orient_memLp false hK))
    refine ⟨?_, (congrArg sSup h).trans hn⟩
    unfold cauchyIsTraceClass at hc ⊢
    exact (congrArg (fun S : Set ℝ => BddAbove S) h).mpr hc

theorem orientation_sub (o : Bool) {K L : ℝ × ℝ → ℂ}
    (hK : MemLp K 2 volPair) (hL : MemLp L 2 volPair)
    (hT : IsTraceClass (integralKernelOp vol K hK - integralKernelOp vol L hL)) :
    cauchyIsTraceClass (orientedOp o K hK - orientedOp o L hL) ∧
      cauchyFullTraceNorm (orientedOp o K hK - orientedOp o L hL) = traceNorm _ hT := by
  obtain ⟨hc, hn⟩ := CornerTrace.norm_formula _ hT
  cases o with
  | true => exact ⟨hc, hn⟩
  | false =>
    have h := CornerKernel.trace_sums_eq_of_swap
      (S := orientedOp false K hK - orientedOp false L hL)
      (T := integralKernelOp vol K hK - integralKernelOp vol L hL) (by
        intro f g
        simp only [_root_.sub_apply, inner_sub_right, orientedOp, orient, Bool.false_eq_true, ite_false]
        rw [CornerKernel.swap_pairing hK, CornerKernel.swap_pairing hL])
    refine ⟨?_, (congrArg sSup h).trans hn⟩
    unfold cauchyIsTraceClass at hc ⊢
    exact (congrArg (fun S : Set ℝ => BddAbove S) h).mpr hc

theorem result (a m : ℝ) (o : Bool) (ha : 0 < a) (hm : 0 ≤ m) :
    ∃ (limit : CauchyCornerOperator) (finite : ℝ → CauchyCornerOperator),
      cauchyRepresents (cauchyCornerKernel a m none o) limit ∧
        cauchyIsTraceClass limit ∧
        (∀ N : ℝ, m ≤ N →
          cauchyRepresents (cauchyCornerKernel a m (some N) o) (finite N) ∧
            cauchyIsTraceClass (finite N) ∧ cauchyIsTraceClass (limit - finite N)) ∧
        (∀ N P : ℝ, m ≤ N → N ≤ P →
          cauchyFullTraceNorm (finite N) ≤ cauchyFullTraceNorm (finite P)) ∧
        Tendsto (fun N => cauchyFullTraceNorm (limit - finite N)) atTop (𝓝 0) ∧
        Tendsto (fun N => cauchyFullTraceNorm (finite N)) atTop
          (𝓝 (cauchyFullTraceNorm limit)) := by
  obtain ⟨hHalf, hHalfT, hK, hT, _, hconv⟩ := cauchy_corner_half_line_convergence a m ha hm
  let H := TraceClass.ofOperator _ hHalfT
  let F (N : ℝ) := TraceClass.ofOperator _ (hT N)
  let limit := orientedOp o (tailKernel a m (Ioi 0)) hHalf
  let fin (N : ℝ) := orientedOp o (cornerKernel a m N) (hK N)
  have hlim : cauchyIsTraceClass limit ∧ cauchyFullTraceNorm limit = ‖H‖ :=
    orientation_norm o hHalf hHalfT
  have hfin (N : ℝ) : cauchyIsTraceClass (fin N) ∧ cauchyFullTraceNorm (fin N) = ‖F N‖ :=
    orientation_norm o (hK N) (hT N)
  have hsub (N : ℝ) :
      cauchyIsTraceClass (limit - fin N) ∧ cauchyFullTraceNorm (limit - fin N) = ‖H - F N‖ :=
    orientation_sub o hHalf (hK N) (TraceClass.isTraceClass_coe (H - F N))
  refine ⟨limit, fin, represents a m none o hHalf, hlim.1, ?_, ?_, ?_, ?_⟩
  · intro N _
    exact ⟨represents a m (some N) o (hK N), (hfin N).1, (hsub N).1⟩
  · intro N P _ hNP
    rw [(hfin N).2, (hfin P).2]
    obtain ⟨A, hA, he⟩ := compression hNP (hK P) (hK N)
    exact compression_norm (hT P) (hT N) hA he
  · simp_rw [(hsub _).2]
    have hdiff : Tendsto (fun N => H - F N) atTop (𝓝 (H - H)) :=
      tendsto_const_nhds.sub (show Tendsto F atTop (𝓝 H) from hconv)
    simpa using hdiff.norm
  · simp_rw [(hfin _).2, hlim.2]
    exact hconv.norm

end HalfLine
