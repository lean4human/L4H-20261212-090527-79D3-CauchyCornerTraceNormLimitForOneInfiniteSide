import Target
import D5.S3.Analytic.Fourier.CauchyCornerRectangle

open MeasureTheory MeasureTheory.Measure Set Filter NullConeGravity
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace CornerKernel

private abbrev vol : Measure ℝ := volume

theorem represents (K : ℝ × ℝ → ℂ) (hK : MemLp K 2 (Measure.prod vol vol)) :
    cauchyRepresents (fun x y => K (x, y)) (integralKernelOp vol K hK) := by
  intro f g
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [integralKernelOp_ae vol K hK f] with x hx
  rw [RCLike.inner_apply', hx]
  rfl

private theorem inner_star (f g : CauchyCornerHilbert) :
    ⟪star f, star g⟫_ℂ = conj ⟪f, g⟫_ℂ := by
  simp only [MeasureTheory.L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star f, Lp.coeFn_star g] with x hfx hgx
  rw [hfx, hgx]
  simp

private theorem orthonormal_star {n : ℕ} {u : Fin n → CauchyCornerHilbert}
    (hu : Orthonormal ℂ u) : Orthonormal ℂ (fun i => star (u i)) := by
  rw [orthonormal_iff_ite] at hu ⊢
  intro i j
  rw [inner_star, hu]
  split <;> simp_all

theorem swap_pairing {K : ℝ × ℝ → ℂ} (hK : MemLp K 2 (Measure.prod vol vol))
    (hK' : MemLp (K ∘ Prod.swap) 2 (Measure.prod vol vol))
    (f g : CauchyCornerHilbert) :
    ⟪g, integralKernelOp vol (K ∘ Prod.swap) hK' f⟫_ℂ =
      ⟪star f, integralKernelOp vol K hK (star g)⟫_ℂ := by
  rw [integralKernelOp_inner, integralKernelOp_inner]
  trans ∫ p : ℝ × ℝ, conj (g p.2) * K p * f p.1 ∂(Measure.prod vol vol)
  · simpa only [Function.comp_apply, Prod.swap] using
      (integral_prod_swap (fun p : ℝ × ℝ => conj (g p.2) * K p * f p.1))
  · apply integral_congr_ae
    filter_upwards [quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_star f),
      quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_star g)] with p hf hg
    simp only [Function.comp_apply] at hf hg
    rw [hf, hg]
    simp only [Pi.star_apply, starRingEnd_apply, star_star]
    ring

theorem trace_sums_eq_of_swap {S T : CauchyCornerOperator}
    (hpair : ∀ f g : CauchyCornerHilbert, ⟪g, S f⟫_ℂ = ⟪star f, T (star g)⟫_ℂ) :
    cauchyTraceSums (fun f g => ⟪g, S f⟫_ℂ) =
      cauchyTraceSums (fun f g => ⟪g, T f⟫_ℂ) := by
  ext r
  constructor
  · rintro ⟨n, u, v, hu, hv, hsum⟩
    refine ⟨n, fun i => star (v i), fun i => star (u i),
      orthonormal_star hv, orthonormal_star hu, ?_⟩
    simpa only [hpair] using hsum
  · rintro ⟨n, u, v, hu, hv, hsum⟩
    refine ⟨n, fun i => star (v i), fun i => star (u i),
      orthonormal_star hv, orthonormal_star hu, ?_⟩
    simpa only [hpair, star_star] using hsum

end CornerKernel
