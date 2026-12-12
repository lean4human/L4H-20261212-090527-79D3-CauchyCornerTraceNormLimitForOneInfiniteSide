import Target
import D5.S3.Quantum.Analysis.TraceClass.IdealNorm
import D5.S3.Quantum.Analysis.TraceClass.Spectral

open Set Filter HilbertSchmidt
open TraceClassSpectral
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace CornerTrace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem sum_bound {T : H →L[ℂ] H} (hT : IsTraceClass T) {n : ℕ}
    {u v : Fin n → H} (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) :
    (∑ j, ‖⟪v j, T (u j)⟫_ℂ‖) ≤ traceNorm T hT := by
  classical
  let U := Submodule.span ℂ (↑(Finset.univ.image u) : Set H)
  let V := Submodule.span ℂ (↑(Finset.univ.image v) : Set H)
  let bu := OrthonormalBasis.span hu Finset.univ
  let bv := OrthonormalBasis.span hv Finset.univ
  let : FiniteDimensional ℂ U := bu.toBasis.finiteDimensional_of_finite
  let e := bu.equiv bv (Equiv.refl _)
  let W : H →L[ℂ] H := V.subtypeL ∘L e.toLinearIsometry.toContinuousLinearMap ∘L
    U.orthogonalProjectionOnto
  have hW : ‖W‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖e (U.orthogonalProjectionOnto x)‖ ≤ 1 * ‖x‖
    rw [e.norm_map, one_mul]
    exact U.norm_orthogonalProjectionOnto_apply_le x
  have hWuv (j : Fin n) : W (u j) = v j := by
    let i : (Finset.univ : Finset (Fin n)) := ⟨j, Finset.mem_univ _⟩
    have h := U.orthogonalProjectionOnto_mem_subspace_eq_self (bu i)
    have hb : (bu i : H) = u j := OrthonormalBasis.span_apply hu Finset.univ i
    change U.orthogonalProjectionOnto (bu i : H) = bu i at h
    change (e (U.orthogonalProjectionOnto (u j)) : H) = v j
    rw [← hb, h, OrthonormalBasis.equiv_apply_basis]
    exact OrthonormalBasis.span_apply hv Finset.univ i
  obtain ⟨w, b, hw, hb⟩ := hu.toSubtypeRange.exists_hilbertBasis_extension
  let idx (i : Fin n) : w := ⟨u i, hw (mem_range_self i)⟩
  have hinj : Function.Injective idx :=
    fun _ _ h => hu.linearIndependent.injective (congrArg Subtype.val h)
  have hidx (i : Fin n) : b (idx i) = u i := congrFun hb (idx i)
  let f (i : w) := ‖⟪W (b i), T (b i)⟫_ℂ‖
  have hs : Summable f := summable_norm_inner_contraction_of_isTraceClass hT hW b
  calc
    _ = ∑ i ∈ Finset.univ.image idx, f i := by
      rw [Finset.sum_image hinj.injOn]
      simp only [f, hidx, hWuv]
    _ ≤ ∑' i, f i := hs.sum_le_tsum _ (fun _ _ => norm_nonneg _)
    _ ≤ _ := tsum_norm_inner_contraction_le_traceNorm hT hW b

private theorem abs_is_trace_class (T : H →L[ℂ] H) (hT : IsTraceClass T) :
    IsTraceClass (CFC.abs T) := by
  obtain ⟨w, b, hb⟩ := hT
  exact ⟨w, b, by rwa [CFC.abs_of_nonneg _ (CFC.abs_nonneg T)]⟩

private theorem partial_sum_realized {T : H →L[ℂ] H} {w : Set H}
    (b : HilbertBasis w ℂ H) {s : w → ℝ}
    (hpos : ∀ i, 0 ≤ s i) (heigen : ∀ i, Polar.absOperator T (b i) = (s i : ℂ) • b i)
    (J : Finset w) :
    ∃ (n : ℕ) (u v : Fin n → H), Orthonormal ℂ u ∧ Orthonormal ℂ v ∧
      (∑ j, ‖⟪v j, T (u j)⟫_ℂ‖) = ∑ i ∈ J, s i := by
  classical
  let J' := J.filter fun i => 0 < s i
  let e := (Fintype.equivFin J').symm
  let i (j : Fin (Fintype.card J')) : w := e j
  have hi : Function.Injective i := Subtype.val_injective.comp e.injective
  have hsi (j) : 0 < s (i j) := (Finset.mem_filter.1 (e j).property).2
  let u := b ∘ i
  have hu : Orthonormal ℂ u := b.orthonormal.comp i hi
  let v := Polar.polarFactor T ∘ u
  have hrange (j) : u j ∈ Polar.rangeClosure T := by
    apply (LinearMap.range (Polar.absOperator T).toLinearMap).le_topologicalClosure
    refine ⟨((s (i j) : ℂ)⁻¹) • u j, ?_⟩
    change Polar.absOperator T (((s (i j) : ℂ)⁻¹) • b (i j)) = b (i j)
    rw [map_smul, heigen, smul_smul, inv_mul_cancel₀, one_smul]
    exact_mod_cast (hsi j).ne'
  have hinner (j k) : ⟪v j, v k⟫_ℂ = ⟪u j, u k⟫_ℂ := by
    change ⟪Polar.polarFactor T (u j), Polar.polarFactor T (u k)⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, ← mul_apply_eq_comp,
      ← ContinuousLinearMap.star_eq_adjoint, Polar.star_polarFactor_mul_polarFactor,
      Submodule.starProjection_eq_self_iff.mpr (hrange k)]
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite] at hu ⊢
    intro j k
    exact (hinner j k).trans (hu j k)
  have happ (j) : T (u j) = (s (i j) : ℂ) • v j := by
    rw [← Polar.polarFactor_mul_absOperator T, mul_apply_eq_comp]
    change Polar.polarFactor T (Polar.absOperator T (b (i j))) = _
    rw [heigen, map_smul]
    rfl
  refine ⟨_, u, v, hu, hv, ?_⟩
  calc
    _ = ∑ j, s (i j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [happ, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp [hv.1 j, Real.norm_of_nonneg (hpos (i j))]
    _ = ∑ x : J', s x := e.sum_comp (fun x : J' => s x)
    _ = ∑ x ∈ J', s x := Finset.sum_attach _ _
    _ = _ := Finset.sum_filter_of_ne fun x _ hx => lt_of_le_of_ne (hpos x) (Ne.symm hx)

private theorem spectral_data (T : H →L[ℂ] H) (hT : IsTraceClass T) :
    ∃ (w : Set H) (b : HilbertBasis w ℂ H) (s : w → ℝ),
      (∀ i, 0 ≤ s i) ∧
      (∀ i, Polar.absOperator T (b i) = (s i : ℂ) • b i) ∧
      Summable s ∧ (∑' i, s i) = traceNorm T hT := by
  obtain ⟨w, b, s, hp, he, hs, _⟩ :=
    exists_nonneg_trace_spectral_data (CFC.abs_nonneg T) (abs_is_trace_class T hT)
  refine ⟨w, b, s, hp, he, hs, ?_⟩
  rw [traceNorm_eq_of_hilbertBasis hT b]
  refine tsum_congr fun i => ?_
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [b.orthonormal.1 i]

theorem norm_formula (T : CauchyCornerHilbert →L[ℂ] CauchyCornerHilbert) (hT : IsTraceClass T) :
    cauchyIsTraceClass T ∧ cauchyFullTraceNorm T = traceNorm T hT := by
  classical
  have hupper : ∀ r ∈ cauchyTraceSums (fun f g => inner ℂ g (T f)), r ≤ traceNorm T hT := by
    rintro r ⟨n, u, v, hu, hv, rfl⟩
    exact sum_bound hT hu hv
  have hbd : cauchyIsTraceClass T := ⟨_, hupper⟩
  have hne : (cauchyTraceSums (fun f g => inner ℂ g (T f))).Nonempty := by
    let f : Fin 0 → CauchyCornerHilbert := Fin.elim0
    have hf : Orthonormal ℂ f := orthonormal_iff_ite.mpr fun i => Fin.elim0 i
    exact ⟨0, 0, f, f, hf, hf, by simp⟩
  refine ⟨hbd, le_antisymm (csSup_le hne hupper) ?_⟩
  obtain ⟨w, b, s, hp, he, hs, htrace⟩ := spectral_data T hT
  rw [← htrace]
  apply hs.tsum_le_of_sum_le
  intro J
  obtain ⟨n, u, v, hu, hv, hsum⟩ := partial_sum_realized b hp he J
  exact le_csSup hbd ⟨n, u, v, hu, hv, hsum⟩

end CornerTrace
