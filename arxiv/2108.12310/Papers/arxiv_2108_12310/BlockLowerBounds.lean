module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Sarajlija, "Intersections of various
   spectra of operator matrices", arXiv:2108.12310, https://arxiv.org/abs/2108.12310. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12310.InductiveSpectral

/-!
# Spectral Lower Bounds for $\Delta_{k1}$, $\Delta_{k2}$, and $\Delta_{n+1}$

This module proves the three block-matrix obstruction lower bounds (`⊇` inclusions) used in
Sections 3 and 4 of `arXiv:2108.12310`:

- `Papers.arxiv_2108_12310.mem_leftEssentialSpectrum_upperTriangularOp_of_not_isClosed_range`
  ($\Delta_{k1}$)
- `mem_leftEssentialSpectrum_upperTriangularOp_of_cofg_and_infinite_nullity` ($\Delta_{k2}$)
- `mem_leftWeylSpectrum_upperTriangularOp_of_sum_deficiency_lt_sum_nullity` ($\Delta_{n+1}$)
-/

@[expose] public section

namespace Papers.arxiv_2108_12310

open ContinuousLinearMap Filter Module Submodule Topology

/-! ### 1. Spectral Lower Bounds for $\Delta_{k1}$, $\Delta_{k2}$, and $\Delta_{n+1}$ -/

section LowerBounds

private lemma range_shiftOp_eq_range_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (μ : ℂ) :
    (shiftOp T μ).range = (T - μ • (1 : E →L[ℂ] E)).range := by
  ext y
  simp only [LinearMap.mem_range, coe_coe, shiftOp_apply, sub_apply, smul_apply]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨-x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨-x, ?_⟩⟩
  · simp [← hx]; abel
  · simp [← hx]; abel

private lemma ker_shiftOp_eq_ker_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (μ : ℂ) :
    (shiftOp T μ).ker = (T - μ • (1 : E →L[ℂ] E)).ker := by
  ext x
  simp only [LinearMap.mem_ker]
  exact ⟨fun h ↦ sub_eq_zero.mpr (sub_eq_zero.mp h).symm,
    fun h ↦ sub_eq_zero.mpr (sub_eq_zero.mp h).symm⟩

private lemma not_isClosed_range_last_step {m : ℕ} {Y : Fin (m + 1) → Type*}
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℂ (Y i)] [∀ i, CompleteSpace (Y i)]
    (D : ∀ i : Fin (m + 1), Y i →L[ℂ] Y i) (A : UpperTriangularTuple Y) (μ : ℂ)
    (h_cofg : ∀ i : Fin m, (D i.castSucc - μ • 1).range.CoFG)
    (h_not_closed : ¬ IsClosed ((D (Fin.last m) - μ • 1).range : Set (Y (Fin.last m)))) :
    ¬ IsClosed ((shiftOp (upperTriangularOp D A) μ).range : Set (∀ i, Y i)) := by
  intro hclosed_all
  let e := piFinSuccEquiv Y
  let M₀ := upperTriangularOp (fun i : Fin m ↦ shiftOp (D i.castSucc) μ)
    (fun i j hij ↦ -A i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))
  let B := ContinuousLinearMap.pi fun i : Fin m ↦
    -A i.castSucc (Fin.last m) (Fin.castSucc_lt_last i)
  let Q := shiftOp (D (Fin.last m)) μ
  have hconj :
      e.toContinuousLinearMap.comp (shiftOp (upperTriangularOp D A) μ) =
        (upperTriangular2 M₀ B Q).comp e.toContinuousLinearMap := by
    rw [shiftOp_upperTriangularOp, piFinSuccEquiv_comp_upperTriangularOp]
  have h2_closed : IsClosed ((upperTriangular2 M₀ B Q).range :
      Set ((∀ i : Fin m, Y i.castSucc) × Y (Fin.last m))) := by
    have hrange_eq : ((upperTriangular2 M₀ B Q).range :
        Set ((∀ i : Fin m, Y i.castSucc) × Y (Fin.last m))) =
        e '' ((shiftOp (upperTriangularOp D A) μ).range : Set (∀ i, Y i)) := by
      ext p
      simp only [SetLike.mem_coe, LinearMap.mem_range, coe_coe, Set.mem_image]
      refine ⟨fun ⟨q, hq⟩ ↦ ⟨shiftOp (upperTriangularOp D A) μ (e.symm q), ⟨e.symm q, rfl⟩, ?_⟩, ?_⟩
      · have h1 := DFunLike.congr_fun hconj (e.symm q)
        simp only [comp_apply, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply] at h1
        rw [h1, hq]
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨e x, ?_⟩
        have h1 := DFunLike.congr_fun hconj x
        simpa [comp_apply] using h1.symm
    rw [hrange_eq]
    exact e.toHomeomorph.isClosed_image.mpr hclosed_all
  let R : ∀ i : Fin m, Submodule ℂ (Y i.castSucc) := fun i ↦ (shiftOp (D i.castSucc) μ).range
  have hR_cofg : ∀ i : Fin m, (R i).CoFG := fun i ↦ by
    simpa [R, range_shiftOp_eq_range_sub] using h_cofg i
  have hR_closed :
      ∀ i : Fin m, IsClosed ((R i : Submodule ℂ (Y i.castSucc)) : Set (Y i.castSucc)) :=
    fun i ↦ by
      have : FiniteDimensional ℂ (Y i.castSucc ⧸ R i) := hR_cofg i
      exact (shiftOp (D i.castSucc) μ).isClosed_range_of_finite_coker
  have : ∀ i : Fin m, CompleteSpace (R i) := fun i ↦ (hR_closed i).completeSpace_coe
  choose F hF using fun i : Fin m ↦ (R i).exists_isCompl
  have hF_fin : ∀ i : Fin m, FiniteDimensional ℂ (F i) := fun i ↦ by
    have : FiniteDimensional ℂ (Y i.castSucc ⧸ R i) := hR_cofg i
    exact ((R i).quotientEquivOfIsCompl (F i) (hF i)).finiteDimensional
  let projF : ∀ i : Fin m, Y i.castSucc →L[ℂ] Y i.castSucc := fun i ↦
    have : IsClosed ((R i : Submodule ℂ (Y i.castSucc)) : Set (Y i.castSucc)) := hR_closed i
    have : FiniteDimensional ℂ (Y i.castSucc ⧸ R i) := hR_cofg i
    have : FiniteDimensional ℂ (F i) := hF_fin i
    (F i).subtypeL.comp
      (((R i).quotientEquivOfIsCompl (F i) (hF i)).toLinearMap.toContinuousLinearMap.comp
        (R i).mkQL)
  have hprojF_mem : ∀ (i : Fin m) (y : Y i.castSucc), projF i y ∈ F i := fun i y ↦
    have : FiniteDimensional ℂ (Y i.castSucc ⧸ R i) := hR_cofg i
    (((R i).quotientEquivOfIsCompl (F i) (hF i)) ((R i).mkQL y)).2
  have hprojF_of_mem_R : ∀ (i : Fin m) {y : Y i.castSucc}, y ∈ R i → projF i y = 0 := by
    intro i y hy
    have hmk0 : (R i).mkQL y = 0 := (Submodule.Quotient.mk_eq_zero (R i)).mpr hy
    simp [projF, hmk0]
  have hsub_mem_R : ∀ (i : Fin m) (y : Y i.castSucc), y - projF i y ∈ R i := by
    intro i y
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
    have hmk : (R i).mkQ (projF i y) = (R i).mkQ y := by
      change (R i).mkQ (((R i).quotientEquivOfIsCompl (F i) (hF i)) ((R i).mkQL y) : Y i.castSucc) =
        (R i).mkQ y
      exact ((R i).quotientEquivOfIsCompl (F i) (hF i)).symm_apply_apply ((R i).mkQ y)
    rw [hmk, sub_self]
  let projR : ∀ i : Fin m, Y i.castSucc →L[ℂ] R i := fun i ↦
    ((ContinuousLinearMap.id ℂ (Y i.castSucc) - projF i)).codRestrict (R i) (hsub_mem_R i)
  let G₀ : ((∀ i : Fin m, Y i.castSucc) × Y (Fin.last m)) →L[ℂ] (∀ i : Fin m, Y i.castSucc) :=
    M₀.comp (fst ℂ _ _) + B.comp (snd ℂ _ _)
  let F₀ : ((∀ i : Fin m, Y i.castSucc) × Y (Fin.last m)) →L[ℂ]
      ((∀ i : Fin m, Y i.castSucc) × Y (Fin.last m)) :=
    (-ContinuousLinearMap.pi fun i : Fin m ↦
      (projF i).comp ((ContinuousLinearMap.proj i).comp G₀)).prod 0
  have hF₀_fin : LinearMap.HasFiniteRange F₀.toLinearMap := by
    have : ∀ i : Fin m, FiniteDimensional ℂ (F i) := hF_fin
    let embF : (∀ i : Fin m, F i) →ₗ[ℂ]
        ((∀ i : Fin m, Y i.castSucc) × Y (Fin.last m)) :=
      { toFun := fun f ↦ (fun i ↦ (f i : Y i.castSucc), 0)
        map_add' := fun _ _ ↦ by ext <;> simp
        map_smul' := fun _ _ ↦ by ext <;> simp }
    have hle : F₀.toLinearMap.range ≤ LinearMap.range embF := by
      rintro _ ⟨p, rfl⟩
      refine ⟨fun i ↦ ⟨-(projF i (G₀ p i)), (F i).neg_mem (hprojF_mem i (G₀ p i))⟩, ?_⟩
      rfl
    unfold LinearMap.HasFiniteRange
    exact (Submodule.fg_iff_finiteDimensional _).mpr
      (Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle))
  have hsum_closed : IsClosed ((upperTriangular2 M₀ B Q + F₀).range :
      Set ((∀ i : Fin m, Y i.castSucc) × Y (Fin.last m))) :=
    (isClosed_range_add_iff_of_hasFiniteRange (upperTriangular2 M₀ B Q) F₀ hF₀_fin).mpr h2_closed
  let incl : ((∀ i : Fin m, R i) × Y (Fin.last m)) →L[ℂ]
      ((∀ i : Fin m, Y i.castSucc) × Y (Fin.last m)) :=
    (ContinuousLinearMap.pi fun i : Fin m ↦
      (R i).subtypeL.comp (ContinuousLinearMap.proj i)).prodMap
      (ContinuousLinearMap.id ℂ (Y (Fin.last m)))
  let M₀_res : (∀ i : Fin m, Y i.castSucc) →L[ℂ] (∀ i : Fin m, R i) :=
    upperTriangularRectOp
      (fun i : Fin m ↦ (shiftOp (D i.castSucc) μ).rangeRestrict)
      (fun i j hij ↦
        (projR i).comp (-A i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)))
  let B_res : Y (Fin.last m) →L[ℂ] (∀ i : Fin m, R i) :=
    ContinuousLinearMap.pi fun i : Fin m ↦
      (projR i).comp (-A i.castSucc (Fin.last m) (Fin.castSucc_lt_last i))
  let M_res : ((∀ i : Fin m, Y i.castSucc) × Y (Fin.last m)) →L[ℂ]
      ((∀ i : Fin m, R i) × Y (Fin.last m)) :=
    (M₀_res.comp (fst ℂ _ _) + B_res.comp (snd ℂ _ _)).prod (Q.comp (snd ℂ _ _))
  have hincl_comp : incl.comp M_res = upperTriangular2 M₀ B Q + F₀ := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    refine Prod.ext (funext fun i : Fin m ↦ ?_) ?_
    · suffices hgoal :
          (shiftOp (D i.castSucc) μ (p.1 i) +
            ((∑ x : Fin m, if h : i < x then
                projR i (-(A i.castSucc x.castSucc (Fin.castSucc_lt_castSucc_iff.mpr h)) (p.1 x))
              else 0) : R i) : Y i.castSucc) +
            ((projR i (-(A i.castSucc (Fin.last m) (Fin.castSucc_lt_last i)) p.2) : R i) :
              Y i.castSucc) =
          (shiftOp (D i.castSucc) μ (p.1 i) +
            (∑ x : Fin m, if h : i < x then
              -(A i.castSucc x.castSucc (Fin.castSucc_lt_castSucc_iff.mpr h)) (p.1 x) else 0) +
            -(A i.castSucc (Fin.last m) (Fin.castSucc_lt_last i)) p.2) -
          projF i (shiftOp (D i.castSucc) μ (p.1 i) +
            (∑ x : Fin m, if h : i < x then
              -(A i.castSucc x.castSucc (Fin.castSucc_lt_castSucc_iff.mpr h)) (p.1 x) else 0) +
            -(A i.castSucc (Fin.last m) (Fin.castSucc_lt_last i)) p.2) by
        simpa [incl, M_res, upperTriangular2_apply, F₀, G₀, M₀, B, upperTriangularOp_apply,
          M₀_res, B_res, upperTriangularRectOp_apply, sub_eq_add_neg] using hgoal
      have hprojR_val : ∀ y : Y i.castSucc, ((projR i y : R i) : Y i.castSucc) = y - projF i y :=
        fun _ ↦ rfl
      have h0 : projF i (shiftOp (D i.castSucc) μ (p.1 i)) = 0 :=
        hprojF_of_mem_R i ⟨p.1 i, rfl⟩
      rw [Submodule.coe_sum, hprojR_val, map_add, map_add, h0, zero_add]
      have hsum_eq :
          (∑ x : Fin m, ((if h : i < x then
              projR i (-(A i.castSucc x.castSucc (Fin.castSucc_lt_castSucc_iff.mpr h)) (p.1 x))
            else 0) : R i) : Y i.castSucc) =
          (∑ x : Fin m, if h : i < x then -(A i.castSucc x.castSucc
              (Fin.castSucc_lt_castSucc_iff.mpr h)) (p.1 x) else 0) -
          ∑ x : Fin m, projF i (if h : i < x then -(A i.castSucc x.castSucc
              (Fin.castSucc_lt_castSucc_iff.mpr h)) (p.1 x) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> simp [hprojR_val]; abel
      rw [hsum_eq]
      simp only [map_neg, map_sum]
      abel
    · simp [incl, M_res, upperTriangular2_apply, F₀]
  have hMres_closed : IsClosed (M_res.range : Set ((∀ i : Fin m, R i) × Y (Fin.last m))) := by
    have hpre : (M_res.range : Set ((∀ i : Fin m, R i) × Y (Fin.last m))) =
        incl ⁻¹' ((upperTriangular2 M₀ B Q + F₀).range :
          Set ((∀ i : Fin m, Y i.castSucc) × Y (Fin.last m))) := by
      ext z
      simp only [SetLike.mem_coe, LinearMap.mem_range, coe_coe, Set.mem_preimage]
      refine ⟨fun ⟨p, hp⟩ ↦ ⟨p, ?_⟩, fun ⟨p, hp⟩ ↦ ⟨p, ?_⟩⟩
      · rw [← hincl_comp, comp_apply, hp]
      · rw [← hincl_comp, comp_apply] at hp
        have h1 : (M_res p).1 = z.1 := funext fun i ↦ Subtype.ext (congrArg (fun q ↦ q.1 i) hp)
        have h2 : (M_res p).2 = z.2 :=
          congrArg (Prod.snd : ((∀ i : Fin m, Y i.castSucc) × Y (Fin.last m)) → Y (Fin.last m)) hp
        exact Prod.ext h1 h2
    rw [hpre]
    exact hsum_closed.preimage incl.continuous
  have hM₀_dense : DenseRange M₀_res :=
    denseRange_upperTriangularRectOp _ _ fun i ↦
      Set.rangeFactorization_surjective.denseRange
  have hQ_closed : IsClosed (Q.range : Set (Y (Fin.last m))) :=
    isClosed_range_snd_of_isClosed_range_upperTriangular M₀_res Q B_res hM₀_dense hMres_closed
  rw [range_shiftOp_eq_range_sub] at hQ_closed
  exact h_not_closed hQ_closed

/-- ($\Delta_{k1}$) If $\mathcal{R}(D_k - \lambda)$ is not closed and
$\sum_{s < k} \beta(D_s - \lambda) < \infty$, then $\lambda \in \sigma_{le}(T_n^d(A))$ for every
$A \in \mathcal{B}_n$. -/
theorem mem_leftEssentialSpectrum_upperTriangularOp_of_not_isClosed_range
    {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (μ : ℂ) (idx : Fin n)
    (h_cofg : ∀ s : Fin n, s < idx → (D s - μ • 1).range.CoFG)
    (h_not_closed : ¬ IsClosed ((D idx - μ • 1).range : Set (X idx)))
    (A : UpperTriangularTuple X) :
    μ ∈ leftEssentialSpectrum (upperTriangularOp D A) := by
  have hlead := leftEssentialSpectrum_leadingBlock_subset D A (idx.1 + 1) (Nat.succ_le_of_lt idx.2)
  apply hlead
  rw [mem_leftEssentialSpectrum_iff]
  intro hL
  have hnot := not_isClosed_range_last_step
    (fun i : Fin (idx.1 + 1) ↦ D (Fin.castLE (Nat.succ_le_of_lt idx.2) i))
    (fun i j hij ↦ A (Fin.castLE _ i) (Fin.castLE _ j) (Fin.lt_def.mpr hij))
    μ
    (fun i ↦ h_cofg (Fin.castLE _ i.castSucc) (Fin.lt_def.mpr (Fin.castSucc_lt_last i)))
    (by
      have hlast : Fin.castLE (Nat.succ_le_of_lt idx.2) (Fin.last idx.1) = idx := Fin.ext rfl
      rw [hlast]
      exact h_not_closed)
  exact hnot hL.2

private lemma linearMap_exists_totalRightInverse {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] (f : E →ₗ[ℂ] F) :
    ∃ g : F →ₗ[ℂ] E, ∀ y ∈ LinearMap.range f, f (g y) = y := by
  obtain ⟨M, hM⟩ := (LinearMap.ker f).exists_isCompl
  obtain ⟨N, hN⟩ := (LinearMap.range f).exists_isCompl
  let q : (E ⧸ LinearMap.ker f) ≃ₗ[ℂ] M :=
    Submodule.quotientEquivOfIsCompl (LinearMap.ker f) M hM
  let s : LinearMap.range f →ₗ[ℂ] E :=
    M.subtype.comp (q.toLinearMap.comp f.quotKerEquivRange.symm.toLinearMap)
  let pR : F →ₗ[ℂ] LinearMap.range f := (LinearMap.range f).projectionOnto N hN
  refine ⟨s.comp pR, fun y hy ↦ ?_⟩
  have hpR : pR y = ⟨y, hy⟩ :=
    Submodule.projectionOnto_apply_left hN ⟨y, hy⟩
  change f (s (pR y)) = y
  rw [hpR]
  have hq_inv : ∀ u : E ⧸ LinearMap.ker f, (LinearMap.ker f).mkQ (q u : E) = u :=
    q.symm_apply_apply
  obtain ⟨x, hx⟩ := hy
  have hy_eq : f.quotKerEquivRange.symm ⟨y, ⟨x, hx⟩⟩ = (LinearMap.ker f).mkQ x := by
    apply f.quotKerEquivRange.injective
    rw [f.quotKerEquivRange.apply_symm_apply]
    ext
    exact hx.symm
  have hdiff : (q ((LinearMap.ker f).mkQ x) : E) - x ∈ LinearMap.ker f := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hq_inv, sub_self]
  calc f (s ⟨y, ⟨x, hx⟩⟩) = f (q (f.quotKerEquivRange.symm ⟨y, ⟨x, hx⟩⟩) : E) := rfl
    _ = f (q ((LinearMap.ker f).mkQ x) : E) := by rw [hy_eq]
    _ = f x := sub_eq_zero.mp (by rw [← map_sub]; exact hdiff)
    _ = y := hx

private lemma not_finiteDimensional_ker_last_step {m : ℕ} {Y : Fin (m + 1) → Type*}
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℂ (Y i)]
    (D : ∀ i : Fin (m + 1), Y i →L[ℂ] Y i) (A : UpperTriangularTuple Y) (μ : ℂ)
    (h_cofg : ∀ i : Fin m, (D i.castSucc - μ • 1).range.CoFG)
    (h_inf_ker : ¬ FiniteDimensional ℂ (D (Fin.last m) - μ • 1).ker) :
    ¬ FiniteDimensional ℂ (shiftOp (upperTriangularOp D A) μ).ker := by
  let P : ∀ i : Fin (m + 1), Y i →L[ℂ] Y i := fun i ↦ shiftOp (D i) μ
  have hP_cofg : ∀ i : Fin m, (P i.castSucc).range.CoFG := fun i ↦ by
    simpa [P, range_shiftOp_eq_range_sub] using h_cofg i
  have hP_inf : ¬ FiniteDimensional ℂ (P (Fin.last m)).ker := by
    rw [ker_shiftOp_eq_ker_sub]
    exact h_inf_ker
  choose sec hsec using fun i : Fin m ↦
    linearMap_exists_totalRightInverse (P i.castSucc).toLinearMap
  have hdesc : ∀ (k : ℕ) (hk : k ≤ m),
      ∃ (V : Submodule ℂ (Y (Fin.last m)))
        (x : ∀ j : Fin (m + 1), Y (Fin.last m) →ₗ[ℂ] Y j),
        V ≤ (P (Fin.last m)).ker ∧
        ¬ FiniteDimensional ℂ V ∧
        x (Fin.last m) = LinearMap.id ∧
        (∀ (j : Fin (m + 1)), m - k ≤ j.1 → ∀ v ∈ V,
          (P j (x j v) +
            ∑ l : Fin (m + 1), if hlt : j < l then (-A j l hlt) (x l v) else 0) = 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨(P (Fin.last m)).ker, Function.update 0 (Fin.last m) LinearMap.id,
        le_rfl, hP_inf, Function.update_self _ _ _, ?_⟩
      intro j hj v hv
      have hj_eq : j = Fin.last m :=
        Fin.ext (le_antisymm (Nat.lt_succ_iff.mp j.2) (by simpa using hj))
      subst hj_eq
      rw [Function.update_self]
      have hv0 : P (Fin.last m) v = 0 := hv
      rw [LinearMap.id_apply, hv0, zero_add]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      split_ifs with hlt
      · exact absurd hlt (not_lt.mpr (Fin.le_last l))
      · rfl
    | succ r ih =>
      intro hrm
      obtain ⟨V', x', hV'_le, hV'_inf, hx'_last, hx'_eq⟩ := ih (Nat.le_of_succ_le hrm)
      let i₀ : Fin m := ⟨m - (r + 1), by omega⟩
      have hi₀_val : (i₀.castSucc).1 = m - (r + 1) := rfl
      let rhs : Y (Fin.last m) →ₗ[ℂ] Y i₀.castSucc :=
        ∑ l : Fin (m + 1), if hlt : i₀.castSucc < l then
          (-A i₀.castSucc l hlt).toLinearMap.comp (x' l)
        else 0
      let qMap : Y (Fin.last m) →ₗ[ℂ] (Y i₀.castSucc ⧸ (P i₀.castSucc).range) :=
        (P i₀.castSucc).range.mkQ.comp rhs
      let φ : V' →ₗ[ℂ] (Y i₀.castSucc ⧸ (P i₀.castSucc).range) := qMap.domRestrict V'
      have : FiniteDimensional ℂ (Y i₀.castSucc ⧸ (P i₀.castSucc).range) := hP_cofg i₀
      have hker_inf : ¬ FiniteDimensional ℂ (LinearMap.ker φ) := by
        intro hker_fin
        have : FiniteDimensional ℂ (LinearMap.range φ) :=
          Submodule.finiteDimensional_of_le (le_top : LinearMap.range φ ≤ ⊤)
        have : FiniteDimensional ℂ (V' ⧸ LinearMap.ker φ) :=
          (LinearMap.quotKerEquivRange φ).symm.finiteDimensional
        exact hV'_inf (Module.Finite.of_submodule_quotient (LinearMap.ker φ))
      let V : Submodule ℂ (Y (Fin.last m)) := V' ⊓ LinearMap.ker qMap
      have hV_map : (LinearMap.ker φ).map V'.subtype = V := by
        ext u
        simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
          Submodule.coe_subtype, Subtype.exists, exists_prop, Submodule.mem_inf, V, φ]
        exact ⟨fun ⟨a, haV', hqa, hau⟩ ↦ hau ▸ ⟨haV', hqa⟩,
          fun ⟨huV', hqu⟩ ↦ ⟨u, huV', hqu, rfl⟩⟩
      have hV_equiv : LinearMap.ker φ ≃ₗ[ℂ] V :=
        LinearEquiv.ofBijective
          ((V'.subtype.domRestrict (LinearMap.ker φ)).codRestrict V fun a ↦
            hV_map ▸ Submodule.mem_map_of_mem a.2)
          ⟨fun a b h ↦ Subtype.ext (Subtype.ext
            (congrArg (fun u : V ↦ (u : Y (Fin.last m))) h)),
           fun ⟨u, hu⟩ ↦ by
             obtain ⟨a, ha, rfl⟩ := hV_map ▸ hu
             exact ⟨⟨a, ha⟩, Subtype.ext rfl⟩⟩
      have hV_inf : ¬ FiniteDimensional ℂ V := fun hV_fin ↦
        hker_inf hV_equiv.symm.finiteDimensional
      let xi₀ : Y (Fin.last m) →ₗ[ℂ] Y i₀.castSucc := -((sec i₀).comp rhs)
      let x : ∀ j : Fin (m + 1), Y (Fin.last m) →ₗ[ℂ] Y j :=
        Function.update x' i₀.castSucc xi₀
      refine ⟨V, x, inf_le_left.trans hV'_le, hV_inf, ?_, ?_⟩
      · have hne : Fin.last m ≠ i₀.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last i₀)
        dsimp only [x]
        rw [Function.update_of_ne hne, hx'_last]
      · intro j hj v hv
        by_cases hj_eq : j = i₀.castSucc
        · subst hj_eq
          dsimp only [x]
          rw [Function.update_self]
          have hmem_range : rhs v ∈ LinearMap.range (P i₀.castSucc).toLinearMap := by
            have hq0 : qMap v = 0 := hv.2
            exact (Submodule.Quotient.mk_eq_zero (P i₀.castSucc).range).mp hq0
          have hPxi₀ : P i₀.castSucc (xi₀ v) = -rhs v := by
            simp only [xi₀, LinearMap.neg_apply, LinearMap.comp_apply, map_neg]
            congr 1
            exact hsec i₀ (rhs v) hmem_range
          rw [hPxi₀, neg_add_eq_zero]
          simp only [rhs, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          split_ifs with hlt
          · rw [Function.update_of_ne hlt.ne', LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
          · rfl
        · have hj_gt : m - r ≤ j.1 := by
            have hne : j.1 ≠ m - (r + 1) := fun h ↦ hj_eq (Fin.ext h)
            omega
          dsimp only [x]
          rw [Function.update_of_ne hj_eq]
          have hsum_eq :
              (∑ l : Fin (m + 1), if hlt : j < l then
                (-A j l hlt) (Function.update x' i₀.castSucc xi₀ l v) else 0) =
              ∑ l : Fin (m + 1), if hlt : j < l then (-A j l hlt) (x' l v) else 0 := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            split_ifs with hlt
            · have hl_ne : l ≠ i₀.castSucc := by
                intro h; subst h; omega
              rw [Function.update_of_ne hl_ne]
            · rfl
          rw [hsum_eq]
          exact hx'_eq j hj_gt v hv.1
  obtain ⟨V, x, hV_le, hV_inf, hx_last, hx_eq⟩ := hdesc m le_rfl
  let emb : V →ₗ[ℂ] (shiftOp (upperTriangularOp D A) μ).ker :=
    { toFun := fun v ↦ ⟨fun j ↦ x j v.1, by
        rw [LinearMap.mem_ker]
        ext j
        rw [shiftOp_upperTriangularOp]
        change upperTriangularOp (fun i ↦ shiftOp (D i) μ) (fun i j h ↦ -A i j h)
          (fun j ↦ x j v.1) j = 0
        rw [upperTriangularOp_apply]
        exact hx_eq j (Nat.sub_self m ▸ Nat.zero_le _) v.1 v.2⟩,
      map_add' := fun v₁ v₂ ↦ Subtype.ext (funext fun j ↦ map_add _ v₁.1 v₂.1),
      map_smul' := fun c v ↦ Subtype.ext (funext fun j ↦ map_smul _ c v.1) }
  have hemb_inj : Function.Injective emb := by
    intro v₁ v₂ h
    have hlast : (emb v₁).1 (Fin.last m) = (emb v₂).1 (Fin.last m) :=
      congrArg (fun u ↦ u.1 (Fin.last m)) h
    change x (Fin.last m) v₁.1 = x (Fin.last m) v₂.1 at hlast
    rw [hx_last] at hlast
    exact Subtype.ext hlast
  intro hker_fin
  exact hV_inf (FiniteDimensional.of_injective emb hemb_inj)

/-- ($\Delta_{k2}$) If $D_s - \lambda$ has finite-codimensional range for $s < k$ and
$\alpha(D_k - \lambda) = \infty$, then $\lambda \in \sigma_{le}(T_n^d(A))$ for every
$A \in \mathcal{B}_n$. -/
theorem mem_leftEssentialSpectrum_upperTriangularOp_of_cofg_and_infinite_nullity
    {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (μ : ℂ) (idx : Fin n)
    (h_cofg : ∀ s : Fin n, s < idx → (D s - μ • 1).range.CoFG)
    (h_inf_ker : ¬ FiniteDimensional ℂ (D idx - μ • 1).ker)
    (A : UpperTriangularTuple X) :
    μ ∈ leftEssentialSpectrum (upperTriangularOp D A) := by
  have hlead := leftEssentialSpectrum_leadingBlock_subset D A (idx.1 + 1) (Nat.succ_le_of_lt idx.2)
  apply hlead
  rw [mem_leftEssentialSpectrum_iff]
  intro hL
  have hnot := not_finiteDimensional_ker_last_step
    (fun i : Fin (idx.1 + 1) ↦ D (Fin.castLE (Nat.succ_le_of_lt idx.2) i))
    (fun i j hij ↦ A (Fin.castLE _ i) (Fin.castLE _ j) (Fin.lt_def.mpr hij))
    μ
    (fun i ↦ h_cofg (Fin.castLE _ i.castSucc) (Fin.lt_def.mpr (Fin.castSucc_lt_last i)))
    (by
      have hlast : Fin.castLE (Nat.succ_le_of_lt idx.2) (Fin.last idx.1) = idx := Fin.ext rfl
      rw [hlast]
      exact h_inf_ker)
  exact hnot ((isLeftFredholm_iff _).mp hL).1

private lemma natCast_sum_toNat {ι : Type*} (s : Finset ι) (f : ι → ℕ∞) (hf : ∀ i ∈ s, f i ≠ ⊤) :
    ((∑ i ∈ s, (f i).toNat : ℕ) : ℕ∞) = ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add,
      ENat.natCast_toNat (hf a (Finset.mem_insert_self a t)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- ($\Delta_{n+1}$) If $\lambda \in \bigcap_{s=1}^n \rho_{le}(D_s)$ and
$\sum_{s=1}^n \beta(D_s - \lambda) < \sum_{s=1}^n \alpha(D_s - \lambda)$, then
$\lambda \in \sigma_{lw}(T_n^d(A))$ for every $A \in \mathcal{B}_n$. -/
theorem mem_leftWeylSpectrum_upperTriangularOp_of_sum_deficiency_lt_sum_nullity
    {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (μ : ℂ)
    (h_not_le : ∀ i : Fin n, μ ∉ leftEssentialSpectrum (D i))
    (h_lt : ∑ i : Fin n, (D i - μ • 1).deficiency < ∑ i : Fin n, (D i - μ • 1).nullity)
    (A : UpperTriangularTuple X) :
    μ ∈ leftWeylSpectrum (upperTriangularOp D A) := by
  have h_def_lt_top : ∀ i : Fin n, (D i - μ • 1).deficiency < ⊤ := by
    intro i
    have hsum_lt : ∑ j : Fin n, (D j - μ • 1).deficiency < ⊤ :=
      lt_of_lt_of_le h_lt le_top
    have hle : (D i - μ • 1).deficiency ≤ ∑ j : Fin n, (D j - μ • 1).deficiency :=
      Finset.single_le_sum (f := fun j : Fin n ↦ (D j - μ • 1).deficiency)
        (fun _ _ ↦ bot_le) (Finset.mem_univ i)
    exact lt_of_le_of_lt hle hsum_lt
  have h_fred : ∀ i : Fin n, (D i - μ • 1).IsFredholm := by
    intro i
    have hL : IsLeftFredholm (shiftOp (D i) μ) := by
      simpa [mem_leftEssentialSpectrum_iff] using h_not_le i
    have hker : FiniteDimensional ℂ (D i - μ • 1).ker := by
      rw [← ker_shiftOp_eq_ker_sub]
      exact ((isLeftFredholm_iff _).mp hL).1
    have hcoker : (D i - μ • 1).range.CoFG :=
      ((D i - μ • 1).deficiency_lt_top_iff).mp (h_def_lt_top i)
    exact .of_finite_ker_coker _ hker hcoker
  obtain ⟨hM_fred, hM_idx⟩ :=
    isFredholm_upperTriangularOp_and_index_eq_sum (fun i ↦ D i - μ • 1) A h_fred
  have h_null_lt_top : ∀ i : Fin n, (D i - μ • 1).nullity < ⊤ := fun i ↦
    ((D i - μ • 1).nullity_lt_top_iff).mpr (h_fred i).finite_ker
  have hsum_nat_lt :
      ∑ i : Fin n, ((D i - μ • 1).deficiency).toNat <
        ∑ i : Fin n, ((D i - μ • 1).nullity).toNat := by
    rw [← Nat.cast_lt (α := ℕ∞),
      natCast_sum_toNat Finset.univ _ (fun i _ ↦ (h_def_lt_top i).ne),
      natCast_sum_toNat Finset.univ _ (fun i _ ↦ (h_null_lt_top i).ne)]
    exact h_lt
  have hM_idx_pos : 0 < (upperTriangularOp (fun i ↦ D i - μ • 1) A).index := by
    rw [hM_idx]
    have hterm : ∀ i : Fin n,
        (D i - μ • 1).index =
          (((D i - μ • 1).nullity).toNat : ℤ) - (((D i - μ • 1).deficiency).toNat : ℤ) := by
      intro i
      rw [index_def, LinearMap.index_eq_finrank_sub,
        (D i - μ • 1).nullity_def, (D i - μ • 1).deficiency_def,
        LinearMap.toNat_nullity_eq_finrank, LinearMap.toNat_deficiency_eq_finrank]
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hcast : (∑ i : Fin n, ((D i - μ • 1).deficiency).toNat : ℤ) <
        (∑ i : Fin n, ((D i - μ • 1).nullity).toNat : ℤ) := by
      exact_mod_cast hsum_nat_lt
    linarith
  have hshift_eq : shiftOp (upperTriangularOp D A) μ =
      -(upperTriangularOp (fun i ↦ D i - μ • 1) A) := by
    ext x i
    simp [shiftOp_apply, upperTriangularOp_apply]
    abel
  intro hW
  rw [isLeftWeyl_iff_extendedIndex_le_zero, hshift_eq] at hW
  have hneg_fred : (-(upperTriangularOp (fun i ↦ D i - μ • 1) A)).IsFredholm := hM_fred.neg
  rw [extendedIndex_of_isFredholm hneg_fred, index_neg] at hW
  exact absurd hM_idx_pos (not_lt.mpr (Int.cast_nonpos.mp (EReal.coe_nonpos.mp hW.2)))

end LowerBounds

end Papers.arxiv_2108_12310
