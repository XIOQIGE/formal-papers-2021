module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anil Kumar Karn,
"Absolute compatibility and poincaré sphere", arXiv:2110.13108 (v1),
https://arxiv.org/abs/2110.13108. Original paper copyright (c) 2021 Anil Kumar Karn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13108.GeneratedAlgebra
public import Papers.arxiv_2110_13108.StrictProjections

/-!
# Operator Convex Combinations of Strict Projections and Main Decomposition Theorems

This module formalizes Theorems 1.3 and 1.4 (stated in Section 1 and proved in Section 3) of
`arXiv:2110.13108v1`.

## Main declarations

- `diagTwoHom_commute_matrixVNA`: centrality of diagonal amplifications in $M_2(\mathcal{M}_0)$
  for abelian $\mathcal{M}_0$.
- `isStrict_and_isAbsolutelyCompatible_of_strictProjection`: Theorem 1.3.
- `exists_strictProjection_decomposition_of_isAbsolutelyCompatible`: Theorem 1.4.

## Source correspondence

* `main.tex` (`arXiv:2110.13108v1`):
  * Sections 1 & 3, Theorem 1.3 (lines 105–111, 192–214):
    `isStrict_and_isAbsolutelyCompatible_of_strictProjection`.
  * Sections 1 & 3, Theorem 1.4 (lines 112–121, 216–239):
    `exists_strictProjection_decomposition_of_isAbsolutelyCompatible`.

## Formalization notes

None.
-/

public section

open scoped InnerProductSpace ComplexOrder NNReal Papers.arxiv_2110_13108

namespace Papers.arxiv_2110_13108

open VonNeumannAlgebra CStarAlgebra ContinuousLinearMap

section MainResultsSectionThree

section TheoremNine

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- When $\mathcal{M}_0$ is abelian, every diagonal amplification $x \otimes I_2$ ($x \in
\mathcal{M}_0$) commutes with every element of $M_2(\mathcal{M}_0)$. -/
theorem diagTwoHom_commute_matrixVNA {M₀ : VonNeumannAlgebra K} (hM₀ : M₀.IsAbelian)
    {x : K →L[ℂ] K} (hx : x ∈ M₀)
    {T : Hn K 2 →L[ℂ] Hn K 2} (hT : T ∈ M₀.matrixVNA 2) :
    Commute (diagTwoHom x) T := by
  have hx_center : x ∈ M₀.center := mem_center_iff.mpr
    ⟨hx, fun y hy ↦ hM₀.comm (hy.elim id fun h ↦ by rw [← star_star y]; exact star_mem h) hx⟩
  have hd_center : diagTwoHom x ∈ (M₀.matrixVNA 2).center := by
    rw [← SetLike.mem_coe, center_matrixVNA]; exact ⟨x, hx_center, rfl⟩
  exact ((mem_center_iff.mp hd_center).2 T (Or.inl hT)).symm

private lemma apply_eq_zero_iff_inner_eq_zero {T : K →L[ℂ] K} (hpos : 0 ≤ T) {ξ : K} :
    T ξ = 0 ↔ ⟪T ξ, ξ⟫_ℂ = 0 := by
  refine ⟨fun h ↦ by rw [h, inner_zero_left], fun h ↦ ?_⟩
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt T) := (CFC.sqrt_nonneg T).isSelfAdjoint
  have hsq_ξ : (CFC.sqrt T * CFC.sqrt T) ξ = T ξ :=
    congrArg (fun S : K →L[ℂ] K ↦ S ξ) (CFC.sqrt_mul_sqrt_self T hpos)
  have hnorm : ‖CFC.sqrt T ξ‖ ^ 2 = 0 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hsqrt_sa.star_eq]
    change RCLike.re ⟪(CFC.sqrt T * CFC.sqrt T) ξ, ξ⟫_ℂ = 0
    rw [hsq_ξ, h, map_zero]
  rw [← hsq_ξ]
  change CFC.sqrt T (CFC.sqrt T ξ) = 0
  rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm), map_zero]

private lemma eq_zero_of_add_apply_eq_zero {T₁ T₂ : K →L[ℂ] K}
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) {ξ : K} (h : (T₁ + T₂) ξ = 0) :
    T₁ ξ = 0 ∧ T₂ ξ = 0 := by
  have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.mp hT₁).inner_nonneg_left ξ
  have h2 := (ContinuousLinearMap.nonneg_iff_isPositive.mp hT₂).inner_nonneg_left ξ
  have hsum : ⟪T₁ ξ, ξ⟫_ℂ + ⟪T₂ ξ, ξ⟫_ℂ = 0 := by
    rw [← inner_add_left, ← add_apply, h, inner_zero_left]
  exact ⟨(apply_eq_zero_iff_inner_eq_zero hT₁).mpr
      (le_antisymm ((le_add_of_nonneg_right h2).trans_eq hsum) h1),
    (apply_eq_zero_iff_inner_eq_zero hT₂).mpr
      (le_antisymm ((le_add_of_nonneg_left h1).trans_eq hsum) h2)⟩

private lemma isStrict_convex_pivotalProjZero_of_strictProjection
    {M₀ : VonNeumannAlgebra K} (hM₀ : M₀.IsAbelian)
    {x₀ : K →L[ℂ] K} (hx₀ : IsStrict M₀ x₀) (hx₀0 : 0 ≤ x₀) (hx₀1 : x₀ ≤ 1)
    {P : Hn K 2 →L[ℂ] Hn K 2} (hP : IsStrictProjection M₀ P) :
    let A := diagTwoHom (1 - x₀) * pivotalProjZero + diagTwoHom x₀ * P
    A ∈ M₀.matrixVNA 2 ∧ 0 ≤ A ∧ A ≤ 1 ∧ IsStrict (M₀.matrixVNA 2) A := by
  dsimp only
  set A := diagTwoHom (1 - x₀) * pivotalProjZero + diagTwoHom x₀ * P
  have h1x₀ : IsStrict M₀ (1 - x₀) := hx₀.one_sub hx₀0
  have hA_mem : A ∈ M₀.matrixVNA 2 := add_mem
    (mul_mem (diagTwoHom_mem_matrixVNA_iff.mpr h1x₀.mem) (pivotalProjZero_mem_matrixVNA M₀))
    (mul_mem (diagTwoHom_mem_matrixVNA_iff.mpr hx₀.mem) hP.mem)
  have hc1 : Commute (diagTwoHom (1 - x₀)) pivotalProjZero :=
    diagTwoHom_commute_matrixVNA hM₀ h1x₀.mem (pivotalProjZero_mem_matrixVNA M₀)
  have hc2 : Commute (diagTwoHom x₀) P := diagTwoHom_commute_matrixVNA hM₀ hx₀.mem hP.mem
  have hT1_0 : 0 ≤ diagTwoHom (1 - x₀) * pivotalProjZero :=
    hc1.mul_nonneg (diagTwoHom_nonneg_iff.mpr (sub_nonneg.mpr hx₀1))
      isStarProjection_pivotalProjZero.nonneg
  have hT2_0 : 0 ≤ diagTwoHom x₀ * P :=
    hc2.mul_nonneg (diagTwoHom_nonneg_iff.mpr hx₀0) hP.isStarProjection.nonneg
  have hA0 : 0 ≤ A := add_nonneg hT1_0 hT2_0
  have h1A_eq : 1 - A =
      diagTwoHom (1 - x₀) * (1 - pivotalProjZero) + diagTwoHom x₀ * (1 - P) := by
    have hsum : diagTwoHom (1 - x₀) + diagTwoHom x₀ = 1 := by
      rw [← diagTwoHom_add, sub_add_cancel, diagTwoHom_one]
    calc 1 - A = (diagTwoHom (1 - x₀) + diagTwoHom x₀) -
            (diagTwoHom (1 - x₀) * pivotalProjZero + diagTwoHom x₀ * P) := by rw [hsum]
      _ = diagTwoHom (1 - x₀) * (1 - pivotalProjZero) + diagTwoHom x₀ * (1 - P) := by
            noncomm_ring
  have hS1_0 : 0 ≤ diagTwoHom (1 - x₀) * (1 - pivotalProjZero) :=
    ((Commute.one_right _).sub_right hc1).mul_nonneg
      (diagTwoHom_nonneg_iff.mpr (sub_nonneg.mpr hx₀1))
      isStarProjection_pivotalProjZero.one_sub.nonneg
  have hS2_0 : 0 ≤ diagTwoHom x₀ * (1 - P) :=
    ((Commute.one_right _).sub_right hc2).mul_nonneg
      (diagTwoHom_nonneg_iff.mpr hx₀0) hP.isStarProjection.one_sub.nonneg
  have hA1 : A ≤ 1 := sub_nonneg.mp (by rw [h1A_eq]; exact add_nonneg hS1_0 hS2_0)
  have hker_1x₀ : (1 - x₀).ker = ⊥ :=
    ((isStrict_iff_ker_eq_bot_of_nonneg h1x₀.mem (sub_nonneg.mpr hx₀1)).mp h1x₀).2.1
  have hker_x₀ : x₀.ker = ⊥ :=
    ((isStrict_iff_ker_eq_bot_of_nonneg hx₀.mem hx₀0).mp hx₀).2.1
  have hker_p₁ : (P.piLpEntry 0 0).ker = ⊥ :=
    ((isStrict_iff_ker_eq_bot_of_nonneg hP.isStrict_piLpEntry_00.mem
      hP.nonneg_piLpEntry_00).mp hP.isStrict_piLpEntry_00).2.1
  have hker_1p₂ : (1 - P.piLpEntry 1 1).ker = ⊥ :=
    ((isStrict_iff_ker_eq_bot_of_nonneg hP.isStrict_piLpEntry_11.mem
      hP.nonneg_piLpEntry_11).mp hP.isStrict_piLpEntry_11).2.2
  have hker_A : A.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro ξ hξ
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hξ
    obtain ⟨hT1_ξ, hT2_ξ⟩ := eq_zero_of_add_apply_eq_zero hT1_0 hT2_0 hξ
    have hξ1 : ξ 1 = 0 := (Submodule.eq_bot_iff _).mp hker_1x₀ _ <| by
      simpa [diagTwoHom_eq_mkMatrixTwo, pivotalProjZero_def] using
        congrArg (fun v ↦ v 1) hT1_ξ
    have hξ0 : ξ 0 = 0 := (Submodule.eq_bot_iff _).mp hker_p₁ _ <|
      (Submodule.eq_bot_iff _).mp hker_x₀ _ <| LinearMap.mem_ker.mpr <| by
        have := congrArg (fun v ↦ v 0) hT2_ξ
        have hs0 : (PiLp.single 2 1 (0 : K) : Hn K 2) = 0 := by ext i; fin_cases i <;> simp
        rw [eq_mkMatrixTwo_piLpEntry P, diagTwoHom_eq_mkMatrixTwo, mkMatrixTwo_mul,
          mkMatrixTwo_apply_zero, hξ1] at this
        simpa [hs0] using this
    ext i; fin_cases i <;> assumption
  have hker_1A : (1 - A).ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro ξ hξ
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hξ
    obtain ⟨hS1_ξ, hS2_ξ⟩ := eq_zero_of_add_apply_eq_zero hS1_0 hS2_0 (h1A_eq ▸ hξ)
    have hξ0 : ξ 0 = 0 := (Submodule.eq_bot_iff _).mp hker_1x₀ _ <| by
      simpa [diagTwoHom_eq_mkMatrixTwo, pivotalProjZero_def] using
        congrArg (fun v ↦ v 0) hS1_ξ
    have hξ1 : ξ 1 = 0 := (Submodule.eq_bot_iff _).mp hker_1p₂ _ <|
      (Submodule.eq_bot_iff _).mp hker_x₀ _ <| LinearMap.mem_ker.mpr <| by
        have := congrArg (fun v ↦ v 1) hS2_ξ
        have hs0 : (PiLp.single 2 0 (0 : K) : Hn K 2) = 0 := by ext i; fin_cases i <;> simp
        rw [eq_mkMatrixTwo_piLpEntry P, diagTwoHom_eq_mkMatrixTwo, ← mkMatrixTwo_one,
          ← mkMatrixTwo_sub, mkMatrixTwo_mul, mkMatrixTwo_apply_one, hξ0] at this
        simpa [hs0, mul_apply_eq_comp] using this
    ext i; fin_cases i <;> assumption
  exact ⟨hA_mem, hA0, hA1,
    (isStrict_iff_ker_eq_bot_of_nonneg hA_mem hA0).mpr ⟨hA1, hker_A, hker_1A⟩⟩

private lemma abs_diagTwoHom_mul_invol {d : K →L[ℂ] K} (hd : 0 ≤ d)
    {J : Hn K 2 →L[ℂ] Hn K 2} (hJ_sa : IsSelfAdjoint J) (hJ_sq : J * J = 1)
    (hcomm : Commute (diagTwoHom d) J) :
    CFC.abs (diagTwoHom d * J) = diagTwoHom d := by
  rw [CFC.abs]
  refine CFC.sqrt_unique ?_ (diagTwoHom_nonneg_iff.mpr hd)
  rw [star_mul, hJ_sa.star_eq, (diagTwoHom_nonneg_iff.mpr hd).isSelfAdjoint.star_eq]
  have h1 : J * (J * diagTwoHom d) = diagTwoHom d := by rw [← mul_assoc, hJ_sq, one_mul]
  calc diagTwoHom d * diagTwoHom d
      = (J * (J * diagTwoHom d)) * diagTwoHom d := by rw [h1]
    _ = (J * (diagTwoHom d * J)) * diagTwoHom d := by rw [hcomm.eq]
    _ = (J * diagTwoHom d) * (J * diagTwoHom d) := by simp only [mul_assoc]
    _ = (J * diagTwoHom d) * (diagTwoHom d * J) := by rw [hcomm.eq]

/-- **Theorem 1.3.** Let $\mathcal{M}_0$ be an abelian von Neumann algebra and let
$$A = \left((1 - x_0) \otimes I_2\right) P_0 + (x_0 \otimes I_2) P, \qquad
B = \left((1 - x_0) \otimes I_2\right) P_0 + (x_0 \otimes I_2) P'$$
for some strict element $x_0 \in \mathcal{M}_0^+$ and a strict projection $P$ in
$M_2(\mathcal{M}_0)$, where $P_0 = \begin{bmatrix} 0 & 0 \\ 0 & 1 \end{bmatrix}$ and
$P' = I_2 - P$. Then $A, B \in [0, I_2]_{M_2(\mathcal{M}_0)}$ are strict elements of
$M_2(\mathcal{M}_0)^+$ and $A$ is absolutely compatible with $B$. -/
theorem isStrict_and_isAbsolutelyCompatible_of_strictProjection
    {M₀ : VonNeumannAlgebra K} (hM₀ : M₀.IsAbelian)
    {x₀ : K →L[ℂ] K} (hx₀ : IsStrict M₀ x₀) (hx₀0 : 0 ≤ x₀)
    {P : Hn K 2 →L[ℂ] Hn K 2} (hP : IsStrictProjection M₀ P) :
    let A := diagTwoHom (1 - x₀) * pivotalProjZero + diagTwoHom x₀ * P
    let B := diagTwoHom (1 - x₀) * pivotalProjZero + diagTwoHom x₀ * (1 - P)
    A ∈ M₀.matrixVNA 2 ∧ B ∈ M₀.matrixVNA 2 ∧
      0 ≤ A ∧ A ≤ 1 ∧ 0 ≤ B ∧ B ≤ 1 ∧
      IsStrict (M₀.matrixVNA 2) A ∧ IsStrict (M₀.matrixVNA 2) B ∧
      IsAbsolutelyCompatible A B := by
  dsimp only
  have hx₀1 : x₀ ≤ 1 := hx₀.le_one hx₀0
  set A := diagTwoHom (1 - x₀) * pivotalProjZero + diagTwoHom x₀ * P
  set B := diagTwoHom (1 - x₀) * pivotalProjZero + diagTwoHom x₀ * (1 - P)
  obtain ⟨hA_mem, hA0, hA1, hA_strict⟩ :=
    isStrict_convex_pivotalProjZero_of_strictProjection hM₀ hx₀ hx₀0 hx₀1 hP
  obtain ⟨hB_mem, hB0, hB1, hB_strict⟩ :=
    isStrict_convex_pivotalProjZero_of_strictProjection hM₀ hx₀ hx₀0 hx₀1 hP.one_sub
  have habs_diff : CFC.abs (A - B) = diagTwoHom x₀ := by
    have hAB : A - B = diagTwoHom x₀ * (2 • P - 1) := by dsimp only [A, B]; noncomm_ring
    rw [hAB]
    refine abs_diagTwoHom_mul_invol hx₀0
      (by rw [two_smul]; simp [IsSelfAdjoint, hP.isStarProjection.isSelfAdjoint.star_eq]) ?_
      (diagTwoHom_commute_matrixVNA hM₀ hx₀.mem
        (sub_mem (nsmul_mem hP.mem 2) (one_mem (M₀.matrixVNA 2))))
    calc (2 • P - 1) * (2 • P - 1)
        = (P + P - 1) * (P + P - 1) := by rw [two_smul]
      _ = 4 • (P * P) - 4 • P + 1 := by noncomm_ring
      _ = 1 := by rw [hP.isStarProjection.isIdempotentElem.eq]; abel
  have habs_sum : CFC.abs (1 - A - B) = diagTwoHom (1 - x₀) := by
    have h1AB : 1 - A - B = diagTwoHom (1 - x₀) * (1 - 2 • pivotalProjZero) := by
      have hsum : diagTwoHom (1 - x₀) + diagTwoHom x₀ = 1 := by
        rw [← diagTwoHom_add, sub_add_cancel, diagTwoHom_one]
      calc 1 - A - B = (diagTwoHom (1 - x₀) + diagTwoHom x₀) - A - B := by rw [hsum]
        _ = diagTwoHom (1 - x₀) * (1 - 2 • pivotalProjZero) := by
              dsimp only [A, B]; rw [two_smul]; noncomm_ring
    have hJ0_eq : (1 : Hn K 2 →L[ℂ] Hn K 2) - 2 • pivotalProjZero = mkMatrixTwo 1 0 0 (-1) := by
      ext w i; fin_cases i <;> simp [pivotalProjZero_def, two_smul]
    rw [h1AB, hJ0_eq]
    refine abs_diagTwoHom_mul_invol (sub_nonneg.mpr hx₀1) (by simp [IsSelfAdjoint]) (by simp)
      (hJ0_eq ▸ diagTwoHom_commute_matrixVNA hM₀ (sub_mem (one_mem M₀) hx₀.mem)
        (sub_mem (one_mem (M₀.matrixVNA 2)) (nsmul_mem (pivotalProjZero_mem_matrixVNA M₀) 2)))
  refine ⟨hA_mem, hB_mem, hA0, hA1, hB0, hB1, hA_strict, hB_strict, ?_⟩
  rw [isAbsolutelyCompatible_iff]
  refine ⟨hA0, hA1, hB0, hB1, ?_⟩
  rw [habs_diff, habs_sum, ← diagTwoHom_add, add_sub_cancel, diagTwoHom_one]

end TheoremNine

section TheoremTen

private lemma le_one_of_sq_le_one {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {x : K →L[ℂ] K} (hx0 : 0 ≤ x) (hsq : x ^ 2 ≤ 1) : x ≤ 1 := by
  have hsa : IsSelfAdjoint x := hx0.isSelfAdjoint
  rw [CFC.le_one_iff (R := ℝ) x hsa]
  have hcfc : cfc (fun t : ℝ ↦ t ^ 2) x ≤ cfc (fun _ : ℝ ↦ (1 : ℝ)) x := by
    rw [cfc_pow_id (R := ℝ) x 2 hsa, cfc_const 1 x hsa]
    simpa [Algebra.algebraMap_eq_smul_one] using hsq
  rw [cfc_le_iff (fun t : ℝ ↦ t ^ 2) (fun _ : ℝ ↦ (1 : ℝ)) x] at hcfc
  intro t ht
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hx0 ht
  have htsq : t ^ 2 ≤ 1 := hcfc t ht
  nlinarith

private lemma nonneg_of_inner_mul_sqrt_nonneg {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {M₀ : VonNeumannAlgebra K} (hM₀ : M₀.IsAbelian)
    {x₀ u : K →L[ℂ] K} (hx₀ : IsStrict M₀ x₀) (hx₀0 : 0 ≤ x₀)
    (huM : u ∈ M₀) (hxu0 : 0 ≤ CFC.sqrt x₀ * u) : 0 ≤ u := by
  have hs₀M : CFC.sqrt x₀ ∈ M₀ := by
    rw [CFC.sqrt_eq_real_sqrt x₀ hx₀0, cfcₙ_eq_cfc]; exact M₀.cfc_mem Real.sqrt hx₀.mem
  have hs₀_st : IsStrict M₀ (CFC.sqrt x₀) :=
    (isStrict_sqrt_iff hx₀.mem hx₀0 (hx₀.le_one hx₀0)).mpr hx₀
  have hu_sa : IsSelfAdjoint u := by
    rw [IsSelfAdjoint, ← sub_eq_zero]
    refine hs₀_st.mul_eq_zero_left ?_
    have hst : star (CFC.sqrt x₀ * u) = CFC.sqrt x₀ * u := hxu0.isSelfAdjoint.star_eq
    rw [star_mul, (CFC.sqrt_nonneg x₀).isSelfAdjoint.star_eq,
      hM₀.comm (star_mem huM) hs₀M] at hst
    rw [mul_sub, hst, sub_self]
  set r₀ := CFC.sqrt (CFC.sqrt x₀)
  have hr₀0 : 0 ≤ r₀ := CFC.sqrt_nonneg _
  have hr₀_sa : IsSelfAdjoint r₀ := hr₀0.isSelfAdjoint
  have hr₀_sq : r₀ * r₀ = CFC.sqrt x₀ := CFC.sqrt_mul_sqrt_self _ (CFC.sqrt_nonneg x₀)
  have hr₀M : r₀ ∈ M₀ := by
    dsimp only [r₀]
    rw [CFC.sqrt_eq_real_sqrt _ (CFC.sqrt_nonneg x₀), cfcₙ_eq_cfc]
    exact M₀.cfc_mem Real.sqrt hs₀M
  have hr₀_strict : IsStrict M₀ r₀ :=
    (isStrict_sqrt_iff hs₀M (CFC.sqrt_nonneg x₀)
      (le_one_of_sq_le_one (CFC.sqrt_nonneg x₀)
        (by rw [sq, CFC.sqrt_mul_sqrt_self x₀ hx₀0]; exact hx₀.le_one hx₀0))).mpr hs₀_st
  have hcomm_r₀_u : Commute r₀ u := hM₀.comm hr₀M huM
  have hinner_range : ∀ ξ : K, 0 ≤ RCLike.re ⟪u (r₀ ξ), r₀ ξ⟫_ℂ := fun ξ ↦ by
    have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.mp hxu0).inner_nonneg_left ξ
    have h_eq : (CFC.sqrt x₀ * u) ξ = r₀ (u (r₀ ξ)) := by
      calc (CFC.sqrt x₀ * u) ξ = ((r₀ * r₀) * u) ξ := by rw [hr₀_sq]
        _ = (r₀ * (u * r₀)) ξ := by rw [mul_assoc, hcomm_r₀_u.eq]
        _ = r₀ (u (r₀ ξ)) := rfl
    rw [h_eq, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hr₀_sa.star_eq] at h1
    exact (Complex.nonneg_iff.mp h1).1
  have hr₀_ker : r₀.ker = ⊥ :=
    ((isStrict_iff_ker_eq_bot_of_nonneg hr₀_strict.mem hr₀0).mp hr₀_strict).2.1
  have hr₀_dense : DenseRange r₀ := by
    rw [denseRange_iff_closure_range]
    change closure (((r₀ : K →ₗ[ℂ] K).range : Submodule ℂ K) : Set K) = Set.univ
    have hcl_orth :
        (r₀.range : Submodule ℂ K).topologicalClosureᗮ = (r₀.range : Submodule ℂ K)ᗮ := by
      ext y
      simp only [Submodule.mem_orthogonal]
      refine ⟨fun hy x hx ↦ hy x ((r₀.range : Submodule ℂ K).le_topologicalClosure hx),
        fun hy x hx ↦ ?_⟩
      let S : Submodule ℂ K :=
        { carrier := {z : K | ⟪z, y⟫_ℂ = 0}
          zero_mem' := inner_zero_left y
          add_mem' := fun {z₁ z₂} hz₁ hz₂ ↦ by
            simp only [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
            rw [inner_add_left, hz₁, hz₂, add_zero]
          smul_mem' := fun c z hz ↦ by
            simp only [Set.mem_ofPred_eq] at hz ⊢
            rw [inner_smul_left, hz, mul_zero] }
      have hsub : (r₀.range : Submodule ℂ K) ≤ S := fun z hz ↦ hy z hz
      have hclosed : IsClosed (S : Set K) :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      exact (r₀.range : Submodule ℂ K).topologicalClosure_minimal hsub hclosed hx
    have : CompleteSpace (r₀.range : Submodule ℂ K).topologicalClosure :=
      (r₀.range : Submodule ℂ K).isClosed_topologicalClosure.completeSpace_coe
    rw [← Submodule.topologicalClosure_coe,
      ← (r₀.range : Submodule ℂ K).topologicalClosure.orthogonal_orthogonal,
      hcl_orth, r₀.orthogonal_range, ← ContinuousLinearMap.star_eq_adjoint, hr₀_sa.star_eq,
      hr₀_ker, Submodule.bot_orthogonal_eq_top]
    rfl
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨hu_sa, fun η ↦ hr₀_dense.induction_on η
    (isClosed_le continuous_const (RCLike.continuous_re.comp (u.continuous.inner continuous_id)))
    hinner_range⟩

private lemma exists_strictProjection_of_commuting_pair {K' : Type*} [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [CompleteSpace K']
    {M₀ : VonNeumannAlgebra K'} (hM₀_abel : M₀.IsAbelian) {a₀ b₀ : K' →L[ℂ] K'}
    (ha₀M : a₀ ∈ M₀) (hb₀M : b₀ ∈ M₀) (ha₀0 : 0 ≤ a₀) (hb₀0 : 0 ≤ b₀)
    (hcomm_a₀_b₀ : Commute a₀ b₀) (hab₀_le1 : a₀ ^ 2 + b₀ ^ 2 ≤ 1)
    (ha₀_st : IsStrict M₀ a₀) (hb₀_st : IsStrict M₀ b₀)
    (hab₀_st : IsStrict M₀ (a₀ ^ 2 + b₀ ^ 2)) :
    ∃ (P : Hn K' 2 →L[ℂ] Hn K' 2) (x₀ : K' →L[ℂ] K'),
      IsStrictProjection M₀ P ∧ IsStrict M₀ x₀ ∧ 0 ≤ x₀ ∧ x₀ ≤ 1 ∧
      (mkMatrixTwo (a₀ ^ 2) (a₀ * b₀) (a₀ * b₀) (1 - a₀ ^ 2) =
        diagTwoHom (1 - x₀) * pivotalProjZero + diagTwoHom x₀ * P) ∧
      (mkMatrixTwo (b₀ ^ 2) (-(a₀ * b₀)) (-(a₀ * b₀)) (1 - b₀ ^ 2) =
        diagTwoHom (1 - x₀) * pivotalProjZero + diagTwoHom x₀ * (1 - P)) := by
  set x₀ : K' →L[ℂ] K' := a₀ ^ 2 + b₀ ^ 2
  have hx₀M : x₀ ∈ M₀ := hab₀_st.mem
  have hx₀0 : 0 ≤ x₀ :=
    add_nonneg (CStarAlgebra.pow_nonneg a₀ 2 ha₀0) (CStarAlgebra.pow_nonneg b₀ 2 hb₀0)
  have hx₀1 : x₀ ≤ 1 := hab₀_le1
  have ha₀_sa : IsSelfAdjoint a₀ := ha₀0.isSelfAdjoint
  have hb₀_sa : IsSelfAdjoint b₀ := hb₀0.isSelfAdjoint
  set s₀ := CFC.sqrt x₀
  have hs₀0 : 0 ≤ s₀ := CFC.sqrt_nonneg x₀
  have hs₀_sq : s₀ * s₀ = x₀ := CFC.sqrt_mul_sqrt_self x₀ hx₀0
  have hs₀_st : IsStrict M₀ s₀ := (isStrict_sqrt_iff hx₀M hx₀0 hx₀1).mpr hab₀_st
  let W := mkMatrixTwo b₀ (-a₀) a₀ b₀
  have hWM : W ∈ M₀.matrixVNA 2 :=
    mkMatrixTwo_mem_matrixVNA_iff.mpr ⟨hb₀M, neg_mem ha₀M, ha₀M, hb₀M⟩
  have hWW : star W * W = diagTwoHom x₀ := by
    dsimp only [W]
    rw [mkMatrixTwo_star, mkMatrixTwo_mul, diagTwoHom_eq_mkMatrixTwo, mkMatrixTwo_inj]
    simp only [star_neg, ha₀_sa.star_eq, hb₀_sa.star_eq, neg_mul_neg]
    refine ⟨add_comm _ _, ?_, ?_, by simp only [sq, x₀]⟩
    · rw [mul_neg, hcomm_a₀_b₀.eq]; abel
    · rw [neg_mul, hcomm_a₀_b₀.eq]; abel
  have hW_mod : W.modulus = diagTwoHom s₀ := by
    rw [W.modulus_eq_abs, CFC.abs]
    refine CFC.sqrt_unique ?_ (diagTwoHom_nonneg_iff.mpr hs₀0)
    rw [← diagTwoHom_mul, hs₀_sq, hWW]
  let UW := W.polarFactor
  have hUW_mem : UW ∈ M₀.matrixVNA 2 := (M₀.matrixVNA 2).polarFactor_mem hWM
  have hW_pol : W = UW * diagTwoHom s₀ := by
    dsimp only [UW]
    rw [← hW_mod, ContinuousLinearMap.mul_def, W.polarFactor_comp_modulus]
  set u₁ := UW.piLpEntry 0 0
  set u₂ := UW.piLpEntry 0 1
  set u₃ := UW.piLpEntry 1 0
  set u₄ := UW.piLpEntry 1 1
  have hu₁M : u₁ ∈ M₀ := mem_matrixVNA_iff.mp hUW_mem 0 0
  have hu₂M : u₂ ∈ M₀ := mem_matrixVNA_iff.mp hUW_mem 0 1
  have hu₃M : u₃ ∈ M₀ := mem_matrixVNA_iff.mp hUW_mem 1 0
  have hu₄M : u₄ ∈ M₀ := mem_matrixVNA_iff.mp hUW_mem 1 1
  have hpol_entries := hW_pol
  rw [eq_mkMatrixTwo_piLpEntry UW, diagTwoHom_eq_mkMatrixTwo, mkMatrixTwo_mul] at hpol_entries
  dsimp only [W] at hpol_entries
  rw [mkMatrixTwo_inj] at hpol_entries
  simp only [mul_zero, add_zero, zero_add] at hpol_entries
  obtain ⟨hb₀_u1, hna₀_u2, ha₀_u3, hb₀_u4⟩ := hpol_entries
  have hb₀_s_u1 : b₀ = s₀ * u₁ := hb₀_u1.trans (hM₀_abel.comm hu₁M hs₀_st.mem)
  have ha₀_s_nu2 : a₀ = s₀ * (-u₂) := by
    rw [neg_eq_iff_eq_neg.mp hna₀_u2, hM₀_abel.comm hu₂M hs₀_st.mem, mul_neg]
  have ha₀_s_u3 : a₀ = s₀ * u₃ := ha₀_u3.trans (hM₀_abel.comm hu₃M hs₀_st.mem)
  have hb₀_s_u4 : b₀ = s₀ * u₄ := hb₀_u4.trans (hM₀_abel.comm hu₄M hs₀_st.mem)
  have hu₁_eq_u₄ : u₁ = u₄ := sub_eq_zero.mp <| hs₀_st.mul_eq_zero_left <| by
    rw [mul_sub, ← hb₀_s_u1, ← hb₀_s_u4, sub_self]
  have hu₂_eq_nu₃ : u₂ = -u₃ := by
    have h0 : u₂ + u₃ = 0 := hs₀_st.mul_eq_zero_left <| by
      rw [mul_add, ← ha₀_s_u3, show s₀ * u₂ = -a₀ by rw [ha₀_s_nu2, mul_neg, neg_neg],
        neg_add_cancel]
    calc u₂ = u₂ + u₃ - u₃ := (add_sub_cancel_right u₂ u₃).symm
      _ = -u₃ := by rw [h0, zero_sub]
  have hu₁₃_sq : u₁ ^ 2 + u₃ ^ 2 = 1 := by
    have hsq1 : b₀ ^ 2 = x₀ * u₁ ^ 2 := by
      calc b₀ ^ 2 = (s₀ * u₁) * (s₀ * u₁) := by rw [sq, hb₀_s_u1]
        _ = (s₀ * s₀) * (u₁ * u₁) := by
              rw [mul_assoc s₀ u₁, ← mul_assoc u₁ s₀, hM₀_abel.comm hu₁M hs₀_st.mem]
              simp only [mul_assoc]
        _ = x₀ * u₁ ^ 2 := by rw [hs₀_sq, sq]
    have hsq3 : a₀ ^ 2 = x₀ * u₃ ^ 2 := by
      calc a₀ ^ 2 = (s₀ * u₃) * (s₀ * u₃) := by rw [sq, ha₀_s_u3]
        _ = (s₀ * s₀) * (u₃ * u₃) := by
              rw [mul_assoc s₀ u₃, ← mul_assoc u₃ s₀, hM₀_abel.comm hu₃M hs₀_st.mem]
              simp only [mul_assoc]
        _ = x₀ * u₃ ^ 2 := by rw [hs₀_sq, sq]
    exact (sub_eq_zero.mp <| hab₀_st.mul_eq_zero_left <| by
      calc x₀ * (1 - (u₁ ^ 2 + u₃ ^ 2)) = x₀ - (x₀ * u₁ ^ 2 + x₀ * u₃ ^ 2) := by noncomm_ring
        _ = x₀ - (b₀ ^ 2 + a₀ ^ 2) := by rw [← hsq1, ← hsq3]
        _ = 0 := by dsimp only [x₀]; rw [add_comm (a₀ ^ 2), sub_self]).symm
  have hu₁0 : 0 ≤ u₁ :=
    nonneg_of_inner_mul_sqrt_nonneg hM₀_abel hab₀_st hx₀0 hu₁M (by rw [← hb₀_s_u1]; exact hb₀0)
  have hu₃0 : 0 ≤ u₃ :=
    nonneg_of_inner_mul_sqrt_nonneg hM₀_abel hab₀_st hx₀0 hu₃M (by rw [← ha₀_s_u3]; exact ha₀0)
  have hu₁_sa : IsSelfAdjoint u₁ := hu₁0.isSelfAdjoint
  have hu₃_sa : IsSelfAdjoint u₃ := hu₃0.isSelfAdjoint
  have hu₁1 : u₁ ≤ 1 := le_one_of_sq_le_one hu₁0
    (by rw [← hu₁₃_sq]; exact le_add_of_nonneg_right (CStarAlgebra.pow_nonneg u₃ 2 hu₃0))
  have hu₃1 : u₃ ≤ 1 := le_one_of_sq_le_one hu₃0
    (by rw [← hu₁₃_sq]; exact le_add_of_nonneg_left (CStarAlgebra.pow_nonneg u₁ 2 hu₁0))
  have hker_a₀ : a₀.ker = ⊥ := ((isStrict_iff_ker_eq_bot_of_nonneg ha₀M ha₀0).mp ha₀_st).2.1
  have hker_b₀ : b₀.ker = ⊥ := ((isStrict_iff_ker_eq_bot_of_nonneg hb₀M hb₀0).mp hb₀_st).2.1
  have hker_u₁ : u₁.ker = ⊥ := (Submodule.eq_bot_iff _).mpr fun ξ hξ ↦
    (Submodule.eq_bot_iff _).mp hker_b₀ ξ <| by
      have h1 : (s₀ * u₁) ξ = 0 := by
        change s₀ (u₁ ξ) = 0; rw [show u₁ ξ = 0 from hξ, map_zero]
      rwa [← hb₀_s_u1] at h1
  have hker_u₃ : u₃.ker = ⊥ := (Submodule.eq_bot_iff _).mpr fun ξ hξ ↦
    (Submodule.eq_bot_iff _).mp hker_a₀ ξ <| by
      have h1 : (s₀ * u₃) ξ = 0 := by
        change s₀ (u₃ ξ) = 0; rw [show u₃ ξ = 0 from hξ, map_zero]
      rwa [← ha₀_s_u3] at h1
  have hker_one_sub {v w : K' →L[ℂ] K'} (hsq : v ^ 2 + w ^ 2 = 1)
      (hw_sa : IsSelfAdjoint w) (hkw : w.ker = ⊥) : (1 - v).ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro ξ hξ
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hξ
    have hwsq_ξ : (w ^ 2) ξ = 0 := by
      have hsub : w ^ 2 = (1 + v) * (1 - v) := by
        calc w ^ 2 = 1 - v ^ 2 := eq_sub_of_add_eq' hsq
          _ = (1 + v) * (1 - v) := by noncomm_ring
      rw [hsub]; change (1 + v) ((1 - v) ξ) = 0; rw [show (1 - v) ξ = 0 from hξ, map_zero]
    have hwξ : w ξ = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, hw_sa.star_eq]
      change RCLike.re ⟪(w ^ 2) ξ, ξ⟫_ℂ = 0
      rw [hwsq_ξ, inner_zero_left, map_zero]
    exact (Submodule.eq_bot_iff _).mp hkw ξ hwξ
  have hu₁_st : IsStrict M₀ u₁ := (isStrict_iff_ker_eq_bot_of_nonneg hu₁M hu₁0).mpr
    ⟨hu₁1, hker_u₁, hker_one_sub hu₁₃_sq hu₃_sa hker_u₃⟩
  have hu₃_st : IsStrict M₀ u₃ := (isStrict_iff_ker_eq_bot_of_nonneg hu₃M hu₃0).mpr
    ⟨hu₃1, hker_u₃, hker_one_sub (add_comm (u₃ ^ 2) (u₁ ^ 2) ▸ hu₁₃_sq) hu₁_sa hker_u₁⟩
  have hUW_strict : IsStrictUnitary M₀ UW := by
    have hUW_eq : UW = mkMatrixTwo u₁ (-u₃) u₃ u₁ := by
      calc UW = mkMatrixTwo u₁ u₂ u₃ u₄ := eq_mkMatrixTwo_piLpEntry UW
        _ = mkMatrixTwo u₁ (-u₃) u₃ u₁ := by rw [hu₂_eq_nu₃, hu₁_eq_u₄]
    rw [isStrictUnitary_iff]
    refine ⟨hUW_mem, ?_, ?_, hu₁_st, ?_, hu₃_st, ?_⟩
    · rw [hUW_eq, mkMatrixTwo_star, mkMatrixTwo_mul, ← mkMatrixTwo_one, mkMatrixTwo_inj]
      simp only [star_neg, neg_mul_neg, hu₁_sa.star_eq, hu₃_sa.star_eq]
      exact ⟨by rw [← sq, ← sq, hu₁₃_sq],
        by rw [mul_neg, hM₀_abel.comm hu₁M hu₃M]; abel,
        by rw [neg_mul, hM₀_abel.comm hu₁M hu₃M]; abel,
        by rw [← sq, ← sq, add_comm, hu₁₃_sq]⟩
    · rw [hUW_eq, mkMatrixTwo_star, mkMatrixTwo_mul, ← mkMatrixTwo_one, mkMatrixTwo_inj]
      simp only [star_neg, neg_mul_neg, hu₁_sa.star_eq, hu₃_sa.star_eq]
      exact ⟨by rw [← sq, ← sq, hu₁₃_sq],
        by rw [neg_mul, hM₀_abel.comm hu₁M hu₃M]; abel,
        by rw [mul_neg, hM₀_abel.comm hu₁M hu₃M]; abel,
        by rw [← sq, ← sq, add_comm, hu₁₃_sq]⟩
    · change IsStrict M₀ u₂; rw [hu₂_eq_nu₃, isStrict_neg_iff]; exact hu₃_st
    · change IsStrict M₀ u₄; rw [← hu₁_eq_u₄]; exact hu₁_st
  let P := star UW * pivotalProjZero * UW
  have hP_strict : IsStrictProjection M₀ P :=
    IsStrictProjection.of_conj_star_pivotalProjZero hM₀_abel hUW_strict
  have hA₀_eq : mkMatrixTwo (a₀ ^ 2) (a₀ * b₀) (a₀ * b₀) (b₀ ^ 2) = diagTwoHom x₀ * P := by
    have hW_conj : star W * pivotalProjZero * W =
        mkMatrixTwo (a₀ ^ 2) (a₀ * b₀) (a₀ * b₀) (b₀ ^ 2) := by
      dsimp only [W]
      rw [pivotalProjZero_def, mkMatrixTwo_star, mkMatrixTwo_mul, mkMatrixTwo_mul, mkMatrixTwo_inj]
      simp only [star_neg, ha₀_sa.star_eq, hb₀_sa.star_eq, zero_mul, mul_zero, zero_add, add_zero,
        mul_one, hcomm_a₀_b₀.eq, sq, and_self]
    have hcomm_s₀_P : Commute (diagTwoHom s₀) P :=
      diagTwoHom_commute_matrixVNA hM₀_abel hs₀_st.mem hP_strict.mem
    rw [← hW_conj, hW_pol, star_mul, (diagTwoHom_nonneg_iff.mpr hs₀0).isSelfAdjoint.star_eq]
    calc diagTwoHom s₀ * star UW * pivotalProjZero * (UW * diagTwoHom s₀)
        = (diagTwoHom s₀ * P) * diagTwoHom s₀ := by dsimp only [P]; noncomm_ring
      _ = (P * diagTwoHom s₀) * diagTwoHom s₀ := by rw [hcomm_s₀_P.eq]
      _ = P * diagTwoHom x₀ := by rw [mul_assoc P, ← diagTwoHom_mul, hs₀_sq]
      _ = diagTwoHom x₀ * P :=
            (diagTwoHom_commute_matrixVNA hM₀_abel hx₀M hP_strict.mem).symm.eq
  have hA_rep : mkMatrixTwo (a₀ ^ 2) (a₀ * b₀) (a₀ * b₀) (1 - a₀ ^ 2) =
      diagTwoHom (1 - x₀) * pivotalProjZero + diagTwoHom x₀ * P := by
    rw [← hA₀_eq, diagTwoHom_eq_mkMatrixTwo, pivotalProjZero_def, mkMatrixTwo_mul,
      ← mkMatrixTwo_add, mkMatrixTwo_inj]
    refine ⟨by simp, by simp, by simp, ?_⟩
    simp only [mul_zero, zero_add, mul_one]; dsimp only [x₀]; abel
  have hB_rep : mkMatrixTwo (b₀ ^ 2) (-(a₀ * b₀)) (-(a₀ * b₀)) (1 - b₀ ^ 2) =
      diagTwoHom (1 - x₀) * pivotalProjZero + diagTwoHom x₀ * (1 - P) := by
    have hAB_sum : mkMatrixTwo (a₀ ^ 2) (a₀ * b₀) (a₀ * b₀) (1 - a₀ ^ 2) +
        mkMatrixTwo (b₀ ^ 2) (-(a₀ * b₀)) (-(a₀ * b₀)) (1 - b₀ ^ 2) =
        2 • (diagTwoHom (1 - x₀) * pivotalProjZero) + diagTwoHom x₀ := by
      simp only [diagTwoHom_eq_mkMatrixTwo, pivotalProjZero_def, mkMatrixTwo_mul, two_smul,
        ← mkMatrixTwo_add, mkMatrixTwo_inj]
      refine ⟨?_, by simp, by simp, ?_⟩
      · simp only [mul_zero, add_zero]; dsimp only [x₀]; abel
      · simp only [mul_zero, zero_add, mul_one]; dsimp only [x₀]; abel
    calc mkMatrixTwo (b₀ ^ 2) (-(a₀ * b₀)) (-(a₀ * b₀)) (1 - b₀ ^ 2)
        = (mkMatrixTwo (a₀ ^ 2) (a₀ * b₀) (a₀ * b₀) (1 - a₀ ^ 2) +
            mkMatrixTwo (b₀ ^ 2) (-(a₀ * b₀)) (-(a₀ * b₀)) (1 - b₀ ^ 2)) -
            mkMatrixTwo (a₀ ^ 2) (a₀ * b₀) (a₀ * b₀) (1 - a₀ ^ 2) :=
            (add_sub_cancel_left _ _).symm
      _ = (2 • (diagTwoHom (1 - x₀) * pivotalProjZero) + diagTwoHom x₀) -
            (diagTwoHom (1 - x₀) * pivotalProjZero + diagTwoHom x₀ * P) := by
            rw [hAB_sum, hA_rep]
      _ = diagTwoHom (1 - x₀) * pivotalProjZero + diagTwoHom x₀ * (1 - P) := by
            rw [two_smul]; noncomm_ring
  exact ⟨P, x₀, hP_strict, hab₀_st, hx₀0, hx₀1, hA_rep, hB_rep⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Theorem 1.4.** Let $\mathcal{M}$ be a von Neumann algebra on $H$, let
$a, b \in [0, 1]_{\mathcal{M}}$ be strict and absolutely compatible, and let $\mathcal{M}_1$ be
the von Neumann subalgebra of $\mathcal{M}$ generated by $a$ and $b$. Then:
1. $p = 1 - r(a \circ b)$ is a halving projection in $\mathcal{M}$ and there exist a unitary
   equivalence $U : H \simeq_{\ell^2} p H \oplus p H$ and an abelian von Neumann algebra
   $\mathcal{M}_0$ on $p H$ such that $\mathcal{M}_1 \simeq_{\star a} M_2(\mathcal{M}_0)$ via
   conjugation by $U$;
2. there exist a strict projection $P$ in $M_2(\mathcal{M}_0)$ and a strict element
   $x_0 \in \mathcal{M}_0^+$ with $0 \le x_0 \le 1$ such that
   $$U a U^* = \left((1 - x_0) \otimes I_2\right) P_0 + (x_0 \otimes I_2) P, \qquad
   U b U^* = \left((1 - x_0) \otimes I_2\right) P_0 + (x_0 \otimes I_2) P'.$$ -/
theorem exists_strictProjection_decomposition_of_isAbsolutelyCompatible
    {M : VonNeumannAlgebra H} {a b : H →L[ℂ] H}
    (ha_strict : IsStrict M a) (hb_strict : IsStrict M b)
    (hab : IsAbsolutelyCompatible a b) :
    let p := 1 - opRangeProj M (jordanProd a b)
    IsHalvingProjection M p ∧
    ∃ (hpM : p ∈ M) (hp : IsStarProjection p)
      (U : H ≃ₗᵢ[ℂ] Hn (cornerSubspace p) 2)
      (M₀ : VonNeumannAlgebra (cornerSubspace p)),
      M.mapLinearIsometryEquiv U = (cornerVonNeumannAlgebra M hpM hp).matrixVNA 2 ∧
      M₀ ≤ cornerVonNeumannAlgebra M hpM hp ∧
      M₀.IsAbelian ∧
      Nonempty ((VonNeumannAlgebra.adjoin ({a, b} : Set (H →L[ℂ] H))) ≃⋆ₐ[ℂ] M₀.matrixVNA 2) ∧
      ∃ (P : Hn (cornerSubspace p) 2 →L[ℂ] Hn (cornerSubspace p) 2)
        (x₀ : cornerSubspace p →L[ℂ] cornerSubspace p),
        IsStrictProjection M₀ P ∧
        IsStrict M₀ x₀ ∧ 0 ≤ x₀ ∧ x₀ ≤ 1 ∧
        (U.conjStarAlgEquiv a =
          diagTwoHom (1 - x₀) * pivotalProjZero + diagTwoHom x₀ * P) ∧
        (U.conjStarAlgEquiv b =
          diagTwoHom (1 - x₀) * pivotalProjZero + diagTwoHom x₀ * (1 - P)) := by
  dsimp only
  have hrep := exists_halving_matrixVNA_representation ha_strict hb_strict hab
  generalize hp_eq : 1 - opRangeProj M (jordanProd a b) = p at hrep ⊢
  obtain ⟨hp_halv, hpM, hp, U, M₀, a₀, b₀, hMapU, hM₀_le, hM₀_abel, ha₀M, hb₀M,
    ha₀0, hb₀0, hcomm_a₀_b₀, hab₀_le1, ha₀_st, hb₀_st, hab₀_st,
    hA₁_eq, hB₁_eq, hadj_eq⟩ := hrep
  have hmap_eq : (VonNeumannAlgebra.adjoin ({a, b} : Set (H →L[ℂ] H))).mapLinearIsometryEquiv U =
      M₀.matrixVNA 2 := by
    rw [mapLinearIsometryEquiv_adjoin, ← hadj_eq]; congr 1; ext x; simp
  let e₁ := mapLinearIsometryEquivStarAlgEquiv U
    (VonNeumannAlgebra.adjoin ({a, b} : Set (H →L[ℂ] H)))
  let e₂ : ((VonNeumannAlgebra.adjoin ({a, b} : Set (H →L[ℂ] H))).mapLinearIsometryEquiv U) ≃⋆ₐ[ℂ]
      M₀.matrixVNA 2 :=
    { toFun y := ⟨y.1, hmap_eq ▸ y.2⟩, invFun y := ⟨y.1, hmap_eq.symm ▸ y.2⟩,
      left_inv _ := rfl, right_inv _ := rfl, map_mul' _ _ := rfl, map_add' _ _ := rfl,
      map_smul' _ _ := rfl, map_star' _ := rfl }
  obtain ⟨P, x₀, hP_st, hx₀_st, hx₀0, hx₀1, hA_rep, hB_rep⟩ :=
    exists_strictProjection_of_commuting_pair hM₀_abel ha₀M hb₀M ha₀0 hb₀0
      hcomm_a₀_b₀ hab₀_le1 ha₀_st hb₀_st hab₀_st
  exact ⟨hp_halv, hpM, hp, U, M₀, hMapU, hM₀_le, hM₀_abel, ⟨e₁.trans e₂⟩,
    P, x₀, hP_st, hx₀_st, hx₀0, hx₀1, hA₁_eq.trans hA_rep, hB₁_eq.trans hB_rep⟩

end TheoremTen

end MainResultsSectionThree

end Papers.arxiv_2110_13108
