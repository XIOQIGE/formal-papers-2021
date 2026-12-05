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

public import Papers.arxiv_2110_13108.MainDecomposition

/-!
# Section 3 Corollary and Infinite-Dimensional Non-Abelian Non-Vacuity Witness

This module formalizes Corollary 3.1 (`main.tex` lines 240–256) of `arXiv:2110.13108v1`
together with an unconditional infinite-dimensional non-abelian joint non-vacuity witness.

## Main declarations

- `isStrict_and_isAbsolutelyCompatible_iff_exists_real_strictProjection`: Corollary 3.1
  (`main.tex` lines 240–256).
- `nonvacuity_infinite_dim_nonabelian`: unconditional joint witness on
  $\mathcal{B}(\ell^2(\mathbb{N}) \oplus \ell^2(\mathbb{N}))$.

## Source correspondence

* `main.tex` (`arXiv:2110.13108v1`):
  * Section 3, Corollary 3.1 (lines 240–256):
    `isStrict_and_isAbsolutelyCompatible_iff_exists_real_strictProjection`.

## Formalization notes

None.
-/

public section

open scoped InnerProductSpace ComplexOrder NNReal Papers.arxiv_2110_13108

namespace Papers.arxiv_2110_13108

open VonNeumannAlgebra CStarAlgebra ContinuousLinearMap

section SectionThreeCorollary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma conj_nonneg {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (w : K →L[ℂ] K) {z : K →L[ℂ] K} (hz : 0 ≤ z) : 0 ≤ w * z * star w := by
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp hz).conj_adjoint w
  rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def,
    ← ContinuousLinearMap.mul_def] at hpos
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos

private lemma abs_unitary_conj {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {w x : K →L[ℂ] K} (hwl : star w * w = 1) :
    CFC.abs (w * x * star w) = w * CFC.abs x * star w := by
  rw [CFC.abs]
  refine CFC.sqrt_unique ?_ (conj_nonneg w (CFC.abs_nonneg x))
  calc (w * CFC.abs x * star w) * (w * CFC.abs x * star w)
      = w * CFC.abs x * (star w * w) * CFC.abs x * star w := by noncomm_ring
    _ = w * (star x * x) * star w := by
          rw [hwl, mul_one, mul_assoc w (CFC.abs x), CFC.abs_mul_abs]
    _ = w * star x * (star w * w) * x * star w := by rw [hwl]; noncomm_ring
    _ = star (w * x * star w) * (w * x * star w) := by simp [mul_assoc]

private lemma isStrict_unitary_conj {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {N : VonNeumannAlgebra K} {w x : K →L[ℂ] K}
    (hwN : w ∈ N) (hwl : star w * w = 1) (hwr : w * star w = 1)
    (hx : IsStrict N x) : IsStrict N (w * x * star w) := by
  obtain ⟨hx1, hkx, hk1x⟩ := (isStrict_iff_ker_eq_bot hx.mem).mp hx
  have hmem : w * x * star w ∈ N := mul_mem (mul_mem hwN hx.mem) (star_mem hwN)
  have h1_sub : 1 - CFC.abs (w * x * star w) = w * (1 - CFC.abs x) * star w := by
    rw [abs_unitary_conj hwl]
    calc 1 - w * CFC.abs x * star w
        = w * star w - w * CFC.abs x * star w := by rw [← hwr]
      _ = w * (1 - CFC.abs x) * star w := by noncomm_ring
  have hle1 : CFC.abs (w * x * star w) ≤ 1 := by
    rw [← sub_nonneg, h1_sub]; exact conj_nonneg w (sub_nonneg.mpr hx1)
  have hker_conj {y : K →L[ℂ] K} (hky : y.ker = ⊥) : (w * y * star w).ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro ξ hξ
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hξ
    have hy0 : y ((star w) ξ) = 0 := by
      have h1 : (star w * (w * y * star w)) ξ = 0 := by
        change star w ((w * y * star w) ξ) = 0; rw [hξ, map_zero]
      have h2 : star w * (w * y * star w) = y * star w := by
        calc star w * (w * y * star w) = (star w * w) * y * star w := by noncomm_ring
          _ = y * star w := by rw [hwl, one_mul]
      rwa [h2] at h1
    have hsw0 : (star w) ξ = 0 := (Submodule.eq_bot_iff _).mp hky _ hy0
    have h1 : (w * star w) ξ = 0 := by change w ((star w) ξ) = 0; rw [hsw0, map_zero]
    rw [hwr, one_apply_eq_self] at h1; exact h1
  exact (isStrict_iff_ker_eq_bot hmem).mpr ⟨hle1, hker_conj hkx, h1_sub ▸ hker_conj hk1x⟩

private lemma isAbsolutelyCompatible_unitary_conj {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {w x y : K →L[ℂ] K}
    (hwl : star w * w = 1) (hwr : w * star w = 1)
    (hxy : IsAbsolutelyCompatible x y) :
    IsAbsolutelyCompatible (w * x * star w) (w * y * star w) := by
  have conj_le_one {z : K →L[ℂ] K} (hz : z ≤ 1) : w * z * star w ≤ 1 := by
    rw [← sub_nonneg, show 1 - w * z * star w = w * (1 - z) * star w by
      calc 1 - w * z * star w = w * star w - w * z * star w := by rw [← hwr]
        _ = w * (1 - z) * star w := by noncomm_ring]
    exact conj_nonneg w (sub_nonneg.mpr hz)
  rw [isAbsolutelyCompatible_iff]
  refine ⟨conj_nonneg w hxy.nonneg_left, conj_le_one hxy.le_one_left,
    conj_nonneg w hxy.nonneg_right, conj_le_one hxy.le_one_right, ?_⟩
  have hdiff : w * x * star w - w * y * star w = w * (x - y) * star w := by noncomm_ring
  have hsum : 1 - w * x * star w - w * y * star w = w * (1 - x - y) * star w := by
    calc 1 - w * x * star w - w * y * star w
        = w * star w - w * x * star w - w * y * star w := by rw [← hwr]
      _ = w * (1 - x - y) * star w := by noncomm_ring
  rw [hdiff, hsum, abs_unitary_conj hwl, abs_unitary_conj hwl]
  calc w * CFC.abs (x - y) * star w + w * CFC.abs (1 - x - y) * star w
      = w * (CFC.abs (x - y) + CFC.abs (1 - x - y)) * star w := by noncomm_ring
    _ = 1 := by rw [hxy.abs_add_abs_eq_one, mul_one, hwr]

private lemma conj_diagTwoHom_add {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {M₀ : VonNeumannAlgebra K} (hM₀ : M₀.IsAbelian)
    {W : Hn K 2 →L[ℂ] Hn K 2} (hWM : W ∈ M₀.matrixVNA 2)
    {x₀ : K →L[ℂ] K} (hx₀ : x₀ ∈ M₀) (A B : Hn K 2 →L[ℂ] Hn K 2) :
    W * (diagTwoHom (1 - x₀) * A + diagTwoHom x₀ * B) * star W =
      diagTwoHom (1 - x₀) * (W * A * star W) + diagTwoHom x₀ * (W * B * star W) := by
  have hc1 : Commute W (diagTwoHom (1 - x₀)) :=
    (diagTwoHom_commute_matrixVNA hM₀ (sub_mem (one_mem M₀) hx₀) hWM).symm
  have hc2 : Commute W (diagTwoHom x₀) := (diagTwoHom_commute_matrixVNA hM₀ hx₀ hWM).symm
  rw [mul_add, add_mul, ← mul_assoc W, hc1.eq, mul_assoc (diagTwoHom (1 - x₀)),
    mul_assoc (diagTwoHom (1 - x₀)), ← mul_assoc W, hc2.eq,
    mul_assoc (diagTwoHom x₀), mul_assoc (diagTwoHom x₀)]

private lemma exists_real_strictProjection_conj {K' : Type*} [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [CompleteSpace K'] {M₀ : VonNeumannAlgebra K'}
    (hM₀_abel : M₀.IsAbelian) {Q : Hn K' 2 →L[ℂ] Hn K' 2} (hQ_st : IsStrictProjection M₀ Q)
    {x₀ : K' →L[ℂ] K'} (hx₀M : x₀ ∈ M₀) (A B : Hn K' 2 →L[ℂ] Hn K' 2)
    (hA : A = diagTwoHom (1 - x₀) * pivotalProjZero + diagTwoHom x₀ * Q)
    (hB : B = diagTwoHom (1 - x₀) * pivotalProjZero + diagTwoHom x₀ * (1 - Q)) :
    ∃ (V_tot : Hn K' 2 →L[ℂ] Hn K' 2) (c₀ : K' →L[ℂ] K'),
      V_tot ∈ M₀.matrixVNA 2 ∧ star V_tot * V_tot = 1 ∧ V_tot * star V_tot = 1 ∧
      IsStrict M₀ c₀ ∧ 0 ≤ c₀ ∧ c₀ ≤ 1 ∧
      let P := mkMatrixTwo (c₀ ^ 2) (c₀ * CFC.sqrt (1 - c₀ ^ 2))
        (c₀ * CFC.sqrt (1 - c₀ ^ 2)) (1 - c₀ ^ 2)
      (star V_tot * A * V_tot =
        diagTwoHom (1 - x₀) * P + diagTwoHom x₀ * pivotalProjZero) ∧
      (star V_tot * B * V_tot =
        diagTwoHom (1 - x₀) * P + diagTwoHom x₀ * pivotalProjOne) := by
  obtain ⟨V, hV_st, hQ_eq⟩ := (isStrictProjection_iff_conj_pivotalProjZero hM₀_abel Q).mp hQ_st
  set Q₁ := V * pivotalProjZero * star V
  have hQ₁_st : IsStrictProjection M₀ Q₁ :=
    isStrictProjection_conj_pivotalProjZero_left hM₀_abel hV_st
  obtain ⟨c₀, w, hc₀_st, hc₀0, hc₀1, hwM, hwl, hwr, hQ₁_eq⟩ :=
    (isStrictProjection_iff_exists_strict_unitary hM₀_abel Q₁).mp hQ₁_st
  let W₀ : Hn K' 2 →L[ℂ] Hn K' 2 := mkMatrixTwo w 0 0 1
  have hW₀M : W₀ ∈ M₀.matrixVNA 2 :=
    mkMatrixTwo_mem_matrixVNA_iff.mpr ⟨hwM, zero_mem M₀, zero_mem M₀, one_mem M₀⟩
  have hW₀l : star W₀ * W₀ = 1 := by
    dsimp only [W₀]; rw [mkMatrixTwo_star, mkMatrixTwo_mul, ← mkMatrixTwo_one, mkMatrixTwo_inj]
    simp [hwl]
  have hW₀r : W₀ * star W₀ = 1 := by
    dsimp only [W₀]; rw [mkMatrixTwo_star, mkMatrixTwo_mul, ← mkMatrixTwo_one, mkMatrixTwo_inj]
    simp [hwr]
  let V_tot := star V * W₀
  have hV_tot_l : star V_tot * V_tot = 1 := by
    calc star (star V * W₀) * (star V * W₀)
        = star W₀ * (V * star V) * W₀ := by simp only [star_mul, star_star, mul_assoc]
      _ = 1 := by rw [hV_st.mul_star_self, mul_one, hW₀l]
  have hV_tot_r : V_tot * star V_tot = 1 := by
    calc (star V * W₀) * star (star V * W₀)
        = star V * (W₀ * star W₀) * V := by simp only [star_mul, star_star, mul_assoc]
      _ = 1 := by rw [hW₀r, mul_one, hV_st.star_mul_self]
  let P := mkMatrixTwo (c₀ ^ 2) (c₀ * CFC.sqrt (1 - c₀ ^ 2))
    (c₀ * CFC.sqrt (1 - c₀ ^ 2)) (1 - c₀ ^ 2)
  have hQ₁_conj : star W₀ * Q₁ * W₀ = P := by
    rw [hQ₁_eq]; dsimp only [W₀, P]
    rw [mkMatrixTwo_star, mkMatrixTwo_mul, mkMatrixTwo_mul, mkMatrixTwo_inj]
    simp only [star_one, star_zero, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one]
    refine ⟨?_, ?_, ?_, trivial⟩
    · calc star w * c₀ ^ 2 * w = star w * (c₀ ^ 2 * w) := by simp only [mul_assoc]
        _ = c₀ ^ 2 := by
              rw [hM₀_abel.comm (pow_mem hc₀_st.mem 2) hwM, ← mul_assoc, hwl, one_mul]
    · calc star w * (w * c₀ * CFC.sqrt (1 - c₀ ^ 2))
          = (star w * w) * (c₀ * CFC.sqrt (1 - c₀ ^ 2)) := by simp only [mul_assoc]
        _ = c₀ * CFC.sqrt (1 - c₀ ^ 2) := by rw [hwl, one_mul]
    · have hc₀_sq1 : c₀ ^ 2 ≤ 1 := by
        simpa using CStarAlgebra.pow_antitone hc₀1 hc₀0 (Nat.zero_le 2)
      have hsqrtM : CFC.sqrt (1 - c₀ ^ 2) ∈ M₀ := by
        rw [CFC.sqrt_eq_real_sqrt _ (sub_nonneg.mpr hc₀_sq1), cfcₙ_eq_cfc]
        exact M₀.cfc_mem Real.sqrt (sub_mem (one_mem M₀) (pow_mem hc₀_st.mem 2))
      calc star w * c₀ * CFC.sqrt (1 - c₀ ^ 2) * w
          = star w * ((c₀ * CFC.sqrt (1 - c₀ ^ 2)) * w) := by simp only [mul_assoc]
        _ = c₀ * CFC.sqrt (1 - c₀ ^ 2) := by
              rw [hM₀_abel.comm (mul_mem hc₀_st.mem hsqrtM) hwM, ← mul_assoc, hwl, one_mul]
  have hW₀_P0 : star W₀ * pivotalProjZero * W₀ = pivotalProjZero := by
    dsimp only [W₀]; rw [pivotalProjZero_def, mkMatrixTwo_star, mkMatrixTwo_mul, mkMatrixTwo_mul]
    simp
  have hW₀_P1 : star W₀ * pivotalProjOne * W₀ = pivotalProjOne := by
    dsimp only [W₀]; rw [pivotalProjOne_def, mkMatrixTwo_star, mkMatrixTwo_mul, mkMatrixTwo_mul]
    simp [hwl]
  have hVQ : V * Q * star V = pivotalProjZero := by
    calc V * Q * star V = (V * star V) * pivotalProjZero * (V * star V) := by
          rw [hQ_eq]; noncomm_ring
      _ = pivotalProjZero := by rw [hV_st.mul_star_self, one_mul, mul_one]
  have hV1Q : V * (1 - Q) * star V = pivotalProjOne := by
    calc V * (1 - Q) * star V = V * star V - V * Q * star V := by noncomm_ring
      _ = pivotalProjOne := by rw [hV_st.mul_star_self, hVQ, pivotalProjOne_eq_one_sub]
  have hVA : V * A * star V = diagTwoHom (1 - x₀) * Q₁ + diagTwoHom x₀ * pivotalProjZero := by
    rw [hA, conj_diagTwoHom_add hM₀_abel hV_st.mem hx₀M, hVQ]
  have hVB : V * B * star V = diagTwoHom (1 - x₀) * Q₁ + diagTwoHom x₀ * pivotalProjOne := by
    rw [hB, conj_diagTwoHom_add hM₀_abel hV_st.mem hx₀M, hV1Q]
  have hW₀_ss : W₀ = star (star W₀) := (star_star W₀).symm
  have hA_eq : star V_tot * A * V_tot =
      diagTwoHom (1 - x₀) * P + diagTwoHom x₀ * pivotalProjZero := by
    have h1 : star V_tot * A * V_tot = star W₀ * (V * A * star V) * W₀ := by
      dsimp only [V_tot]; simp only [star_mul, star_star]; noncomm_ring
    rw [h1, hVA]; nth_rw 2 [hW₀_ss]
    rw [conj_diagTwoHom_add hM₀_abel (star_mem hW₀M) hx₀M, star_star, hQ₁_conj, hW₀_P0]
  have hB_eq : star V_tot * B * V_tot =
      diagTwoHom (1 - x₀) * P + diagTwoHom x₀ * pivotalProjOne := by
    have h1 : star V_tot * B * V_tot = star W₀ * (V * B * star V) * W₀ := by
      dsimp only [V_tot]; simp only [star_mul, star_star]; noncomm_ring
    rw [h1, hVB]; nth_rw 2 [hW₀_ss]
    rw [conj_diagTwoHom_add hM₀_abel (star_mem hW₀M) hx₀M, star_star, hQ₁_conj, hW₀_P1]
  exact ⟨V_tot, c₀, mul_mem (star_mem hV_st.mem) hW₀M, hV_tot_l, hV_tot_r,
    hc₀_st, hc₀0, hc₀1, hA_eq, hB_eq⟩

private lemma isStrict_and_isAbsolutelyCompatible_of_real_strictProjection
    {K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
    {M₀ : VonNeumannAlgebra K'} (hM₀_abel : M₀.IsAbelian) {x₀ c₀ : K' →L[ℂ] K'}
    (hx₀_st : IsStrict M₀ x₀) (hx₀0 : 0 ≤ x₀)
    (hc₀_st : IsStrict M₀ c₀) (hc₀0 : 0 ≤ c₀) (hc₀1 : c₀ ≤ 1) :
    let P := mkMatrixTwo (c₀ ^ 2) (c₀ * CFC.sqrt (1 - c₀ ^ 2))
      (c₀ * CFC.sqrt (1 - c₀ ^ 2)) (1 - c₀ ^ 2)
    let A := diagTwoHom (1 - x₀) * P + diagTwoHom x₀ * pivotalProjZero
    let B := diagTwoHom (1 - x₀) * P + diagTwoHom x₀ * pivotalProjOne
    IsStrict (M₀.matrixVNA 2) A ∧ IsStrict (M₀.matrixVNA 2) B ∧ IsAbsolutelyCompatible A B := by
  dsimp only
  let P := mkMatrixTwo (c₀ ^ 2) (c₀ * CFC.sqrt (1 - c₀ ^ 2))
    (c₀ * CFC.sqrt (1 - c₀ ^ 2)) (1 - c₀ ^ 2)
  let A := diagTwoHom (1 - x₀) * P + diagTwoHom x₀ * pivotalProjZero
  let B := diagTwoHom (1 - x₀) * P + diagTwoHom x₀ * pivotalProjOne
  have hP_st : IsStrictProjection M₀ P := by
    rw [isStrictProjection_iff_exists_strict_unitary hM₀_abel]
    refine ⟨c₀, 1, hc₀_st, hc₀0, hc₀1, one_mem M₀, by simp, by simp, ?_⟩; simp [P]
  obtain ⟨V, hV_st, hP_eq⟩ := (isStrictProjection_iff_conj_pivotalProjZero hM₀_abel P).mp hP_st
  set Q := V * pivotalProjZero * star V
  have hQ_st : IsStrictProjection M₀ Q :=
    isStrictProjection_conj_pivotalProjZero_left hM₀_abel hV_st
  have hVP : V * P * star V = pivotalProjZero := by
    calc V * P * star V = (V * star V) * pivotalProjZero * (V * star V) := by
          rw [hP_eq]; noncomm_ring
      _ = pivotalProjZero := by rw [hV_st.mul_star_self, one_mul, mul_one]
  have hVP1 : V * pivotalProjOne * star V = 1 - Q := by
    calc V * pivotalProjOne * star V = V * (1 - pivotalProjZero) * star V := by
          rw [pivotalProjOne_eq_one_sub]
      _ = 1 - Q := by noncomm_ring [hV_st.mul_star_self]
  have hVA : V * A * star V = diagTwoHom (1 - x₀) * pivotalProjZero + diagTwoHom x₀ * Q := by
    dsimp only [A]; rw [conj_diagTwoHom_add hM₀_abel hV_st.mem hx₀_st.mem, hVP]
  have hVB : V * B * star V = diagTwoHom (1 - x₀) * pivotalProjZero + diagTwoHom x₀ * (1 - Q) := by
    dsimp only [B]; rw [conj_diagTwoHom_add hM₀_abel hV_st.mem hx₀_st.mem, hVP, hVP1]
  obtain ⟨_, _, _, _, _, _, hVA_st, hVB_st, hVAB_ac⟩ :=
    isStrict_and_isAbsolutelyCompatible_of_strictProjection hM₀_abel hx₀_st hx₀0 hQ_st
  rw [← hVA] at hVA_st hVAB_ac
  rw [← hVB] at hVB_st hVAB_ac
  have hV_star_l : star (star V) * star V = 1 := by rw [star_star, hV_st.mul_star_self]
  have hV_star_r : star V * star (star V) = 1 := by rw [star_star, hV_st.star_mul_self]
  have hunconj (T : Hn K' 2 →L[ℂ] Hn K' 2) :
      star V * (V * T * star V) * star (star V) = T := by
    calc star V * (V * T * star V) * star (star V)
        = (star V * V) * T * (star V * V) := by rw [star_star]; noncomm_ring
      _ = T := by rw [hV_st.star_mul_self, one_mul, mul_one]
  have hA_eq : A = star V * (V * A * star V) * star (star V) := (hunconj A).symm
  have hB_eq : B = star V * (V * B * star V) * star (star V) := (hunconj B).symm
  refine ⟨?_, ?_, ?_⟩
  · change IsStrict (M₀.matrixVNA 2) A; rw [hA_eq]
    exact isStrict_unitary_conj (star_mem hV_st.mem) hV_star_l hV_star_r hVA_st
  · change IsStrict (M₀.matrixVNA 2) B; rw [hB_eq]
    exact isStrict_unitary_conj (star_mem hV_st.mem) hV_star_l hV_star_r hVB_st
  · change IsAbsolutelyCompatible A B; rw [hA_eq, hB_eq]
    exact isAbsolutelyCompatible_unitary_conj hV_star_l hV_star_r hVAB_ac

private lemma conjStarAlgEquiv_unitary_and_conj {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (V : H₂ →L[ℂ] H₂)
    (hVl : star V * V = 1) (hVr : V * star V = 1) :
    star (U.conjStarAlgEquiv.symm V) * (U.conjStarAlgEquiv.symm V) = 1 ∧
      (U.conjStarAlgEquiv.symm V) * star (U.conjStarAlgEquiv.symm V) = 1 ∧
      ∀ x : H₁ →L[ℂ] H₁, U.conjStarAlgEquiv (star (U.conjStarAlgEquiv.symm V) * x *
        (U.conjStarAlgEquiv.symm V)) = star V * U.conjStarAlgEquiv x * V := by
  have hu : U.conjStarAlgEquiv (U.conjStarAlgEquiv.symm V) = V :=
    U.conjStarAlgEquiv.apply_symm_apply V
  refine ⟨EquivLike.injective U.conjStarAlgEquiv ?_, EquivLike.injective U.conjStarAlgEquiv ?_,
    fun x ↦ ?_⟩
  · rw [map_mul, map_star, hu, hVl, map_one]
  · rw [map_mul, map_star, hu, hVr, map_one]
  · rw [map_mul, map_mul, map_star, hu]

private lemma isStrict_and_isAbsolutelyCompatible_of_real_rep
    {M : VonNeumannAlgebra H} {a b p : H →L[ℂ] H} (hpM : p ∈ M) (hp : IsStarProjection p)
    (U₀ : H ≃ₗᵢ[ℂ] Hn (cornerSubspace p) 2) (u : H →L[ℂ] H)
    (M₀ : VonNeumannAlgebra (cornerSubspace p))
    (x₀ c₀ : cornerSubspace p →L[ℂ] cornerSubspace p)
    (hMapU₀ : M.mapLinearIsometryEquiv U₀ = (cornerVonNeumannAlgebra M hpM hp).matrixVNA 2)
    (huM : u ∈ M) (hul : star u * u = 1) (hur : u * star u = 1)
    (hM₀_le : M₀ ≤ cornerVonNeumannAlgebra M hpM hp) (hM₀_abel : M₀.IsAbelian)
    (hx₀_st : IsStrict M₀ x₀) (hx₀0 : 0 ≤ x₀)
    (hc₀_st : IsStrict M₀ c₀) (hc₀0 : 0 ≤ c₀) (hc₀1 : c₀ ≤ 1)
    (hA_rep : U₀.conjStarAlgEquiv (star u * a * u) =
      diagTwoHom (1 - x₀) *
        mkMatrixTwo (c₀ ^ 2) (c₀ * CFC.sqrt (1 - c₀ ^ 2))
          (c₀ * CFC.sqrt (1 - c₀ ^ 2)) (1 - c₀ ^ 2) +
        diagTwoHom x₀ * pivotalProjZero)
    (hB_rep : U₀.conjStarAlgEquiv (star u * b * u) =
      diagTwoHom (1 - x₀) *
        mkMatrixTwo (c₀ ^ 2) (c₀ * CFC.sqrt (1 - c₀ ^ 2))
          (c₀ * CFC.sqrt (1 - c₀ ^ 2)) (1 - c₀ ^ 2) +
        diagTwoHom x₀ * pivotalProjOne) :
    IsStrict M a ∧ IsStrict M b ∧ IsAbsolutelyCompatible a b := by
  obtain ⟨hA_st, hB_st, hAB_ac⟩ :=
    isStrict_and_isAbsolutelyCompatible_of_real_strictProjection
      (K' := cornerSubspace p) (M₀ := M₀) hM₀_abel hx₀_st hx₀0 hc₀_st hc₀0 hc₀1
  rw [← hA_rep] at hA_st hAB_ac
  rw [← hB_rep] at hB_st hAB_ac
  have hsub : M₀.matrixVNA 2 ≤ M.mapLinearIsometryEquiv U₀ := by
    rw [hMapU₀]
    exact fun T hT ↦ mem_matrixVNA_iff.mpr fun i j ↦ hM₀_le (mem_matrixVNA_iff.mp hT i j)
  have hua_st : IsStrict M (star u * a * u) :=
    (isStrict_conjStarAlgEquiv_iff U₀ M (star u * a * u)).mp
      ((isStrict_iff_of_le hsub hA_st.mem).mpr hA_st)
  have hub_st : IsStrict M (star u * b * u) :=
    (isStrict_conjStarAlgEquiv_iff U₀ M (star u * b * u)).mp
      ((isStrict_iff_of_le hsub hB_st.mem).mpr hB_st)
  have huab_ac : IsAbsolutelyCompatible (star u * a * u) (star u * b * u) := by
    simpa only [StarAlgEquiv.symm_apply_apply] using hAB_ac.map U₀.conjStarAlgEquiv.symm
  have hundo (x : H →L[ℂ] H) : u * (star u * x * u) * star u = x := by
    calc u * (star u * x * u) * star u = (u * star u) * x * (u * star u) := by noncomm_ring
      _ = x := by rw [hur, one_mul, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hundo a]; exact isStrict_unitary_conj huM hul hur hua_st
  · rw [← hundo b]; exact isStrict_unitary_conj huM hul hur hub_st
  · rw [← hundo a, ← hundo b]; exact isAbsolutelyCompatible_unitary_conj hul hur huab_ac

private lemma exists_real_strictProjection_of_isStrict
    {M : VonNeumannAlgebra H} {a b : H →L[ℂ] H}
    (ha_st : IsStrict M a) (hb_st : IsStrict M b) (hab : IsAbsolutelyCompatible a b) :
    ∃ (p : H →L[ℂ] H) (hpM : p ∈ M) (hp : IsStarProjection p)
      (U₀ : H ≃ₗᵢ[ℂ] Hn (cornerSubspace p) 2)
      (u : H →L[ℂ] H)
      (M₀ : VonNeumannAlgebra (cornerSubspace p))
      (x₀ c₀ : cornerSubspace p →L[ℂ] cornerSubspace p),
      IsHalvingProjection M p ∧
      M.mapLinearIsometryEquiv U₀ = (cornerVonNeumannAlgebra M hpM hp).matrixVNA 2 ∧
      u ∈ M ∧ star u * u = 1 ∧ u * star u = 1 ∧
      M₀ ≤ cornerVonNeumannAlgebra M hpM hp ∧
      M₀.IsAbelian ∧
      IsStrict M₀ x₀ ∧ 0 ≤ x₀ ∧ x₀ ≤ 1 ∧
      IsStrict M₀ c₀ ∧ 0 ≤ c₀ ∧ c₀ ≤ 1 ∧
      let P := mkMatrixTwo (c₀ ^ 2) (c₀ * CFC.sqrt (1 - c₀ ^ 2))
        (c₀ * CFC.sqrt (1 - c₀ ^ 2)) (1 - c₀ ^ 2)
      (U₀.conjStarAlgEquiv (star u * a * u) =
        diagTwoHom (1 - x₀) * P + diagTwoHom x₀ * pivotalProjZero) ∧
      (U₀.conjStarAlgEquiv (star u * b * u) =
        diagTwoHom (1 - x₀) * P + diagTwoHom x₀ * pivotalProjOne) := by
  have hdec := exists_strictProjection_decomposition_of_isAbsolutelyCompatible ha_st hb_st hab
  generalize 1 - opRangeProj M (jordanProd a b) = p at hdec
  obtain ⟨hp_halv, hpM, hp, U₀, M₀, hMapU₀, hM₀_le, hM₀_abel, _, Q, x₀,
    hQ_st, hx₀_st, hx₀0, hx₀1, hA_Q, hB_Q⟩ := hdec
  obtain ⟨V_tot, c₀, hV_tot_M₀, hV_tot_l, hV_tot_r, hc₀_st, hc₀0, hc₀1, hA_V, hB_V⟩ :=
    exists_real_strictProjection_conj hM₀_abel hQ_st hx₀_st.mem
      (U₀.conjStarAlgEquiv a) (U₀.conjStarAlgEquiv b) hA_Q hB_Q
  have hV_tot_map : V_tot ∈ M.mapLinearIsometryEquiv U₀ := by
    rw [hMapU₀, mem_matrixVNA_iff]
    intro i j; exact hM₀_le (mem_matrixVNA_iff.mp hV_tot_M₀ i j)
  let u := U₀.conjStarAlgEquiv.symm V_tot
  have huM : u ∈ M :=
    (mem_mapLinearIsometryEquiv_iff (U := U₀) (M := M) (T := V_tot)).mp hV_tot_map
  obtain ⟨hul, hur, hconj⟩ := conjStarAlgEquiv_unitary_and_conj U₀ V_tot hV_tot_l hV_tot_r
  refine ⟨p, hpM, hp, U₀, u, M₀, x₀, c₀, hp_halv, hMapU₀, huM, hul, hur, hM₀_le, hM₀_abel,
    hx₀_st, hx₀0, hx₀1, hc₀_st, hc₀0, hc₀1, ?_, ?_⟩
  · exact (hconj a).trans hA_V
  · exact (hconj b).trans hB_V

/-- **Corollary 3.1 (`main.tex` lines 240–256).** Let $\mathcal{M}$ be a von Neumann
algebra on $H$ and $a, b \in [0, 1]_{\mathcal{M}}$. Then $a, b$ form a strict and absolutely
compatible pair if and only if there exist a halving projection $p \in \mathcal{M}$, a unitary
equivalence $U_0 : H \simeq_{\ell^2} p H \oplus p H$, a unitary $u \in \mathcal{M}$, an abelian
von Neumann algebra $\mathcal{M}_0 \le p \mathcal{M} p$ on $p H$, and strict elements
$x_0, c_0 \in \mathcal{M}_0^+$ with $0 \le x_0 \le 1$ and $0 \le c_0 \le 1$ such that, setting
$$P = \begin{bmatrix} c_0^2 & c_0 (1 - c_0^2)^{1/2} \\
c_0 (1 - c_0^2)^{1/2} & 1 - c_0^2 \end{bmatrix},$$
we have
$$U_0 (u^* a u) U_0^* = \left((1 - x_0) \otimes I_2\right) P + (x_0 \otimes I_2) P_0, \qquad
U_0 (u^* b u) U_0^* = \left((1 - x_0) \otimes I_2\right) P + (x_0 \otimes I_2) P_1.$$ -/
theorem isStrict_and_isAbsolutelyCompatible_iff_exists_real_strictProjection
    {M : VonNeumannAlgebra H} {a b : H →L[ℂ] H} :
    (IsStrict M a ∧ IsStrict M b ∧ IsAbsolutelyCompatible a b) ↔
      ∃ (p : H →L[ℂ] H) (hpM : p ∈ M) (hp : IsStarProjection p)
        (U₀ : H ≃ₗᵢ[ℂ] Hn (cornerSubspace p) 2)
        (u : H →L[ℂ] H)
        (M₀ : VonNeumannAlgebra (cornerSubspace p))
        (x₀ c₀ : cornerSubspace p →L[ℂ] cornerSubspace p),
        IsHalvingProjection M p ∧
        M.mapLinearIsometryEquiv U₀ = (cornerVonNeumannAlgebra M hpM hp).matrixVNA 2 ∧
        u ∈ M ∧ star u * u = 1 ∧ u * star u = 1 ∧
        M₀ ≤ cornerVonNeumannAlgebra M hpM hp ∧
        M₀.IsAbelian ∧
        IsStrict M₀ x₀ ∧ 0 ≤ x₀ ∧ x₀ ≤ 1 ∧
        IsStrict M₀ c₀ ∧ 0 ≤ c₀ ∧ c₀ ≤ 1 ∧
        let P := mkMatrixTwo (c₀ ^ 2) (c₀ * CFC.sqrt (1 - c₀ ^ 2))
          (c₀ * CFC.sqrt (1 - c₀ ^ 2)) (1 - c₀ ^ 2)
        (U₀.conjStarAlgEquiv (star u * a * u) =
          diagTwoHom (1 - x₀) * P + diagTwoHom x₀ * pivotalProjZero) ∧
        (U₀.conjStarAlgEquiv (star u * b * u) =
          diagTwoHom (1 - x₀) * P + diagTwoHom x₀ * pivotalProjOne) :=
  ⟨fun ⟨ha_st, hb_st, hab⟩ ↦
      exists_real_strictProjection_of_isStrict ha_st hb_st hab,
    fun ⟨_, hpM, hp, U₀, u, M₀, x₀, c₀, _, hMapU₀, huM, hul, hur, hM₀_le, hM₀_abel,
      hx₀_st, hx₀0, _, hc₀_st, hc₀0, hc₀1, hA_rep, hB_rep⟩ ↦
      isStrict_and_isAbsolutelyCompatible_of_real_rep hpM hp U₀ u M₀ x₀ c₀
        hMapU₀ huM hul hur hM₀_le hM₀_abel hx₀_st hx₀0 hc₀_st hc₀0 hc₀1 hA_rep hB_rep⟩

end SectionThreeCorollary

section Nonvacuity

/-- Unconditional joint non-vacuity witness on the infinite-dimensional non-abelian von Neumann
algebra $\mathcal{B}(\ell^2(\mathbb{N}) \oplus \ell^2(\mathbb{N}))$: $\mathcal{M} = \top$ is
non-abelian and infinite-dimensional, and there exist an abelian von Neumann algebra
$\mathcal{M}_0 = \bot$ on $\ell^2(\mathbb{N})$, a halving projection $p \in \mathcal{M}$, a
strict unitary $U \in M_2(\mathcal{M}_0)$, a strict projection $P \in M_2(\mathcal{M}_0)$, and a
strict absolutely compatible pair $a, b \in \mathcal{M}$. -/
theorem nonvacuity_infinite_dim_nonabelian :
    let H := Hn (lp (fun _ : ℕ ↦ ℂ) 2) 2
    let M : VonNeumannAlgebra H := ⊤
    ¬ M.IsAbelian ∧ ¬ FiniteDimensional ℂ H ∧
      ∃ (M₀ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)) (p U P a b : H →L[ℂ] H),
        M₀.IsAbelian ∧ IsHalvingProjection M p ∧ IsStrictUnitary M₀ U ∧
        IsStrictProjection M₀ P ∧ IsStrict M a ∧ IsStrict M b ∧
        IsAbsolutelyCompatible a b := by
  dsimp only
  let K := lp (fun _ : ℕ ↦ ℂ) 2
  let H := Hn K 2
  let M : VonNeumannAlgebra H := ⊤
  have h_not_abel : ¬ M.IsAbelian := fun hAb ↦ by
    have hcomm : pivotalProjZero (K := K) * matrixUnit01 =
        matrixUnit01 * pivotalProjZero := hAb.comm mem_top mem_top
    have h01 := congrArg
      (fun T : H →L[ℂ] H ↦ (T.piLpEntry 0 1) (lp.single 2 (0 : ℕ) (1 : ℂ)) 0) hcomm
    simp only [pivotalProjZero_def, matrixUnit01_def, mkMatrixTwo_mul, zero_mul, mul_zero,
      add_zero, zero_add, one_mul, piLpEntry_mkMatrixTwo_01, zero_apply] at h01
    exact zero_ne_one h01
  have h_not_fd : ¬ FiniteDimensional ℂ H := fun _ ↦ by
    let f : ℕ → H := fun n ↦ WithLp.toLp 2 ![lp.single 2 n (1 : ℂ), 0]
    have hf_orth : Orthonormal ℂ f := by
      rw [orthonormal_iff_ite]; intro m n
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, inner_zero_left, add_zero]
      rw [lp.inner_single_left]
      split_ifs with h <;> simp [h, lp.single_apply]
    exact Finite.false hf_orth.linearIndependent.finite
  let M₀ : VonNeumannAlgebra K := ⊥
  have hM₀_abel : M₀.IsAbelian := VonNeumannAlgebra.isAbelian_bot
  have hp_halv : IsHalvingProjection M (pivotalProjZero (K := K)) := by
    rw [isHalvingProjection_iff]
    refine ⟨mem_top, isStarProjection_pivotalProjZero, matrixUnit01, mem_top, ?_, ?_⟩
    · rw [pivotalProjZero_def, matrixUnit01_def, mkMatrixTwo_star, mkMatrixTwo_mul]; simp
    · rw [pivotalProjOne_eq_one_sub.symm, pivotalProjOne_def, matrixUnit01_def,
        mkMatrixTwo_star, mkMatrixTwo_mul]
      simp
  let s : K →L[ℂ] K := (1 / 2 : ℂ) • (1 : K →L[ℂ] K)
  have hsM : s ∈ M₀ := by
    rw [VonNeumannAlgebra.mem_bot]
    exact ⟨(1 / 2 : ℂ), by ext v i; simp [s, Algebra.algebraMap_eq_smul_one]⟩
  have hs0 : 0 ≤ s := by
    let t : K →L[ℂ] K := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : K →L[ℂ] K)
    have hts : star t * t = s := by
      have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
        rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
        norm_num
      ext v i
      change (star t (t v)) i = (s v) i
      simp only [t, s, star_smul, star_one, smul_apply, one_apply_eq_self,
        RCLike.star_def, Complex.conj_ofReal, map_smul, smul_smul, hsq]
    rw [← hts]; exact star_mul_self_nonneg t
  have h1s_eq : 1 - s = s := by
    calc (1 : K →L[ℂ] K) - s
        = (1 : ℂ) • (1 : K →L[ℂ] K) - (1 / 2 : ℂ) • (1 : K →L[ℂ] K) := by rw [one_smul]
      _ = ((1 : ℂ) - 1 / 2) • (1 : K →L[ℂ] K) := (sub_smul _ _ _).symm
      _ = s := by norm_num [s]
  have hs1 : s ≤ 1 := by rw [← sub_nonneg, h1s_eq]; exact hs0
  have hker_s : s.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, s, smul_apply] at hv
    simpa [smul_smul] using congrArg ((2 : ℂ) • ·) hv
  have hs_st : IsStrict M₀ s :=
    (isStrict_iff_ker_eq_bot_of_nonneg hsM hs0).mpr ⟨hs1, hker_s, by rw [h1s_eq]; exact hker_s⟩
  let P := mkMatrixTwo (s ^ 2) (s * CFC.sqrt (1 - s ^ 2))
    (s * CFC.sqrt (1 - s ^ 2)) (1 - s ^ 2)
  have hP_st : IsStrictProjection M₀ P := by
    rw [isStrictProjection_iff_exists_strict_unitary hM₀_abel]
    refine ⟨s, 1, hs_st, hs0, hs1, one_mem M₀, by simp, by simp, ?_⟩
    simp only [P, one_mul, star_one]; rfl
  obtain ⟨U, hU_st, _⟩ := (isStrictProjection_iff_conj_pivotalProjZero hM₀_abel P).mp hP_st
  obtain ⟨_, _, _, _, _, _, ha_M₀, hb_M₀, hab⟩ :=
    isStrict_and_isAbsolutelyCompatible_of_strictProjection hM₀_abel hs_st hs0 hP_st
  have ha_top : IsStrict M (diagTwoHom (1 - s) * pivotalProjZero + diagTwoHom s * P) := by
    dsimp only [M]; exact (isStrict_iff_of_le le_top ha_M₀.mem).mpr ha_M₀
  have hb_top : IsStrict M (diagTwoHom (1 - s) * pivotalProjZero + diagTwoHom s * (1 - P)) := by
    dsimp only [M]; exact (isStrict_iff_of_le le_top hb_M₀.mem).mpr hb_M₀
  exact ⟨h_not_abel, h_not_fd, M₀, pivotalProjZero, U, P, _, _,
    hM₀_abel, hp_halv, hU_st, hP_st, ha_top, hb_top, hab⟩

end Nonvacuity

end Papers.arxiv_2110_13108
