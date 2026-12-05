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

public import Papers.arxiv_2110_13108.StrictUnitaries

/-!
# Polar Forms and Pivotal Conjugations of Strict Unitaries and Strict Projections

This module formalizes the parametric polar characterization of strict unitaries and strict
projections in $M_2(\mathcal{M}_0)$ over an abelian von Neumann algebra $\mathcal{M}_0$,
together with the unitary conjugation characterization relative to the pivotal projection $P_0$.

## Main declarations

- `isStrictUnitary_iff_polar`: polar parametrization of strict unitaries in $M_2(\mathcal{M}_0)$
  by a positive strict contraction $a_0$ and three unitaries $w_1, w_2, w_3 \in \mathcal{M}_0$.
- `isStrictProjection_iff_exists_strict_unitary`: parametric form of strict projections in
  $M_2(\mathcal{M}_0)$.
- `isStrictProjection_iff_conj_pivotalProjZero`,
  `IsStrictProjection.of_conj_star_pivotalProjZero`,
  `isStrictProjection_conj_pivotalProjZero_left`,
  `isStrictProjection_iff_conj_pivotalProjZero_left`: characterization of strict projections as
  conjugates $U^* P_0 U$ and $U P_0 U^*$ of the pivotal projection $P_0$.

## Source correspondence

* `main.tex` (`arXiv:2110.13108v1`, Section 2):
  * Lemma 2.4 (lines 165–175): `isStrictUnitary_iff_polar`.
  * Corollary 2.5 (lines 177–179): `isStrictProjection_iff_exists_strict_unitary`.
  * Lemma 2.6 (lines 180–187): `isStrictProjection_iff_conj_pivotalProjZero`.

## Formalization notes

None.
-/

public section

open scoped InnerProductSpace ComplexOrder NNReal Papers.arxiv_2110_13108

namespace Papers.arxiv_2110_13108

open VonNeumannAlgebra CStarAlgebra ContinuousLinearMap

section StrictProjections

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma abs_mem {M : VonNeumannAlgebra K} {a : K →L[ℂ] K} (ha : a ∈ M) :
    CFC.abs a ∈ M :=
  a.modulus_eq_abs ▸ M.modulus_mem ha

private lemma isStrict_sqrt_one_sub_sq {M₀ : VonNeumannAlgebra K} {a₀ : K →L[ℂ] K}
    (ha₀ : IsStrict M₀ a₀) (ha₀0 : 0 ≤ a₀) (ha₀1 : a₀ ≤ 1) :
    IsStrict M₀ (CFC.sqrt (1 - a₀ ^ 2)) := by
  have ha₀_sq1 : a₀ ^ 2 ≤ 1 := by
    simpa using CStarAlgebra.pow_antitone ha₀1 ha₀0 (Nat.zero_le 2)
  have ha₀_sq_st : IsStrict M₀ (a₀ ^ 2) := (isStrict_sq_iff ha₀.mem ha₀0 ha₀1).mpr ha₀
  have h1a2_st : IsStrict M₀ (1 - a₀ ^ 2) :=
    ha₀_sq_st.one_sub (CStarAlgebra.pow_nonneg a₀ 2 ha₀0)
  exact (isStrict_sqrt_iff h1a2_st.mem (sub_nonneg.mpr ha₀_sq1)
    (h1a2_st.le_one (sub_nonneg.mpr ha₀_sq1))).mpr h1a2_st

/-- Polar parametrization of strict unitaries: over an abelian von Neumann algebra
$\mathcal{M}_0$, $U \in M_2(\mathcal{M}_0)$ is a strict unitary if and only if there exist a
positive strict element $a_0 \in \mathcal{M}_0$ ($0 \le a_0 \le 1$) and unitaries
$w_1, w_2, w_3 \in \mathcal{M}_0$ such that
$U = \begin{bmatrix} w_1 a_0 & w_2 (1 - a_0^2)^{1/2} \\
w_3 (1 - a_0^2)^{1/2} & -w_1^* w_2 w_3 a_0 \end{bmatrix}$. -/
theorem isStrictUnitary_iff_polar {M₀ : VonNeumannAlgebra K} (hM₀ : M₀.IsAbelian)
    (U : Hn K 2 →L[ℂ] Hn K 2) :
    IsStrictUnitary M₀ U ↔
      ∃ (a₀ w₁ w₂ w₃ : K →L[ℂ] K),
        IsStrict M₀ a₀ ∧ 0 ≤ a₀ ∧ a₀ ≤ 1 ∧
        w₁ ∈ M₀ ∧ star w₁ * w₁ = 1 ∧ w₁ * star w₁ = 1 ∧
        w₂ ∈ M₀ ∧ star w₂ * w₂ = 1 ∧ w₂ * star w₂ = 1 ∧
        w₃ ∈ M₀ ∧ star w₃ * w₃ = 1 ∧ w₃ * star w₃ = 1 ∧
        U = mkMatrixTwo (w₁ * a₀) (w₂ * CFC.sqrt (1 - a₀ ^ 2))
          (w₃ * CFC.sqrt (1 - a₀ ^ 2)) (-(star w₁ * w₂ * w₃ * a₀)) := by
  refine ⟨fun hU ↦ ?_, fun ⟨a₀, w₁, w₂, w₃, ha₀_st, ha₀0, ha₀1, hw₁M, hw₁l, hw₁r,
    hw₂M, hw₂l, hw₂r, hw₃M, hw₃l, hw₃r, hU_eq⟩ ↦ ?_⟩
  · set u₁ := U.piLpEntry 0 0
    set u₂ := U.piLpEntry 0 1
    set u₃ := U.piLpEntry 1 0
    set u₄ := U.piLpEntry 1 1
    have hu₁M : u₁ ∈ M₀ := mem_matrixVNA_iff.mp hU.mem 0 0
    have hu₂M : u₂ ∈ M₀ := mem_matrixVNA_iff.mp hU.mem 0 1
    have hUl : star U * U = 1 := hU.star_mul_self
    have hUr : U * star U = 1 := hU.mul_star_self
    rw [eq_mkMatrixTwo_piLpEntry U, mkMatrixTwo_star, mkMatrixTwo_mul, ← mkMatrixTwo_one,
      mkMatrixTwo_inj] at hUl hUr
    obtain ⟨hl00, hl01, _, hl11⟩ := hUl
    obtain ⟨hr00, _, _, _⟩ := hUr
    have hu₁₂_sum : star u₁ * u₁ + star u₂ * u₂ = 1 := by
      dsimp only [u₁, u₂]
      rw [hM₀.comm (star_mem hu₁M) hu₁M, hM₀.comm (star_mem hu₂M) hu₂M]
      exact hr00
    have hu₂₃_eq : star u₂ * u₂ = star u₃ * u₃ :=
      add_left_cancel (hu₁₂_sum.trans hl00.symm)
    have hu₁₄_eq : star u₁ * u₁ = star u₄ * u₄ :=
      add_left_cancel (by rw [add_comm, hu₁₂_sum, ← hl11])
    set a₀ := CFC.abs u₁
    have ha₀_st : IsStrict M₀ a₀ := (isStrict_abs_iff hu₁M).mpr hU.isStrict_piLpEntry_00
    have ha₀0 : 0 ≤ a₀ := CFC.abs_nonneg u₁
    have ha₀1 : a₀ ≤ 1 := ha₀_st.le_one ha₀0
    have ha₀_sq : a₀ ^ 2 = star u₁ * u₁ := by rw [sq, CFC.abs_mul_abs]
    have h1_sub_a₀_sq : 1 - a₀ ^ 2 = star u₂ * u₂ := by
      rw [ha₀_sq, ← hu₁₂_sum, add_sub_cancel_left]
    have habs_u₂ : CFC.abs u₂ = CFC.sqrt (1 - a₀ ^ 2) := by rw [CFC.abs, h1_sub_a₀_sq]
    have habs_u₃ : CFC.abs u₃ = CFC.sqrt (1 - a₀ ^ 2) := by
      rw [CFC.abs, ← hu₂₃_eq, h1_sub_a₀_sq]
    have habs_u₄ : CFC.abs u₄ = a₀ := by
      rw [CFC.abs, ← hu₁₄_eq, ← ha₀_sq, sq, CFC.sqrt_mul_self a₀ ha₀0]
    obtain ⟨w₁s, hw₁u, hw₁_pol⟩ :=
      IsAbelian.exists_unitary_mul_abs_of_isStrict hM₀ hU.isStrict_piLpEntry_00
    obtain ⟨w₂s, hw₂u, hw₂_pol⟩ :=
      IsAbelian.exists_unitary_mul_abs_of_isStrict hM₀ hU.isStrict_piLpEntry_01
    obtain ⟨w₃s, hw₃u, hw₃_pol⟩ :=
      IsAbelian.exists_unitary_mul_abs_of_isStrict hM₀ hU.isStrict_piLpEntry_10
    obtain ⟨w₄s, hw₄u, hw₄_pol⟩ :=
      IsAbelian.exists_unitary_mul_abs_of_isStrict hM₀ hU.isStrict_piLpEntry_11
    set w₁ : K →L[ℂ] K := w₁s.1
    set w₂ : K →L[ℂ] K := w₂s.1
    set w₃ : K →L[ℂ] K := w₃s.1
    set w₄ : K →L[ℂ] K := w₄s.1
    have hw₁M : w₁ ∈ M₀ := w₁s.2
    have hw₂M : w₂ ∈ M₀ := w₂s.2
    have hw₃M : w₃ ∈ M₀ := w₃s.2
    have hw₄M : w₄ ∈ M₀ := w₄s.2
    have hw₁l : star w₁ * w₁ = 1 := congrArg Subtype.val (Unitary.mem_iff.mp hw₁u).1
    have hw₂l : star w₂ * w₂ = 1 := congrArg Subtype.val (Unitary.mem_iff.mp hw₂u).1
    have hw₃l : star w₃ * w₃ = 1 := congrArg Subtype.val (Unitary.mem_iff.mp hw₃u).1
    have hw₄l : star w₄ * w₄ = 1 := congrArg Subtype.val (Unitary.mem_iff.mp hw₄u).1
    have hw₁r : w₁ * star w₁ = 1 := congrArg Subtype.val (Unitary.mem_iff.mp hw₁u).2
    have hw₂r : w₂ * star w₂ = 1 := congrArg Subtype.val (Unitary.mem_iff.mp hw₂u).2
    have hw₃r : w₃ * star w₃ = 1 := congrArg Subtype.val (Unitary.mem_iff.mp hw₃u).2
    have hw₄r : w₄ * star w₄ = 1 := congrArg Subtype.val (Unitary.mem_iff.mp hw₄u).2
    set b₀ := CFC.sqrt (1 - a₀ ^ 2)
    have hb₀_st : IsStrict M₀ b₀ := isStrict_sqrt_one_sub_sq ha₀_st ha₀0 ha₀1
    have ha₀_sa : IsSelfAdjoint a₀ := ha₀0.isSelfAdjoint
    have hb₀_sa : IsSelfAdjoint b₀ := (CFC.sqrt_nonneg _).isSelfAdjoint
    have hu₁_eq : u₁ = w₁ * a₀ := hw₁_pol
    have hu₂_eq : u₂ = w₂ * b₀ := by dsimp only [u₂]; rw [hw₂_pol, habs_u₂]
    have hu₃_eq : u₃ = w₃ * b₀ := by dsimp only [u₃]; rw [hw₃_pol, habs_u₃]
    have hu₄_eq : u₄ = w₄ * a₀ := by dsimp only [u₄]; rw [hw₄_pol, habs_u₄]
    have hprod_zero : a₀ * (b₀ * (star w₁ * w₂ + star w₃ * w₄)) = 0 := by
      have hc1 : b₀ * star w₁ = star w₁ * b₀ := hM₀.comm hb₀_st.mem (star_mem hw₁M)
      have hc2 : b₀ * w₂ = w₂ * b₀ := hM₀.comm hb₀_st.mem hw₂M
      have hc3 : a₀ * star w₃ = star w₃ * a₀ := hM₀.comm ha₀_st.mem (star_mem hw₃M)
      have hc4 : a₀ * w₄ = w₄ * a₀ := hM₀.comm ha₀_st.mem hw₄M
      have hcab : a₀ * b₀ = b₀ * a₀ := hM₀.comm ha₀_st.mem hb₀_st.mem
      calc a₀ * (b₀ * (star w₁ * w₂ + star w₃ * w₄))
          = a₀ * (b₀ * star w₁ * w₂) + (a₀ * b₀) * (star w₃ * w₄) := by noncomm_ring
        _ = a₀ * (star w₁ * (b₀ * w₂)) + b₀ * (a₀ * star w₃ * w₄) := by
              rw [hc1, hcab]; noncomm_ring
        _ = (a₀ * star w₁) * (w₂ * b₀) + (b₀ * star w₃) * (w₄ * a₀) := by
              rw [hc2, hc3, mul_assoc (star w₃) a₀ w₄, hc4]; noncomm_ring
        _ = star u₁ * u₂ + star u₃ * u₄ := by
              rw [hu₁_eq, hu₂_eq, hu₃_eq, hu₄_eq, star_mul, star_mul, ha₀_sa.star_eq,
                hb₀_sa.star_eq]
        _ = 0 := hl01
    have hw_sum : star w₁ * w₂ + star w₃ * w₄ = 0 :=
      hb₀_st.mul_eq_zero_left (ha₀_st.mul_eq_zero_left hprod_zero)
    have hw₄_eq : w₄ = -(star w₁ * w₂ * w₃) := by
      have h1 : w₃ * (star w₁ * w₂ + star w₃ * w₄) = 0 := by rw [hw_sum, mul_zero]
      rw [mul_add, ← mul_assoc w₃ (star w₃) w₄, hw₃r, one_mul] at h1
      have hw₄_neg : w₄ = -(w₃ * (star w₁ * w₂)) := eq_neg_of_add_eq_zero_right h1
      calc w₄ = -(w₃ * star w₁ * w₂) := by rw [hw₄_neg, mul_assoc]
        _ = -(star w₁ * w₃ * w₂) := by rw [hM₀.comm hw₃M (star_mem hw₁M)]
        _ = -(star w₁ * (w₃ * w₂)) := by simp only [mul_assoc]
        _ = -(star w₁ * w₂ * w₃) := by rw [hM₀.comm hw₃M hw₂M, mul_assoc]
    refine ⟨a₀, w₁, w₂, w₃, ha₀_st, ha₀0, ha₀1, hw₁M, hw₁l, hw₁r, hw₂M, hw₂l, hw₂r,
      hw₃M, hw₃l, hw₃r, ?_⟩
    rw [eq_mkMatrixTwo_piLpEntry U]
    change mkMatrixTwo u₁ u₂ u₃ u₄ =
      mkMatrixTwo (w₁ * a₀) (w₂ * b₀) (w₃ * b₀) (-(star w₁ * w₂ * w₃ * a₀))
    rw [hu₁_eq, hu₂_eq, hu₃_eq, hu₄_eq, hw₄_eq]
    simp only [neg_mul, mul_assoc]
  · set b₀ := CFC.sqrt (1 - a₀ ^ 2)
    have ha₀_sq1 : a₀ ^ 2 ≤ 1 := by
      simpa using CStarAlgebra.pow_antitone ha₀1 ha₀0 (Nat.zero_le 2)
    have hb₀_st : IsStrict M₀ b₀ := isStrict_sqrt_one_sub_sq ha₀_st ha₀0 ha₀1
    have hb₀_sq : b₀ * b₀ = 1 - a₀ ^ 2 := CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr ha₀_sq1)
    have ha₀_sa : IsSelfAdjoint a₀ := ha₀0.isSelfAdjoint
    have hb₀_sa : IsSelfAdjoint b₀ := (CFC.sqrt_nonneg _).isSelfAdjoint
    set w₄ := -(star w₁ * w₂ * w₃)
    have hU_eq' : U = mkMatrixTwo (w₁ * a₀) (w₂ * b₀) (w₃ * b₀) (w₄ * a₀) := by
      rw [hU_eq]; simp [w₄, mul_assoc]
    have hw₄M : w₄ ∈ M₀ := neg_mem (mul_mem (mul_mem (star_mem hw₁M) hw₂M) hw₃M)
    have hw₄l : star w₄ * w₄ = 1 := by
      dsimp only [w₄]; simp only [star_neg, star_mul, star_star]
      calc -(star w₃ * (star w₂ * w₁)) * -(star w₁ * w₂ * w₃)
          = star w₃ * (star w₂ * (w₁ * star w₁) * w₂) * w₃ := by noncomm_ring
        _ = star w₃ * (star w₂ * w₂) * w₃ := by rw [hw₁r, mul_one]
        _ = 1 := by rw [hw₂l, mul_one, hw₃l]
    have hw₄r : w₄ * star w₄ = 1 := by
      dsimp only [w₄]; simp only [star_neg, star_mul, star_star]
      calc -(star w₁ * w₂ * w₃) * -(star w₃ * (star w₂ * w₁))
          = star w₁ * (w₂ * (w₃ * star w₃) * star w₂) * w₁ := by noncomm_ring
        _ = star w₁ * (w₂ * star w₂) * w₁ := by rw [hw₃r, mul_one]
        _ = 1 := by rw [hw₂r, mul_one, hw₁l]
    have hU_mem : U ∈ M₀.matrixVNA 2 := by
      rw [hU_eq', mkMatrixTwo_mem_matrixVNA_iff]
      exact ⟨mul_mem hw₁M ha₀_st.mem, mul_mem hw₂M hb₀_st.mem, mul_mem hw₃M hb₀_st.mem,
        mul_mem hw₄M ha₀_st.mem⟩
    have hl01_id : a₀ * star w₁ * (w₂ * b₀) + b₀ * star w₃ * (w₄ * a₀) = 0 := by
      have hc1 : a₀ * star w₁ = star w₁ * a₀ := hM₀.comm ha₀_st.mem (star_mem hw₁M)
      have hc2 : b₀ * star w₃ = star w₃ * b₀ := hM₀.comm hb₀_st.mem (star_mem hw₃M)
      have hc3 : a₀ * w₂ = w₂ * a₀ := hM₀.comm ha₀_st.mem hw₂M
      have hc4 : b₀ * w₄ = w₄ * b₀ := hM₀.comm hb₀_st.mem hw₄M
      have hc5 : b₀ * a₀ = a₀ * b₀ := hM₀.comm hb₀_st.mem ha₀_st.mem
      have hsum0 : star w₁ * w₂ + star w₃ * w₄ = 0 := by
        dsimp only [w₄]
        have hc : star w₃ * (star w₁ * w₂) = (star w₁ * w₂) * star w₃ :=
          hM₀.comm (star_mem hw₃M) (mul_mem (star_mem hw₁M) hw₂M)
        calc star w₁ * w₂ + star w₃ * -(star w₁ * w₂ * w₃)
            = star w₁ * w₂ - (star w₃ * (star w₁ * w₂)) * w₃ := by noncomm_ring
          _ = star w₁ * w₂ - (star w₁ * w₂) * (star w₃ * w₃) := by rw [hc, mul_assoc]
          _ = 0 := by rw [hw₃l, mul_one, sub_self]
      calc a₀ * star w₁ * (w₂ * b₀) + b₀ * star w₃ * (w₄ * a₀)
          = (star w₁ * a₀) * w₂ * b₀ + (star w₃ * b₀) * w₄ * a₀ := by
              rw [hc1, hc2]; noncomm_ring
        _ = star w₁ * (a₀ * w₂) * b₀ + star w₃ * (b₀ * w₄) * a₀ := by noncomm_ring
        _ = (star w₁ * w₂) * (a₀ * b₀) + (star w₃ * w₄) * (b₀ * a₀) := by
              rw [hc3, hc4]; noncomm_ring
        _ = (star w₁ * w₂ + star w₃ * w₄) * (a₀ * b₀) := by rw [hc5]; noncomm_ring
        _ = 0 := by rw [hsum0, zero_mul]
    have hUl : star U * U = 1 := by
      rw [hU_eq', mkMatrixTwo_star, mkMatrixTwo_mul, ← mkMatrixTwo_one, mkMatrixTwo_inj]
      simp only [star_mul, ha₀_sa.star_eq, hb₀_sa.star_eq]
      refine ⟨?_, hl01_id, ?_, ?_⟩
      · calc a₀ * star w₁ * (w₁ * a₀) + b₀ * star w₃ * (w₃ * b₀)
            = a₀ * (star w₁ * w₁) * a₀ + b₀ * (star w₃ * w₃) * b₀ := by noncomm_ring
          _ = a₀ * a₀ + b₀ * b₀ := by rw [hw₁l, hw₃l, mul_one, mul_one]
          _ = 1 := by rw [hb₀_sq, ← sq, add_sub_cancel]
      · have hst := congrArg star hl01_id
        simpa only [star_add, star_mul, star_star, ha₀_sa.star_eq, hb₀_sa.star_eq,
          star_zero, mul_assoc] using hst
      · calc b₀ * star w₂ * (w₂ * b₀) + a₀ * star w₄ * (w₄ * a₀)
            = b₀ * (star w₂ * w₂) * b₀ + a₀ * (star w₄ * w₄) * a₀ := by noncomm_ring
          _ = b₀ * b₀ + a₀ * a₀ := by rw [hw₂l, hw₄l, mul_one, mul_one]
          _ = 1 := by rw [hb₀_sq, ← sq, sub_add_cancel]
    have hr01_id : w₁ * a₀ * (b₀ * star w₃) + w₂ * b₀ * (a₀ * star w₄) = 0 := by
      have hc1 : a₀ * b₀ * star w₃ = star w₃ * (a₀ * b₀) :=
        hM₀.comm (mul_mem ha₀_st.mem hb₀_st.mem) (star_mem hw₃M)
      have hc2 : b₀ * a₀ * star w₄ = star w₄ * (b₀ * a₀) :=
        hM₀.comm (mul_mem hb₀_st.mem ha₀_st.mem) (star_mem hw₄M)
      have hc3 : b₀ * a₀ = a₀ * b₀ := hM₀.comm hb₀_st.mem ha₀_st.mem
      have hsum0 : w₁ * star w₃ + w₂ * star w₄ = 0 := by
        dsimp only [w₄]; simp only [star_neg, star_mul, star_star]
        calc w₁ * star w₃ + w₂ * -(star w₃ * (star w₂ * w₁))
            = w₁ * star w₃ - (w₂ * star w₂) * (star w₃ * w₁) := by
                rw [← mul_assoc (star w₃) (star w₂) w₁,
                  hM₀.comm (star_mem hw₃M) (star_mem hw₂M)]
                noncomm_ring
          _ = w₁ * star w₃ - star w₃ * w₁ := by rw [hw₂r, one_mul]
          _ = 0 := by rw [hM₀.comm hw₁M (star_mem hw₃M), sub_self]
      calc w₁ * a₀ * (b₀ * star w₃) + w₂ * b₀ * (a₀ * star w₄)
          = w₁ * ((a₀ * b₀) * star w₃) + w₂ * ((b₀ * a₀) * star w₄) := by noncomm_ring
        _ = (w₁ * star w₃) * (a₀ * b₀) + (w₂ * star w₄) * (b₀ * a₀) := by
              rw [hc1, hc2]; noncomm_ring
        _ = (w₁ * star w₃ + w₂ * star w₄) * (a₀ * b₀) := by rw [hc3]; noncomm_ring
        _ = 0 := by rw [hsum0, zero_mul]
    have hUr : U * star U = 1 := by
      rw [hU_eq', mkMatrixTwo_star, mkMatrixTwo_mul, ← mkMatrixTwo_one, mkMatrixTwo_inj]
      simp only [star_mul, ha₀_sa.star_eq, hb₀_sa.star_eq]
      refine ⟨?_, hr01_id, ?_, ?_⟩
      · calc w₁ * a₀ * (a₀ * star w₁) + w₂ * b₀ * (b₀ * star w₂)
            = w₁ * (a₀ * a₀) * star w₁ + w₂ * (b₀ * b₀) * star w₂ := by noncomm_ring
          _ = (a₀ * a₀) * (w₁ * star w₁) + (b₀ * b₀) * (w₂ * star w₂) := by
                rw [hM₀.comm hw₁M (mul_mem ha₀_st.mem ha₀_st.mem),
                  hM₀.comm hw₂M (mul_mem hb₀_st.mem hb₀_st.mem)]
                simp only [mul_assoc]
          _ = 1 := by rw [hw₁r, hw₂r, mul_one, mul_one, hb₀_sq, ← sq, add_sub_cancel]
      · have hst := congrArg star hr01_id
        simpa only [star_add, star_mul, star_star, ha₀_sa.star_eq, hb₀_sa.star_eq,
          star_zero, mul_assoc] using hst
      · calc w₃ * b₀ * (b₀ * star w₃) + w₄ * a₀ * (a₀ * star w₄)
            = w₃ * (b₀ * b₀) * star w₃ + w₄ * (a₀ * a₀) * star w₄ := by noncomm_ring
          _ = (b₀ * b₀) * (w₃ * star w₃) + (a₀ * a₀) * (w₄ * star w₄) := by
                rw [hM₀.comm hw₃M (mul_mem hb₀_st.mem hb₀_st.mem),
                  hM₀.comm hw₄M (mul_mem ha₀_st.mem ha₀_st.mem)]
                simp only [mul_assoc]
          _ = 1 := by rw [hw₃r, hw₄r, mul_one, mul_one, hb₀_sq, ← sq, sub_add_cancel]
    rw [isStrictUnitary_iff]
    refine ⟨hU_mem, hUl, hUr, ?_, ?_, ?_, ?_⟩
    · rw [hU_eq', piLpEntry_mkMatrixTwo_00]
      exact isStrict_mul_of_star_mul_self_eq_one hw₁M hw₁l ha₀_st
    · rw [hU_eq', piLpEntry_mkMatrixTwo_01]
      exact isStrict_mul_of_star_mul_self_eq_one hw₂M hw₂l hb₀_st
    · rw [hU_eq', piLpEntry_mkMatrixTwo_10]
      exact isStrict_mul_of_star_mul_self_eq_one hw₃M hw₃l hb₀_st
    · rw [hU_eq', piLpEntry_mkMatrixTwo_11]
      exact isStrict_mul_of_star_mul_self_eq_one hw₄M hw₄l ha₀_st

/-- Parametric form of strict projections: over an abelian von Neumann algebra $\mathcal{M}_0$,
$P \in M_2(\mathcal{M}_0)$ is a strict projection if and only if there exist a positive strict
element $a_0 \in \mathcal{M}_0$ ($0 \le a_0 \le 1$) and a unitary $w \in \mathcal{M}_0$ such that
$P = \begin{bmatrix} a_0^2 & w a_0 (1 - a_0^2)^{1/2} \\
w^* a_0 (1 - a_0^2)^{1/2} & 1 - a_0^2 \end{bmatrix}$. -/
theorem isStrictProjection_iff_exists_strict_unitary {M₀ : VonNeumannAlgebra K}
    (hM₀ : M₀.IsAbelian) (P : Hn K 2 →L[ℂ] Hn K 2) :
    IsStrictProjection M₀ P ↔
      ∃ (a₀ w : K →L[ℂ] K),
        IsStrict M₀ a₀ ∧ 0 ≤ a₀ ∧ a₀ ≤ 1 ∧
        w ∈ M₀ ∧ star w * w = 1 ∧ w * star w = 1 ∧
        P = mkMatrixTwo (a₀ ^ 2) (w * a₀ * CFC.sqrt (1 - a₀ ^ 2))
          (star w * a₀ * CFC.sqrt (1 - a₀ ^ 2)) (1 - a₀ ^ 2) := by
  refine ⟨fun hP ↦ ?_, fun ⟨a₀, w, ha₀_st, ha₀0, ha₀1, hwM, hwl, hwr, hP_eq⟩ ↦ ?_⟩
  · obtain ⟨U, hU, hP_eq, _⟩ := (isStrictProjection_iff_exists_isStrictUnitary hM₀ P).mp hP
    obtain ⟨a₀, w₁, w₂, _, ha₀_st, ha₀0, ha₀1, hw₁M, hw₁l, hw₁r, hw₂M, hw₂l, hw₂r,
      _, _, _, hU_eq⟩ := (isStrictUnitary_iff_polar hM₀ U).mp hU
    set b₀ := CFC.sqrt (1 - a₀ ^ 2)
    have hb₀M : b₀ ∈ M₀ := (isStrict_sqrt_one_sub_sq ha₀_st ha₀0 ha₀1).mem
    have ha₀_sq1 : a₀ ^ 2 ≤ 1 := by
      simpa using CStarAlgebra.pow_antitone ha₀1 ha₀0 (Nat.zero_le 2)
    have hb₀_sq : b₀ * b₀ = 1 - a₀ ^ 2 := CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr ha₀_sq1)
    have ha₀_sa : IsSelfAdjoint a₀ := ha₀0.isSelfAdjoint
    have hb₀_sa : IsSelfAdjoint b₀ := (CFC.sqrt_nonneg _).isSelfAdjoint
    set w := star w₁ * w₂
    have hwM : w ∈ M₀ := mul_mem (star_mem hw₁M) hw₂M
    have hwl : star w * w = 1 := by
      dsimp only [w]; simp only [star_mul, star_star]
      calc star w₂ * w₁ * (star w₁ * w₂) = star w₂ * (w₁ * star w₁) * w₂ := by noncomm_ring
        _ = 1 := by rw [hw₁r, mul_one, hw₂l]
    have hwr : w * star w = 1 := by
      dsimp only [w]; simp only [star_mul, star_star]
      calc star w₁ * w₂ * (star w₂ * w₁) = star w₁ * (w₂ * star w₂) * w₁ := by noncomm_ring
        _ = 1 := by rw [hw₂r, mul_one, hw₁l]
    refine ⟨a₀, w, ha₀_st, ha₀0, ha₀1, hwM, hwl, hwr, ?_⟩
    rw [hP_eq, hU_eq]
    simp only [piLpEntry_mkMatrixTwo_00, piLpEntry_mkMatrixTwo_01, star_mul,
      ha₀_sa.star_eq, hb₀_sa.star_eq, mkMatrixTwo_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc a₀ * star w₁ * (w₁ * a₀) = a₀ * (star w₁ * w₁) * a₀ := by noncomm_ring
        _ = a₀ ^ 2 := by rw [hw₁l, mul_one, sq]
    · calc a₀ * star w₁ * (w₂ * b₀)
          = star w₁ * (a₀ * w₂) * b₀ := by
              rw [hM₀.comm ha₀_st.mem (star_mem hw₁M)]; noncomm_ring
        _ = (star w₁ * w₂) * a₀ * b₀ := by
              rw [hM₀.comm ha₀_st.mem hw₂M]; noncomm_ring
        _ = w * a₀ * b₀ := by dsimp only [w]
    · calc b₀ * star w₂ * (w₁ * a₀) = b₀ * (star w₂ * w₁ * a₀) := by noncomm_ring
        _ = (star w₂ * w₁ * a₀) * b₀ :=
              hM₀.comm hb₀M (mul_mem (mul_mem (star_mem hw₂M) hw₁M) ha₀_st.mem)
        _ = star w * a₀ * b₀ := by dsimp only [w]; simp only [star_mul, star_star, mul_assoc]
    · calc b₀ * star w₂ * (w₂ * b₀) = b₀ * (star w₂ * w₂) * b₀ := by noncomm_ring
        _ = 1 - a₀ ^ 2 := by rw [hw₂l, mul_one, hb₀_sq]
  · set b₀ := CFC.sqrt (1 - a₀ ^ 2)
    have hb₀M : b₀ ∈ M₀ := (isStrict_sqrt_one_sub_sq ha₀_st ha₀0 ha₀1).mem
    have ha₀_sa : IsSelfAdjoint a₀ := ha₀0.isSelfAdjoint
    have hb₀_sa : IsSelfAdjoint b₀ := (CFC.sqrt_nonneg _).isSelfAdjoint
    have ha₀_sq1 : a₀ ^ 2 ≤ 1 := by
      simpa using CStarAlgebra.pow_antitone ha₀1 ha₀0 (Nat.zero_le 2)
    have hb₀_sq : b₀ * b₀ = 1 - a₀ ^ 2 := CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr ha₀_sq1)
    let U := mkMatrixTwo a₀ (w * b₀) b₀ (-(w * a₀))
    have hU : IsStrictUnitary M₀ U := by
      rw [isStrictUnitary_iff_polar hM₀]
      refine ⟨a₀, 1, w, 1, ha₀_st, ha₀0, ha₀1, one_mem M₀, by simp, by simp,
        hwM, hwl, hwr, one_mem M₀, by simp, by simp, ?_⟩
      simp [U, b₀]
    rw [isStrictProjection_iff_exists_isStrictUnitary hM₀]
    refine ⟨U, hU, ?_, ?_⟩
    · rw [hP_eq]; symm
      simp only [U, piLpEntry_mkMatrixTwo_00, piLpEntry_mkMatrixTwo_01, star_mul,
        ha₀_sa.star_eq, hb₀_sa.star_eq, mkMatrixTwo_inj]
      refine ⟨(sq a₀).symm, ?_, ?_, ?_⟩
      · calc a₀ * (w * b₀) = (a₀ * w) * b₀ := by simp only [mul_assoc]
          _ = w * a₀ * b₀ := by rw [hM₀.comm ha₀_st.mem hwM]
      · calc b₀ * star w * a₀ = (b₀ * star w) * a₀ := rfl
          _ = (star w * b₀) * a₀ := by rw [hM₀.comm hb₀M (star_mem hwM)]
          _ = star w * a₀ * b₀ := by
                rw [mul_assoc (star w) b₀ a₀, hM₀.comm hb₀M ha₀_st.mem, ← mul_assoc]
      · calc b₀ * star w * (w * b₀) = b₀ * (star w * w) * b₀ := by noncomm_ring
          _ = 1 - a₀ ^ 2 := by rw [hwl, mul_one, hb₀_sq]
    · rw [hP_eq, ← mkMatrixTwo_one, ← mkMatrixTwo_sub]; symm
      simp only [U, piLpEntry_mkMatrixTwo_10, piLpEntry_mkMatrixTwo_11, star_neg, star_mul,
        ha₀_sa.star_eq, hb₀_sa.star_eq, mkMatrixTwo_inj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact hb₀_sq
      · calc b₀ * -(w * a₀) = -(w * a₀ * b₀) := by
              rw [mul_neg, hM₀.comm hb₀M (mul_mem hwM ha₀_st.mem)]
          _ = 0 - w * a₀ * b₀ := (zero_sub _).symm
      · calc -(a₀ * star w) * b₀ = -(star w * a₀ * b₀) := by
              rw [hM₀.comm ha₀_st.mem (star_mem hwM)]; noncomm_ring
          _ = 0 - star w * a₀ * b₀ := (zero_sub _).symm
      · calc -(a₀ * star w) * -(w * a₀) = a₀ * (star w * w) * a₀ := by noncomm_ring
          _ = 1 - (1 - a₀ ^ 2) := by rw [hwl, mul_one, ← sq, sub_sub_cancel]

/-- Pivotal conjugation characterization of strict projections: over an abelian von Neumann
algebra $\mathcal{M}_0$, $P \in M_2(\mathcal{M}_0)$ is a strict projection if and only if there
exists a strict unitary $U \in M_2(\mathcal{M}_0)$ such that
$P = U^* \begin{bmatrix} 0 & 0 \\ 0 & 1 \end{bmatrix} U$. -/
theorem isStrictProjection_iff_conj_pivotalProjZero {M₀ : VonNeumannAlgebra K}
    (hM₀ : M₀.IsAbelian) (P : Hn K 2 →L[ℂ] Hn K 2) :
    IsStrictProjection M₀ P ↔
      ∃ U : Hn K 2 →L[ℂ] Hn K 2,
        IsStrictUnitary M₀ U ∧ P = star U * pivotalProjZero * U := by
  refine ⟨fun hP ↦ ?_, fun ⟨U, hU, hP_eq⟩ ↦ ?_⟩
  · obtain ⟨a₀, w, ha₀_st, ha₀0, ha₀1, hwM, hwl, hwr, hP_eq⟩ :=
      (isStrictProjection_iff_exists_strict_unitary hM₀ P).mp hP
    set b₀ := CFC.sqrt (1 - a₀ ^ 2)
    have hb₀_st : IsStrict M₀ b₀ := isStrict_sqrt_one_sub_sq ha₀_st ha₀0 ha₀1
    have ha₀_sa : IsSelfAdjoint a₀ := ha₀0.isSelfAdjoint
    have hb₀_sa : IsSelfAdjoint b₀ := (CFC.sqrt_nonneg _).isSelfAdjoint
    have ha₀_sq1 : a₀ ^ 2 ≤ 1 := by
      simpa using CStarAlgebra.pow_antitone ha₀1 ha₀0 (Nat.zero_le 2)
    have hb₀_sq : b₀ * b₀ = 1 - a₀ ^ 2 := CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr ha₀_sq1)
    let U := mkMatrixTwo b₀ (-(w * a₀)) a₀ (w * b₀)
    have hU : IsStrictUnitary M₀ U := by
      rw [isStrictUnitary_iff_polar hM₀]
      have hb₀0 : 0 ≤ b₀ := CFC.sqrt_nonneg _
      have hb₀1 : b₀ ≤ 1 := hb₀_st.le_one hb₀0
      have hb₀_sqrt_eq : CFC.sqrt (1 - b₀ ^ 2) = a₀ := by
        have h1b : 1 - b₀ ^ 2 = a₀ ^ 2 := by rw [sq, hb₀_sq, sub_sub_cancel]
        rw [h1b, sq, CFC.sqrt_mul_self a₀ ha₀0]
      refine ⟨b₀, 1, -w, 1, hb₀_st, hb₀0, hb₀1, one_mem M₀, by simp, by simp,
        neg_mem hwM, by simp [hwl], by simp [hwr], one_mem M₀, by simp, by simp, ?_⟩
      simp [U, hb₀_sqrt_eq]
    refine ⟨U, hU, ?_⟩
    rw [hP_eq, pivotalProjZero_def]; symm
    dsimp only [U]
    rw [mkMatrixTwo_star, mkMatrixTwo_mul, mkMatrixTwo_mul, mkMatrixTwo_inj]
    simp only [star_mul, ha₀_sa.star_eq, hb₀_sa.star_eq, zero_mul, mul_zero, zero_add, add_zero,
      mul_one]
    refine ⟨(sq a₀).symm, ?_, ?_, ?_⟩
    · rw [← mul_assoc, hM₀.comm ha₀_st.mem hwM]
    · rw [hM₀.comm hb₀_st.mem (star_mem hwM), mul_assoc (star w) b₀ a₀,
        hM₀.comm hb₀_st.mem ha₀_st.mem, ← mul_assoc]
    · calc b₀ * star w * (w * b₀) = b₀ * (star w * w) * b₀ := by noncomm_ring
        _ = 1 - a₀ ^ 2 := by rw [hwl, mul_one, hb₀_sq]
  · set u₃ := U.piLpEntry 1 0
    set u₄ := U.piLpEntry 1 1
    have hu₃M : u₃ ∈ M₀ := mem_matrixVNA_iff.mp hU.mem 1 0
    have hu₄M : u₄ ∈ M₀ := mem_matrixVNA_iff.mp hU.mem 1 1
    have hP_mat :
        P = mkMatrixTwo (star u₃ * u₃) (star u₃ * u₄) (star u₄ * u₃) (star u₄ * u₄) := by
      rw [hP_eq, eq_mkMatrixTwo_piLpEntry U, pivotalProjZero_def, mkMatrixTwo_star,
        mkMatrixTwo_mul, mkMatrixTwo_mul]
      simp [u₃, u₄]
    have hP_mem : P ∈ M₀.matrixVNA 2 := by
      rw [hP_eq]
      exact mul_mem (mul_mem (star_mem hU.mem) (pivotalProjZero_mem_matrixVNA M₀)) hU.mem
    have hP_idem : IsIdempotentElem P := by
      rw [IsIdempotentElem, hP_eq]
      calc (star U * pivotalProjZero * U) * (star U * pivotalProjZero * U)
          = star U * pivotalProjZero * (U * star U) * pivotalProjZero * U := by noncomm_ring
        _ = star U * (pivotalProjZero * pivotalProjZero) * U := by
              rw [hU.mul_star_self]; noncomm_ring
        _ = star U * pivotalProjZero * U := by
              rw [isStarProjection_pivotalProjZero.isIdempotentElem.eq]
    have hP_sa : IsSelfAdjoint P := by
      rw [IsSelfAdjoint, hP_eq]
      simp only [star_mul, star_star, isStarProjection_pivotalProjZero.isSelfAdjoint.star_eq,
        mul_assoc]
    have hP00_strict : IsStrict M₀ (P.piLpEntry 0 0) := by
      have hp00 : P.piLpEntry 0 0 = CFC.abs u₃ ^ 2 := by
        rw [hP_mat, piLpEntry_mkMatrixTwo_00, sq, CFC.abs_mul_abs]
      have habs_strict : IsStrict M₀ (CFC.abs u₃) :=
        (isStrict_abs_iff hu₃M).mpr hU.isStrict_piLpEntry_10
      rw [hp00]
      exact (isStrict_sq_iff (abs_mem hu₃M) (CFC.abs_nonneg u₃)
        (habs_strict.le_one (CFC.abs_nonneg u₃))).mpr habs_strict
    have h11 : u₃ * star u₃ + u₄ * star u₄ = 1 := by
      have hUr := congrArg (fun T : Hn K 2 →L[ℂ] Hn K 2 ↦ T.piLpEntry 1 1) hU.mul_star_self
      simpa [u₃, u₄] using hUr
    have hP_trace : P.piLpEntry 0 0 + P.piLpEntry 1 1 = 1 := by
      rw [hP_mat, piLpEntry_mkMatrixTwo_00, piLpEntry_mkMatrixTwo_11,
        hM₀.comm (star_mem hu₃M) hu₃M, hM₀.comm (star_mem hu₄M) hu₄M, h11]
    rw [isStrictProjection_iff]
    exact ⟨hP_mem, ⟨hP_idem, hP_sa⟩, hP00_strict, hP_trace⟩

/-- Conjugating `pivotalProjZero` on the left by `star U` for a strict unitary `U` yields a
strict projection. -/
theorem IsStrictProjection.of_conj_star_pivotalProjZero {M₀ : VonNeumannAlgebra K}
    (hM₀ : M₀.IsAbelian) {U : Hn K 2 →L[ℂ] Hn K 2} (hU : IsStrictUnitary M₀ U) :
    IsStrictProjection M₀ (star U * pivotalProjZero * U) :=
  (isStrictProjection_iff_conj_pivotalProjZero hM₀ _).mpr ⟨U, hU, rfl⟩

/-- Conjugating `pivotalProjZero` on the left by a strict unitary `U` (`U * P₀ * U^*`) yields a
strict projection. -/
theorem isStrictProjection_conj_pivotalProjZero_left {M₀ : VonNeumannAlgebra K}
    (hM₀ : M₀.IsAbelian) {U : Hn K 2 →L[ℂ] Hn K 2} (hU : IsStrictUnitary M₀ U) :
    IsStrictProjection M₀ (U * pivotalProjZero * star U) := by
  simpa only [star_star] using
    IsStrictProjection.of_conj_star_pivotalProjZero hM₀ (hU.star hM₀)

/-- Alternative pivotal conjugation characterization of strict projections via `U * P₀ * U^*`. -/
theorem isStrictProjection_iff_conj_pivotalProjZero_left {M₀ : VonNeumannAlgebra K}
    (hM₀ : M₀.IsAbelian) (P : Hn K 2 →L[ℂ] Hn K 2) :
    IsStrictProjection M₀ P ↔
      ∃ U : Hn K 2 →L[ℂ] Hn K 2,
        IsStrictUnitary M₀ U ∧ P = U * pivotalProjZero * star U := by
  rw [isStrictProjection_iff_conj_pivotalProjZero hM₀]
  refine ⟨fun ⟨U, hU, hP⟩ ↦ ⟨star U, hU.star hM₀, by simpa only [star_star] using hP⟩,
    fun ⟨U, hU, hP⟩ ↦ ⟨star U, hU.star hM₀, by simpa only [star_star] using hP⟩⟩

end StrictProjections

end Papers.arxiv_2110_13108
