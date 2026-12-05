module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Ángeles García-Ferrero, David
   Gómez-Ullate, Robert Milson, and James Munday, "Exceptional Gegenbauer polynomials via
   isospectral deformation", arXiv:2110.04059 (v1), https://arxiv.org/abs/2110.04059.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2110_04059.GegenbauerCDT
public import Papers.arxiv_2110_04059.GegenbauerCDTNorms
public import Papers.arxiv_2110_04059.GegenbauerCompleteness
public import Papers.arxiv_2110_04059.SecondKindPositivity

/-!
# Main Theorems and Explicit Examples for Exceptional Gegenbauer Polynomials of the Second Kind

Formalizes the main theorems of Section 5.1 (`\label{thm:Teigen}`, lines
2099–2151) and the 1-parameter and 2-parameter explicit examples of Section 6
(`\label{sec:examples}`, lines 2474–2592) of `arxiv-xgegen.tex`
(`arXiv:2110.04059v1`) under standard Lean axioms:

* **Theorem 5.1**: For every positive half-integer `α ∈ ℕ + 1/2`, every
  tuple `m : Fin n → ℕ`, and every parameter vector `t : Fin n → ℝ`, the operator
  `exceptionalGegenbauerOp α (gegenbauerTauPoly α m t)` is an exceptional Gegenbauer operator
  satisfying `T_m^{(α)} C_{m;i}^{(α)} = -i(2α + i) C_{m;i}^{(α)}` for all `i : ℕ`.
* **Theorem 5.2**: When `m_1, ..., m_n` are distinct, `τ_m^{(α)}` has no
  zeros on `[-1, 1]` if and only if `t_{m_j} > -(ν_{m_j}^{(α)})⁻¹` for all `j`, in which case
  `{C_{m;i}^{(α)}}_{i ∈ ℕ}` is a complete orthogonal family of exceptional Gegenbauer polynomials
  with squared norms `ν_i^{(α)} / (1 + δ_{i, m} t_i ν_i^{(α)})`.
* **Section 6 Examples**: Explicit 1-parameter and 2-parameter formulas, norming constants, and
  the concrete `α = 3/2, m = 4` polynomial family `C_{4;i}^{(3/2)}(z, t_4)` for `i = 0, ..., 4`.
-/

namespace Papers.arxiv_2110_04059

public section

open MeasureTheory Polynomial Set

/-! ### Section 5.1: Main Spectral and Orthogonality Theorems -/

private lemma denom_eval_neg_one_gegenbauerRecRho (α : ℝ) {n : ℕ} (m : Fin n → ℕ)
    (t : Fin n → ℝ) (i₁ i₂ : ℕ) :
    (gegenbauerRecRho α m t i₁ i₂).denom.eval (-1) ≠ 0 := by
  have hdvd : (gegenbauerRecRho α m t i₁ i₂).denom ∣ gegenbauerTauPoly α m t :=
    (RatFunc.denom_dvd (gegenbauerTauPoly_ne_zero α m t)).mpr
      ⟨gegenbauerRhoNumPoly α m t i₁ i₂, gegenbauerRecRho_eq_div α m t i₁ i₂⟩
  rcases hdvd with ⟨r, hr⟩
  intro h0
  have hev : (gegenbauerTauPoly α m t).eval (-1) = 0 := by
    rw [hr, eval_mul, h0, zero_mul]
  rw [eval_neg_one_gegenbauerTauPoly] at hev
  exact one_ne_zero hev

/-- **Theorem 5.1 (`\label{thm:Teigen}`, equation `\eqref{eq:Teigen}`)**: for every positive
half-integer `α ∈ ℕ + 1/2`, tuple `m : Fin n → ℕ`, parameter vector `t : Fin n → ℝ`, and
index `i : ℕ`, `secondKindGegenbauerPoly α m t i` is an eigenpolynomial of
`exceptionalGegenbauerOp α (gegenbauerTauPoly α m t)` with eigenvalue `-i(2α + i)`. -/
theorem secondKindGegenbauerOp_apply_poly {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ}
    (m : Fin n → ℕ) (t : Fin n → ℝ) (i : ℕ) :
    (exceptionalGegenbauerOp α (gegenbauerTauPoly α m t)).apply
        (algebraMap ℝ[X] (RatFunc ℝ) (secondKindGegenbauerPoly α m t i)) =
      RatFunc.C (-(i : ℝ) * (2 * α + (i : ℝ))) *
        algebraMap ℝ[X] (RatFunc ℝ) (secondKindGegenbauerPoly α m t i) := by
  induction n generalizing i with
  | zero =>
    rw [gegenbauerTauPoly_zero_steps, secondKindGegenbauerPoly_zero_steps]
    exact exceptionalGegenbauerOp_one_gegenbauerPoly α i
  | succ n ih =>
    set m' := Fin.init m
    set t' := Fin.init t
    set mj := m (Fin.last n)
    set tj := t (Fin.last n)
    have hm_eq : Fin.snoc m' mj = m := Fin.snoc_init_self m
    have ht_eq : Fin.snoc t' tj = t := Fin.snoc_init_self t
    rw [← hm_eq, ← ht_eq]
    have hτ'_neg1 : (gegenbauerTauPoly α m' t').eval (-1) ≠ 0 := by
      rw [eval_neg_one_gegenbauerTauPoly]; exact one_ne_zero
    have hπ_mj : secondKindGegenbauerPoly α m' t' mj ≠ 0 :=
      secondKindGegenbauerPoly_ne_zero hα m' t' mj
    have hτ_snoc : gegenbauerTauPoly α (Fin.snoc m' mj) (Fin.snoc t' tj) ≠ 0 :=
      gegenbauerTauPoly_ne_zero α (Fin.snoc m' mj) (Fin.snoc t' tj)
    have hτm_eq :
        algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerTauPoly α (Fin.snoc m' mj) (Fin.snoc t' tj)) =
          gegenbauerCDTTauRat (gegenbauerTauPoly α m' t') (gegenbauerRecRho α m' t' mj mj) tj := by
      rw [algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau, gegenbauerRecTau_snoc,
        gegenbauerCDTTauRat_def, ← algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau, mul_comm]
    have hπmi_eq :
        algebraMap ℝ[X] (RatFunc ℝ)
            (secondKindGegenbauerPoly α (Fin.snoc m' mj) (Fin.snoc t' tj) i) =
          gegenbauerCDTPiRat (secondKindGegenbauerPoly α m' t' i)
            (secondKindGegenbauerPoly α m' t' mj)
            (gegenbauerRecRho α m' t' mj mj) (gegenbauerRecRho α m' t' mj i) tj := by
      rw [algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi, gegenbauerRecPi_snoc,
        gegenbauerCDTPiRat_def, ← algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi,
        ← algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi,
        gegenbauerRecRho_comm α m' t' i mj]
    have hderiv_mm :
        RatFunc.deriv (gegenbauerRecRho α m' t' mj mj) =
          algebraMap ℝ[X] (RatFunc ℝ)
              (secondKindGegenbauerPoly α m' t' mj * secondKindGegenbauerPoly α m' t' mj *
                gegenbauerWeightPoly α) /
            algebraMap ℝ[X] (RatFunc ℝ) ((gegenbauerTauPoly α m' t') ^ 2) := by
      rw [deriv_gegenbauerRecRho, ← algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau,
        ← algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi,
        map_mul, map_mul, map_pow, mul_assoc]
    have hderiv_mi :
        RatFunc.deriv (gegenbauerRecRho α m' t' mj i) =
          algebraMap ℝ[X] (RatFunc ℝ)
              (secondKindGegenbauerPoly α m' t' mj * secondKindGegenbauerPoly α m' t' i *
                gegenbauerWeightPoly α) /
            algebraMap ℝ[X] (RatFunc ℝ) ((gegenbauerTauPoly α m' t') ^ 2) := by
      rw [deriv_gegenbauerRecRho, ← algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau,
        ← algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi,
        ← algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi,
        map_mul, map_mul, map_pow, mul_assoc]
    have hcase : secondKindGegenbauerPoly α m' t' i = secondKindGegenbauerPoly α m' t' mj ∨
        -(i : ℝ) * (2 * α + (i : ℝ)) ≠ -(mj : ℝ) * (2 * α + (mj : ℝ)) := by
      by_cases him : i = mj
      · exact Or.inl (congrArg (secondKindGegenbauerPoly α m' t') him)
      · right
        intro hlam
        have hpos_α : 0 < α := hα.pos
        have hfac : ((i : ℝ) - (mj : ℝ)) * ((i : ℝ) + (mj : ℝ) + 2 * α) = 0 := by
          linear_combination -hlam
        have hsum_pos : 0 < (i : ℝ) + (mj : ℝ) + 2 * α := by positivity
        have hijR : (i : ℝ) = (mj : ℝ) :=
          sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsum_pos.ne')
        exact him (Nat.cast_injective hijR)
    exact exceptionalGegenbauerOp_apply_cdtPi hα hτ'_neg1 hπ_mj hτ_snoc
      (ih m' t' mj) (ih m' t' i) hderiv_mm hderiv_mi
      (denom_eval_neg_one_gegenbauerRecRho α m' t' mj i)
      (eval_neg_one_gegenbauerRecRho α m' t' mj i) hτm_eq hπmi_eq hcase

/-- **Theorem 5.1**: for every positive half-integer `α ∈ ℕ + 1/2`,
tuple `m : Fin n → ℕ`, and parameter vector `t : Fin n → ℝ`,
`exceptionalGegenbauerOp α (gegenbauerTauPoly α m t)` is an exceptional Gegenbauer operator
witnessed by the second-kind family `secondKindGegenbauerPoly α m t`. -/
theorem isExceptionalGegenbauerOp_secondKind {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ}
    (m : Fin n → ℕ) (t : Fin n → ℝ) :
    IsExceptionalGegenbauerOp α (gegenbauerTauPoly α m t) := by
  rw [isExceptionalGegenbauerOp_iff]
  refine ⟨secondKindGegenbauerPoly α m t, ?_⟩
  rw [isExceptionalGegenbauerEigenFamily_iff]
  exact ⟨gegenbauerTauPoly_ne_zero α m t,
    fun i ↦ secondKindGegenbauerPoly_ne_zero hα m t i,
    fun i ↦ ⟨-(i : ℝ) * (2 * α + (i : ℝ)), secondKindGegenbauerOp_apply_poly hα m t i⟩,
    injective_natDegree_secondKindGegenbauerPoly hα m t,
    finite_compl_range_natDegree_secondKindGegenbauerPoly hα m t⟩

private theorem secondKindGegenbauer_cdt_step_rels {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ}
    (m' : Fin n → ℕ) (t' : Fin n → ℝ) (mj : ℕ) (tj : ℝ)
    (hτ' : ∀ z ∈ Icc (-1 : ℝ) 1, (gegenbauerTauPoly α m' t').eval z ≠ 0) :
    (∀ z ∈ Icc (-1 : ℝ) 1,
      (gegenbauerTauPoly α (Fin.snoc m' mj) (Fin.snoc t' tj)).eval z =
        (gegenbauerTauPoly α m' t').eval z *
          (1 + tj * gegenbauerCDTRho α (gegenbauerTauPoly α m' t')
            (secondKindGegenbauerPoly α m' t' mj) (secondKindGegenbauerPoly α m' t' mj) z)) ∧
    (∀ i : ℕ, ∀ z ∈ Icc (-1 : ℝ) 1,
      (secondKindGegenbauerPoly α (Fin.snoc m' mj) (Fin.snoc t' tj) i).eval z =
        (1 + tj * gegenbauerCDTRho α (gegenbauerTauPoly α m' t')
            (secondKindGegenbauerPoly α m' t' mj) (secondKindGegenbauerPoly α m' t' mj) z) *
          (secondKindGegenbauerPoly α m' t' i).eval z -
        tj * gegenbauerCDTRho α (gegenbauerTauPoly α m' t')
            (secondKindGegenbauerPoly α m' t' mj) (secondKindGegenbauerPoly α m' t' i) z *
          (secondKindGegenbauerPoly α m' t' mj).eval z) := by
  set τ' := gegenbauerTauPoly α m' t'
  set S_mm := gegenbauerRhoNumPoly α m' t' mj mj
  have hτ'_ne : τ' ≠ 0 := gegenbauerTauPoly_ne_zero α m' t'
  have hrho : ∀ i₁ i₂ : ℕ, ∀ z ∈ Icc (-1 : ℝ) 1,
      (gegenbauerRhoNumPoly α m' t' i₁ i₂).eval z / τ'.eval z =
        gegenbauerCDTRho α τ' (secondKindGegenbauerPoly α m' t' i₁)
          (secondKindGegenbauerPoly α m' t' i₂) z := by
    intro i₁ i₂ z hz
    symm
    dsimp only [τ']
    rw [gegenbauerCDTRho_def]
    simp_rw [gegenbauerWeight_def]
    rw [← eval_gegenbauerRecRho_eq_intervalIntegral hα m' t' hτ' i₁ i₂ hz,
      gegenbauerRecRho_eq_div, ratFunc_eval_div_algebraMap (hτ' z hz)]
  have hpoly_tau :
      gegenbauerTauPoly α (Fin.snoc m' mj) (Fin.snoc t' tj) = τ' + C tj * S_mm := by
    apply RatFunc.algebraMap_injective ℝ
    rw [algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau, gegenbauerRecTau_snoc,
      gegenbauerRecRho_eq_div, ← algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau]
    have hden : algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerTauPoly α m' t') ≠ 0 :=
      RatFunc.algebraMap_ne_zero hτ'_ne
    simp only [map_add, map_mul, RatFunc.algebraMap_C]
    field_simp [hden]
    rfl
  constructor
  · intro z hz
    have hτ'z : τ'.eval z ≠ 0 := hτ' z hz
    rw [hpoly_tau, eval_add, eval_mul, eval_C, ← hrho mj mj z hz]
    field_simp [hτ'z]
    rfl
  · intro i z hz
    set S_mi := gegenbauerRhoNumPoly α m' t' mj i
    have hpoly_pi :
        τ' * secondKindGegenbauerPoly α (Fin.snoc m' mj) (Fin.snoc t' tj) i =
          (τ' + C tj * S_mm) * secondKindGegenbauerPoly α m' t' i -
            C tj * S_mi * secondKindGegenbauerPoly α m' t' mj := by
      apply RatFunc.algebraMap_injective ℝ
      rw [map_mul, algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi, gegenbauerRecPi_snoc,
        gegenbauerRecRho_comm α m' t' i mj, gegenbauerRecRho_eq_div, gegenbauerRecRho_eq_div,
        ← algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi,
        ← algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi]
      have hden : algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerTauPoly α m' t') ≠ 0 :=
        RatFunc.algebraMap_ne_zero hτ'_ne
      simp only [map_sub, map_add, map_mul, RatFunc.algebraMap_C]
      field_simp [hden]
      dsimp only [S_mm, S_mi, τ']
      ring
    have hτ'z : τ'.eval z ≠ 0 := hτ' z hz
    have heval := congrArg (eval z) hpoly_pi
    simp only [eval_mul, eval_sub, eval_add, eval_C] at heval
    rw [← hrho mj mj z hz, ← hrho mj i z hz]
    apply mul_left_cancel₀ hτ'z
    rw [heval]
    field_simp [hτ'z]
    ring

/-- Inductive step packaging admissibility, exceptionality, and reciprocal norms along `Fin.snoc`
for Theorem 5.2. -/
private theorem secondKindGegenbauer_inductive_ortho {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ}
    (m : Fin n → ℕ) (t : Fin n → ℝ) (hm : Function.Injective m)
    (ht : ∀ j : Fin n, -(gegenbauerNormSq α (m j))⁻¹ < t j) :
    IsExceptionalGegenbauerPolys α (gegenbauerTauPoly α m t) (secondKindGegenbauerPoly α m t) ∧
      ∀ i : ℕ,
        (gegenbauerNorm α (gegenbauerTauPoly α m t) (secondKindGegenbauerPoly α m t i))⁻¹ =
          (gegenbauerNormSq α i)⁻¹ + ∑ j : Fin n, if i = m j then t j else 0 := by
  induction n with
  | zero =>
    have hpi0 : secondKindGegenbauerPoly α m t = gegenbauerPoly ℝ α :=
      funext (secondKindGegenbauerPoly_zero_steps α m t)
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [gegenbauerTauPoly_zero_steps, hpi0]
      exact isExceptionalGegenbauerPolys_classical hα.pos
    · rw [gegenbauerTauPoly_zero_steps, hpi0, gegenbauerNorm_classical]
      simp
  | succ n ih =>
    set m' := Fin.init m
    set t' := Fin.init t
    set mj := m (Fin.last n)
    set tj := t (Fin.last n)
    have hm_eq : Fin.snoc m' mj = m := Fin.snoc_init_self m
    have ht_eq : Fin.snoc t' tj = t := Fin.snoc_init_self t
    have hm' : Function.Injective m' := fun a b hab ↦
      Fin.castSucc_injective n (hm hab)
    have ht' : ∀ j : Fin n, -(gegenbauerNormSq α (m' j))⁻¹ < t' j := fun j ↦
      ht (Fin.castSucc j)
    have htj : -(gegenbauerNormSq α mj)⁻¹ < tj := ht (Fin.last n)
    obtain ⟨hpolys', hinv'⟩ := ih m' t' hm' ht'
    obtain ⟨hτ'_ne, hfam', hcomp'⟩ := isExceptionalGegenbauerPolys_iff.mp hpolys'
    have hmj_notin : ∀ j : Fin n, mj ≠ m' j := fun j heq ↦
      Fin.castSucc_ne_last j (hm heq).symm
    have hnorm_mj :
        gegenbauerNorm α (gegenbauerTauPoly α m' t') (secondKindGegenbauerPoly α m' t' mj) =
          gegenbauerNormSq α mj := by
      have hinv_mj := hinv' mj
      have hsum0 : (∑ j : Fin n, if mj = m' j then t' j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hmj_notin j)
      rw [hsum0, add_zero] at hinv_mj
      exact inv_injective hinv_mj
    have h1t :
        0 < 1 + tj * gegenbauerNorm α (gegenbauerTauPoly α m' t')
          (secondKindGegenbauerPoly α m' t' mj) := by
      rw [hnorm_mj]
      have hν_pos : 0 < gegenbauerNormSq α mj := gegenbauerNormSq_pos hα.pos mj
      have hmul := mul_lt_mul_of_pos_right htj hν_pos
      rw [neg_mul, inv_mul_cancel₀ hν_pos.ne'] at hmul
      linarith
    have h1t_Icc :
        ∀ z ∈ Icc (-1 : ℝ) 1,
          0 < 1 + tj * ∫ u in (-1 : ℝ)..z,
            (secondKindGegenbauerPoly α m' t' mj).eval u *
              (secondKindGegenbauerPoly α m' t' mj).eval u *
              gegenbauerWeight α (gegenbauerTauPoly α m' t') u := by
      intro z hz
      simpa only [gegenbauerCDTRho_def] using
        (one_add_mul_gegenbauerCDTRho_pos_on_Icc_iff hα.gt_neg_half hτ'_ne
          (secondKindGegenbauerPoly α m' t' mj) tj).mpr h1t z hz
    obtain ⟨hτ_step, hπ_step⟩ := secondKindGegenbauer_cdt_step_rels hα m' t' mj tj hτ'_ne
    have hτ_snoc_ne :
        ∀ z ∈ Icc (-1 : ℝ) 1,
          (gegenbauerTauPoly α (Fin.snoc m' mj) (Fin.snoc t' tj)).eval z ≠ 0 := by
      rw [hm_eq, ht_eq]
      exact (gegenbauerTauPoly_eval_ne_zero_on_Icc_iff hα m t hm).mpr ht
    have hfam_snoc :
        IsExceptionalGegenbauerEigenFamily α
          (gegenbauerTauPoly α (Fin.snoc m' mj) (Fin.snoc t' tj))
          (secondKindGegenbauerPoly α (Fin.snoc m' mj) (Fin.snoc t' tj)) := by
      rw [isExceptionalGegenbauerEigenFamily_iff]
      exact ⟨gegenbauerTauPoly_ne_zero α _ _,
        fun i ↦ secondKindGegenbauerPoly_ne_zero hα _ _ i,
        fun i ↦ ⟨-(i : ℝ) * (2 * α + (i : ℝ)), secondKindGegenbauerOp_apply_poly hα _ _ i⟩,
        injective_natDegree_secondKindGegenbauerPoly hα _ _,
        finite_compl_range_natDegree_secondKindGegenbauerPoly hα _ _⟩
    rw [← hm_eq, ← ht_eq]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [isExceptionalGegenbauerPolys_iff]
      refine ⟨hτ_snoc_ne, hfam_snoc, fun f hf horth ↦ ?_⟩
      refine isComplete_gegenbauerMeasure_cdt hα hτ'_ne h1t_Icc
        (fun z hz ↦ by simpa only [gegenbauerCDTRho_def] using hτ_step z hz)
        (fun i z hz ↦ ?_) hcomp' f hf horth
      simpa only [gegenbauerCDTRho_def, mul_comm] using hπ_step i z hz
    · rw [inv_gegenbauerNorm_cdtPi_eq hα.gt_neg_half hτ'_ne hfam' h1t
        (fun z hz ↦ hτ_step z hz) (fun z hz ↦ hπ_step i z hz), hinv' i]
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, add_assoc]

/-- **Theorem 5.2 (`\label{thm:Portho}`, `\eqref{eq:tconstraints}`–`\eqref{eq:deltaibm}`)**:
for `α ∈ ℕ + 1/2` and `m : Fin n → ℕ` with distinct entries (`Function.Injective m`):
1. `gegenbauerTauPoly α m t` has no zeros on `[-1, 1]` if and only if
   `t_j > -(gegenbauerNormSq α (m j))⁻¹` for every `j : Fin n`.
2. Whenever those parameter constraints hold, `secondKindGegenbauerPoly α m t` is a family of
   exceptional Gegenbauer polynomials (`IsExceptionalGegenbauerPolys`) with squared norms
   `ν_i^{(α)} / (1 + δ_{i, m} t_i ν_i^{(α)})`. -/
theorem isExceptionalGegenbauerPolys_secondKind_and_norms {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ}
    (m : Fin n → ℕ) (t : Fin n → ℝ) (hm : Function.Injective m) :
    ((∀ z ∈ Icc (-1 : ℝ) 1, (gegenbauerTauPoly α m t).eval z ≠ 0) ↔
      ∀ j : Fin n, -(gegenbauerNormSq α (m j))⁻¹ < t j) ∧
    ((∀ j : Fin n, -(gegenbauerNormSq α (m j))⁻¹ < t j) →
      IsExceptionalGegenbauerPolys α (gegenbauerTauPoly α m t) (secondKindGegenbauerPoly α m t) ∧
      ∀ i : ℕ,
        gegenbauerNorm α (gegenbauerTauPoly α m t) (secondKindGegenbauerPoly α m t i) =
          gegenbauerNormSq α i /
            (1 + (∑ j : Fin n, if i = m j then t j else 0) * gegenbauerNormSq α i)) := by
  refine ⟨gegenbauerTauPoly_eval_ne_zero_on_Icc_iff hα m t hm, fun ht ↦ ?_⟩
  obtain ⟨hpolys, hinv⟩ := secondKindGegenbauer_inductive_ortho hα m t hm ht
  refine ⟨hpolys, fun i ↦ ?_⟩
  have hν_pos : 0 < gegenbauerNormSq α i := gegenbauerNormSq_pos hα.pos i
  have hinv_i := hinv i
  have h1 :
      (gegenbauerNorm α (gegenbauerTauPoly α m t) (secondKindGegenbauerPoly α m t i))⁻¹ =
        (gegenbauerNormSq α i /
          (1 + (∑ j : Fin n, if i = m j then t j else 0) * gegenbauerNormSq α i))⁻¹ := by
    rw [hinv_i, inv_div]
    field_simp [hν_pos.ne']
  exact inv_injective h1

/-- Explicit norm formula from Theorem 5.2 for a seed index `i = m j`:
`‖C_{m; m_j}^{(α)}‖² = ν_{m_j}^{(α)} / (1 + t_j ν_{m_j}^{(α)})`. -/
theorem gegenbauerNorm_secondKindGegenbauerPoly_mem {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ}
    (m : Fin n → ℕ) (t : Fin n → ℝ) (hm : Function.Injective m)
    (ht : ∀ j : Fin n, -(gegenbauerNormSq α (m j))⁻¹ < t j) (j₀ : Fin n) :
    gegenbauerNorm α (gegenbauerTauPoly α m t) (secondKindGegenbauerPoly α m t (m j₀)) =
      gegenbauerNormSq α (m j₀) / (1 + t j₀ * gegenbauerNormSq α (m j₀)) := by
  rw [(isExceptionalGegenbauerPolys_secondKind_and_norms hα m t hm).2 ht |>.2 (m j₀)]
  have hsum : (∑ j : Fin n, if m j₀ = m j then t j else 0) = t j₀ := by
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj_ne
      exact ite_eq_right_iff.mpr fun h_eq ↦ absurd (hm h_eq.symm) hj_ne
    · intro hj0_not; exact absurd (Finset.mem_univ j₀) hj0_not
  rw [hsum]

/-- Explicit norm formula from Theorem 5.2 for a non-seed index `i ∉ Set.range m`:
`‖C_{m; i}^{(α)}‖² = ν_i^{(α)}`. -/
theorem gegenbauerNorm_secondKindGegenbauerPoly_not_mem {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ}
    (m : Fin n → ℕ) (t : Fin n → ℝ) (hm : Function.Injective m)
    (ht : ∀ j : Fin n, -(gegenbauerNormSq α (m j))⁻¹ < t j) {i : ℕ}
    (hi : i ∉ Set.range m) :
    gegenbauerNorm α (gegenbauerTauPoly α m t) (secondKindGegenbauerPoly α m t i) =
      gegenbauerNormSq α i := by
  rw [(isExceptionalGegenbauerPolys_secondKind_and_norms hα m t hm).2 ht |>.2 i]
  have hsum : (∑ j : Fin n, if i = m j then t j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h_eq ↦ absurd ⟨j, h_eq.symm⟩ hi
  rw [hsum]
  simp

/-- Mutual orthogonality of distinct second-kind exceptional Gegenbauer polynomials on `[-1, 1]`
under the admissible parameter constraints of Theorem 5.2. -/
theorem secondKindGegenbauerPoly_orthogonal {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ}
    (m : Fin n → ℕ) (t : Fin n → ℝ) (hm : Function.Injective m)
    (ht : ∀ j : Fin n, -(gegenbauerNormSq α (m j))⁻¹ < t j) {i j : ℕ} (hij : i ≠ j) :
    ∫ z in (-1 : ℝ)..1,
      (secondKindGegenbauerPoly α m t i).eval z * (secondKindGegenbauerPoly α m t j).eval z *
        gegenbauerWeight α (gegenbauerTauPoly α m t) z = 0 := by
  obtain ⟨hpolys, _⟩ := (isExceptionalGegenbauerPolys_secondKind_and_norms hα m t hm).2 ht
  obtain ⟨hτ, hfam, _⟩ := isExceptionalGegenbauerPolys_iff.mp hpolys
  exact integral_mul_gegenbauerWeight_eq_zero hα.gt_neg_half hτ hfam hij

/-- Unconditional non-vacuity witness for Theorem 5.2: for `α = 3 / 2`,
distinct indices `m = ![2, 4]`, and nonzero deformation parameters `t = ![1 / 2, 1 / 2]`, all
standing and local hypotheses hold simultaneously and produce a genuine 2-parameter exceptional
Gegenbauer family. -/
theorem secondKindGegenbauer_nonvacuity_witness :
    let α : ℝ := 3 / 2
    let m : Fin 2 → ℕ := ![2, 4]
    let t : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    IsPosHalfInt α ∧ Function.Injective m ∧
      (∀ j : Fin 2, -(gegenbauerNormSq α (m j))⁻¹ < t j) ∧
      IsExceptionalGegenbauerPolys α (gegenbauerTauPoly α m t) (secondKindGegenbauerPoly α m t)
        := by
  intro α m t
  have hm : Function.Injective m := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [m]
  have ht : ∀ j : Fin 2, -(gegenbauerNormSq α (m j))⁻¹ < t j := by
    intro j
    fin_cases j
    · change -(gegenbauerNormSq (3 / 2) 2)⁻¹ < 1 / 2
      have hpos := gegenbauerNormSq_pos isPosHalfInt_three_halves.pos 2
      have hinv : 0 < (gegenbauerNormSq (3 / 2) 2)⁻¹ := inv_pos.mpr hpos
      linarith
    · change -(gegenbauerNormSq (3 / 2) 4)⁻¹ < 1 / 2
      have hpos := gegenbauerNormSq_pos isPosHalfInt_three_halves.pos 4
      have hinv : 0 < (gegenbauerNormSq (3 / 2) 4)⁻¹ := inv_pos.mpr hpos
      linarith
  exact ⟨isPosHalfInt_three_halves, hm, ht,
    ((isExceptionalGegenbauerPolys_secondKind_and_norms isPosHalfInt_three_halves m t hm).2 ht).1⟩

/-! ### Section 6.1: 1-Parameter Exceptional Gegenbauer Polynomials of the Second Kind -/

/-- Explicit 1-parameter denominator formula (`Section 6.1`, line 2488):
`τ_m^{(α)}(z, t_m) = 1 + t_m ρ_{m m}^{(α)}(z)`. -/
theorem gegenbauerTauPoly_one_param (α : ℝ) (m : ℕ) (t_m : ℝ) :
    gegenbauerTauPoly α ![m] ![t_m] = 1 + C t_m * gegenbauerAntiderivPoly α m m := by
  apply RatFunc.algebraMap_injective ℝ
  have hsnoc_m : (Fin.snoc (fun _ : Fin 0 ↦ (0 : ℕ)) m) = ![m] := by
    ext j; fin_cases j; rfl
  have hsnoc_t : (Fin.snoc (fun _ : Fin 0 ↦ (0 : ℝ)) t_m) = ![t_m] := by
    ext j; fin_cases j; rfl
  rw [← hsnoc_m, ← hsnoc_t, algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau,
    gegenbauerRecTau_snoc]
  simp [RatFunc.algebraMap_C]

/-- Explicit 1-parameter polynomial formula (`Section 6.1`, line 2489):
`C_{m; i}^{(α)}(z, t_m) =
  (1 + t_m ρ_{m m}^{(α)}(z)) C_i^{(α)}(z) - t_m ρ_{i m}^{(α)}(z) C_m^{(α)}(z)`. -/
theorem secondKindGegenbauerPoly_one_param (α : ℝ) (m i : ℕ) (t_m : ℝ) :
    secondKindGegenbauerPoly α ![m] ![t_m] i =
      (1 + C t_m * gegenbauerAntiderivPoly α m m) * gegenbauerPoly ℝ α i -
        C t_m * gegenbauerAntiderivPoly α i m * gegenbauerPoly ℝ α m := by
  apply RatFunc.algebraMap_injective ℝ
  have hsnoc_m : (Fin.snoc (fun _ : Fin 0 ↦ (0 : ℕ)) m) = ![m] := by
    ext j; fin_cases j; rfl
  have hsnoc_t : (Fin.snoc (fun _ : Fin 0 ↦ (0 : ℝ)) t_m) = ![t_m] := by
    ext j; fin_cases j; rfl
  rw [← hsnoc_m, ← hsnoc_t, algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi,
    gegenbauerRecPi_snoc]
  simp [RatFunc.algebraMap_C]

/-- Self-invariance in the 1-parameter case (`Section 6.1`, line 2493):
`C_{m; m}^{(α)}(z, t_m) = C_m^{(α)}(z)`. -/
@[simp, grind =]
theorem secondKindGegenbauerPoly_one_param_self (α : ℝ) (m : ℕ) (t_m : ℝ) :
    secondKindGegenbauerPoly α ![m] ![t_m] m = gegenbauerPoly ℝ α m := by
  rw [secondKindGegenbauerPoly_one_param]
  ring

/-- 1-parameter orthogonality and norming constants (`Section 6.1`, lines 2498–2511). -/
theorem secondKindGegenbauer_one_param_ortho_and_norms {α : ℝ} (hα : IsPosHalfInt α)
    (m : ℕ) {t_m : ℝ} (ht : -(gegenbauerNormSq α m)⁻¹ < t_m) :
    IsExceptionalGegenbauerPolys α (gegenbauerTauPoly α ![m] ![t_m])
        (secondKindGegenbauerPoly α ![m] ![t_m]) ∧
      (∀ i : ℕ, i ≠ m →
        gegenbauerNorm α (gegenbauerTauPoly α ![m] ![t_m])
          (secondKindGegenbauerPoly α ![m] ![t_m] i) = gegenbauerNormSq α i) ∧
      gegenbauerNorm α (gegenbauerTauPoly α ![m] ![t_m])
        (secondKindGegenbauerPoly α ![m] ![t_m] m) =
        gegenbauerNormSq α m / (1 + t_m * gegenbauerNormSq α m) := by
  have hm : Function.Injective (![m] : Fin 1 → ℕ) := fun a b _ ↦ Subsingleton.elim a b
  have ht' : ∀ j : Fin 1, -(gegenbauerNormSq α (![m] j))⁻¹ < (![t_m] j) := fun j ↦ by
    fin_cases j; exact ht
  refine ⟨((isExceptionalGegenbauerPolys_secondKind_and_norms hα ![m] ![t_m] hm).2 ht').1,
    fun i him ↦ gegenbauerNorm_secondKindGegenbauerPoly_not_mem hα ![m] ![t_m] hm ht'
      (fun ⟨j, hj⟩ ↦ by fin_cases j; exact him hj.symm),
    gegenbauerNorm_secondKindGegenbauerPoly_mem hα ![m] ![t_m] hm ht' 0⟩

private lemma poly_eq_of_derivative_eq_of_eval_neg_one {p q : ℝ[X]}
    (hderiv : p.derivative = q.derivative) (heval : p.eval (-1) = q.eval (-1)) : p = q := by
  have h0 : (p - q).derivative = 0 := by rw [derivative_sub, hderiv, sub_self]
  have hc := eq_C_of_derivative_eq_zero h0
  have hc0 : (p - q).coeff 0 = 0 := by
    have := congrArg (eval (-1)) hc
    simpa [eval_sub, heval] using this.symm
  rw [hc0, map_zero] at hc
  exact sub_eq_zero.mp hc

private lemma poly_eq_of_eval_eq_on_nat {p q : ℝ[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (heval : ∀ k ∈ Finset.range (d + 1), p.eval (k : ℝ) = q.eval (k : ℝ)) : p = q := by
  by_contra hne
  have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (p - q).natDegree ≤ d := (natDegree_sub_le p q).trans (max_le hp hq)
  have hsub : (Finset.range (d + 1)).image (fun k : ℕ ↦ (k : ℝ)) ⊆ (p - q).roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hsub_ne, IsRoot, eval_sub, sub_eq_zero]
    exact heval k hk
  have hcard1 : ((Finset.range (d + 1)).image (fun k : ℕ ↦ (k : ℝ))).card = d + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hcard2 : ((p - q).roots.toFinset).card ≤ (p - q).natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots' (p - q))
  have hle := Finset.card_le_card hsub
  omega

private lemma gegenbauerPoly_three_halves_two :
    gegenbauerPoly ℝ (3 / 2) 2 = C (15 / 2) * X ^ 2 - C (3 / 2) := by
  apply poly_eq_of_eval_eq_on_nat (d := 2) (natDegree_gegenbauerPoly_le ℝ (3 / 2) 2)
    (by compute_degree!)
  intro k hk
  simp only [Finset.mem_range] at hk
  have h := congrArg (eval (k : ℝ)) (gegenbauerPoly_add_two ℝ (3 / 2) 0)
  rw [gegenbauerPoly_zero, gegenbauerPoly_one] at h
  interval_cases k <;>
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one,
      Nat.cast_zero, Nat.cast_ofNat] at h ⊢ <;>
    linarith

private lemma gegenbauerPoly_three_halves_three :
    gegenbauerPoly ℝ (3 / 2) 3 = C (35 / 2) * X ^ 3 - C (15 / 2) * X := by
  apply poly_eq_of_eval_eq_on_nat (d := 3) (natDegree_gegenbauerPoly_le ℝ (3 / 2) 3)
    (by compute_degree!)
  intro k hk
  simp only [Finset.mem_range] at hk
  have h := congrArg (eval (k : ℝ)) (gegenbauerPoly_add_two ℝ (3 / 2) 1)
  rw [gegenbauerPoly_one, gegenbauerPoly_three_halves_two] at h
  interval_cases k <;>
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C,
      Nat.cast_one, Nat.cast_ofNat] at h ⊢ <;>
    linarith

private lemma gegenbauerPoly_three_halves_four :
    gegenbauerPoly ℝ (3 / 2) 4 = C (315 / 8) * X ^ 4 - C (105 / 4) * X ^ 2 + C (15 / 8) := by
  apply poly_eq_of_eval_eq_on_nat (d := 4) (natDegree_gegenbauerPoly_le ℝ (3 / 2) 4)
    (by compute_degree!)
  intro k hk
  simp only [Finset.mem_range] at hk
  have h := congrArg (eval (k : ℝ)) (gegenbauerPoly_add_two ℝ (3 / 2) 2)
  rw [gegenbauerPoly_three_halves_two, gegenbauerPoly_three_halves_three] at h
  interval_cases k <;>
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, Nat.cast_ofNat] at h ⊢ <;>
    linarith

private lemma gegenbauerAntiderivPoly_three_halves_eq {i : ℕ} (hi : i ≤ 4) {q : ℝ[X]}
    (hq_deg : q.natDegree ≤ 11)
    (hderiv : ∀ k ∈ Finset.range 11,
      q.derivative.eval (k : ℝ) =
        (gegenbauerPoly ℝ (3 / 2) i * gegenbauerPoly ℝ (3 / 2) 4 * (1 - X ^ 2)).eval (k : ℝ))
    (heval : q.eval (-1) = 0) :
    gegenbauerAntiderivPoly (3 / 2) i 4 = q := by
  apply poly_eq_of_derivative_eq_of_eval_neg_one
  · rw [derivative_gegenbauerAntiderivPoly, gegenbauerWeightPoly_def]
    have hfl : ⌊(3 / 2 : ℝ) - 1 / 2⌋₊ = 1 := by norm_num
    rw [hfl, pow_one]
    apply poly_eq_of_eval_eq_on_nat (d := 10)
    · have h1 : (gegenbauerPoly ℝ (3 / 2) i * gegenbauerPoly ℝ (3 / 2) 4 *
          (1 - X ^ 2)).natDegree ≤
          (gegenbauerPoly ℝ (3 / 2) i * gegenbauerPoly ℝ (3 / 2) 4).natDegree +
            (1 - X ^ 2 : ℝ[X]).natDegree := natDegree_mul_le
      have h2 : (gegenbauerPoly ℝ (3 / 2) i * gegenbauerPoly ℝ (3 / 2) 4).natDegree ≤
          (gegenbauerPoly ℝ (3 / 2) i).natDegree + (gegenbauerPoly ℝ (3 / 2) 4).natDegree :=
        natDegree_mul_le
      have hd1 := natDegree_gegenbauerPoly_le ℝ (3 / 2) i
      have hd4 := natDegree_gegenbauerPoly_le ℝ (3 / 2) 4
      have hw : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree!
      omega
    · exact (natDegree_derivative_le _).trans (by omega)
    · intro k hk
      exact (hderiv k hk).symm
  · rw [eval_neg_one_gegenbauerAntiderivPoly, heval]

/-- Explicit polynomials `C_{4; i}^{(3/2)}(z, t_4)` for `i = 0, 1, 2, 3, 4` (`Section 6.1`,
lines 2535–2545 of `arxiv-xgegen.tex`). -/
theorem secondKindGegenbauer_three_halves_four_explicit (t_4 : ℝ) :
    secondKindGegenbauerPoly (3 / 2) ![4] ![t_4] 0 =
      gegenbauerPoly ℝ (3 / 2) 0 +
        C ((15 / 176 : ℝ) * t_4) *
          (C 945 * X ^ 11 - C 3080 * X ^ 9 + C 3630 * X ^ 7 - C 1848 * X ^ 5 +
            C 385 * X ^ 3 + C 32) ∧
    secondKindGegenbauerPoly (3 / 2) ![4] ![t_4] 1 =
      gegenbauerPoly ℝ (3 / 2) 1 +
        C ((45 / 5632 : ℝ) * t_4) *
          (C 19845 * X ^ 12 - C 59290 * X ^ 10 + C 59455 * X ^ 8 - C 20636 * X ^ 6 +
            C 275 * X ^ 4 + C 1430 * X ^ 2 + C 1024 * X - C 55) ∧
    secondKindGegenbauerPoly (3 / 2) ![4] ![t_4] 2 =
      gegenbauerPoly ℝ (3 / 2) 2 +
        C ((45 / 704 : ℝ) * t_4) *
          (C 3675 * X ^ 13 - C 11515 * X ^ 11 + C 13310 * X ^ 9 - C 7590 * X ^ 7 +
            C 2871 * X ^ 5 - C 495 * X ^ 3 + C 320 * X ^ 2 - C 64) ∧
    secondKindGegenbauerPoly (3 / 2) ![4] ![t_4] 3 =
      gegenbauerPoly ℝ (3 / 2) 3 +
        C ((75 / 2816 : ℝ) * t_4) *
          (C 9261 * X ^ 14 - C 30919 * X ^ 12 + C 39501 * X ^ 10 - C 24783 * X ^ 8 +
            C 7007 * X ^ 6 + C 2739 * X ^ 4 + C 1792 * X ^ 3 - C 1881 * X ^ 2 - C 768 * X + C 99) ∧
    secondKindGegenbauerPoly (3 / 2) ![4] ![t_4] 4 =
      gegenbauerPoly ℝ (3 / 2) 4 := by
  have hr44 : gegenbauerAntiderivPoly (3 / 2) 4 4 =
      C (-99225 / 704) * X ^ 11 + C (25725 / 64) * X ^ 9 - C (13275 / 32) * X ^ 7 +
        C (5985 / 32) * X ^ 5 - C (2175 / 64) * X ^ 3 + C (225 / 64) * X + C (30 / 11) := by
    refine gegenbauerAntiderivPoly_three_halves_eq (by decide) (by compute_degree!)
      (fun k hk ↦ ?_) ?_
    · simp only [Finset.mem_range] at hk
      rw [gegenbauerPoly_three_halves_four]
      simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow,
        derivative_C, Nat.cast_ofNat]
      interval_cases k <;>
        simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one,
          eval_zero, Nat.cast_ofNat] <;>
        norm_num
    · simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; norm_num
  have hr04 : gegenbauerAntiderivPoly (3 / 2) 0 4 =
      C (-45 / 8) * X ^ 7 + C (105 / 8) * X ^ 5 - C (75 / 8) * X ^ 3 + C (15 / 8) * X := by
    refine gegenbauerAntiderivPoly_three_halves_eq (by decide) (by compute_degree!)
      (fun k hk ↦ ?_) ?_
    · simp only [Finset.mem_range] at hk
      rw [gegenbauerPoly_zero, gegenbauerPoly_three_halves_four]
      simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, Nat.cast_ofNat]
      interval_cases k <;>
        simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one,
          Nat.cast_ofNat] <;>
        norm_num
    · simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; norm_num
  have hr14 : gegenbauerAntiderivPoly (3 / 2) 1 4 =
      C (-945 / 64) * X ^ 8 + C (525 / 16) * X ^ 6 - C (675 / 32) * X ^ 4 +
        C (45 / 16) * X ^ 2 + C (15 / 64) := by
    refine gegenbauerAntiderivPoly_three_halves_eq (by decide) (by compute_degree!)
      (fun k hk ↦ ?_) ?_
    · simp only [Finset.mem_range] at hk
      rw [gegenbauerPoly_one, gegenbauerPoly_three_halves_four]
      simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow,
        derivative_C, Nat.cast_ofNat]
      interval_cases k <;>
        simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one,
          eval_zero, Nat.cast_ofNat] <;>
        norm_num
    · simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; norm_num
  have hr24 : gegenbauerAntiderivPoly (3 / 2) 2 4 =
      C (-525 / 16) * X ^ 9 + C (315 / 4) * X ^ 7 - C (495 / 8) * X ^ 5 +
        C (75 / 4) * X ^ 3 - C (45 / 16) * X := by
    refine gegenbauerAntiderivPoly_three_halves_eq (by decide) (by compute_degree!)
      (fun k hk ↦ ?_) ?_
    · simp only [Finset.mem_range] at hk
      rw [gegenbauerPoly_three_halves_two, gegenbauerPoly_three_halves_four]
      simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow,
        derivative_C, Nat.cast_ofNat]
      interval_cases k <;>
        simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one,
          eval_zero, Nat.cast_ofNat] <;>
        norm_num
    · simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; norm_num
  have hr34 : gegenbauerAntiderivPoly (3 / 2) 3 4 =
      C (-2205 / 32) * X ^ 10 + C (5775 / 32) * X ^ 8 - C (2625 / 16) * X ^ 6 +
        C (975 / 16) * X ^ 4 - C (225 / 32) * X ^ 2 - C (45 / 32) := by
    refine gegenbauerAntiderivPoly_three_halves_eq (by decide) (by compute_degree!)
      (fun k hk ↦ ?_) ?_
    · simp only [Finset.mem_range] at hk
      rw [gegenbauerPoly_three_halves_three, gegenbauerPoly_three_halves_four]
      simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow,
        derivative_C, Nat.cast_ofNat]
      interval_cases k <;>
        simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one,
          Nat.cast_ofNat] <;>
        norm_num
    · simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; norm_num
  refine ⟨?_, ?_, ?_, ?_, secondKindGegenbauerPoly_one_param_self (3 / 2) 4 t_4⟩
  · rw [secondKindGegenbauerPoly_one_param, hr44, hr04, gegenbauerPoly_zero,
      gegenbauerPoly_three_halves_four]
    apply poly_eq_of_eval_eq_on_nat (d := 11) (by compute_degree!) (by compute_degree!)
    intro k hk
    simp only [Finset.mem_range] at hk
    interval_cases k <;>
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one,
        Nat.cast_ofNat] <;>
      ring
  · rw [secondKindGegenbauerPoly_one_param, hr44, hr14, gegenbauerPoly_one,
      gegenbauerPoly_three_halves_four]
    apply poly_eq_of_eval_eq_on_nat (d := 12) (by compute_degree!) (by compute_degree!)
    intro k hk
    simp only [Finset.mem_range] at hk
    interval_cases k <;>
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one,
        Nat.cast_ofNat] <;>
      ring
  · rw [secondKindGegenbauerPoly_one_param, hr44, hr24, gegenbauerPoly_three_halves_two,
      gegenbauerPoly_three_halves_four]
    apply poly_eq_of_eval_eq_on_nat (d := 13) (by compute_degree!) (by compute_degree!)
    intro k hk
    simp only [Finset.mem_range] at hk
    interval_cases k <;>
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one,
        Nat.cast_ofNat] <;>
      ring
  · rw [secondKindGegenbauerPoly_one_param, hr44, hr34, gegenbauerPoly_three_halves_three,
      gegenbauerPoly_three_halves_four]
    apply poly_eq_of_eval_eq_on_nat (d := 14) (by compute_degree!) (by compute_degree!)
    intro k hk
    simp only [Finset.mem_range] at hk
    interval_cases k <;>
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one,
        Nat.cast_ofNat] <;>
      ring

/-! ### Section 6.2: 2-Parameter Exceptional Gegenbauer Polynomials of the Second Kind -/

/-- Explicit 2-parameter denominator formula (`Section 6.2`, line 2560):
`τ_{(m₁, m₂)}^{(α)}(z; (t₁, t₂)) =
  τ_{m₁}^{(α)}(z, t₁) τ_{m₂}^{(α)}(z, t₂) - t₁ t₂ (ρ_{m₁ m₂}^{(α)}(z))^2`. -/
theorem gegenbauerTauPoly_two_param (α : ℝ) (m₁ m₂ : ℕ) (t₁ t₂ : ℝ) :
    gegenbauerTauPoly α ![m₁, m₂] ![t₁, t₂] =
      gegenbauerTauPoly α ![m₁] ![t₁] * gegenbauerTauPoly α ![m₂] ![t₂] -
        C (t₁ * t₂) * gegenbauerAntiderivPoly α m₁ m₂ ^ 2 := by
  rw [gegenbauerTauPoly_def, gegenbauerTauPoly_one_param, gegenbauerTauPoly_one_param,
    Matrix.det_fin_two]
  simp only [gegenbauerRMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ↓reduceIte, one_ne_zero, zero_ne_one,
    gegenbauerAntiderivPoly_comm α m₂ m₁, map_mul]
  ring

/-- Explicit 2-parameter polynomial formula in `RatFunc ℝ` (`Section 6.2`, lines 2561–2563,
with corrected parameter `t₁` on the second 1-parameter `τ_{m₁}` factor):
`C_{(m₁, m₂); i}^{(α)} =
  C_i^{(α)} τ_{(m₁, m₂)}^{(α)} - t₁ C_{m₁}^{(α)} τ_{m₂}^{(α)} ρ_{m₂; m₁ i}^{(α)} -
    t₂ C_{m₂}^{(α)} τ_{m₁}^{(α)} ρ_{m₁; m₂ i}^{(α)}`. -/
theorem secondKindGegenbauerPoly_two_param (α : ℝ) (m₁ m₂ i : ℕ) (t₁ t₂ : ℝ) :
    algebraMap ℝ[X] (RatFunc ℝ) (secondKindGegenbauerPoly α ![m₁, m₂] ![t₁, t₂] i) =
      algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerPoly ℝ α i) *
          algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerTauPoly α ![m₁, m₂] ![t₁, t₂]) -
        RatFunc.C t₁ * algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerPoly ℝ α m₁) *
          algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerTauPoly α ![m₂] ![t₂]) *
          gegenbauerRecRho α ![m₂] ![t₂] m₁ i -
        RatFunc.C t₂ * algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerPoly ℝ α m₂) *
          algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerTauPoly α ![m₁] ![t₁]) *
          gegenbauerRecRho α ![m₁] ![t₁] m₂ i := by
  have hsnoc2_m : (Fin.snoc (![m₁] : Fin 1 → ℕ) m₂) = ![m₁, m₂] := by
    ext j; fin_cases j <;> rfl
  have hsnoc2_t : (Fin.snoc (![t₁] : Fin 1 → ℝ) t₂) = ![t₁, t₂] := by
    ext j; fin_cases j <;> rfl
  have hsnoc1 : ∀ (k : ℕ), (Fin.snoc (fun _ : Fin 0 ↦ (0 : ℕ)) k) = ![k] := fun k ↦ by
    ext j; fin_cases j; rfl
  have hsnoc1_t : ∀ (s : ℝ), (Fin.snoc (fun _ : Fin 0 ↦ (0 : ℝ)) s) = ![s] := fun s ↦ by
    ext j; fin_cases j; rfl
  have htau1 : ∀ (k : ℕ) (s : ℝ),
      gegenbauerRecTau α ![k] ![s] =
        1 + RatFunc.C s * algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerAntiderivPoly α k k) := by
    intro k s
    rw [← algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau, gegenbauerTauPoly_one_param]
    simp [RatFunc.algebraMap_C]
  rw [← hsnoc2_m, ← hsnoc2_t, algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi,
    gegenbauerRecPi_snoc, algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau,
    algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau,
    algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau,
    gegenbauerRecTau_snoc, htau1 m₁ t₁, htau1 m₂ t₂,
    ← hsnoc1 m₁, ← hsnoc1_t t₁, ← hsnoc1 m₂, ← hsnoc1_t t₂]
  simp only [gegenbauerRecPi_snoc, gegenbauerRecRho_snoc,
    gegenbauerRecRho_zero, gegenbauerRecPi_zero,
    gegenbauerAntiderivPoly_comm α m₂ m₁, gegenbauerAntiderivPoly_comm α i m₁,
    gegenbauerAntiderivPoly_comm α i m₂]
  have hs1 : 1 + RatFunc.C t₁ * algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerAntiderivPoly α m₁ m₁) ≠
    0 := by
    simpa [hsnoc1 m₁, hsnoc1_t t₁] using
      one_add_mul_gegenbauerRecRho_ne_zero α (fun _ : Fin 0 ↦ 0) (fun _ : Fin 0 ↦ 0) m₁ t₁
  have hs2 : 1 + RatFunc.C t₂ * algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerAntiderivPoly α m₂ m₂) ≠
    0 := by
    simpa [hsnoc1 m₂, hsnoc1_t t₂] using
      one_add_mul_gegenbauerRecRho_ne_zero α (fun _ : Fin 0 ↦ 0) (fun _ : Fin 0 ↦ 0) m₂ t₂
  field_simp [hs1, hs2]
  ring

/-- 2-parameter orthogonality and norming constants (`Section 6.2`, lines 2575–2590). -/
theorem secondKindGegenbauer_two_param_ortho_and_norms {α : ℝ} (hα : IsPosHalfInt α)
    {m₁ m₂ : ℕ} (hm : m₁ ≠ m₂) {t₁ t₂ : ℝ}
    (ht₁ : -(gegenbauerNormSq α m₁)⁻¹ < t₁) (ht₂ : -(gegenbauerNormSq α m₂)⁻¹ < t₂) :
    IsExceptionalGegenbauerPolys α (gegenbauerTauPoly α ![m₁, m₂] ![t₁, t₂])
        (secondKindGegenbauerPoly α ![m₁, m₂] ![t₁, t₂]) ∧
      (∀ i : ℕ, i ≠ m₁ → i ≠ m₂ →
        gegenbauerNorm α (gegenbauerTauPoly α ![m₁, m₂] ![t₁, t₂])
          (secondKindGegenbauerPoly α ![m₁, m₂] ![t₁, t₂] i) = gegenbauerNormSq α i) ∧
      gegenbauerNorm α (gegenbauerTauPoly α ![m₁, m₂] ![t₁, t₂])
        (secondKindGegenbauerPoly α ![m₁, m₂] ![t₁, t₂] m₁) =
        gegenbauerNormSq α m₁ / (1 + t₁ * gegenbauerNormSq α m₁) ∧
      gegenbauerNorm α (gegenbauerTauPoly α ![m₁, m₂] ![t₁, t₂])
        (secondKindGegenbauerPoly α ![m₁, m₂] ![t₁, t₂] m₂) =
        gegenbauerNormSq α m₂ / (1 + t₂ * gegenbauerNormSq α m₂) := by
  have hinj : Function.Injective (![m₁, m₂] : Fin 2 → ℕ) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have ht : ∀ j : Fin 2, -(gegenbauerNormSq α (![m₁, m₂] j))⁻¹ < (![t₁, t₂] j) := by
    intro j; fin_cases j <;> assumption
  refine ⟨((isExceptionalGegenbauerPolys_secondKind_and_norms hα ![m₁, m₂] ![t₁, t₂] hinj).2 ht).1,
    fun i hi1 hi2 ↦ gegenbauerNorm_secondKindGegenbauerPoly_not_mem hα ![m₁, m₂] ![t₁, t₂] hinj ht
      (fun ⟨j, hj⟩ ↦ by fin_cases j <;> simp_all),
    gegenbauerNorm_secondKindGegenbauerPoly_mem hα ![m₁, m₂] ![t₁, t₂] hinj ht 0,
    gegenbauerNorm_secondKindGegenbauerPoly_mem hα ![m₁, m₂] ![t₁, t₂] hinj ht 1⟩

private lemma inv_gegenbauerNormSq_eq_gamma {α : ℝ} (hα : 0 < α) (i : ℕ) :
    (gegenbauerNormSq α i)⁻¹ =
      (2 : ℝ) ^ (2 * α - 1) * (i.factorial : ℝ) * ((i : ℝ) + α) * (Real.Gamma α) ^ 2 /
        (Real.pi * Real.Gamma ((i : ℝ) + 2 * α)) := by
  have hnorm := gegenbauerNormSq_eq hα i
  have hpow : (2 : ℝ) ^ (-(1 - 2 * α)) = (2 : ℝ) ^ (2 * α - 1) := by ring_nf
  have hrpow : (2 : ℝ) ^ (1 - 2 * α) = ((2 : ℝ) ^ (2 * α - 1))⁻¹ := by
    rw [← hpow, Real.rpow_neg (by norm_num)]
    simp
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hfac : (i.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos i)).ne'
  have hia : (i : ℝ) + α ≠ 0 := by positivity
  have hg1 : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hg2 : Real.Gamma ((i : ℝ) + 2 * α) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h2pow : (2 : ℝ) ^ (2 * α - 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  rw [hnorm, hrpow]
  field_simp

private lemma self_norm_eq_gamma {α : ℝ} (hα : 0 < α) (i : ℕ) {t_i : ℝ}
    (ht : -(gegenbauerNormSq α i)⁻¹ < t_i) :
    gegenbauerNormSq α i / (1 + t_i * gegenbauerNormSq α i) =
      Real.pi * (2 : ℝ) ^ (1 - 2 * α) * Real.Gamma ((i : ℝ) + 2 * α) /
        ((i.factorial : ℝ) * ((i : ℝ) + α) * (Real.Gamma α) ^ 2 +
          t_i * Real.pi * (2 : ℝ) ^ (1 - 2 * α) * Real.Gamma ((i : ℝ) + 2 * α)) := by
  have hν_pos : 0 < gegenbauerNormSq α i := gegenbauerNormSq_pos hα i
  have hden1 : 0 < 1 + t_i * gegenbauerNormSq α i := by
    have hmul := mul_lt_mul_of_pos_right ht hν_pos
    rw [neg_mul, inv_mul_cancel₀ hν_pos.ne'] at hmul
    linarith
  have hfac : 0 < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
  have hia : 0 < (i : ℝ) + α := by positivity
  have hg1 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hD_pos : 0 < (i.factorial : ℝ) * ((i : ℝ) + α) * (Real.Gamma α) ^ 2 := by positivity
  have hnorm := gegenbauerNormSq_eq hα i
  have hden2 : (i.factorial : ℝ) * ((i : ℝ) + α) * (Real.Gamma α) ^ 2 +
      t_i * Real.pi * (2 : ℝ) ^ (1 - 2 * α) * Real.Gamma ((i : ℝ) + 2 * α) ≠ 0 := by
    have hmul : (i.factorial : ℝ) * ((i : ℝ) + α) * (Real.Gamma α) ^ 2 *
        (1 + t_i * gegenbauerNormSq α i) =
        (i.factorial : ℝ) * ((i : ℝ) + α) * (Real.Gamma α) ^ 2 +
          t_i * Real.pi * (2 : ℝ) ^ (1 - 2 * α) * Real.Gamma ((i : ℝ) + 2 * α) := by
      rw [hnorm]
      have hD_ne : (i.factorial : ℝ) * ((i : ℝ) + α) * (Real.Gamma α) ^ 2 ≠ 0 := hD_pos.ne'
      field_simp
    rw [← hmul]
    exact (mul_pos hD_pos hden1).ne'
  rw [hnorm]
  have hD_ne : (i.factorial : ℝ) * ((i : ℝ) + α) * (Real.Gamma α) ^ 2 ≠ 0 := hD_pos.ne'
  have h1_ne : 1 + t_i * (Real.pi * (2 : ℝ) ^ (1 - 2 * α) * Real.Gamma ((i : ℝ) + 2 * α) /
      ((i.factorial : ℝ) * ((i : ℝ) + α) * (Real.Gamma α) ^ 2)) ≠ 0 := hnorm ▸ hden1.ne'
  field_simp

/-- Explicit 1-parameter orthogonality integrals and Gamma-function norm formulas
(`Section 6.1`, lines 2498–2511 of `arxiv-xgegen.tex`). -/
theorem secondKindGegenbauer_one_param_gamma_ortho_and_norms {α : ℝ} (hα : IsPosHalfInt α)
    (m : ℕ) {t_m : ℝ}
    (ht : -((2 : ℝ) ^ (2 * α - 1) * (m.factorial : ℝ) * ((m : ℝ) + α) * (Real.Gamma α) ^ 2 /
      (Real.pi * Real.Gamma ((m : ℝ) + 2 * α))) < t_m) :
    IsExceptionalGegenbauerPolys α (gegenbauerTauPoly α ![m] ![t_m])
        (secondKindGegenbauerPoly α ![m] ![t_m]) ∧
      (∀ i j : ℕ, i ≠ m → j ≠ m →
        ∫ z in (-1 : ℝ)..1,
          (secondKindGegenbauerPoly α ![m] ![t_m] i).eval z *
            (secondKindGegenbauerPoly α ![m] ![t_m] j).eval z *
            gegenbauerWeight α (gegenbauerTauPoly α ![m] ![t_m]) z =
          if i = j then
            Real.pi * (2 : ℝ) ^ (1 - 2 * α) * Real.Gamma ((i : ℝ) + 2 * α) /
              ((i.factorial : ℝ) * ((i : ℝ) + α) * (Real.Gamma α) ^ 2)
          else 0) ∧
      ∫ z in (-1 : ℝ)..1,
        ((secondKindGegenbauerPoly α ![m] ![t_m] m).eval z) ^ 2 *
          gegenbauerWeight α (gegenbauerTauPoly α ![m] ![t_m]) z =
        Real.pi * (2 : ℝ) ^ (1 - 2 * α) * Real.Gamma ((m : ℝ) + 2 * α) /
          ((m.factorial : ℝ) * ((m : ℝ) + α) * (Real.Gamma α) ^ 2 +
            t_m * Real.pi * (2 : ℝ) ^ (1 - 2 * α) * Real.Gamma ((m : ℝ) + 2 * α)) := by
  have ht' : -(gegenbauerNormSq α m)⁻¹ < t_m := by
    simpa only [inv_gegenbauerNormSq_eq_gamma hα.pos m] using ht
  have hm_inj : Function.Injective (![m] : Fin 1 → ℕ) := fun a b _ ↦ Subsingleton.elim a b
  have ht_fin : ∀ k : Fin 1, -(gegenbauerNormSq α (![m] k))⁻¹ < (![t_m] k) := fun k ↦ by
    fin_cases k; exact ht'
  obtain ⟨hpolys, hnorm_not, hnorm_self⟩ :=
    secondKindGegenbauer_one_param_ortho_and_norms hα m ht'
  refine ⟨hpolys, fun i j hi hj ↦ ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      simpa only [↓reduceIte, ← sq, ← gegenbauerNorm_def, gegenbauerNormSq_eq hα.pos i]
        using hnorm_not i hi
    · simp only [hij, ↓reduceIte]
      exact secondKindGegenbauerPoly_orthogonal hα ![m] ![t_m] hm_inj ht_fin hij
  · simpa only [← gegenbauerNorm_def, self_norm_eq_gamma hα.pos m ht'] using hnorm_self

/-- Explicit 2-parameter orthogonality integrals and Gamma-function norm formulas
(`Section 6.2`, lines 2575–2590 of `arxiv-xgegen.tex`). -/
theorem secondKindGegenbauer_two_param_gamma_ortho_and_norms {α : ℝ} (hα : IsPosHalfInt α)
    {m₁ m₂ : ℕ} (hm : m₁ ≠ m₂) {t₁ t₂ : ℝ}
    (ht₁ : -((2 : ℝ) ^ (2 * α - 1) * (m₁.factorial : ℝ) * ((m₁ : ℝ) + α) * (Real.Gamma α) ^ 2 /
      (Real.pi * Real.Gamma ((m₁ : ℝ) + 2 * α))) < t₁)
    (ht₂ : -((2 : ℝ) ^ (2 * α - 1) * (m₂.factorial : ℝ) * ((m₂ : ℝ) + α) * (Real.Gamma α) ^ 2 /
      (Real.pi * Real.Gamma ((m₂ : ℝ) + 2 * α))) < t₂) :
    IsExceptionalGegenbauerPolys α (gegenbauerTauPoly α ![m₁, m₂] ![t₁, t₂])
        (secondKindGegenbauerPoly α ![m₁, m₂] ![t₁, t₂]) ∧
      (∀ i j : ℕ, i ≠ m₁ → i ≠ m₂ → j ≠ m₁ → j ≠ m₂ →
        ∫ z in (-1 : ℝ)..1,
          (secondKindGegenbauerPoly α ![m₁, m₂] ![t₁, t₂] i).eval z *
            (secondKindGegenbauerPoly α ![m₁, m₂] ![t₁, t₂] j).eval z *
            gegenbauerWeight α (gegenbauerTauPoly α ![m₁, m₂] ![t₁, t₂]) z =
          if i = j then
            Real.pi * (2 : ℝ) ^ (1 - 2 * α) * Real.Gamma ((i : ℝ) + 2 * α) /
              ((i.factorial : ℝ) * ((i : ℝ) + α) * (Real.Gamma α) ^ 2)
          else 0) ∧
      (∫ z in (-1 : ℝ)..1,
        ((secondKindGegenbauerPoly α ![m₁, m₂] ![t₁, t₂] m₁).eval z) ^ 2 *
          gegenbauerWeight α (gegenbauerTauPoly α ![m₁, m₂] ![t₁, t₂]) z =
        Real.pi * (2 : ℝ) ^ (1 - 2 * α) * Real.Gamma ((m₁ : ℝ) + 2 * α) /
          ((m₁.factorial : ℝ) * ((m₁ : ℝ) + α) * (Real.Gamma α) ^ 2 +
            t₁ * Real.pi * (2 : ℝ) ^ (1 - 2 * α) * Real.Gamma ((m₁ : ℝ) + 2 * α))) ∧
      (∫ z in (-1 : ℝ)..1,
        ((secondKindGegenbauerPoly α ![m₁, m₂] ![t₁, t₂] m₂).eval z) ^ 2 *
          gegenbauerWeight α (gegenbauerTauPoly α ![m₁, m₂] ![t₁, t₂]) z =
        Real.pi * (2 : ℝ) ^ (1 - 2 * α) * Real.Gamma ((m₂ : ℝ) + 2 * α) /
          ((m₂.factorial : ℝ) * ((m₂ : ℝ) + α) * (Real.Gamma α) ^ 2 +
            t₂ * Real.pi * (2 : ℝ) ^ (1 - 2 * α) * Real.Gamma ((m₂ : ℝ) + 2 * α))) := by
  have ht₁' : -(gegenbauerNormSq α m₁)⁻¹ < t₁ := by
    simpa only [inv_gegenbauerNormSq_eq_gamma hα.pos m₁] using ht₁
  have ht₂' : -(gegenbauerNormSq α m₂)⁻¹ < t₂ := by
    simpa only [inv_gegenbauerNormSq_eq_gamma hα.pos m₂] using ht₂
  have hinj : Function.Injective (![m₁, m₂] : Fin 2 → ℕ) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have ht_fin : ∀ j : Fin 2, -(gegenbauerNormSq α (![m₁, m₂] j))⁻¹ < (![t₁, t₂] j) := by
    intro j; fin_cases j <;> assumption
  obtain ⟨hpolys, hnorm_not, hnorm_1, hnorm_2⟩ :=
    secondKindGegenbauer_two_param_ortho_and_norms hα hm ht₁' ht₂'
  refine ⟨hpolys, fun i j hi1 hi2 hj1 hj2 ↦ ?_, ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      simpa only [↓reduceIte, ← sq, ← gegenbauerNorm_def, gegenbauerNormSq_eq hα.pos i]
        using hnorm_not i hi1 hi2
    · simp only [hij, ↓reduceIte]
      exact secondKindGegenbauerPoly_orthogonal hα ![m₁, m₂] ![t₁, t₂] hinj ht_fin hij
  · simpa only [← gegenbauerNorm_def, self_norm_eq_gamma hα.pos m₁ ht₁'] using hnorm_1
  · simpa only [← gegenbauerNorm_def, self_norm_eq_gamma hα.pos m₂ ht₂'] using hnorm_2

/-- Counterexample refuting the printed Section 6.2 display equation (`arxiv-xgegen.tex:2562`)
that writes `τ_{m₁}^{(α)}(z; t_{m₂})` instead of `τ_{m₁}^{(α)}(z; t_{m₁})` in the third term,
taken under all standing admissibility hypotheses (`α = 1/2`, `m = (0, 1)`, `t = (0, 1)`, `i = 1`).
-/
theorem not_printed_secondKindGegenbauerPoly_two_param_eq :
    IsPosHalfInt (1 / 2) ∧ (0 : ℕ) ≠ 1 ∧
      -(gegenbauerNormSq (1 / 2) 0)⁻¹ < (0 : ℝ) ∧
      -(gegenbauerNormSq (1 / 2) 1)⁻¹ < (1 : ℝ) ∧
      algebraMap ℝ[X] (RatFunc ℝ) (secondKindGegenbauerPoly (1 / 2) ![0, 1] ![0, 1] 1) ≠
        algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerPoly ℝ (1 / 2) 1) *
            algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerTauPoly (1 / 2) ![0, 1] ![0, 1]) -
          RatFunc.C 0 * algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerPoly ℝ (1 / 2) 0) *
            algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerTauPoly (1 / 2) ![1] ![1]) *
            gegenbauerRecRho (1 / 2) ![1] ![1] 0 1 -
          RatFunc.C 1 * algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerPoly ℝ (1 / 2) 1) *
            algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerTauPoly (1 / 2) ![0] ![1]) *
            gegenbauerRecRho (1 / 2) ![0] ![0] 1 1 := by
  have h0_pos : 0 < gegenbauerNormSq (1 / 2) 0 := gegenbauerNormSq_pos isPosHalfInt_half.pos 0
  have h1_pos : 0 < gegenbauerNormSq (1 / 2) 1 := gegenbauerNormSq_pos isPosHalfInt_half.pos 1
  refine ⟨isPosHalfInt_half, Nat.zero_ne_one, neg_lt_zero.mpr (inv_pos.mpr h0_pos),
    lt_trans (neg_lt_zero.mpr (inv_pos.mpr h1_pos)) zero_lt_one, ?_⟩
  intro heq
  have htrue := secondKindGegenbauerPoly_two_param (1 / 2) 0 1 1 0 1
  rw [htrue] at heq
  have hdiff :
      RatFunc.C (1 : ℝ) * algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerPoly ℝ (1 / 2) 1) *
          (algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerTauPoly (1 / 2) ![0] ![1]) -
            algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerTauPoly (1 / 2) ![0] ![0])) *
          gegenbauerRecRho (1 / 2) ![0] ![0] 1 1 = 0 := by
    linear_combination heq
  have hc1 : RatFunc.C (1 : ℝ) ≠ 0 := by simp
  have hC1_ne : algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerPoly ℝ (1 / 2) 1) ≠ 0 := by
    have hpoly : gegenbauerPoly ℝ (1 / 2) 1 ≠ 0 := by
      rw [gegenbauerPoly_one]
      norm_num
    exact RatFunc.algebraMap_ne_zero hpoly
  have htau_ne : algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerTauPoly (1 / 2) ![0] ![1]) -
      algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerTauPoly (1 / 2) ![0] ![0]) ≠ 0 := by
    intro h0
    have heq_tau : gegenbauerTauPoly (1 / 2) ![0] ![1] =
        gegenbauerTauPoly (1 / 2) ![0] ![0] :=
      RatFunc.algebraMap_injective ℝ (sub_eq_zero.mp h0)
    have hev := congrArg (eval (1 : ℝ)) heq_tau
    rw [gegenbauerTauPoly_one_param, gegenbauerTauPoly_one_param, eval_add, eval_add,
      eval_one, eval_mul, eval_mul, eval_C, eval_C,
      eval_one_gegenbauerAntiderivPoly isPosHalfInt_half 0 0] at hev
    simp only [↓reduceIte] at hev
    linarith
  have hrho_ne : gegenbauerRecRho (1 / 2) ![0] ![0] 1 1 ≠ 0 := by
    have hsnoc0 : (Fin.snoc (fun _ : Fin 0 ↦ (0 : ℕ)) 0) = ![0] := by
      ext j; fin_cases j; rfl
    have hsnoc0_t : (Fin.snoc (fun _ : Fin 0 ↦ (0 : ℝ)) 0) = ![0] := by
      ext j; fin_cases j; rfl
    rw [← hsnoc0, ← hsnoc0_t, gegenbauerRecRho_snoc, gegenbauerRecRho_zero]
    simp only [map_zero, zero_mul, zero_div, sub_zero]
    apply RatFunc.algebraMap_ne_zero
    intro h0
    have hev := congrArg (eval (1 : ℝ)) h0
    rw [eval_one_gegenbauerAntiderivPoly isPosHalfInt_half 1 1, eval_zero] at hev
    simp only [↓reduceIte] at hev
    linarith
  rcases mul_eq_zero.mp hdiff with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact hc1 h1
      · exact hC1_ne h2
    · exact htau_ne h3
  · exact hrho_ne h4

end

end Papers.arxiv_2110_04059
