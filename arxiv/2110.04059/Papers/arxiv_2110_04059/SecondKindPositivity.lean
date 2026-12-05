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

public import Papers.arxiv_2110_04059.SecondKindDegrees

/-!
# Symmetric-Matrix Positivity Criterion for Second-Kind Exceptional Gegenbauer Polynomials

Establishes the exact parameter characterization for nonvanishing and strict positivity of the
Wronskian-type polynomial determinant `gegenbauerTauPoly α m t` on `[-1, 1]` for a positive
half-integer parameter `α ∈ ℕ + 1/2` and distinct degree indices `m : Fin n → ℕ`.

Sufficiency proceeds inductively along the multi-step confluent Darboux recursion using the
monotonicity of the diagonal antiderivatives `gegenbauerRecRho α m t j j` on `[-1, 1]`. Necessity
follows unconditionally from a connectedness argument on the symmetric Gram-type matrix family
`G(z) = K(z) + K(z) D K(z)` over `(z₀, 1]`, avoiding any a priori nonvanishing assumption on
intermediate steps.

## Main declarations

* `eval_one_gegenbauerRMatrix`, `eval_one_gegenbauerTauPoly`.
* `gegenbauerTauPoly_eval_ne_zero_on_Icc_iff`.
* `gegenbauerTauPoly_eval_pos_on_Icc_iff`.
* `gegenbauerTauPoly_eval_pos_three_halves_four`.

## Source correspondence

* `arxiv-xgegen.tex` (`arXiv:2110.04059v1`):
  - `\label{thm:Portho}` (nonvanishing and strict positivity equivalence on `[-1, 1]`) and
    `\label{eq:tconstraints}` (admissible parameter bounds
    `t_{m_j} > -(\nu_{m_j}^{(\alpha)})^{-1}`): `gegenbauerTauPoly_eval_ne_zero_on_Icc_iff`,
    `gegenbauerTauPoly_eval_pos_on_Icc_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial Set
open scoped Matrix

namespace Papers.arxiv_2110_04059

/-! ### Section 1: Endpoint evaluations and inductive sufficiency -/

/-- At `z = 1`, when the index tuple `m` is injective, the polynomial matrix
`gegenbauerRMatrix α m t` evaluates to the diagonal matrix with entries
`1 + t j * gegenbauerNormSq α (m j)`. -/
theorem eval_one_gegenbauerRMatrix {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ}
    (m : Fin n → ℕ) (t : Fin n → ℝ) (hm : Function.Injective m) :
    (evalRingHom (1 : ℝ)).mapMatrix (gegenbauerRMatrix α m t) =
      Matrix.diagonal (fun j ↦ 1 + t j * gegenbauerNormSq α (m j)) := by
  ext k ℓ
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, gegenbauerRMatrix_apply,
    coe_evalRingHom, eval_add, eval_mul, eval_C, eval_one_gegenbauerAntiderivPoly hα,
    Matrix.diagonal_apply]
  by_cases hkℓ : k = ℓ
  · subst hkℓ
    simp
  · have hne : m k ≠ m ℓ := fun h ↦ hkℓ (hm h)
    simp [hkℓ, hne]

/-- At `z = 1`, when the index tuple `m` is injective, `gegenbauerTauPoly α m t` evaluates to
the product `∏ j, (1 + t j * gegenbauerNormSq α (m j))`. -/
theorem eval_one_gegenbauerTauPoly {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ}
    (m : Fin n → ℕ) (t : Fin n → ℝ) (hm : Function.Injective m) :
    (gegenbauerTauPoly α m t).eval 1 =
      ∏ j : Fin n, (1 + t j * gegenbauerNormSq α (m j)) := by
  rw [gegenbauerTauPoly_def]
  change evalRingHom (1 : ℝ) (gegenbauerRMatrix α m t).det = _
  rw [RingHom.map_det, eval_one_gegenbauerRMatrix hα m t hm, Matrix.det_diagonal]

private lemma eval_gegenbauerRecRho_step_mono_nonneg {α : ℝ} (hα : IsPosHalfInt α)
    {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (hτ : ∀ u ∈ Icc (-1 : ℝ) 1, (gegenbauerTauPoly α m t).eval u ≠ 0)
    (j : ℕ) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    0 ≤ RatFunc.eval (RingHom.id ℝ) z (gegenbauerRecRho α m t j j) ∧
      RatFunc.eval (RingHom.id ℝ) z (gegenbauerRecRho α m t j j) ≤
        RatFunc.eval (RingHom.id ℝ) 1 (gegenbauerRecRho α m t j j) := by
  have hz1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  rw [eval_gegenbauerRecRho_eq_intervalIntegral hα m t hτ j j hz,
    eval_gegenbauerRecRho_eq_intervalIntegral hα m t hτ j j hz1]
  set f : ℝ → ℝ := fun u ↦
    (secondKindGegenbauerPoly α m t j).eval u * (secondKindGegenbauerPoly α m t j).eval u *
      ((1 - u ^ 2) ^ (α - 1 / 2) / ((gegenbauerTauPoly α m t).eval u) ^ 2)
  have hf_nonneg : ∀ u ∈ Icc (-1 : ℝ) 1, 0 ≤ f u := by
    intro u hu
    have h1u2 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hsq1 : 0 ≤ (secondKindGegenbauerPoly α m t j).eval u *
        (secondKindGegenbauerPoly α m t j).eval u := mul_self_nonneg _
    have hw : 0 ≤ (1 - u ^ 2) ^ (α - 1 / 2) := Real.rpow_nonneg h1u2 _
    exact mul_nonneg hsq1 (div_nonneg hw (sq_nonneg _))
  have hf_cont : ContinuousOn f (Icc (-1 : ℝ) 1) := by
    have hnum : ContinuousOn
        (fun u ↦ (secondKindGegenbauerPoly α m t j *
          secondKindGegenbauerPoly α m t j * gegenbauerWeightPoly α).eval u)
        (Icc (-1 : ℝ) 1) :=
      (Polynomial.continuous _).continuousOn
    have hden : ContinuousOn (fun u ↦ ((gegenbauerTauPoly α m t).eval u) ^ 2)
        (Icc (-1 : ℝ) 1) :=
      ((gegenbauerTauPoly α m t).continuous.pow 2).continuousOn
    have hcongr : EqOn f
        (fun u ↦ (secondKindGegenbauerPoly α m t j *
          secondKindGegenbauerPoly α m t j * gegenbauerWeightPoly α).eval u /
            ((gegenbauerTauPoly α m t).eval u) ^ 2)
        (Icc (-1 : ℝ) 1) := by
      intro u _
      simp only [eval_mul, eval_gegenbauerWeightPoly_eq_rpow hα, f, mul_div_assoc]
    exact (hnum.div hden fun u hu ↦ pow_ne_zero 2 (hτ u hu)).congr hcongr
  have hint_left : IntervalIntegrable f volume (-1 : ℝ) z :=
    (hf_cont.mono (Icc_subset_Icc_right hz.2)).intervalIntegrable_of_Icc hz.1
  have hint_right : IntervalIntegrable f volume z 1 :=
    (hf_cont.mono (Icc_subset_Icc_left hz.1)).intervalIntegrable_of_Icc hz.2
  constructor
  · exact intervalIntegral.integral_nonneg hz.1 fun u hu ↦
      hf_nonneg u (Icc_subset_Icc_right hz.2 hu)
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_left hint_right
    have hnonneg_r : 0 ≤ ∫ u in z..1, f u :=
      intervalIntegral.integral_nonneg hz.2 fun u hu ↦ hf_nonneg u (Icc_subset_Icc_left hz.1 hu)
    linarith

private lemma eval_one_gegenbauerRhoNumPoly_not_mem {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ}
    (m : Fin n → ℕ) (t : Fin n → ℝ) {a b : ℕ} (ha : a ∉ Set.range m) :
    (gegenbauerRhoNumPoly α m t a b).eval 1 =
      (gegenbauerTauPoly α m t).eval 1 * (if a = b then gegenbauerNormSq α a else 0) := by
  rw [gegenbauerRhoNumPoly_def, eval_sub, eval_mul, eval_one_gegenbauerAntiderivPoly hα a b]
  have hmap_dot : (dotProduct (fun ℓ ↦ C (t ℓ) * gegenbauerAntiderivPoly α a (m ℓ))
      ((gegenbauerRMatrix α m t).adjugate.mulVec
        (fun k ↦ gegenbauerAntiderivPoly α (m k) b))).eval 1 = 0 := by
    change evalRingHom (1 : ℝ) _ = 0
    simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, coe_evalRingHom, eval_C]
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    have hne : a ≠ m ℓ := fun h ↦ ha ⟨ℓ, h.symm⟩
    simp [eval_one_gegenbauerAntiderivPoly hα a (m ℓ), hne]
  rw [hmap_dot, sub_zero]

private lemma tau_pos_of_constraints {α : ℝ} (hα : IsPosHalfInt α) :
    ∀ {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ),
      Function.Injective m → (∀ j, -(gegenbauerNormSq α (m j))⁻¹ < t j) →
      ∀ z ∈ Icc (-1 : ℝ) 1, 0 < (gegenbauerTauPoly α m t).eval z := by
  intro n
  induction n with
  | zero =>
    intro m t _ _ z _
    simp
  | succ n ih =>
    intro m t hm ht z hz
    set m' := Fin.init m
    set t' := Fin.init t
    set μ := m (Fin.last n)
    set s := t (Fin.last n)
    have hm' : Function.Injective m' := fun x y hxy ↦ Fin.castSucc_injective n (hm hxy)
    have ht' : ∀ j : Fin n, -(gegenbauerNormSq α (m' j))⁻¹ < t' j := fun j ↦ ht j.castSucc
    have hτ'_pos : ∀ u ∈ Icc (-1 : ℝ) 1, 0 < (gegenbauerTauPoly α m' t').eval u :=
      ih m' t' hm' ht'
    have hτ'_ne : ∀ u ∈ Icc (-1 : ℝ) 1, (gegenbauerTauPoly α m' t').eval u ≠ 0 :=
      fun u hu ↦ (hτ'_pos u hu).ne'
    have hμ_notin : μ ∉ Set.range m' := fun ⟨j, hj⟩ ↦ Fin.castSucc_ne_last j (hm hj)
    have htau1_ne : (gegenbauerTauPoly α m' t').eval 1 ≠ 0 :=
      hτ'_ne 1 ⟨by norm_num, le_rfl⟩
    have hS1 : (gegenbauerRhoNumPoly α m' t' μ μ).eval 1 =
        (gegenbauerTauPoly α m' t').eval 1 * gegenbauerNormSq α μ := by
      simpa using eval_one_gegenbauerRhoNumPoly_not_mem hα m' t' hμ_notin (b := μ)
    have hrho1 : RatFunc.eval (RingHom.id ℝ) 1 (gegenbauerRecRho α m' t' μ μ) =
        gegenbauerNormSq α μ := by
      rw [gegenbauerRecRho_eq_div, ratFunc_eval_div_algebraMap htau1_ne, hS1,
        mul_div_cancel_left₀ _ htau1_ne]
    obtain ⟨h0_le, h_le1⟩ := eval_gegenbauerRecRho_step_mono_nonneg hα m' t' hτ'_ne μ hz
    rw [hrho1] at h_le1
    have hfactor_pos :
        0 < 1 + s * RatFunc.eval (RingHom.id ℝ) z (gegenbauerRecRho α m' t' μ μ) := by
      have hν_pos : 0 < gegenbauerNormSq α μ := gegenbauerNormSq_pos hα.pos μ
      have hs_bound : -(gegenbauerNormSq α μ)⁻¹ < s := ht (Fin.last n)
      have h1sν : 0 < 1 + s * gegenbauerNormSq α μ := by
        have := mul_lt_mul_of_pos_right hs_bound hν_pos
        rw [neg_mul, inv_mul_cancel₀ hν_pos.ne'] at this
        linarith
      by_cases hs0 : 0 ≤ s
      · nlinarith
      · have hs_neg : s < 0 := lt_of_not_ge hs0
        nlinarith
    have htau_eq : gegenbauerTauPoly α m t =
        gegenbauerTauPoly α m' t' + C s * gegenbauerRhoNumPoly α m' t' μ μ := by
      apply RatFunc.algebraMap_injective ℝ
      have h1 := algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau α m t
      rw [gegenbauerRecTau_succ, gegenbauerRecRho_eq_div] at h1
      rw [show Fin.init m = m' from rfl, show Fin.init t = t' from rfl,
        show m (Fin.last n) = μ from rfl, show t (Fin.last n) = s from rfl,
        ← algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau] at h1
      have hτ'_rat : algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerTauPoly α m' t') ≠ 0 :=
        RatFunc.algebraMap_ne_zero (gegenbauerTauPoly_ne_zero α m' t')
      rw [h1]
      simp only [map_add, map_mul, ← RatFunc.algebraMap_C]
      field_simp [hτ'_rat]
    have hrhoz : RatFunc.eval (RingHom.id ℝ) z (gegenbauerRecRho α m' t' μ μ) =
        (gegenbauerRhoNumPoly α m' t' μ μ).eval z / (gegenbauerTauPoly α m' t').eval z := by
      rw [gegenbauerRecRho_eq_div, ratFunc_eval_div_algebraMap (hτ'_ne z hz)]
    have heval_eq : (gegenbauerTauPoly α m t).eval z =
        (1 + s * RatFunc.eval (RingHom.id ℝ) z (gegenbauerRecRho α m' t' μ μ)) *
          (gegenbauerTauPoly α m' t').eval z := by
      rw [htau_eq, eval_add, eval_mul, eval_C, hrhoz]
      have hτz := hτ'_ne z hz
      field_simp [hτz]
    rw [heval_eq]
    exact mul_pos hfactor_pos (hτ'_pos z hz)

/-! ### Section 2: Symmetric-matrix positivity helpers -/

private lemma K_matrix_symm_pos_def {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ}
    (m : Fin n → ℕ) (hm : Function.Injective m) {z : ℝ} (hz : z ∈ Ioc (-1 : ℝ) 1) :
    let K : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun k ℓ ↦ (gegenbauerAntiderivPoly α (m k) (m ℓ)).eval z
    K.IsSymm ∧ (∀ w : Fin n → ℝ, w ≠ 0 → 0 < dotProduct w (K.mulVec w)) := by
  intro K
  refine ⟨by ext k ℓ; simp [K, gegenbauerAntiderivPoly_comm], fun w hw ↦ ?_⟩
  set P : ℝ[X] := ∑ k : Fin n, C (w k) * gegenbauerPoly ℝ α (m k)
  have hP_ne : P ≠ 0 := by
    have hlin : LinearIndependent ℝ (fun k : Fin n ↦ gegenbauerPoly ℝ α (m k)) :=
      linearIndependent_of_injective_natDegree
        (fun k h0 ↦ (eval_one_gegenbauerPoly_pos hα.pos (m k)).ne' (by simp [h0]))
        (fun k₁ k₂ hdeg ↦ hm (by
          simpa [natDegree_gegenbauerPoly hα.pos] using hdeg))
    rw [linearIndependent_iff'] at hlin
    intro h0; apply hw; ext k
    exact hlin Finset.univ w (by simpa [P, smul_eq_C_mul] using h0) k (Finset.mem_univ k)
  have hdot_eq : dotProduct w (K.mulVec w) =
      ∫ u in (-1 : ℝ)..z, (P.eval u) ^ 2 * (1 - u ^ 2) ^ (α - 1 / 2) := by
    let f : Fin n → Fin n → ℝ → ℝ := fun k ℓ u ↦
      w k * w ℓ * ((gegenbauerPoly ℝ α (m k)).eval u * (gegenbauerPoly ℝ α (m ℓ)).eval u *
        (1 - u ^ 2) ^ (α - 1 / 2))
    have hcongr : (fun u ↦ (P.eval u) ^ 2 * (1 - u ^ 2) ^ (α - 1 / 2)) =
        fun u ↦ ∑ k : Fin n, ∑ ℓ : Fin n, f k ℓ u := by
      ext u; simp only [P, f, eval_finsetSum, eval_mul, eval_C, sq]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    have hint : ∀ k ℓ : Fin n, IntervalIntegrable (f k ℓ) volume (-1 : ℝ) z := fun k ℓ ↦ by
      have hfun : f k ℓ = fun u ↦ w k * w ℓ * (gegenbauerPoly ℝ α (m k) *
          gegenbauerPoly ℝ α (m ℓ) * gegenbauerWeightPoly α).eval u := by
        ext u; simp [f, eval_mul, eval_gegenbauerWeightPoly_eq_rpow hα]
      rw [hfun]
      exact (Continuous.const_mul (Polynomial.continuous _) _).intervalIntegrable (-1 : ℝ) z
    rw [hcongr]
    have hsum1 : (∫ u in (-1 : ℝ)..z, ∑ k : Fin n, ∑ ℓ : Fin n, f k ℓ u) =
        ∑ k : Fin n, ∑ ℓ : Fin n, ∫ u in (-1 : ℝ)..z, f k ℓ u := by
      have h1 : (∫ u in (-1 : ℝ)..z, ∑ k : Fin n, ∑ ℓ : Fin n, f k ℓ u) =
          ∑ k : Fin n, ∫ u in (-1 : ℝ)..z, ∑ ℓ : Fin n, f k ℓ u := by
        refine intervalIntegral.integral_finsetSum (s := Finset.univ)
          (f := fun k u ↦ ∑ ℓ : Fin n, f k ℓ u) fun k _ ↦ ?_
        have hsum_fn : (fun u ↦ ∑ ℓ : Fin n, f k ℓ u) =
            ∑ ℓ ∈ (Finset.univ : Finset (Fin n)), f k ℓ := by ext u; simp
        rw [hsum_fn]
        exact IntervalIntegrable.sum Finset.univ fun ℓ _ ↦ hint k ℓ
      rw [h1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact intervalIntegral.integral_finsetSum (s := Finset.univ) (f := fun ℓ u ↦ f k ℓ u)
        fun ℓ _ ↦ hint k ℓ
    calc
      dotProduct w (K.mulVec w) = ∑ k : Fin n, ∑ ℓ : Fin n,
          w k * w ℓ * (gegenbauerAntiderivPoly α (m k) (m ℓ)).eval z := by
        simp only [dotProduct, Matrix.mulVec, K, Matrix.of_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
      _ = ∑ k : Fin n, ∑ ℓ : Fin n, ∫ u in (-1 : ℝ)..z, f k ℓ u := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [eval_gegenbauerAntiderivPoly_eq_intervalIntegral hα,
          ← intervalIntegral.integral_const_mul]
      _ = ∫ u in (-1 : ℝ)..z, ∑ k : Fin n, ∑ ℓ : Fin n, f k ℓ u := hsum1.symm
  rw [hdot_eq]
  have hf_cont : ContinuousOn (fun u ↦ (P.eval u) ^ 2 * (1 - u ^ 2) ^ (α - 1 / 2))
      (Icc (-1 : ℝ) z) := by
    have hfun : EqOn (fun u ↦ (P.eval u) ^ 2 * (1 - u ^ 2) ^ (α - 1 / 2))
        (fun u ↦ (P ^ 2 * gegenbauerWeightPoly α).eval u) (Icc (-1 : ℝ) z) := fun u _ ↦ by
      simp [eval_mul, eval_pow, eval_gegenbauerWeightPoly_eq_rpow hα]
    exact (Polynomial.continuous (P ^ 2 * gegenbauerWeightPoly α)).continuousOn.congr hfun
  have hf_nonneg : ∀ u ∈ Icc (-1 : ℝ) z, 0 ≤ (P.eval u) ^ 2 * (1 - u ^ 2) ^ (α - 1 / 2) :=
    fun u hu ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg
      (by have h := Icc_subset_Icc_right hz.2 hu; nlinarith [h.1, h.2]) _)
  have hroots : Set.Finite {u : ℝ | P.eval u = 0} := P.roots.toFinset.finite_toSet.subset
    fun u (hu : P.eval u = 0) ↦ by simp [P.mem_roots hP_ne |>.mpr hu]
  obtain ⟨c, hcIoo, hPc⟩ := ((Set.Ioo_infinite hz.1).sdiff hroots).nonempty
  have h1c2 : 0 < 1 - c ^ 2 := by nlinarith [hcIoo.1, lt_of_lt_of_le hcIoo.2 hz.2]
  exact intervalIntegral.integral_pos hz.1 hf_cont
    (fun u hu ↦ hf_nonneg u (Ioc_subset_Icc_self hu))
    ⟨c, Ioo_subset_Icc_self hcIoo, mul_pos (sq_pos_of_ne_zero (by simpa using hPc))
      (Real.rpow_pos_of_pos h1c2 _)⟩

private lemma symm_dotProduct_mulVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (u v : Fin n → ℝ) : dotProduct u (M.mulVec v) = dotProduct v (M.mulVec u) := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm]
  congr 1; ext j; simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hji : M i j = M j i := by simpa using congrFun (congrFun hM.eq j) i
  rw [hji, mul_comm]

private lemma norm_mulVec_sq_le_trace_mul_dotProduct {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK_symm : K.IsSymm) (hK_psd : ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (K.mulVec v))
    (w : Fin n → ℝ) :
    dotProduct (K.mulVec w) (K.mulVec w) ≤ K.trace * dotProduct w (K.mulVec w) := by
  have hcs : ∀ k : Fin n, (K.mulVec w k) ^ 2 ≤ K k k * dotProduct w (K.mulVec w) := fun k ↦ by
    set ek : Fin n → ℝ := Pi.single k 1
    have hek_k : K.mulVec w k = dotProduct ek (K.mulVec w) := by simp [ek]
    have hek_diag : K k k = dotProduct ek (K.mulVec ek) := by
      simp [ek, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hquad_exp : ∀ s : ℝ, 0 ≤ dotProduct w (K.mulVec w) * s ^ 2 +
        2 * dotProduct ek (K.mulVec w) * s + dotProduct ek (K.mulVec ek) := fun s ↦ by
      have h := hK_psd (ek + s • w)
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        symm_dotProduct_mulVec hK_symm w ek] at h
      simp only [smul_eq_mul] at h
      linarith
    set a := dotProduct w (K.mulVec w); set b := dotProduct ek (K.mulVec w)
    set c := dotProduct ek (K.mulVec ek)
    rw [hek_k, hek_diag]
    by_cases ha : a = 0
    · have hb0 : b = 0 := by_contra fun hb ↦ by
        have h1 := hquad_exp (-(c + 1) / (2 * b))
        have heq : 2 * b * (-(c + 1) / (2 * b)) + c = -1 := by field_simp [hb]; ring
        rw [ha, zero_mul, zero_add, heq] at h1; linarith
      rw [hb0, ha, mul_zero, zero_pow (by decide)]
    · have ha_pos : 0 < a := lt_of_le_of_ne (hK_psd w) (Ne.symm ha)
      have h1 := hquad_exp (-b / a)
      have heq : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = c - b ^ 2 / a := by
        field_simp [ha]; ring
      rw [heq] at h1
      have hle : b ^ 2 ≤ c * a := by
        have h2 := (div_le_iff₀ ha_pos).mp (sub_nonneg.mp h1)
        linarith [h2]
      exact hle
  calc
    dotProduct (K.mulVec w) (K.mulVec w) = ∑ k : Fin n, (K.mulVec w k) ^ 2 := by
      simp [dotProduct, sq]
    _ ≤ ∑ k : Fin n, K k k * dotProduct w (K.mulVec w) := Finset.sum_le_sum fun k _ ↦ hcs k
    _ = K.trace * dotProduct w (K.mulVec w) := by rw [← Finset.sum_mul]; rfl

private lemma posDef_of_posSemidef_of_det_ne_zero {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG_symm : G.IsSymm) (hG_psd : ∀ w : Fin n → ℝ, 0 ≤ dotProduct w (G.mulVec w))
    (hG_det : G.det ≠ 0) :
    ∀ w : Fin n → ℝ, w ≠ 0 → 0 < dotProduct w (G.mulVec w) := by
  intro w hw; by_contra hle
  have h0 : dotProduct w (G.mulVec w) = 0 := le_antisymm (not_lt.mp hle) (hG_psd w)
  have hG_mulVec : G.mulVec w = 0 := by
    ext k; by_contra hwk
    set ek : Fin n → ℝ := Pi.single k 1
    set c := dotProduct ek (G.mulVec ek); set b := G.mulVec w k
    have hc_nonneg : 0 ≤ c := hG_psd ek
    have hquad_exp : ∀ s : ℝ, 0 ≤ c * s ^ 2 + 2 * b * s := fun s ↦ by
      have h := hG_psd (w + s • ek)
      have hek_k : dotProduct ek (G.mulVec w) = b := by simp [b, ek]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, h0,
        zero_add, ← symm_dotProduct_mulVec hG_symm ek w, hek_k] at h
      simp only [smul_eq_mul] at h
      linarith
    have hneg := hquad_exp (-b / (c + 1))
    have hc1 : c + 1 ≠ 0 := by linarith
    have hval : c * (-b / (c + 1)) ^ 2 + 2 * b * (-b / (c + 1)) =
        -b ^ 2 * (c + 2) / (c + 1) ^ 2 := by field_simp [hc1]; ring
    rw [hval] at hneg
    have hwk' : b ≠ 0 := by simpa [b] using hwk
    have hdiv_neg : -b ^ 2 * (c + 2) / (c + 1) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_ne_zero hwk']) (sq_pos_of_ne_zero hc1)
    linarith
  have hinj := (Matrix.mulVec_injective_iff_isUnit (A := G)).mpr
    ((Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_iff_ne_zero.mpr hG_det))
  exact hw (hinj (by simpa using hG_mulVec))

private lemma quad_unit_sphere_scale {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    {w : Fin n → ℝ} (hw : w ≠ 0) :
    let r := Real.sqrt (∑ j : Fin n, (w j) ^ 2)
    let u : Fin n → ℝ := fun j ↦ r⁻¹ * w j
    (∑ j : Fin n, (u j) ^ 2 = 1) ∧
      dotProduct u (G.mulVec u) = r⁻¹ ^ 2 * dotProduct w (G.mulVec w) := by
  intro r u
  have hr2 : 0 < ∑ j : Fin n, (w j) ^ 2 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ j₀))
  refine ⟨?_, ?_⟩
  · change ∑ j : Fin n, (r⁻¹ * w j) ^ 2 = 1
    simp_rw [mul_pow, ← Finset.mul_sum]
    rw [inv_pow, Real.sq_sqrt hr2.le, inv_mul_cancel₀ hr2.ne']
  · simp only [u, Matrix.mulVec, dotProduct]
    calc
      ∑ x : Fin n, r⁻¹ * w x * ∑ x_1 : Fin n, G x x_1 * (r⁻¹ * w x_1) =
          ∑ x : Fin n, ∑ x_1 : Fin n, r⁻¹ ^ 2 * (w x * (G x x_1 * w x_1)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x_1 _ ↦ by ring
      _ = r⁻¹ ^ 2 * ∑ x : Fin n, w x * ∑ x_1 : Fin n, G x x_1 * w x_1 := by
        simp_rw [Finset.mul_sum]

/-! ### Section 3: Nonvanishing and strict positivity criterion on `[-1, 1]` -/

/-- **Positivity and nonvanishing criterion on `[-1, 1]`**: for a positive half-integer `α` and a
tuple `m : Fin n → ℕ` with distinct entries, `gegenbauerTauPoly α m t` has no zeros on `[-1, 1]`
if and only if every deformation parameter satisfies `-(gegenbauerNormSq α (m j))⁻¹ < t j`. -/
theorem gegenbauerTauPoly_eval_ne_zero_on_Icc_iff {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ}
    (m : Fin n → ℕ) (t : Fin n → ℝ) (hm : Function.Injective m) :
    (∀ z ∈ Icc (-1 : ℝ) 1, (gegenbauerTauPoly α m t).eval z ≠ 0) ↔
      ∀ j : Fin n, -(gegenbauerNormSq α (m j))⁻¹ < t j := by
  constructor
  · intro hτ_ne
    by_cases hn0 : n = 0
    · subst hn0; intro j; exact Fin.elim0 j
    set K : ℝ → Matrix (Fin n) (Fin n) ℝ := fun z ↦
      Matrix.of fun k ℓ ↦ (gegenbauerAntiderivPoly α (m k) (m ℓ)).eval z
    set D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal t
    set G : ℝ → Matrix (Fin n) (Fin n) ℝ := fun z ↦ K z + K z * D * K z
    have hK_symm : ∀ z : ℝ, (K z).IsSymm := fun z ↦ by
      ext k ℓ; simp [K, gegenbauerAntiderivPoly_comm]
    have hG_symm : ∀ z : ℝ, (G z).IsSymm := fun z ↦ by
      change (G z)ᵀ = G z; dsimp only [G]
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        (hK_symm z).eq, Matrix.diagonal_transpose]
      simp [Matrix.mul_assoc, D]
    have hG_factor :
        ∀ z : ℝ, G z = K z * ((1 : Matrix (Fin n) (Fin n) ℝ) + D * K z) := fun z ↦ by
      change K z + K z * D * K z = K z * ((1 : Matrix (Fin n) (Fin n) ℝ) + D * K z)
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
    have hR_eval : ∀ z : ℝ, ((1 : Matrix (Fin n) (Fin n) ℝ) + D * K z)ᵀ =
        (evalRingHom z).mapMatrix (gegenbauerRMatrix α m t) := fun z ↦ by
      ext k ℓ
      simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
        D, K, Matrix.diagonal_apply, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        gegenbauerRMatrix_apply, coe_evalRingHom, eval_add, eval_mul, eval_C, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, gegenbauerAntiderivPoly_comm]
      by_cases hkℓ : k = ℓ
      · subst hkℓ; simp
      · simp [hkℓ, Ne.symm hkℓ]
    have hG_det_ne : ∀ z ∈ Ioc (-1 : ℝ) 1, (G z).det ≠ 0 := fun z hz ↦ by
      rw [hG_factor, Matrix.det_mul, ← Matrix.det_transpose ((1 : Matrix _ _ _) + D * K z),
        hR_eval, ← RingHom.map_det, ← gegenbauerTauPoly_def]
      have hK_pd := (K_matrix_symm_pos_def hα m hm hz).2
      have hK_inj : Function.Injective (K z).mulVec := fun x y hxy ↦ by_contra fun hne ↦ by
        have hpos := hK_pd (x - y) (sub_ne_zero.mpr hne)
        rw [Matrix.mulVec_sub, hxy, sub_self, dotProduct_zero] at hpos
        exact lt_irrefl 0 hpos
      have hK_det : (K z).det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det (K z)).mp
          ((Matrix.mulVec_injective_iff_isUnit (A := K z)).mp hK_inj)).ne_zero
      exact mul_ne_zero hK_det (hτ_ne z (Ioc_subset_Icc_self hz))
    set M : ℝ := ∑ j : Fin n, |t j|
    have htrace_cont : Continuous (fun z ↦ (K z).trace) := by
      change Continuous (fun z ↦ ∑ k : Fin n, K z k k)
      exact continuous_finsetSum _ fun k _ ↦ (gegenbauerAntiderivPoly α (m k) (m k)).continuous
    have htrace_neg1 : (K (-1)).trace = 0 := by simp [Matrix.trace, Matrix.diag, K]
    have hlim : Filter.Tendsto (fun z ↦ M * (K z).trace)
        (nhdsWithin (-1) (Ioc (-1) 1)) (nhds 0) := by
      have h1 := (htrace_cont.const_mul M).continuousAt.tendsto (x := (-1 : ℝ))
      rw [htrace_neg1, mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hne_bot : (nhdsWithin (-1 : ℝ) (Ioc (-1 : ℝ) 1)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc (by norm_num : (-1 : ℝ) ≠ 1)]
      exact ⟨le_rfl, by norm_num⟩
    obtain ⟨z₀, hz₀_lt, hz₀_mem⟩ := ((hlim.eventually (gt_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 2))).and self_mem_nhdsWithin).exists
    have hG_pd_z₀ : ∀ w : Fin n → ℝ, w ≠ 0 → 0 < dotProduct w ((G z₀).mulVec w) := by
      intro w hw
      have hK_pd := (K_matrix_symm_pos_def hα m hm hz₀_mem).2
      have hK_psd : ∀ v, 0 ≤ dotProduct v ((K z₀).mulVec v) := fun v ↦
        if hv : v = 0 then by subst hv; simp else (hK_pd v hv).le
      have hcs := norm_mulVec_sq_le_trace_mul_dotProduct (hK_symm z₀) hK_psd w
      set v := (K z₀).mulVec w
      have hdot_D : dotProduct v (D.mulVec v) = ∑ j : Fin n, t j * (v j) ^ 2 := by
        simp only [D, dotProduct, Matrix.mulVec, Matrix.diagonal_apply, sq, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      have hkv_bound : |dotProduct v (D.mulVec v)| ≤ M * dotProduct v v := by
        rw [hdot_D]
        calc
          |∑ j : Fin n, t j * (v j) ^ 2| ≤ ∑ j : Fin n, |t j * (v j) ^ 2| :=
            Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin n, |t j| * (v j) ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (v j))]
          _ ≤ ∑ j : Fin n, |t j| * dotProduct v v := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left ((Finset.single_le_sum (fun r _ ↦ sq_nonneg (v r))
              (Finset.mem_univ j)).trans_eq (by simp [dotProduct, sq])) (abs_nonneg _)
          _ = M * dotProduct v v := (Finset.sum_mul _ _ _).symm
      have hsym_mul : dotProduct w ((K z₀ * D * K z₀).mulVec w) = dotProduct v (D.mulVec v) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        exact (symm_dotProduct_mulVec (hK_symm z₀) w (D.mulVec v)).trans
          (by simp [v, dotProduct_comm])
      have hgw : dotProduct w ((G z₀).mulVec w) =
          dotProduct w ((K z₀).mulVec w) + dotProduct v (D.mulVec v) := by
        simp only [G, Matrix.add_mulVec, dotProduct_add, hsym_mul]
      have hneg_ge : -(M * (K z₀).trace * dotProduct w ((K z₀).mulVec w)) ≤
          dotProduct v (D.mulVec v) := by
        have h1 := (abs_le.mp hkv_bound).1
        have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ abs_nonneg (t j)
        have h2 := mul_le_mul_of_nonneg_left hcs hM_nonneg
        linarith
      have hpos_K : 0 < dotProduct w ((K z₀).mulVec w) := hK_pd w hw
      have hM_lt : M * (K z₀).trace < 1 / 2 := hz₀_lt
      nlinarith
    let S : Set (Fin n → ℝ) := {w : Fin n → ℝ | ∑ j : Fin n, (w j) ^ 2 = 1}
    have hS_compact : IsCompact S := by
      have hsub : S ⊆ Set.pi Set.univ (fun _ : Fin n ↦ Icc (-1 : ℝ) 1) := fun w hw j _ ↦ by
        have hj := (Finset.single_le_sum (fun r _ ↦ sq_nonneg (w r))
          (Finset.mem_univ j)).trans_eq hw
        exact ⟨by nlinarith, by nlinarith⟩
      exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
        (isClosed_singleton.preimage
          (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).pow 2))
        hsub
    let Q : ℝ × (Fin n → ℝ) → ℝ := fun p ↦ dotProduct p.2 ((G p.1).mulVec p.2)
    have hQ_cont : Continuous Q := by
      change Continuous fun p : ℝ × (Fin n → ℝ) ↦
        ∑ k : Fin n, p.2 k * ∑ ℓ : Fin n, G p.1 k ℓ * p.2 ℓ
      refine continuous_finsetSum _ fun k _ ↦ ((continuous_apply k).comp continuous_snd).mul
        (continuous_finsetSum _ fun ℓ _ ↦ Continuous.mul ?_
          ((continuous_apply ℓ).comp continuous_snd))
      have hG_cont : Continuous fun z : ℝ ↦ G z k ℓ := by
        simp only [G, K, D, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
          Matrix.diagonal_apply]
        exact (gegenbauerAntiderivPoly α (m k) (m ℓ)).continuous.add
          (continuous_finsetSum _ fun r _ ↦
            (continuous_finsetSum _ fun s _ ↦
              (gegenbauerAntiderivPoly α (m k) (m s)).continuous.mul continuous_const).mul
              (gegenbauerAntiderivPoly α (m r) (m ℓ)).continuous)
      exact hG_cont.comp continuous_fst
    have hpd_iff_S :
        ∀ z : ℝ, (∀ w : Fin n → ℝ, w ≠ 0 → 0 < Q (z, w)) ↔ ∀ w ∈ S, 0 < Q (z, w) :=
      fun z ↦ ⟨fun h w hw ↦ h w (fun hw0 ↦ by simp [S, hw0] at hw), fun h w hw ↦ by
        obtain ⟨huS, hscale⟩ := quad_unit_sphere_scale (G z) hw
        have hQu : 0 < Q (z, _) := h _ huS
        change 0 < dotProduct _ _ at hQu
        rw [hscale] at hQu
        have hr_pos : 0 < (Real.sqrt (∑ j : Fin n, (w j) ^ 2))⁻¹ ^ 2 := by
          obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw
          have hr2 : 0 < ∑ j : Fin n, (w j) ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
            (Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ j₀))
          exact sq_pos_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hr2))
        exact pos_of_mul_pos_right hQu hr_pos.le⟩
    let U : Set ℝ := {z ∈ Icc z₀ 1 | ∀ w : Fin n → ℝ, w ≠ 0 → 0 < Q (z, w)}
    have hU_open_in : IsOpen ((Subtype.val : Icc z₀ 1 → ℝ) ⁻¹' U) := by
      rw [isOpen_iff_forall_mem_open]; intro z hz
      have hsub_prod : {z.1} ×ˢ S ⊆ Q ⁻¹' Ioi 0 := by
        rintro ⟨a, w⟩ ⟨ha, hw⟩; rw [mem_singleton_iff] at ha; subst ha
        exact (hpd_iff_S z.1).mp hz.2 w hw
      obtain ⟨V, _, hV_open, _, hzV, hSW, hVW⟩ := generalized_tube_lemma isCompact_singleton
        hS_compact (isOpen_Ioi.preimage hQ_cont) hsub_prod
      exact ⟨(Subtype.val : Icc z₀ 1 → ℝ) ⁻¹' V, fun y hyV ↦ ⟨y.2, (hpd_iff_S y.1).mpr
        fun w hw ↦ hVW ⟨hyV, hSW hw⟩⟩, hV_open.preimage continuous_subtype_val, hzV rfl⟩
    have hU_closed_in : IsClosed ((Subtype.val : Icc z₀ 1 → ℝ) ⁻¹' U) := by
      have heq : (Subtype.val : Icc z₀ 1 → ℝ) ⁻¹' U =
          (Subtype.val : Icc z₀ 1 → ℝ) ⁻¹' {z : ℝ | ∀ w ∈ S, 0 ≤ Q (z, w)} := by
        ext z
        change (z.1 ∈ Icc z₀ 1 ∧ ∀ w : Fin n → ℝ, w ≠ 0 → 0 < Q (z.1, w)) ↔
          ∀ w ∈ S, 0 ≤ Q (z.1, w)
        rw [and_iff_right z.2]
        refine ⟨fun h w hw ↦ ((hpd_iff_S z.1).mp h w hw).le, fun h ↦
          posDef_of_posSemidef_of_det_ne_zero (hG_symm z.1) (fun w ↦ by
            by_cases hw : w = 0
            · subst hw; simp [dotProduct]
            · obtain ⟨huS, hscale⟩ := quad_unit_sphere_scale (G z.1) hw
              have hu_ge : 0 ≤ Q (z.1, _) := h _ huS
              change 0 ≤ dotProduct _ _ at hu_ge
              rw [hscale] at hu_ge
              have hr_pos : 0 < (Real.sqrt (∑ j : Fin n, (w j) ^ 2))⁻¹ ^ 2 := by
                obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw
                have hr2 : 0 < ∑ j : Fin n, (w j) ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
                  (Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ j₀))
                exact sq_pos_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hr2))
              exact nonneg_of_mul_nonneg_right hu_ge hr_pos)
            (hG_det_ne z.1 ⟨lt_of_lt_of_le hz₀_mem.1 z.2.1, z.2.2⟩)⟩
      have hU_closed : IsClosed {z : ℝ | ∀ w ∈ S, 0 ≤ Q (z, w)} := by
        rw [show {z : ℝ | ∀ w ∈ S, 0 ≤ Q (z, w)} =
          ⋂ w ∈ S, {z : ℝ | 0 ≤ Q (z, w)} by ext z; simp]
        exact isClosed_biInter fun w _ ↦
          isClosed_le continuous_const (hQ_cont.comp (continuous_id.prodMk continuous_const))
      rw [heq]; exact hU_closed.preimage continuous_subtype_val
    have : PreconnectedSpace (Icc z₀ 1) := Subtype.preconnectedSpace isPreconnected_Icc
    have hG1_pd : ∀ w : Fin n → ℝ, w ≠ 0 → 0 < Q (1, w) := by
      have heq_univ : (Subtype.val : Icc z₀ 1 → ℝ) ⁻¹' U = Set.univ :=
        IsClopen.eq_univ ⟨hU_closed_in, hU_open_in⟩ ⟨⟨z₀, ⟨le_rfl, hz₀_mem.2⟩⟩,
          ⟨⟨le_rfl, hz₀_mem.2⟩, hG_pd_z₀⟩⟩
      have h1 : (⟨1, ⟨hz₀_mem.2, le_rfl⟩⟩ : Icc z₀ 1) ∈ (Subtype.val : Icc z₀ 1 → ℝ) ⁻¹' U := by
        rw [heq_univ]; trivial
      exact h1.2
    intro j
    set ν := gegenbauerNormSq α (m j)
    have hν_pos : 0 < ν := gegenbauerNormSq_pos hα.pos (m j)
    have hpos_ej := hG1_pd (Pi.single j 1) (by simp)
    have hG1_diag : G 1 = Matrix.diagonal (fun r ↦ gegenbauerNormSq α (m r) *
        (1 + t r * gegenbauerNormSq α (m r))) := by
      have hK1 : K 1 = Matrix.diagonal (fun r ↦ gegenbauerNormSq α (m r)) := by
        ext r s
        simp only [K, Matrix.of_apply, eval_one_gegenbauerAntiderivPoly hα, Matrix.diagonal_apply]
        by_cases hrs : r = s
        · subst hrs; simp
        · have hne : m r ≠ m s := fun h ↦ hrs (hm h)
          simp [hrs, hne]
      rw [hG_factor, hK1]; ext r s
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.one_apply,
        Matrix.diagonal_apply, D]
      by_cases hrs : r = s
      · subst hrs; simp [mul_add]
      · simp [hrs]
    have hval_pos : 0 < ν * (1 + t j * ν) := by
      change 0 < dotProduct (Pi.single j 1) ((G 1).mulVec (Pi.single j 1)) at hpos_ej
      rw [hG1_diag] at hpos_ej
      simpa [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, ν] using hpos_ej
    have h1tj := pos_of_mul_pos_right hval_pos hν_pos.le
    have hdiv := div_lt_div_of_pos_right (by linarith : -1 < t j * ν) hν_pos
    rwa [mul_div_cancel_right₀ _ hν_pos.ne', neg_div, one_div] at hdiv
  · intro ht z hz
    exact (tau_pos_of_constraints hα m t hm ht z hz).ne'

/-- Strict positivity equivalence for `gegenbauerTauPoly α m t` on `[-1, 1]`. -/
theorem gegenbauerTauPoly_eval_pos_on_Icc_iff {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ}
    (m : Fin n → ℕ) (t : Fin n → ℝ) (hm : Function.Injective m) :
    (∀ z ∈ Icc (-1 : ℝ) 1, 0 < (gegenbauerTauPoly α m t).eval z) ↔
      ∀ j : Fin n, -(gegenbauerNormSq α (m j))⁻¹ < t j := by
  rw [← gegenbauerTauPoly_eval_ne_zero_on_Icc_iff hα m t hm]
  constructor
  · intro hpos z hz; exact (hpos z hz).ne'
  · intro hne z hz
    by_contra hle; push Not at hle
    have hneg1 : (0 : ℝ) < (gegenbauerTauPoly α m t).eval (-1) := by simp
    obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hz.1
      (gegenbauerTauPoly α m t).continuous.continuousOn ⟨hle, hneg1.le⟩
    exact hne c (Icc_subset_Icc_right hz.2 hc) hcz

/-- Concrete non-vacuity witness for `gegenbauerTauPoly_eval_pos_on_Icc_iff`: for `α = 3 / 2`,
single index `m = ![4]`, and parameter `t = ![1 / 2]`, `gegenbauerTauPoly` is strictly positive on
`[-1, 1]`. -/
theorem gegenbauerTauPoly_eval_pos_three_halves_four :
    ∀ z ∈ Icc (-1 : ℝ) 1,
      0 < (gegenbauerTauPoly (3 / 2) ![4] ![1 / 2]).eval z := by
  refine (gegenbauerTauPoly_eval_pos_on_Icc_iff isPosHalfInt_three_halves ![4] ![1 / 2]
    (fun i j _ ↦ Subsingleton.elim i j)).mpr fun j ↦ ?_
  fin_cases j
  change -(gegenbauerNormSq (3 / 2) 4)⁻¹ < 1 / 2
  have hpos : 0 < gegenbauerNormSq (3 / 2) 4 :=
    gegenbauerNormSq_pos isPosHalfInt_three_halves.pos 4
  have hinv : 0 < (gegenbauerNormSq (3 / 2) 4)⁻¹ := inv_pos.mpr hpos
  linarith

end Papers.arxiv_2110_04059
