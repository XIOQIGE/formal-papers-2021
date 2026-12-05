module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Christandl, Omar Fawzi, Hoang Ta,
   Jeroen Zuiddam, "Larger Corner-Free Sets from Combinatorial Degenerations", arXiv:2111.08262,
   https://arxiv.org/abs/2111.08262, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2111_08262.TightnessEntropy

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Int.Interval

/-!
# Empirical Type Classes, Fiber Regularity, and `ZMod p` Subspace Bounds

This module provides the method-of-types and `ZMod p` linear-algebra foundations for the
Strassen (1991) lower bound of Theorem 35 (`\label{thm:tight}`, L1896-1902) in
Christandl, Fawzi, Ta, and Zuiddam (`arXiv:2111.08262v1`):

* Empirical marginal counts `marginalCount`, empirical probability mass functions `empiricalPMF`,
  empirical type classes `empType`, permutation transitivity and factorial size identity, and
  the exponential entropy lower bound `card_empType_lower_bound`.
* Joint empirical support sets `jointTypeSet`, nonemptiness from integer support profiles via
  list flattening, and exact fiber regularity (`card_empType_dvd_card_jointTypeSet`,
  `card_jointTypeSet_filter_le_div_min`).
* Injectivity of bounded integer vectors `[-2U, 2U]^n` modulo primes `p > 4 * U`, cardinality
  bounds in dimension `0`, `1`, and `2`, and orthogonal hyperplane solution bounds in
  `Fin n → ZMod p`.

## Main declarations

* `Papers.arxiv_2111_08262.marginalCount`, `Papers.arxiv_2111_08262.empiricalPMF`,
  `Papers.arxiv_2111_08262.empType`, `Papers.arxiv_2111_08262.card_empType_lower_bound`.
* `Papers.arxiv_2111_08262.jointTypeSet`, `Papers.arxiv_2111_08262.jointTypeSet_nonempty`,
  `Papers.arxiv_2111_08262.minMarginalCard`,
  `Papers.arxiv_2111_08262.card_jointTypeSet_filter_le_div_min`.
* `Papers.arxiv_2111_08262.int_eq_of_natAbs_le_of_zmod_eq`,
  `Papers.arxiv_2111_08262.card_le_of_zmod_mem_span_one`,
  `Papers.arxiv_2111_08262.card_le_of_zmod_mem_span_two`,
  `Papers.arxiv_2111_08262.card_filter_zmodDot_eq_zero_one_mul`,
  `Papers.arxiv_2111_08262.card_filter_zmodDot_eq_zero_two_mul`,
  `Papers.arxiv_2111_08262.card_filter_zmodDot_eq_zero_three_mul`.

## Source correspondence

* `larger-corner-free-sets-itcs-arxiv.tex`, Section 3.3 (L1896-1902, Theorem 35
  `\label{thm:tight}`).
-/

public section

namespace Papers.arxiv_2111_08262

open scoped BigOperators ENNReal Nat

/-! ### Empirical counts, empirical PMFs, and type classes -/

/-- Marginal integer count of `t : (Fin k → V) → ℕ` on coordinate `i : Fin k` at `v : V`. -/
def marginalCount {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (t : (Fin k → V) → ℕ) (i : Fin k) (v : V) : ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e : Fin k → V ↦ e i = v), t e

lemma marginalCount_def {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (t : (Fin k → V) → ℕ) (i : Fin k) (v : V) :
    marginalCount t i v = ∑ e ∈ Finset.univ.filter (fun e : Fin k → V ↦ e i = v), t e := by
  rfl

/-- Marginal counts sum to the total count `∑ e, t e`. -/
lemma sum_marginalCount {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (t : (Fin k → V) → ℕ) (i : Fin k) :
    ∑ v : V, marginalCount t i v = ∑ e : Fin k → V, t e := by
  simp_rw [marginalCount_def]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) t

/-- Empirical probability mass function associated to counts `s : V → ℕ` summing to `n ≥ 1`. -/
noncomputable def empiricalPMF {V : Type*} [Fintype V] {n : ℕ} (hn : 1 ≤ n)
    (s : V → ℕ) (hs : ∑ v : V, s v = n) : PMF V :=
  PMF.ofFintype (fun v : V ↦ (s v : ℝ≥0∞) / (n : ℝ≥0∞)) (by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum, hs]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top n))

lemma empiricalPMF_def {V : Type*} [Fintype V] {n : ℕ} (hn : 1 ≤ n)
    (s : V → ℕ) (hs : ∑ v : V, s v = n) :
    (empiricalPMF hn s hs : V → ℝ≥0∞) = fun v : V ↦ (s v : ℝ≥0∞) / (n : ℝ≥0∞) := by
  rfl

@[simp]
lemma empiricalPMF_apply {V : Type*} [Fintype V] {n : ℕ} (hn : 1 ≤ n)
    (s : V → ℕ) (hs : ∑ v : V, s v = n) (v : V) :
    empiricalPMF hn s hs v = (s v : ℝ≥0∞) / (n : ℝ≥0∞) := by
  rfl

lemma toReal_empiricalPMF_apply {V : Type*} [Fintype V] {n : ℕ} (hn : 1 ≤ n)
    (s : V → ℕ) (hs : ∑ v : V, s v = n) (v : V) :
    (empiricalPMF hn s hs v).toReal = (s v : ℝ) / (n : ℝ) := by
  rw [empiricalPMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- The empirical type (histogram) `v ↦ #{j : Fin n | y j = v}` of `y : Fin n → V`. -/
def typeOf {V : Type*} [DecidableEq V] {n : ℕ} (y : Fin n → V) (v : V) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ y j = v).card

lemma typeOf_def {V : Type*} [DecidableEq V] {n : ℕ} (y : Fin n → V) (v : V) :
    typeOf y v = (Finset.univ.filter fun j : Fin n ↦ y j = v).card := by
  rfl

lemma sum_typeOf {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (y : Fin n → V) :
    ∑ v : V, typeOf y v = n := by
  simp_rw [typeOf_def, Finset.card_eq_sum_ones]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) (fun _ : Fin n ↦ (1 : ℕ))]
  simp

lemma typeOf_le {V : Type*} [Finite V] [DecidableEq V] {n : ℕ} (y : Fin n → V) (v : V) :
    typeOf y v ≤ n := by
  cases nonempty_fintype V
  calc
    typeOf y v ≤ ∑ w : V, typeOf y w :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
    _ = n := sum_typeOf y

lemma typeOf_comp_perm {V : Type*} [DecidableEq V] {n : ℕ} (y : Fin n → V)
    (σ : Equiv.Perm (Fin n)) (v : V) : typeOf (y ∘ σ) v = typeOf y v := by
  rw [typeOf_def, typeOf_def]
  refine Finset.card_bij (fun j _ ↦ σ j) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ σ.injective h)
    (fun k hk ↦ ⟨σ.symm k, ?_, σ.apply_symm_apply k⟩)
  · simpa using hj
  · simpa using hk

/-- The empirical type class of vectors `y : Fin n → V` having histogram `s : V → ℕ`. -/
def empType {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ) (s : V → ℕ) :
    Finset (Fin n → V) :=
  Finset.univ.filter fun y : Fin n → V ↦ ∀ v : V, typeOf y v = s v

lemma empType_def {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ) (s : V → ℕ) :
    empType n s = Finset.univ.filter fun y : Fin n → V ↦ ∀ v : V, typeOf y v = s v := by
  rfl

@[simp]
lemma mem_empType_iff {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} {s : V → ℕ}
    {y : Fin n → V} : y ∈ empType n s ↔ ∀ v : V, typeOf y v = s v := by
  simp [empType_def]

lemma empType_comp_perm_mem {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} {s : V → ℕ}
    {y : Fin n → V} (hy : y ∈ empType n s) (σ : Equiv.Perm (Fin n)) :
    y ∘ σ ∈ empType n s := by
  rw [mem_empType_iff] at hy ⊢
  intro v
  rw [typeOf_comp_perm, hy v]

lemma exists_perm_comp_eq_of_mem_empType {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {s : V → ℕ} {y y₀ : Fin n → V} (hy : y ∈ empType n s) (hy₀ : y₀ ∈ empType n s) :
    ∃ σ : Equiv.Perm (Fin n), y ∘ σ = y₀ := by
  rw [mem_empType_iff] at hy hy₀
  have hcard : ∀ v : V,
      Fintype.card {j : Fin n // y₀ j = v} = Fintype.card {j : Fin n // y j = v} := fun v ↦ by
    simp only [Fintype.card_subtype]
    exact (hy₀ v).trans (hy v).symm
  let e : ∀ v : V, {j : Fin n // y₀ j = v} ≃ {j : Fin n // y j = v} :=
    fun v ↦ Fintype.equivOfCardEq (hcard v)
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sigmaFiberEquiv y₀).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv y))
  refine ⟨σ, funext fun j ↦ ?_⟩
  have hσ : σ j = (e (y₀ j) ⟨j, rfl⟩).1 := rfl
  rw [Function.comp_apply, hσ]
  exact (e (y₀ j) ⟨j, rfl⟩).2

private lemma card_perm_stabilizer_empType {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {s : V → ℕ} {y₀ : Fin n → V} (hy₀ : y₀ ∈ empType n s) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ y₀ ∘ σ = y₀).card =
      ∏ v : V, (s v)! := by
  rw [mem_empType_iff] at hy₀
  let F : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ y₀ ∘ σ = y₀
  let G := ∀ v : V, Equiv.Perm {j : Fin n // y₀ j = v}
  have eFG : F ≃ G :=
    { toFun := fun σ v ↦
        { toFun := fun j ↦ ⟨σ.1 j.1, by
            have h := congr_fun (Finset.mem_filter.mp σ.2).2 j.1
            exact h.trans j.2⟩
          invFun := fun j ↦ ⟨σ.1.symm j.1, by
            have h := congr_fun (Finset.mem_filter.mp σ.2).2 (σ.1.symm j.1)
            dsimp only [Function.comp_apply] at h
            rw [σ.1.apply_symm_apply] at h
            exact h.symm.trans j.2⟩
          left_inv := fun j ↦ Subtype.ext (σ.1.symm_apply_apply j.1)
          right_inv := fun j ↦ Subtype.ext (σ.1.apply_symm_apply j.1) }
      invFun := fun π ↦
        ⟨(Equiv.sigmaFiberEquiv y₀).symm.trans
            ((Equiv.sigmaCongrRight π).trans (Equiv.sigmaFiberEquiv y₀)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j ↦
            (π (y₀ j) ⟨j, rfl⟩).2⟩⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ by
        ext j
        rfl
      right_inv := fun π ↦ by
        ext v ⟨j, hj⟩
        subst hj
        rfl }
  have hcardF : F.card = Fintype.card G := by
    rw [← Fintype.card_coe F]
    exact Fintype.card_congr eFG
  rw [hcardF, Fintype.card_pi]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Fintype.card_perm, Fintype.card_subtype]
  exact congrArg Nat.factorial (hy₀ v)

/-- Factorial formula for the cardinality of any nonempty empirical type class:
`#(empType n s) * ∏ v, (s v)! = n!`. -/
theorem card_empType_mul_prod_factorial {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {s : V → ℕ} {y₀ : Fin n → V} (hy₀ : y₀ ∈ empType n s) :
    (empType n s).card * ∏ v : V, (s v)! = n ! := by
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
      ∑ y ∈ empType n s, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ y₀ ∘ σ = y).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := fun σ : Equiv.Perm (Fin n) ↦ y₀ ∘ σ) (t := empType n s)
      (fun σ _ ↦ empType_comp_perm_mem hy₀ σ)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.card_eq_sum_ones]
  have hfib : ∀ y ∈ empType n s,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ y₀ ∘ σ = y).card =
        ∏ v : V, (s v)! := fun y hy ↦ by
    obtain ⟨τ, hτ⟩ := exists_perm_comp_eq_of_mem_empType hy₀ hy
    rw [← card_perm_stabilizer_empType hy₀]
    refine Finset.card_bij (fun σ _ ↦ σ * τ.symm) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, funext fun j ↦ ?_⟩
      calc
        y₀ (σ (τ.symm j)) = y (τ.symm j) := congr_fun hσ.2 (τ.symm j)
        _ = y₀ (τ (τ.symm j)) := (congr_fun hτ (τ.symm j)).symm
        _ = y₀ j := by rw [τ.apply_symm_apply]
    · intro σ₁ _ σ₂ _ h
      exact mul_right_cancel h
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      refine ⟨σ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j ↦ ?_⟩,
        mul_inv_cancel_right σ τ⟩
      calc
        y₀ (σ (τ j)) = y₀ (τ j) := congr_fun hσ.2 (τ j)
        _ = y j := congr_fun hτ j
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hpart
  rw [hpart, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

private lemma real_pow_div_factorial_le (a b : ℕ) :
    (a : ℝ) ^ b / (b ! : ℝ) ≤ (a : ℝ) ^ a / (a ! : ℝ) := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb; simp
    · simp [zero_pow hb]
  · let f : ℕ → ℝ := fun k ↦ (a : ℝ) ^ k / (k ! : ℝ)
    have hstep_up : ∀ k, k < a → f k ≤ f (k + 1) := fun k hk ↦ by
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hratio : (1 : ℝ) ≤ (a : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        rw [one_le_div hkpos]
        exact_mod_cast hk
      have hfnn : 0 ≤ f k := by positivity
      dsimp only [f]
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      calc
        (a : ℝ) ^ k / (k ! : ℝ) = (a : ℝ) ^ k / (k ! : ℝ) * 1 := (mul_one _).symm
        _ ≤ (a : ℝ) ^ k / (k ! : ℝ) * ((a : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio hfnn
        _ = (a : ℝ) ^ k * (a : ℝ) / (((k + 1 : ℕ) : ℝ) * (k ! : ℝ)) := by ring
    have hstep_down : ∀ k, a ≤ k → f (k + 1) ≤ f k := fun k hk ↦ by
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hratio : (a : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hkpos]
        exact_mod_cast Nat.le_succ_of_le hk
      have hfnn : 0 ≤ f k := by positivity
      dsimp only [f]
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      calc
        (a : ℝ) ^ k * (a : ℝ) / (((k + 1 : ℕ) : ℝ) * (k ! : ℝ))
          = (a : ℝ) ^ k / (k ! : ℝ) * ((a : ℝ) / ((k + 1 : ℕ) : ℝ)) := by ring
        _ ≤ (a : ℝ) ^ k / (k ! : ℝ) * 1 := mul_le_mul_of_nonneg_left hratio hfnn
        _ = (a : ℝ) ^ k / (k ! : ℝ) := mul_one _
    rcases le_total b a with hba | hab
    · have hle : ∀ d k, k + d ≤ a → f k ≤ f (k + d) := fun d ↦ by
        induction d with
        | zero => intro k _; simp
        | succ d ih =>
          intro k hkd
          calc
            f k ≤ f (k + 1) := hstep_up k (by omega)
            _ ≤ f ((k + 1) + d) := ih (k + 1) (by omega)
            _ = f (k + (d + 1)) := by rw [Nat.add_assoc, Nat.add_comm 1 d]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hba
      have hle' := hle d b (by omega)
      rwa [← hd] at hle'
    · induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => exact (hstep_down k hk).trans ih

/-- Method-of-types exponential lower bound on an empirical type class:
`2 ^ (n * H_2(Q)) / (n + 1) ^ |V| ≤ #(empType n s)`. -/
theorem card_empType_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (hn : 1 ≤ n) {s : V → ℕ} (hs_sum : ∑ v : V, s v = n)
    {y₀ : Fin n → V} (hy₀ : y₀ ∈ empType n s) :
    (2 : ℝ) ^ ((n : ℝ) * InformationTheory.pmfEntropyBase 2 (empiricalPMF hn s hs_sum)) /
        (n + 1 : ℝ) ^ Fintype.card V ≤ ((empType n s).card : ℝ) := by
  let Q : PMF V := empiricalPMF hn s hs_sum
  let q : V → ℝ := fun v ↦ (Q v).toReal
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq_eq : ∀ v : V, q v = (s v : ℝ) / (n : ℝ) := fun v ↦ toReal_empiricalPMF_apply hn s hs_sum v
  have hq_nn : ∀ v : V, 0 ≤ q v := fun _ ↦ ENNReal.toReal_nonneg
  have hq_sum : ∑ v : V, q v = 1 := by
    simp_rw [hq_eq, ← Finset.sum_div, ← Nat.cast_sum, hs_sum, div_self hn_pos.ne']
  have hprod_ent : ∏ v : V, (q v) ^ (s v) =
      (2 : ℝ) ^ (-(n : ℝ) * InformationTheory.pmfEntropyBase 2 Q) := by
    have hfac : ∀ v : V, (q v) ^ (s v) = Real.exp ((s v : ℝ) * Real.log (q v)) := fun v ↦ by
      by_cases hsv : s v = 0
      · simp [hsv]
      · have hqv_pos : 0 < q v := by
          rw [hq_eq]
          exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsv)) hn_pos
        rw [← Real.log_pow, Real.exp_log (pow_pos hqv_pos _)]
    simp_rw [hfac, ← Real.exp_sum]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    rw [InformationTheory.pmfEntropyBase_def]
    have hlog2_ne : Real.log ((2 : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hmul_log : Real.log 2 * (-(n : ℝ) *
        ((∑ v : V, Real.negMulLog (q v)) / Real.log ((2 : ℕ) : ℝ))) =
        -(n : ℝ) * ∑ v : V, Real.negMulLog (q v) := by
      have h2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
      rw [h2]
      field_simp [hlog2_ne]
    rw [hmul_log, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Real.negMulLog_def, hq_eq]
    field_simp [hn_pos.ne']
  let typeFin (y : Fin n → V) : V → Fin (n + 1) :=
    fun v ↦ ⟨typeOf y v, Nat.lt_succ_of_le (typeOf_le y v)⟩
  have hsum_one : (1 : ℝ) = ∑ s' : V → Fin (n + 1),
      ((empType n fun v ↦ (s' v : ℕ)).card : ℝ) * ∏ v : V, (q v) ^ (s' v : ℕ) := by
    calc
      (1 : ℝ) = (∑ v : V, q v) ^ n := by rw [hq_sum, one_pow]
      _ = ∑ y : Fin n → V, ∏ j : Fin n, q (y j) := Fintype.sum_pow q n
      _ = ∑ y : Fin n → V, ∏ v : V, (q v) ^ (typeOf y v) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← Finset.prod_fiberwise_of_maps_to' (g := y) (t := (Finset.univ : Finset V))
          (fun _ _ ↦ Finset.mem_univ _) q]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [Finset.prod_const, typeOf_def]
      _ = ∑ s' : V → Fin (n + 1),
          ∑ y ∈ Finset.univ.filter (fun y : Fin n → V ↦ typeFin y = s'),
            ∏ v : V, (q v) ^ (typeOf y v) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := typeFin) (fun _ _ ↦ Finset.mem_univ _)]
      _ = ∑ s' : V → Fin (n + 1),
          ((empType n fun v ↦ (s' v : ℕ)).card : ℝ) * ∏ v : V, (q v) ^ (s' v : ℕ) := by
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        have hfilt : Finset.univ.filter (fun y : Fin n → V ↦ typeFin y = s') =
            empType n fun v ↦ (s' v : ℕ) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_empType_iff,
            funext_iff, Fin.ext_iff, typeFin]
        rw [hfilt]
        have hterm : ∑ y ∈ empType n fun v ↦ (s' v : ℕ), ∏ v : V, (q v) ^ (typeOf y v) =
            ∑ _y ∈ empType n fun v ↦ (s' v : ℕ), ∏ v : V, (q v) ^ (s' v : ℕ) := by
          refine Finset.sum_congr rfl fun y hy ↦ Finset.prod_congr rfl fun v _ ↦ ?_
          rw [mem_empType_iff.mp hy v]
        rw [hterm, Finset.sum_const, nsmul_eq_mul]
  have hterm_le : ∀ s' : V → Fin (n + 1),
      ((empType n fun v ↦ (s' v : ℕ)).card : ℝ) * ∏ v : V, (q v) ^ (s' v : ℕ) ≤
        ((empType n s).card : ℝ) * ∏ v : V, (q v) ^ (s v) := fun s' ↦ by
    let sNat : V → ℕ := fun v ↦ (s' v : ℕ)
    rcases (empType n sNat).eq_empty_or_nonempty with hemp | ⟨y', hy'⟩
    · rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun v _ ↦ pow_nonneg (hq_nn v) _)
    · have hsNat_sum : ∑ v : V, sNat v = n := by
        calc
          ∑ v : V, sNat v = ∑ v : V, typeOf y' v :=
            Finset.sum_congr rfl fun v _ ↦ (mem_empType_iff.mp hy' v).symm
          _ = n := sum_typeOf y'
      have hc1 : ((empType n sNat).card : ℝ) * ∏ v : V, ((sNat v)! : ℝ) = (n ! : ℝ) := by
        exact_mod_cast card_empType_mul_prod_factorial hy'
      have hc0 : ((empType n s).card : ℝ) * ∏ v : V, ((s v)! : ℝ) = (n ! : ℝ) := by
        exact_mod_cast card_empType_mul_prod_factorial hy₀
      have hfac_pos : ∀ f : V → ℕ, 0 < ∏ v : V, ((f v)! : ℝ) := fun f ↦
        Finset.prod_pos fun v _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos hn_pos n
      have hratio : ∏ v : V, (q v) ^ (sNat v) / ((sNat v)! : ℝ) ≤
          ∏ v : V, (q v) ^ (s v) / ((s v)! : ℝ) := by
        have hLHS : ∏ v : V, (q v) ^ (sNat v) / ((sNat v)! : ℝ) =
            (∏ v : V, (s v : ℝ) ^ (sNat v) / ((sNat v)! : ℝ)) / (n : ℝ) ^ n := by
          have hpt : ∀ v : V, (q v) ^ (sNat v) / ((sNat v)! : ℝ) =
              ((s v : ℝ) ^ (sNat v) / ((sNat v)! : ℝ)) / (n : ℝ) ^ (sNat v) := fun v ↦ by
            rw [hq_eq, div_pow]; ring
          simp_rw [hpt, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hsNat_sum]
        have hRHS : ∏ v : V, (q v) ^ (s v) / ((s v)! : ℝ) =
            (∏ v : V, (s v : ℝ) ^ (s v) / ((s v)! : ℝ)) / (n : ℝ) ^ n := by
          have hpt : ∀ v : V, (q v) ^ (s v) / ((s v)! : ℝ) =
              ((s v : ℝ) ^ (s v) / ((s v)! : ℝ)) / (n : ℝ) ^ (s v) := fun v ↦ by
            rw [hq_eq, div_pow]; ring
          simp_rw [hpt, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hs_sum]
        rw [hLHS, hRHS]
        refine div_le_div_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
          fun v _ ↦ real_pow_div_factorial_le (s v) (sNat v)) hn_pow_pos.le
      have hmul := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg (n !))
      have hLHS_eq : (n ! : ℝ) * ∏ v : V, (q v) ^ (sNat v) / ((sNat v)! : ℝ) =
          ((empType n sNat).card : ℝ) * ∏ v : V, (q v) ^ (sNat v) := by
        rw [← hc1, mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        have hfpos : ((sNat v)! : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
        field_simp [hfpos]
      have hRHS_eq : (n ! : ℝ) * ∏ v : V, (q v) ^ (s v) / ((s v)! : ℝ) =
          ((empType n s).card : ℝ) * ∏ v : V, (q v) ^ (s v) := by
        rw [← hc0, mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        have hfpos : ((s v)! : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
        field_simp [hfpos]
      rwa [hLHS_eq, hRHS_eq] at hmul
  have hsum_le : (1 : ℝ) ≤ ((n + 1 : ℝ) ^ Fintype.card V) * (((empType n s).card : ℝ) *
      (2 : ℝ) ^ (-(n : ℝ) * InformationTheory.pmfEntropyBase 2 Q)) := by
    calc
      (1 : ℝ) = ∑ s' : V → Fin (n + 1),
          ((empType n fun v ↦ (s' v : ℕ)).card : ℝ) * ∏ v : V, (q v) ^ (s' v : ℕ) := hsum_one
      _ ≤ ∑ _s' : V → Fin (n + 1), ((empType n s).card : ℝ) * ∏ v : V, (q v) ^ (s v) :=
        Finset.sum_le_sum fun s' _ ↦ hterm_le s'
      _ = ((n + 1 : ℝ) ^ Fintype.card V) *
          (((empType n s).card : ℝ) *
            (2 : ℝ) ^ (-(n : ℝ) * InformationTheory.pmfEntropyBase 2 Q)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
          hprod_ent]
        push_cast
        rfl
  have hden_pos : (0 : ℝ) < (n + 1 : ℝ) ^ Fintype.card V := by positivity
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * InformationTheory.pmfEntropyBase 2 Q) :=
    by positivity
  rw [div_le_iff₀ hden_pos]
  calc
    (2 : ℝ) ^ ((n : ℝ) * InformationTheory.pmfEntropyBase 2 Q)
      = (2 : ℝ) ^ ((n : ℝ) * InformationTheory.pmfEntropyBase 2 Q) * 1 := (mul_one _).symm
    _ ≤ (2 : ℝ) ^ ((n : ℝ) * InformationTheory.pmfEntropyBase 2 Q) *
        (((n + 1 : ℝ) ^ Fintype.card V) * (((empType n s).card : ℝ) *
          (2 : ℝ) ^ (-(n : ℝ) * InformationTheory.pmfEntropyBase 2 Q))) :=
      mul_le_mul_of_nonneg_left hsum_le hpow_pos.le
    _ = ((empType n s).card : ℝ) * (n + 1 : ℝ) ^ Fintype.card V *
        ((2 : ℝ) ^ ((n : ℝ) * InformationTheory.pmfEntropyBase 2 Q) *
          (2 : ℝ) ^ (-(n : ℝ) * InformationTheory.pmfEntropyBase 2 Q)) := by ring
    _ = ((empType n s).card : ℝ) * (n + 1 : ℝ) ^ Fintype.card V := by
      rw [← Real.rpow_add (by norm_num), neg_mul, add_neg_cancel, Real.rpow_zero, mul_one]

/-! ### Joint empirical support sets and fiber regularity -/

/-- Joint empirical type set `T_* ⊆ (Fin 3 → Fin n → V)` of matrices whose rows belong to the
marginal type classes `empType n (marginalCount t i)` and whose columns belong to `Φ`. -/
noncomputable def jointTypeSet {V : Type*} [Fintype V] [DecidableEq V]
    (Φ : Set (Fin 3 → V)) (n : ℕ) (t : (Fin 3 → V) → ℕ) : Finset (Fin 3 → Fin n → V) :=
  by classical
    exact (Fintype.piFinset fun i : Fin 3 ↦ empType n (marginalCount t i)).filter
      fun x ↦ ∀ j : Fin n, (fun i ↦ x i j) ∈ Φ

lemma jointTypeSet_def {V : Type*} [Fintype V] [DecidableEq V]
    (Φ : Set (Fin 3 → V)) (n : ℕ) (t : (Fin 3 → V) → ℕ) :
    jointTypeSet Φ n t = by classical
      exact (Fintype.piFinset fun i : Fin 3 ↦ empType n (marginalCount t i)).filter
        fun x ↦ ∀ j : Fin n, (fun i ↦ x i j) ∈ Φ := by
  rfl

@[simp]
lemma mem_jointTypeSet_iff {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : Set (Fin 3 → V)} {n : ℕ} {t : (Fin 3 → V) → ℕ} {x : Fin 3 → Fin n → V} :
    x ∈ jointTypeSet Φ n t ↔
      (∀ i : Fin 3, x i ∈ empType n (marginalCount t i)) ∧ x ∈ supportPow Φ n := by
  classical
  simp [jointTypeSet_def, mem_supportPow_iff]

lemma jointTypeSet_subset_supportPow {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : Set (Fin 3 → V)} {n : ℕ} {t : (Fin 3 → V) → ℕ} :
    (jointTypeSet Φ n t : Set (Fin 3 → Fin n → V)) ⊆ supportPow Φ n := fun _ hx ↦
  (mem_jointTypeSet_iff.mp hx).2

private lemma list_countP_eq_card_filter {α : Type*} (p : α → Bool) (L : List α) :
    L.countP p = (Finset.univ.filter fun j : Fin L.length ↦ p L[j.1] = true).card := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.countP_cons, ih, Finset.card_filter, List.length_cons, Fin.sum_univ_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ, add_comm]
    rfl

private lemma list_countP_flatMap {α β : Type*} (f : α → List β) (p : β → Bool) (l : List α) :
    (l.flatMap f).countP p = (l.map fun a ↦ (f a).countP p).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.countP_append, ih]

private lemma list_sum_map_toList {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.sum_eq_multiset_sum]

/-- Nonemptiness of `jointTypeSet Φ n t` when `t` is supported on `Φ` and sums to `n`. -/
theorem jointTypeSet_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : Set (Fin 3 → V)} {n : ℕ} {t : (Fin 3 → V) → ℕ}
    (ht_supp : ∀ e, t e ≠ 0 → e ∈ Φ) (ht_sum : ∑ e : Fin 3 → V, t e = n) :
    (jointTypeSet Φ n t).Nonempty := by
  classical
  let L : List (Fin 3 → V) :=
    (Finset.univ : Finset (Fin 3 → V)).toList.flatMap fun e ↦ List.replicate (t e) e
  have hlen : L.length = n := by
    calc
      L.length = ((Finset.univ : Finset (Fin 3 → V)).toList.map fun e ↦ t e).sum := by
        simp [L, List.length_flatMap]
      _ = ∑ e : Fin 3 → V, t e := list_sum_map_toList _ t
      _ = n := ht_sum
  let x₀ : Fin 3 → Fin n → V := fun i j ↦ (L[j.1]'(hlen ▸ j.2)) i
  refine ⟨x₀, mem_jointTypeSet_iff.mpr ⟨fun i ↦ mem_empType_iff.mpr fun v ↦ ?_,
    mem_supportPow_iff.mpr fun j ↦ ?_⟩⟩
  · have hcast : (Finset.univ.filter fun j : Fin n ↦ x₀ i j = v).card =
        (Finset.univ.filter fun j : Fin L.length ↦ decide (L[j.1] i = v) = true).card := by
      refine Finset.card_bij (fun j _ ↦ Fin.cast hlen.symm j) (fun j hj ↦ ?_)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) (fun k hk ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj ⊢
        exact hj
      · refine ⟨Fin.cast hlen k, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hk ⊢
        exact hk
    rw [typeOf_def, hcast, ← list_countP_eq_card_filter (fun a ↦ decide (a i = v)) L,
      list_countP_flatMap]
    have hmap : (Finset.univ : Finset (Fin 3 → V)).toList.map
        (fun e ↦ (List.replicate (t e) e).countP (fun a ↦ decide (a i = v))) =
        (Finset.univ : Finset (Fin 3 → V)).toList.map
          (fun e ↦ if e i = v then t e else 0) := by
      refine List.map_congr_left fun e _ ↦ ?_
      simp only [List.countP_replicate, decide_eq_true_eq]
    rw [hmap, list_sum_map_toList, marginalCount_def, ← Finset.sum_filter]
  · have hmem : L[j.1]'(hlen ▸ j.2) ∈ L := List.getElem_mem _
    obtain ⟨e, _, he_rep⟩ := List.mem_flatMap.mp hmem
    obtain ⟨hne, heq⟩ := List.mem_replicate.mp he_rep
    have hx_eq : (fun i ↦ x₀ i j) = e := funext fun i ↦ congr_fun heq i
    rw [hx_eq]
    exact ht_supp e hne

private lemma jointTypeSet_comp_perm_mem {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : Set (Fin 3 → V)} {n : ℕ} {t : (Fin 3 → V) → ℕ} {x : Fin 3 → Fin n → V}
    (hx : x ∈ jointTypeSet Φ n t) (σ : Equiv.Perm (Fin n)) :
    (fun i j ↦ x i (σ j)) ∈ jointTypeSet Φ n t := by
  rw [mem_jointTypeSet_iff] at hx ⊢
  refine ⟨fun i ↦ empType_comp_perm_mem (hx.1 i) σ, mem_supportPow_iff.mpr fun j ↦ ?_⟩
  exact (mem_supportPow_iff.mp hx.2) (σ j)

/-- Exact fiber regularity of `jointTypeSet`: for every `i : Fin 3` and any two `y₁, y₂` in the
`i`-th marginal type class, the corresponding fibers in `jointTypeSet` have equal cardinality. -/
theorem card_jointTypeSet_filter_eq {V : Type*} [Fintype V] [DecidableEq V]
    (Φ : Set (Fin 3 → V)) (n : ℕ) (t : (Fin 3 → V) → ℕ) (i : Fin 3)
    {y₁ y₂ : Fin n → V} (hy₁ : y₁ ∈ empType n (marginalCount t i))
    (hy₂ : y₂ ∈ empType n (marginalCount t i)) :
    ((jointTypeSet Φ n t).filter fun x ↦ x i = y₁).card =
      ((jointTypeSet Φ n t).filter fun x ↦ x i = y₂).card := by
  obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_mem_empType hy₁ hy₂
  refine Finset.card_bij (fun x _ r j ↦ x r (σ j)) (fun x hx ↦ ?_) ?_ ?_
  · rw [Finset.mem_filter] at hx ⊢
    refine ⟨jointTypeSet_comp_perm_mem hx.1 σ, funext fun j ↦ ?_⟩
    calc
      x i (σ j) = y₁ (σ j) := congr_fun hx.2 (σ j)
      _ = y₂ j := congr_fun hσ j
  · intro x₁ _ x₂ _ h
    ext r j
    simpa using congr_fun (congr_fun h r) (σ.symm j)
  · intro x' hx'
    rw [Finset.mem_filter] at hx'
    refine ⟨fun r j ↦ x' r (σ.symm j),
      Finset.mem_filter.mpr ⟨jointTypeSet_comp_perm_mem hx'.1 σ.symm, funext fun j ↦ ?_⟩, ?_⟩
    · calc
        x' i (σ.symm j) = y₂ (σ.symm j) := congr_fun hx'.2 (σ.symm j)
        _ = y₁ (σ (σ.symm j)) := (congr_fun hσ (σ.symm j)).symm
        _ = y₁ j := by rw [σ.apply_symm_apply]
    · ext r j; simp

theorem card_empType_mul_fiber_eq_card_jointTypeSet {V : Type*} [Fintype V] [DecidableEq V]
    (Φ : Set (Fin 3 → V)) (n : ℕ) (t : (Fin 3 → V) → ℕ) (i : Fin 3)
    {y₀ : Fin n → V} (hy₀ : y₀ ∈ empType n (marginalCount t i)) :
    (empType n (marginalCount t i)).card *
        ((jointTypeSet Φ n t).filter fun x ↦ x i = y₀).card =
      (jointTypeSet Φ n t).card := by
  have hpart : (jointTypeSet Φ n t).card =
      ∑ y ∈ empType n (marginalCount t i),
        ((jointTypeSet Φ n t).filter fun x ↦ x i = y).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := fun x : Fin 3 → Fin n → V ↦ x i)
      (t := empType n (marginalCount t i))
      (fun x hx ↦ (mem_jointTypeSet_iff.mp hx).1 i)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.card_eq_sum_ones]
  have hconst : ∑ y ∈ empType n (marginalCount t i),
      ((jointTypeSet Φ n t).filter fun x ↦ x i = y).card =
      (empType n (marginalCount t i)).card *
        ((jointTypeSet Φ n t).filter fun x ↦ x i = y₀).card := by
    rw [Finset.sum_congr rfl fun y hy ↦ card_jointTypeSet_filter_eq Φ n t i hy hy₀,
      Finset.sum_const, smul_eq_mul]
  exact hconst.symm.trans hpart.symm

theorem card_empType_dvd_card_jointTypeSet {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : Set (Fin 3 → V)} {n : ℕ} {t : (Fin 3 → V) → ℕ}
    (hne : (jointTypeSet Φ n t).Nonempty) (i : Fin 3) :
    (empType n (marginalCount t i)).card ∣ (jointTypeSet Φ n t).card := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact ⟨((jointTypeSet Φ n t).filter fun x ↦ x i = x₀ i).card,
    (card_empType_mul_fiber_eq_card_jointTypeSet Φ n t i
      ((mem_jointTypeSet_iff.mp hx₀).1 i)).symm⟩

/-- Minimum marginal type-class size `\min_{i \in Fin 3} M_i`. -/
def minMarginalCard {V : Type*} [Fintype V] [DecidableEq V]
    (n : ℕ) (t : (Fin 3 → V) → ℕ) : ℕ :=
  Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ fun i : Fin 3 ↦
    (empType n (marginalCount t i)).card

lemma minMarginalCard_def {V : Type*} [Fintype V] [DecidableEq V]
    (n : ℕ) (t : (Fin 3 → V) → ℕ) :
    minMarginalCard n t = Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ fun i : Fin 3 ↦
      (empType n (marginalCount t i)).card := by
  rfl

lemma minMarginalCard_le {V : Type*} [Fintype V] [DecidableEq V]
    (n : ℕ) (t : (Fin 3 → V) → ℕ) (i : Fin 3) :
    minMarginalCard n t ≤ (empType n (marginalCount t i)).card :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma exists_minMarginalCard_eq {V : Type*} [Fintype V] [DecidableEq V]
    (n : ℕ) (t : (Fin 3 → V) → ℕ) :
    ∃ i : Fin 3, minMarginalCard n t = (empType n (marginalCount t i)).card := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨(0 : Fin 3), Finset.mem_univ _⟩
    fun i : Fin 3 ↦ (empType n (marginalCount t i)).card
  exact ⟨i, hi⟩

lemma one_le_minMarginalCard {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : Set (Fin 3 → V)} {n : ℕ} {t : (Fin 3 → V) → ℕ}
    (hne : (jointTypeSet Φ n t).Nonempty) : 1 ≤ minMarginalCard n t := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨i, hi⟩ := exists_minMarginalCard_eq n t
  rw [hi]
  exact Finset.card_pos.mpr ⟨x₀ i, (mem_jointTypeSet_iff.mp hx₀).1 i⟩

lemma minMarginalCard_dvd_card_jointTypeSet {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : Set (Fin 3 → V)} {n : ℕ} {t : (Fin 3 → V) → ℕ}
    (hne : (jointTypeSet Φ n t).Nonempty) :
    minMarginalCard n t ∣ (jointTypeSet Φ n t).card := by
  obtain ⟨i, hi⟩ := exists_minMarginalCard_eq n t
  rw [hi]
  exact card_empType_dvd_card_jointTypeSet hne i

lemma minMarginalCard_le_card_jointTypeSet {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : Set (Fin 3 → V)} {n : ℕ} {t : (Fin 3 → V) → ℕ}
    (hne : (jointTypeSet Φ n t).Nonempty) :
    minMarginalCard n t ≤ (jointTypeSet Φ n t).card :=
  Nat.le_of_dvd (Finset.card_pos.mpr hne) (minMarginalCard_dvd_card_jointTypeSet hne)

theorem card_jointTypeSet_filter_le_div_min {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : Set (Fin 3 → V)} {n : ℕ} {t : (Fin 3 → V) → ℕ}
    (hne : (jointTypeSet Φ n t).Nonempty) (i : Fin 3) (y : Fin n → V) :
    ((jointTypeSet Φ n t).filter fun x ↦ x i = y).card ≤
      (jointTypeSet Φ n t).card / minMarginalCard n t := by
  by_cases hy : y ∈ empType n (marginalCount t i)
  · have hmul := card_empType_mul_fiber_eq_card_jointTypeSet Φ n t i hy
    have hMpos : 0 < (empType n (marginalCount t i)).card := Finset.card_pos.mpr ⟨y, hy⟩
    have hdiv : ((jointTypeSet Φ n t).filter fun x ↦ x i = y).card =
        (jointTypeSet Φ n t).card / (empType n (marginalCount t i)).card := by
      rw [← hmul, Nat.mul_div_cancel_left _ hMpos]
    rw [hdiv]
    exact Nat.div_le_div_left (minMarginalCard_le n t i) (one_le_minMarginalCard hne)
  · have hemp : (jointTypeSet Φ n t).filter (fun x ↦ x i = y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx heq
      exact hy (heq ▸ (mem_jointTypeSet_iff.mp hx).1 i)
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

/-! ### Bounded integer vectors and `ZMod p` subspace bounds -/

/-- Injectivity of `ℤ → ZMod p` on `[-2U, 2U]` when `4 * U < p`. -/
theorem int_eq_of_natAbs_le_of_zmod_eq {p U : ℕ} (hp : 4 * U < p) {a b : ℤ}
    (ha : a.natAbs ≤ 2 * U) (hb : b.natAbs ≤ 2 * U) (heq : (a : ZMod p) = (b : ZMod p)) :
    a = b := by
  have hzero : ((a - b : ℤ) : ZMod p) = 0 := by simp [heq]
  have hdvd : (p : ℤ) ∣ a - b := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) p).mp hzero
  have hdvd_nat : p ∣ (a - b).natAbs := Int.natCast_dvd.mp hdvd
  by_contra hne
  have hpos : 0 < (a - b).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hle : p ≤ (a - b).natAbs := Nat.le_of_dvd hpos hdvd_nat
  have htri : (a - b).natAbs ≤ a.natAbs + b.natAbs := by
    simpa [sub_eq_add_neg] using Int.natAbs_add_le a (-b)
  omega

theorem vec_eq_of_natAbs_le_of_zmod_eq {p U n : ℕ} (hp : 4 * U < p) {v w : Fin n → ℤ}
    (hv : ∀ j, (v j).natAbs ≤ 2 * U) (hw : ∀ j, (w j).natAbs ≤ 2 * U)
    (heq : (fun j ↦ (v j : ZMod p)) = fun j ↦ (w j : ZMod p)) : v = w :=
  funext fun j ↦ int_eq_of_natAbs_le_of_zmod_eq hp (hv j) (hw j) (congr_fun heq j)

private def boundedIntInterval (U : ℕ) : Finset ℤ :=
  Finset.Icc (-(2 * (U : ℤ))) (2 * (U : ℤ))

private lemma mem_boundedIntInterval_of_natAbs_le {U : ℕ} {z : ℤ} (hz : z.natAbs ≤ 2 * U) :
    z ∈ boundedIntInterval U := by
  rw [boundedIntInterval, Finset.mem_Icc]
  omega

private lemma card_boundedIntInterval (U : ℕ) : (boundedIntInterval U).card = 4 * U + 1 := by
  rw [boundedIntInterval, Int.card_Icc]
  omega

/-- Dimension-0 bounded integer vector bound over `ZMod p`. -/
theorem card_le_one_of_zmod_eq_zero {α : Type*} {p U n : ℕ} (hp : 4 * U < p)
    {S : Finset α} {f : α → Fin n → ℤ} (hf : Set.InjOn f S)
    (hbdd : ∀ a ∈ S, ∀ j, (f a j).natAbs ≤ 2 * U)
    (hzero : ∀ a ∈ S, (fun j ↦ (f a j : ZMod p)) = 0) : S.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  exact hf ha hb (vec_eq_of_natAbs_le_of_zmod_eq hp (hbdd a ha) (hbdd b hb)
    ((hzero a ha).trans (hzero b hb).symm))

/-- Dimension-1 bounded integer vector bound over `ZMod p`. -/
theorem card_le_of_zmod_mem_span_one {α : Type*} {p U n : ℕ} [Fact (Nat.Prime p)]
    (hp : 4 * U < p) {S : Finset α} {f : α → Fin n → ℤ} (hf : Set.InjOn f S)
    (hbdd : ∀ a ∈ S, ∀ j, (f a j).natAbs ≤ 2 * U) (r₁ : Fin n → ZMod p)
    (hspan : ∀ a ∈ S, ∃ c : ZMod p, (fun j ↦ (f a j : ZMod p)) = c • r₁) :
    S.card ≤ 4 * U + 1 := by
  classical
  by_cases hr₁ : r₁ = 0
  · subst hr₁
    refine (card_le_one_of_zmod_eq_zero hp hf hbdd fun a ha ↦ ?_).trans (by omega)
    obtain ⟨c, hc⟩ := hspan a ha
    simpa using hc
  · obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp hr₁
    simp only [Pi.zero_apply] at hj₁
    have hinj : Set.InjOn (fun a ↦ f a j₁) S := fun a ha b hb heq ↦ by
      obtain ⟨ca, hca⟩ := hspan a ha
      obtain ⟨cb, hcb⟩ := hspan b hb
      have heq_z : (f a j₁ : ZMod p) = (f b j₁ : ZMod p) := congrArg (Int.cast : ℤ → ZMod p) heq
      have hmod : ca * r₁ j₁ = cb * r₁ j₁ := by
        have ha1 := congr_fun hca j₁
        have hb1 := congr_fun hcb j₁
        simp only [Pi.smul_apply, smul_eq_mul] at ha1 hb1
        rw [← ha1, ← hb1, heq_z]
      have hc : ca = cb := mul_right_cancel₀ hj₁ hmod
      exact hf ha hb (vec_eq_of_natAbs_le_of_zmod_eq hp (hbdd a ha) (hbdd b hb)
        (hca.trans (hc ▸ hcb.symm)))
    rw [← Finset.card_image_of_injOn hinj]
    refine (Finset.card_le_card fun z hz ↦ ?_).trans (card_boundedIntInterval U).le
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact mem_boundedIntInterval_of_natAbs_le (hbdd a ha j₁)

/-- Dimension-2 bounded integer vector bound over `ZMod p`. -/
theorem card_le_of_zmod_mem_span_two {α : Type*} {p U n : ℕ} [Fact (Nat.Prime p)]
    (hp : 4 * U < p) {S : Finset α} {f : α → Fin n → ℤ} (hf : Set.InjOn f S)
    (hbdd : ∀ a ∈ S, ∀ j, (f a j).natAbs ≤ 2 * U) (r₁ r₂ : Fin n → ZMod p)
    (hspan : ∀ a ∈ S, ∃ c₁ c₂ : ZMod p, (fun j ↦ (f a j : ZMod p)) = c₁ • r₁ + c₂ • r₂) :
    S.card ≤ (4 * U + 1) ^ 2 := by
  classical
  by_cases hr₁ : r₁ = 0
  · subst hr₁
    refine (card_le_of_zmod_mem_span_one hp hf hbdd r₂ fun a ha ↦ ?_).trans ?_
    · obtain ⟨_, c₂, hc⟩ := hspan a ha
      exact ⟨c₂, by simpa using hc⟩
    · nlinarith
  · obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp hr₁
    simp only [Pi.zero_apply] at hj₁
    let α₂ : ZMod p := r₂ j₁ * (r₁ j₁)⁻¹
    let r'₂ : Fin n → ZMod p := r₂ - α₂ • r₁
    have hr'₂_j₁ : r'₂ j₁ = 0 := by
      simp [r'₂, α₂, mul_assoc, inv_mul_cancel₀ hj₁]
    have hspan' : ∀ a ∈ S, ∃ c'₁ c₂ : ZMod p, (fun j ↦ (f a j : ZMod p)) = c'₁ • r₁ + c₂ • r'₂ :=
      fun a ha ↦ by
        obtain ⟨c₁, c₂, hc⟩ := hspan a ha
        refine ⟨c₁ + c₂ * α₂, c₂, hc.trans ?_⟩
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, r'₂]
        ring
    by_cases hr'₂ : r'₂ = 0
    · refine (card_le_of_zmod_mem_span_one hp hf hbdd r₁ fun a ha ↦ ?_).trans ?_
      · obtain ⟨c'₁, _, hc⟩ := hspan' a ha
        exact ⟨c'₁, by simpa [hr'₂] using hc⟩
      · nlinarith
    · obtain ⟨j₂, hj₂⟩ := Function.ne_iff.mp hr'₂
      simp only [Pi.zero_apply] at hj₂
      have hinj : Set.InjOn (fun a ↦ (f a j₁, f a j₂)) S := fun a ha b hb heq ↦ by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
        dsimp only at h1 h2
        have h1_z : (f a j₁ : ZMod p) = (f b j₁ : ZMod p) := congrArg (Int.cast : ℤ → ZMod p) h1
        have h2_z : (f a j₂ : ZMod p) = (f b j₂ : ZMod p) := congrArg (Int.cast : ℤ → ZMod p) h2
        obtain ⟨ca₁, ca₂, hca⟩ := hspan' a ha
        obtain ⟨cb₁, cb₂, hcb⟩ := hspan' b hb
        have hmod1 : ca₁ * r₁ j₁ = cb₁ * r₁ j₁ := by
          have ha1 := congr_fun hca j₁
          have hb1 := congr_fun hcb j₁
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr'₂_j₁, mul_zero, add_zero]
            at ha1 hb1
          rw [← ha1, ← hb1, h1_z]
        have hc1 : ca₁ = cb₁ := mul_right_cancel₀ hj₁ hmod1
        have hmod2 : ca₂ * r'₂ j₂ = cb₂ * r'₂ j₂ := by
          have ha2 := congr_fun hca j₂
          have hb2 := congr_fun hcb j₂
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha2 hb2
          rw [hc1] at ha2
          have hsub : cb₁ * r₁ j₂ + ca₂ * r'₂ j₂ = cb₁ * r₁ j₂ + cb₂ * r'₂ j₂ := by
            rw [← ha2, ← hb2, h2_z]
          exact add_left_cancel hsub
        have hc2 : ca₂ = cb₂ := mul_right_cancel₀ hj₂ hmod2
        exact hf ha hb (vec_eq_of_natAbs_le_of_zmod_eq hp (hbdd a ha) (hbdd b hb)
          (hca.trans (hc1 ▸ hc2 ▸ hcb.symm)))
      rw [← Finset.card_image_of_injOn hinj]
      refine (Finset.card_le_card (t := boundedIntInterval U ×ˢ boundedIntInterval U)
          fun z hz ↦ ?_).trans ?_
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_product.mpr ⟨mem_boundedIntInterval_of_natAbs_le (hbdd a ha j₁),
          mem_boundedIntInterval_of_natAbs_le (hbdd a ha j₂)⟩
      · rw [Finset.card_product, card_boundedIntInterval, sq]

/-! ### Dot product and orthogonal subspace bounds in `Fin n → ZMod p` -/

/-- Dot product on `Fin n → ZMod p`. -/
def zmodDot {n p : ℕ} (w v : Fin n → ZMod p) : ZMod p :=
  ∑ j : Fin n, w j * v j

lemma zmodDot_def {n p : ℕ} (w v : Fin n → ZMod p) :
    zmodDot w v = ∑ j : Fin n, w j * v j := by
  rfl

lemma zmodDot_sub_left {n p : ℕ} (w₁ w₂ v : Fin n → ZMod p) :
    zmodDot (w₁ - w₂) v = zmodDot w₁ v - zmodDot w₂ v := by
  simp only [zmodDot_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma zmodDot_sub_right {n p : ℕ} (w v₁ v₂ : Fin n → ZMod p) :
    zmodDot w (v₁ - v₂) = zmodDot w v₁ - zmodDot w v₂ := by
  simp only [zmodDot_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma zmodDot_smul_right {n p : ℕ} (w : Fin n → ZMod p) (c : ZMod p) (v : Fin n → ZMod p) :
    zmodDot w (c • v) = c * zmodDot w v := by
  simp only [zmodDot_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma zmodDot_eq_zero_of_support_subset {n p : ℕ} [Fact (Nat.Prime p)]
    {d v : Fin n → ZMod p} (hd : zmodDot d v = 0) {j₀ : Fin n} (hv : v j₀ ≠ 0)
    (hvan : ∀ j : Fin n, j ≠ j₀ → d j = 0 ∨ v j = 0) : d j₀ = 0 := by
  have hsum : ∑ j : Fin n, d j * v j = d j₀ * v j₀ := by
    refine Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_)
      (fun h ↦ False.elim (h (Finset.mem_univ j₀)))
    rcases hvan j hj with hdj | hvj
    · rw [hdj, zero_mul]
    · rw [hvj, mul_zero]
  rw [← zmodDot_def, hd] at hsum
  exact mul_eq_zero.mp hsum.symm |>.resolve_right hv

private lemma card_filter_mul_pow_le_pow_of_injOn_compl {p n k : ℕ} [Fact (Nat.Prime p)]
    (S : Finset (Fin n)) (hS : S.card = k) {F : Finset (Fin n → ZMod p)}
    (huniq : ∀ w₁ ∈ F, ∀ w₂ ∈ F, (∀ j : Fin n, j ∉ S → (w₁ - w₂) j = 0) →
      ∀ j ∈ S, (w₁ - w₂) j = 0) : F.card * p ^ k ≤ p ^ n := by
  let R := {j : Fin n // j ∉ S}
  have hinj : Set.InjOn (fun (w : Fin n → ZMod p) (j : R) ↦ w j.1) F := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hout : ∀ j : Fin n, j ∉ S → (w₁ - w₂) j = 0 := fun j hj ↦
      sub_eq_zero.mpr (congr_fun heq ⟨j, hj⟩)
    have hin := huniq w₁ hw₁ w₂ hw₂ hout
    ext j
    by_cases hj : j ∈ S
    · exact sub_eq_zero.mp (hin j hj)
    · exact sub_eq_zero.mp (hout j hj)
  have hcardR : Fintype.card R = n - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS]
  have hkn : k ≤ n := by
    simpa [hS, Fintype.card_fin] using S.card_le_univ
  have hle : F.card ≤ p ^ (n - k) := by
    calc
      F.card = (F.image fun (w : Fin n → ZMod p) (j : R) ↦ w j.1).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (R → ZMod p) := Finset.card_le_univ _
      _ = p ^ (n - k) := by rw [Fintype.card_fun, ZMod.card, hcardR]
  calc
    F.card * p ^ k ≤ p ^ (n - k) * p ^ k := Nat.mul_le_mul_right (p ^ k) hle
    _ = p ^ n := by rw [← pow_add, Nat.sub_add_cancel hkn]

theorem card_filter_zmodDot_eq_zero_one_mul {p n : ℕ} [Fact (Nat.Prime p)]
    {v₁ : Fin n → ZMod p} (hv₁ : v₁ ≠ 0) :
    (Finset.univ.filter fun w : Fin n → ZMod p ↦ zmodDot w v₁ = 0).card * p ≤ p ^ n := by
  classical
  obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp hv₁
  simp only [Pi.zero_apply] at hj₁
  simpa only [pow_one] using card_filter_mul_pow_le_pow_of_injOn_compl
    {j₁} (Finset.card_singleton j₁) fun w₁ hw₁ w₂ hw₂ hout j hj ↦ by
      rw [Finset.mem_singleton] at hj
      subst hj
      have hd1 : zmodDot (w₁ - w₂) v₁ = 0 := by
        rw [zmodDot_sub_left, (Finset.mem_filter.mp hw₁).2, (Finset.mem_filter.mp hw₂).2, sub_self]
      exact zmodDot_eq_zero_of_support_subset hd1 hj₁ fun j' hj' ↦
        Or.inl (hout j' (by simpa using hj'))

theorem card_filter_zmodDot_eq_zero_two_mul {p n : ℕ} [Fact (Nat.Prime p)]
    {v₁ v₂ : Fin n → ZMod p} (hv₁ : v₁ ≠ 0) (hv₂ : ∀ c : ZMod p, v₂ ≠ c • v₁) :
    (Finset.univ.filter fun w : Fin n → ZMod p ↦ zmodDot w v₁ = 0 ∧ zmodDot w v₂ = 0).card *
        p ^ 2 ≤ p ^ n := by
  classical
  obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp hv₁
  simp only [Pi.zero_apply] at hj₁
  let α₂ : ZMod p := v₂ j₁ * (v₁ j₁)⁻¹
  let v'₂ : Fin n → ZMod p := v₂ - α₂ • v₁
  have hv'₂_j₁ : v'₂ j₁ = 0 := by simp [v'₂, α₂, mul_assoc, inv_mul_cancel₀ hj₁]
  have hv'₂_ne : v'₂ ≠ 0 := fun h ↦ hv₂ α₂ (sub_eq_zero.mp h)
  obtain ⟨j₂, hj₂⟩ := Function.ne_iff.mp hv'₂_ne
  simp only [Pi.zero_apply] at hj₂
  have hj₁₂ : j₁ ≠ j₂ := fun h ↦ hj₂ (h ▸ hv'₂_j₁)
  refine card_filter_mul_pow_le_pow_of_injOn_compl {j₁, j₂} (Finset.card_pair hj₁₂)
    fun w₁ hw₁ w₂ hw₂ hout j hj ↦ ?_
  rw [Finset.mem_filter] at hw₁ hw₂
  have hd1 : zmodDot (w₁ - w₂) v₁ = 0 := by rw [zmodDot_sub_left, hw₁.2.1, hw₂.2.1, sub_self]
  have hd2 : zmodDot (w₁ - w₂) v₂ = 0 := by rw [zmodDot_sub_left, hw₁.2.2, hw₂.2.2, sub_self]
  have hd'₂ : zmodDot (w₁ - w₂) v'₂ = 0 := by
    rw [zmodDot_sub_right, zmodDot_smul_right, hd1, hd2, mul_zero, sub_zero]
  have hdj₂ : (w₁ - w₂) j₂ = 0 := zmodDot_eq_zero_of_support_subset hd'₂ hj₂ fun k hk ↦ by
    by_cases h1 : k = j₁
    · exact Or.inr (h1 ▸ hv'₂_j₁)
    · exact Or.inl (hout k (by simp [h1, hk]))
  have hdj₁ : (w₁ - w₂) j₁ = 0 := zmodDot_eq_zero_of_support_subset hd1 hj₁ fun k hk ↦ by
    by_cases h2 : k = j₂
    · exact Or.inl (h2 ▸ hdj₂)
    · exact Or.inl (hout k (by simp [hk, h2]))
  rcases Finset.mem_insert.mp hj with rfl | hj'
  · exact hdj₁
  · rw [Finset.mem_singleton] at hj'; subst hj'; exact hdj₂

theorem card_filter_zmodDot_eq_zero_three_mul {p n : ℕ} [Fact (Nat.Prime p)]
    {v₁ v₂ v₃ : Fin n → ZMod p} (hv₁ : v₁ ≠ 0) (hv₂ : ∀ c : ZMod p, v₂ ≠ c • v₁)
    (hv₃ : ∀ c₁ c₂ : ZMod p, v₃ ≠ c₁ • v₁ + c₂ • v₂) :
    (Finset.univ.filter fun w : Fin n → ZMod p ↦
        zmodDot w v₁ = 0 ∧ zmodDot w v₂ = 0 ∧ zmodDot w v₃ = 0).card * p ^ 3 ≤ p ^ n := by
  classical
  obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp hv₁
  simp only [Pi.zero_apply] at hj₁
  let α₂ : ZMod p := v₂ j₁ * (v₁ j₁)⁻¹
  let v'₂ : Fin n → ZMod p := v₂ - α₂ • v₁
  have hv'₂_j₁ : v'₂ j₁ = 0 := by simp [v'₂, α₂, mul_assoc, inv_mul_cancel₀ hj₁]
  have hv'₂_ne : v'₂ ≠ 0 := fun h ↦ hv₂ α₂ (sub_eq_zero.mp h)
  obtain ⟨j₂, hj₂⟩ := Function.ne_iff.mp hv'₂_ne
  simp only [Pi.zero_apply] at hj₂
  have hj₁₂ : j₁ ≠ j₂ := fun h ↦ hj₂ (h ▸ hv'₂_j₁)
  let α₃ : ZMod p := v₃ j₁ * (v₁ j₁)⁻¹
  let v'₃ : Fin n → ZMod p := v₃ - α₃ • v₁
  have hv'₃_j₁ : v'₃ j₁ = 0 := by simp [v'₃, α₃, mul_assoc, inv_mul_cancel₀ hj₁]
  let β₃ : ZMod p := v'₃ j₂ * (v'₂ j₂)⁻¹
  let v''₃ : Fin n → ZMod p := v'₃ - β₃ • v'₂
  have hv''₃_j₁ : v''₃ j₁ = 0 := by simp [v''₃, hv'₃_j₁, hv'₂_j₁]
  have hv''₃_j₂ : v''₃ j₂ = 0 := by simp [v''₃, β₃, mul_assoc, inv_mul_cancel₀ hj₂]
  have hv''₃_ne : v''₃ ≠ 0 := fun h ↦ by
    refine hv₃ (α₃ - β₃ * α₂) β₃ ?_
    ext j
    have hj := congr_fun h j
    simp only [v''₃, v'₃, v'₂, Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hj ⊢
    linear_combination hj
  obtain ⟨j₃, hj₃⟩ := Function.ne_iff.mp hv''₃_ne
  simp only [Pi.zero_apply] at hj₃
  have hj₁₃ : j₁ ≠ j₃ := fun h ↦ hj₃ (h ▸ hv''₃_j₁)
  have hj₂₃ : j₂ ≠ j₃ := fun h ↦ hj₃ (h ▸ hv''₃_j₂)
  have hS_card : (insert j₁ ({j₂, j₃} : Finset (Fin n))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hj₁₂, hj₁₃]), Finset.card_pair hj₂₃]
  refine card_filter_mul_pow_le_pow_of_injOn_compl (insert j₁ {j₂, j₃}) hS_card
    fun w₁ hw₁ w₂ hw₂ hout j hj ↦ ?_
  rw [Finset.mem_filter] at hw₁ hw₂
  have hd1 : zmodDot (w₁ - w₂) v₁ = 0 := by rw [zmodDot_sub_left, hw₁.2.1, hw₂.2.1, sub_self]
  have hd2 : zmodDot (w₁ - w₂) v₂ = 0 := by rw [zmodDot_sub_left, hw₁.2.2.1, hw₂.2.2.1, sub_self]
  have hd3 : zmodDot (w₁ - w₂) v₃ = 0 := by rw [zmodDot_sub_left, hw₁.2.2.2, hw₂.2.2.2, sub_self]
  have hd'₂ : zmodDot (w₁ - w₂) v'₂ = 0 := by
    rw [zmodDot_sub_right, zmodDot_smul_right, hd1, hd2, mul_zero, sub_zero]
  have hd'₃ : zmodDot (w₁ - w₂) v'₃ = 0 := by
    rw [zmodDot_sub_right, zmodDot_smul_right, hd1, hd3, mul_zero, sub_zero]
  have hd''₃ : zmodDot (w₁ - w₂) v''₃ = 0 := by
    rw [zmodDot_sub_right, zmodDot_smul_right, hd'₂, hd'₃, mul_zero, sub_zero]
  have hdj₃ : (w₁ - w₂) j₃ = 0 := zmodDot_eq_zero_of_support_subset hd''₃ hj₃ fun k hk ↦ by
    by_cases h1 : k = j₁
    · exact Or.inr (h1 ▸ hv''₃_j₁)
    · by_cases h2 : k = j₂
      · exact Or.inr (h2 ▸ hv''₃_j₂)
      · exact Or.inl (hout k (by simp [h1, h2, hk]))
  have hdj₂ : (w₁ - w₂) j₂ = 0 := zmodDot_eq_zero_of_support_subset hd'₂ hj₂ fun k hk ↦ by
    by_cases h1 : k = j₁
    · exact Or.inr (h1 ▸ hv'₂_j₁)
    · by_cases h3 : k = j₃
      · exact Or.inl (h3 ▸ hdj₃)
      · exact Or.inl (hout k (by simp [h1, hk, h3]))
  have hdj₁ : (w₁ - w₂) j₁ = 0 := zmodDot_eq_zero_of_support_subset hd1 hj₁ fun k hk ↦ by
    by_cases h2 : k = j₂
    · exact Or.inl (h2 ▸ hdj₂)
    · by_cases h3 : k = j₃
      · exact Or.inl (h3 ▸ hdj₃)
      · exact Or.inl (hout k (by simp [hk, h2, h3]))
  rcases Finset.mem_insert.mp hj with rfl | hj'
  · exact hdj₁
  · rcases Finset.mem_insert.mp hj' with rfl | hj''
    · exact hdj₂
    · rw [Finset.mem_singleton] at hj''; subst hj''; exact hdj₃

end Papers.arxiv_2111_08262
