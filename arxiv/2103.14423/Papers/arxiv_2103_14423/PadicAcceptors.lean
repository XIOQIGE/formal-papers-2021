module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Nur Cakir, Mehwish Saleemi,
   Karl-Heinz Zimmermann, "On the Theory of Stochastic Automata", arXiv:2103.14423 (v1),
   https://arxiv.org/abs/2103.14423. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14423.AcceptorsBasic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Fintype.Pigeonhole

/-!
# `p`-Adic Stochastic Acceptors, Rationality Criterion, and Uncountability

This module formalizes the second part of Chapter 9 ("Stochastic Acceptors") of Cakir, Saleemi,
and Zimmermann, *On the Theory of Stochastic Automata* (`arXiv:2103.14423v1`, lines 4709–4879):
`p`-adic stochastic acceptors, the Myhill–Nerode rationality characterization of their cut-point
languages (``), uncountability of the class of stochastic languages over `Fin 2`,
and the five-state rational acceptor recognizing a non-regular language at cut point `1 / 2`
(``).

## Main declarations

- `exists_pow_gt_nat`, `foldl_affine_append_singleton`, `twoState_affine_wordMatrix_col1`.
- `padicAcceptor`, `padicFrac`, `padicAcceptor_acceptProb`, `padicAcceptor_acceptedLanguage`,
  `isRegular_padicAcceptor_acceptedLanguage_iff`, `padicAcceptor_acceptedLanguage_injOn`,
  `uncountable_stochasticLanguage`.
- `exampleRatAcceptor`, `exampleRatAcceptor_wordMatrix_zero_ne`,
  `exampleRatAcceptor_wordMatrix_false_succ`, `exampleRatAcceptor_wordMatrix_true_succ`,
  `exampleRatAcceptor_acceptProb_false_pow_append_true_pow`,
  `exampleRatAcceptor_acceptProb_eq_zero_of_not_form`,
  `exampleRatAcceptor_acceptedLanguage_half`, `exampleRatAcceptor_not_isRegular`.

## Source correspondence

- `main.tex` (`arXiv:2103.14423v1`, Chapter 9, lines 4709–4879):
  - `p`-adic acceptor & Proposition (line 4730): `padicAcceptor`, `padicFrac`,
    `padicAcceptor_acceptProb`, `padicAcceptor_acceptedLanguage`.
  - Proposition `` & uncountability (lines 4757–4814):
    `isRegular_padicAcceptor_acceptedLanguage_iff`, `padicAcceptor_acceptedLanguage_injOn`,
    `uncountable_stochasticLanguage`.
  - Example `` (lines 4816–4879): `exampleRatAcceptor`,
    `exampleRatAcceptor_wordMatrix_zero_ne`, `exampleRatAcceptor_wordMatrix_false_succ`,
    `exampleRatAcceptor_wordMatrix_true_succ`,
    `exampleRatAcceptor_acceptProb_false_pow_append_true_pow`,
    `exampleRatAcceptor_acceptProb_eq_zero_of_not_form`,
    `exampleRatAcceptor_acceptedLanguage_half`, `exampleRatAcceptor_not_isRegular`.

## Formalization Notes

1. In Example `` (lines 4832–4840 of `arXiv:2103.14423v1`), the displayed matrix
   for `P(a^i)` sets rows 2–4 to `(0, 0, 0, 0, 1)` for all `i \ge 0`. For `i = 0`, `a^0 = \epsilon`
   has `P(\epsilon) = I_5`, whose `(2, 2)` and `(3, 3)` entries are `1` rather than `0`
   (`exampleRatAcceptor_wordMatrix_zero_ne`). The displayed formula holds for all `i \ge 1`
   (`exampleRatAcceptor_wordMatrix_false_succ`), and row 0 agrees for all `i \ge 0`.
-/

@[expose] public section

open Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2103_14423

section PadicAcceptors

/-- For every integer base `p \ge 2` and real number `x`, there exists `k : ℕ` with `x < p^k`. -/
theorem exists_pow_gt_nat {p : ℕ} (hp : 2 ≤ p) (x : ℝ) : ∃ k : ℕ, x < (p : ℝ) ^ k := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  have hlt : n < p ^ n := Nat.lt_pow_self (by omega : 1 < p)
  exact ⟨n, hn.trans (by exact_mod_cast hlt)⟩

/-- Appending a single symbol `a` applies one affine step `acc ↦ u a + c * acc` to a left fold. -/
theorem foldl_affine_append_singleton {α : Type*} (u : α → ℝ) (c : ℝ) (x : List α) (a : α) :
    (x ++ [a]).foldl (fun acc b ↦ u b + c * acc) 0 =
      u a + c * x.foldl (fun acc b ↦ u b + c * acc) 0 := by
  simp [List.foldl_append]

/-- Closed-form second column of the word transition matrix `P(x)` for a two-state stochastic
acceptor satisfying `P(a)_{0, 1} = u(a)` and `P(a)_{1, 1} = u(a) + c`. -/
theorem twoState_affine_wordMatrix_col1 {α : Type*} (A : StochasticAcceptor (Fin 2) α)
    (u : α → ℝ) (c : ℝ) (h01 : ∀ a, A.P a 0 1 = u a) (h11 : ∀ a, A.P a 1 1 = u a + c)
    (x : List α) :
    A.wordMatrix x 0 1 = x.foldl (fun acc a ↦ u a + c * acc) 0 ∧
      A.wordMatrix x 1 1 = x.foldl (fun acc a ↦ u a + c * acc) 0 + c ^ x.length := by
  induction x using List.reverseRecOn with
  | nil => simp [StochasticAcceptor.wordMatrix_apply]
  | append_singleton x' a ih =>
    have hrow0 : A.wordMatrix x' 0 0 = 1 - A.wordMatrix x' 0 1 := by
      have hsum := (A.wordMatrix_mem_stochastic x').2 0; rw [Fin.sum_univ_two] at hsum; linarith
    have hrow1 : A.wordMatrix x' 1 0 = 1 - A.wordMatrix x' 1 1 := by
      have hsum := (A.wordMatrix_mem_stochastic x').2 1; rw [Fin.sum_univ_two] at hsum; linarith
    rw [StochasticAcceptor.wordMatrix_append, StochasticAcceptor.wordMatrix_singleton,
      Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      hrow0, hrow1, h01 a, h11 a, ih.1, ih.2, foldl_affine_append_singleton,
      List.length_append, List.length_singleton, pow_succ']
    exact ⟨by ring, by ring⟩

/-- The `p`-adic stochastic acceptor over state set `Fin 2` and alphabet `Fin p` (`2 \le p`). -/
noncomputable def padicAcceptor (p : ℕ) (hp : 2 ≤ p) : StochasticAcceptor (Fin 2) (Fin p) where
  nonempty := ⟨0⟩
  P a := Matrix.of
    ![![1 - (a.val : ℝ) / p, (a.val : ℝ) / p],
      ![1 - ((a.val : ℝ) + 1) / p, ((a.val : ℝ) + 1) / p]]
  stochastic a := by
    have hp_pos : (0 : ℝ) < p := by positivity
    have ha_nonneg : (0 : ℝ) ≤ a.val := Nat.cast_nonneg a.val
    have ha_le : (a.val : ℝ) + 1 ≤ p := by exact_mod_cast a.isLt
    exact isStochasticMatrix_fin2 _ (sub_nonneg.2 ((div_le_one hp_pos).2 (by linarith)))
      (div_nonneg ha_nonneg hp_pos.le) (by simp)
      (sub_nonneg.2 ((div_le_one hp_pos).2 ha_le))
      (div_nonneg (by linarith) hp_pos.le) (by simp)
  init := StateDistribution.single 0
  final s := s == 1

@[simp] theorem padicAcceptor_P (p : ℕ) (hp : 2 ≤ p) (a : Fin p) :
    (padicAcceptor p hp).P a = Matrix.of
      ![![1 - (a.val : ℝ) / p, (a.val : ℝ) / p],
        ![1 - ((a.val : ℝ) + 1) / p, ((a.val : ℝ) + 1) / p]] := rfl
@[simp] theorem padicAcceptor_init (p : ℕ) (hp : 2 ≤ p) :
    (padicAcceptor p hp).init = StateDistribution.single 0 := rfl
@[simp] theorem padicAcceptor_final (p : ℕ) (hp : 2 ≤ p) (s : Fin 2) :
    (padicAcceptor p hp).final s = (s == 1) := rfl

/-- Real number `0.x_k \dots x_1` in base `p` associated with a word `x = x_1 \dots x_k` over
`Fin p`. -/
noncomputable def padicFrac (p : ℕ) : List (Fin p) → ℝ
  | [] => 0
  | a :: x => (a.val : ℝ) / (p : ℝ) ^ (x.length + 1) + padicFrac p x

@[simp] theorem padicFrac_nil (p : ℕ) : padicFrac p [] = 0 := rfl
@[simp] theorem padicFrac_cons (p : ℕ) (a : Fin p) (x : List (Fin p)) :
    padicFrac p (a :: x) = (a.val : ℝ) / (p : ℝ) ^ (x.length + 1) + padicFrac p x := rfl

/-- Appending a single digit `a` to `x` shifts `padicFrac p x` right by one base-`p` place. -/
theorem padicFrac_append_singleton (p : ℕ) (hp : 2 ≤ p) (x : List (Fin p)) (a : Fin p) :
    padicFrac p (x ++ [a]) = ((a.val : ℝ) + padicFrac p x) / p := by
  have hp_ne : (p : ℝ) ≠ 0 := by positivity
  induction x with
  | nil => simp
  | cons b x' ih =>
    simp only [List.cons_append, padicFrac_cons, List.length_append, List.length_singleton, ih,
      pow_succ']; field_simp [hp_ne]; ring

/-- Concatenation formula for `padicFrac p (x ++ z)`. -/
theorem padicFrac_append (p : ℕ) (hp : 2 ≤ p) (x z : List (Fin p)) :
    padicFrac p (x ++ z) = padicFrac p z + padicFrac p x / (p : ℝ) ^ z.length := by
  have hp_ne : (p : ℝ) ≠ 0 := by positivity
  induction z using List.reverseRecOn with
  | nil => simp
  | append_singleton z' a ih =>
    rw [← List.append_assoc, padicFrac_append_singleton p hp, ih, padicFrac_append_singleton p hp]
    simp only [List.length_append, List.length_singleton, pow_succ']; field_simp [hp_ne]; ring

/-- Every base-`p` fraction `padicFrac p x` is nonnegative. -/
theorem padicFrac_nonneg (p : ℕ) (x : List (Fin p)) : 0 ≤ padicFrac p x := by
  induction x with | nil => simp | cons a x' ih => rw [padicFrac_cons]; positivity

/-- Every base-`p` fraction `padicFrac p x` is strictly less than `1`. -/
theorem padicFrac_lt_one (p : ℕ) (hp : 2 ≤ p) (x : List (Fin p)) : padicFrac p x < 1 := by
  have hp_pos : (0 : ℝ) < p := by positivity
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x' a ih =>
    rw [padicFrac_append_singleton p hp, div_lt_one hp_pos]
    have ha : (a.val : ℝ) + 1 ≤ p := by exact_mod_cast a.isLt
    linarith

private def padicNat (p : ℕ) : List (Fin p) → ℕ
  | [] => 0
  | a :: x => a.val + p * padicNat p x

private theorem pow_mul_padicFrac (p : ℕ) (hp : 2 ≤ p) (x : List (Fin p)) :
    (p : ℝ) ^ x.length * padicFrac p x = (padicNat p x : ℝ) := by
  have hp_ne : (p : ℝ) ≠ 0 := by positivity
  induction x with
  | nil => simp [padicNat]
  | cons a x' ih =>
    simp only [List.length_cons, padicFrac_cons, padicNat, Nat.cast_add, Nat.cast_mul]
    rw [mul_add, mul_div_cancel₀ _ (pow_ne_zero _ hp_ne), pow_succ', mul_assoc, ih]

private theorem exists_word_padicFrac (p : ℕ) (hp : 2 ≤ p) (k m : ℕ) (hm : m < p ^ k) :
    ∃ x : List (Fin p), x.length = k ∧ padicFrac p x = (m : ℝ) / (p : ℝ) ^ k := by
  have hp_pos : 0 < p := by omega
  have hp_ne : (p : ℝ) ≠ 0 := by positivity
  induction k generalizing m with
  | zero => rcases Nat.lt_one_iff.1 (by simpa using hm) with rfl; exact ⟨[], rfl, by simp⟩
  | succ k ih =>
    obtain ⟨x', hxlen, hxfrac⟩ := ih (m / p) (Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hm))
    refine ⟨⟨m % p, Nat.mod_lt m hp_pos⟩ :: x', by simp [hxlen], ?_⟩
    simp only [padicFrac_cons, hxlen, hxfrac]
    have hdiv : (m : ℝ) = (m % p : ℕ) + (p : ℝ) * (m / p : ℕ) := by
      exact_mod_cast (Nat.mod_add_div m p).symm
    rw [hdiv, pow_succ']; field_simp [hp_ne]

private theorem exists_padicFrac_between (p : ℕ) (hp : 2 ≤ p) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ x : List (Fin p), u < padicFrac p x ∧ padicFrac p x < v := by
  obtain ⟨k, hk⟩ := exists_pow_gt_nat hp (1 / (v - u))
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ k := by positivity
  rw [div_lt_iff₀ (sub_pos.2 huv)] at hk
  let m : ℕ := Nat.floor ((p : ℝ) ^ k * u) + 1
  have hm_lo : (p : ℝ) ^ k * u < m := by dsimp [m]; push_cast; exact Nat.lt_floor_add_one _
  have hm_hi : (m : ℝ) < (p : ℝ) ^ k * v := by
    dsimp [m]; push_cast; linarith [Nat.floor_le (mul_nonneg hp_pos.le hu)]
  have hm_lt : m < p ^ k := by
    exact_mod_cast hm_hi.trans_le (mul_le_of_le_one_right hp_pos.le hv)
  obtain ⟨x, _, hx⟩ := exists_word_padicFrac p hp k m hm_lt
  exact ⟨x, by rw [hx, lt_div_iff₀ hp_pos]; linarith, by rw [hx, div_lt_iff₀ hp_pos]; linarith⟩

/-- Acceptance probability of `x` in `padicAcceptor p hp` equals `padicFrac p x`. -/
@[simp]
theorem padicAcceptor_acceptProb (p : ℕ) (hp : 2 ≤ p) (x : List (Fin p)) :
    (padicAcceptor p hp).acceptProb x = padicFrac p x := by
  have h01 : ∀ a : Fin p, (padicAcceptor p hp).P a 0 1 = (a.val : ℝ) / p := fun a ↦ by simp
  have h11 : ∀ a : Fin p, (padicAcceptor p hp).P a 1 1 = (a.val : ℝ) / p + 1 / (p : ℝ) :=
    fun a ↦ by simp [add_div]
  have hfold : x.foldl (fun acc (a : Fin p) ↦ (a.val : ℝ) / p + 1 / (p : ℝ) * acc) 0 =
      padicFrac p x := by
    induction x using List.reverseRecOn with
    | nil => simp
    | append_singleton x' a ih =>
      rw [foldl_affine_append_singleton, ih, padicFrac_append_singleton p hp]; ring
  have hcol := (twoState_affine_wordMatrix_col1 (padicAcceptor p hp)
    (fun a : Fin p ↦ (a.val : ℝ) / p) (1 / (p : ℝ)) h01 h11 x).1
  rw [StochasticAcceptor.acceptProb_def]
  simp only [Fin.sum_univ_two, StateDistribution.single_apply, padicAcceptor_init,
    padicAcceptor_final, StochasticAcceptor.finalVec_apply, hcol, hfold]
  norm_num

/-- The `p`-adic acceptor accepts `x_1 \dots x_k` at cut point `\lambda` if and only if
`0.x_k \dots x_1 > \lambda`. -/
theorem padicAcceptor_acceptedLanguage (p : ℕ) (hp : 2 ≤ p) (lam : ℝ) :
    (padicAcceptor p hp).acceptedLanguage lam =
      ({ x : List (Fin p) | lam < padicFrac p x } : Language (Fin p)) := by
  ext x; change lam < (padicAcceptor p hp).acceptProb x ↔ lam < padicFrac p x
  rw [padicAcceptor_acceptProb]

/-- The language accepted by a `p`-adic acceptor at cut point `\lambda \in [0, 1]` is regular if
and only if `\lambda` is rational. -/
theorem isRegular_padicAcceptor_acceptedLanguage_iff (p : ℕ) (hp : 2 ≤ p) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ((padicAcceptor p hp).acceptedLanguage lam).IsRegular ↔ ∃ q : ℚ, (q : ℝ) = lam := by
  rw [padicAcceptor_acceptedLanguage p hp lam]
  set L : Language (Fin p) := { x : List (Fin p) | lam < padicFrac p x }
  refine ⟨fun hreg ↦ ?_, ?_⟩
  · by_contra hrat
    have h0' : 0 < lam := lt_of_le_of_ne h0 fun h ↦ hrat ⟨0, by simp [← h]⟩
    have h1' : lam < 1 := lt_of_le_of_ne h1 fun h ↦ hrat ⟨1, by simp [h]⟩
    have hp_pos : (0 : ℝ) < p := by positivity
    let m : ℕ → ℕ := fun n ↦ Nat.floor ((p : ℝ) ^ n * lam)
    let α : ℕ → ℝ := fun n ↦ (p : ℝ) ^ n * lam - (m n : ℝ)
    have hm_lt : ∀ n : ℕ, m n < p ^ n := fun n ↦ by
      have h : (m n : ℝ) < (p : ℝ) ^ n :=
        (Nat.floor_le (by positivity)).trans_lt (mul_lt_of_lt_one_right (by positivity) h1')
      exact_mod_cast h
    have hα_pos : ∀ n : ℕ, 0 < α n := fun n ↦
      lt_of_le_of_ne (sub_nonneg.2 (Nat.floor_le (by positivity))) fun hzero ↦ by
        have hzero' : (p : ℝ) ^ n * lam = m n := sub_eq_zero.1 hzero.symm
        exact hrat ⟨(m n : ℚ) / (p : ℚ) ^ n, by
          push_cast; rw [div_eq_iff (pow_ne_zero n hp_pos.ne')]; linarith⟩
    have hα_lt : ∀ n : ℕ, α n < 1 := fun n ↦ by
      dsimp [α, m]; linarith [Nat.lt_floor_add_one ((p : ℝ) ^ n * lam)]
    have hrat_of_lt : ∀ a b : ℕ, a < b → α a = α b → ∃ q : ℚ, (q : ℝ) = lam := by
      intro a b hlt heq
      have hdiff_ne : ((p : ℝ) ^ b - (p : ℝ) ^ a) ≠ 0 :=
        sub_ne_zero.2 (pow_lt_pow_right₀ (by exact_mod_cast (by omega : 1 < p)) hlt).ne'
      refine ⟨((m b : ℚ) - (m a : ℚ)) / ((p : ℚ) ^ b - (p : ℚ) ^ a), ?_⟩
      simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_pow, Rat.cast_natCast]
      rw [div_eq_iff hdiff_ne]; dsimp [α] at heq; linarith
    have hα_inj : Function.Injective α := fun n₁ n₂ heq ↦ by_contra fun hne ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hrat (hrat_of_lt n₁ n₂ hlt heq)
      · exact hrat (hrat_of_lt n₂ n₁ hlt heq.symm)
    choose z hzlen hzfrac using fun n ↦ exists_word_padicFrac p hp n (m n) (hm_lt n)
    have hmem : ∀ (x : List (Fin p)) (n : ℕ), x ++ z n ∈ L ↔ α n < padicFrac p x := by
      intro x n; change lam < padicFrac p (x ++ z n) ↔ α n < padicFrac p x
      rw [padicFrac_append p hp, hzlen n, hzfrac n]
      have hp_pow_pos : (0 : ℝ) < (p : ℝ) ^ n := by positivity
      rw [← mul_lt_mul_iff_right₀ hp_pow_pos, mul_add, mul_div_cancel₀ _ hp_pow_pos.ne',
        mul_div_cancel₀ _ hp_pow_pos.ne']
      dsimp [α]; constructor <;> intro h <;> linarith
    classical
    have : Finite (Set.range L.leftQuotient) := hreg.finite_range_leftQuotient
    let _ : Fintype (Set.range L.leftQuotient) := Fintype.ofFinite _
    let Ψ : ℕ → (Set.range L.leftQuotient → Bool) := fun n Q ↦ decide (z n ∈ Q.1)
    obtain ⟨n₁, n₂, hne, hΨ⟩ := Finite.exists_ne_map_eq_of_infinite Ψ
    have hiff : ∀ x : List (Fin p), α n₁ < padicFrac p x ↔ α n₂ < padicFrac p x := fun x ↦ by
      have hx := congrFun hΨ ⟨L.leftQuotient x, x, rfl⟩
      simp only [Ψ, decide_eq_decide, Language.mem_leftQuotient] at hx
      exact (hmem x n₁).symm.trans (hx.trans (hmem x n₂))
    rcases lt_or_gt_of_ne (hα_inj.ne hne) with hlt | hlt
    · obtain ⟨x, hx1, hx2⟩ := exists_padicFrac_between p hp (hα_pos n₁).le hlt (hα_lt n₂).le
      exact (not_lt.2 hx2.le) ((hiff x).1 hx1)
    · obtain ⟨x, hx2, hx1⟩ := exists_padicFrac_between p hp (hα_pos n₂).le hlt (hα_lt n₁).le
      exact (not_lt.2 hx1.le) ((hiff x).2 hx2)
  · rintro ⟨q, rfl⟩
    classical
    rw [Language.isRegular_iff_finite_range_leftQuotient]
    let b : ℕ := q.den; have hb_pos : 0 < b := q.pos; let a : ℤ := q.num
    let Φ : List (Fin p) → (Fin b → Bool) := fun x k ↦ decide ((k.val : ℝ) / b < padicFrac p x)
    have hquot : ∀ x₁ x₂ : List (Fin p), Φ x₁ = Φ x₂ → L.leftQuotient x₁ = L.leftQuotient x₂ := by
      intro x₁ x₂ hΦ; ext z
      change (q : ℝ) < padicFrac p (x₁ ++ z) ↔ (q : ℝ) < padicFrac p (x₂ ++ z)
      rw [padicFrac_append p hp x₁ z, padicFrac_append p hp x₂ z]
      let N : ℕ := padicNat p z
      have hN : (p : ℝ) ^ z.length * padicFrac p z = (N : ℝ) := pow_mul_padicFrac p hp z
      let k : ℤ := (p ^ z.length : ℤ) * a - (b : ℤ) * (N : ℤ)
      have hp_pow_pos : (0 : ℝ) < (p : ℝ) ^ z.length := by positivity
      have hb_real_pos : (0 : ℝ) < b := by positivity
      have hrewrite : ∀ x : List (Fin p),
          ((q : ℝ) < padicFrac p z + padicFrac p x / (p : ℝ) ^ z.length) ↔
            (k : ℝ) / b < padicFrac p x := by
        intro x
        have hk_div : (k : ℝ) / b = (p : ℝ) ^ z.length * ((a : ℝ) / b) - N := by
          dsimp [k]; push_cast; field_simp [hb_real_pos.ne']
        rw [Rat.cast_def q, ← mul_lt_mul_iff_right₀ hp_pow_pos, mul_add, hN,
          mul_div_cancel₀ _ hp_pow_pos.ne', hk_div]
        constructor <;> intro h <;> linarith
      rw [hrewrite x₁, hrewrite x₂]
      by_cases hk0 : k < 0
      · have hk_neg : (k : ℝ) / b < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hk0) hb_real_pos
        exact iff_of_true (hk_neg.trans_le (padicFrac_nonneg p x₁))
          (hk_neg.trans_le (padicFrac_nonneg p x₂))
      · have hk_nonneg : 0 ≤ k := not_lt.1 hk0
        by_cases hkb : (b : ℤ) ≤ k
        · have hk_ge_one : 1 ≤ (k : ℝ) / b := (one_le_div hb_real_pos).2 (by exact_mod_cast hkb)
          exact iff_of_false (not_lt.2 ((padicFrac_lt_one p hp x₁).le.trans hk_ge_one))
            (not_lt.2 ((padicFrac_lt_one p hp x₂).le.trans hk_ge_one))
        · have hk_lt_b : k.toNat < b := by omega
          have hk_eq : (k : ℝ) = (k.toNat : ℕ) := by
            exact_mod_cast (Int.toNat_of_nonneg hk_nonneg).symm
          have hkx := congrFun hΦ ⟨k.toNat, hk_lt_b⟩
          simp only [Φ, decide_eq_decide] at hkx; simpa [hk_eq] using hkx
    have himg : Set.range L.leftQuotient ⊆
        Set.range (fun f : Fin b → Bool ↦
          if h : ∃ x : List (Fin p), Φ x = f then L.leftQuotient h.choose else 0) := by
      rintro _ ⟨x, rfl⟩; refine ⟨Φ x, ?_⟩
      have hex : ∃ y : List (Fin p), Φ y = Φ x := ⟨x, rfl⟩
      dsimp only; rw [dite_eq_left hex]; exact hquot hex.choose x hex.choose_spec
    exact (Set.finite_range _).subset himg

/-- Distinct cut points in `[0, 1]` yield distinct languages for the `2`-adic acceptor. -/
theorem padicAcceptor_acceptedLanguage_injOn :
    Set.InjOn (padicAcceptor 2 (by norm_num)).acceptedLanguage (Set.Icc (0 : ℝ) 1) := by
  intro lam₁ hlam₁ lam₂ hlam₂ heq; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨x, hx1, hx2⟩ := exists_padicFrac_between 2 (by norm_num) hlam₁.1 hlt hlam₂.2
    have h1 : x ∈ (padicAcceptor 2 (by norm_num)).acceptedLanguage lam₁ := by
      rw [padicAcceptor_acceptedLanguage]; exact hx1
    have h2 : x ∈ (padicAcceptor 2 (by norm_num)).acceptedLanguage lam₂ := heq ▸ h1
    rw [padicAcceptor_acceptedLanguage] at h2; exact (not_lt.2 hx2.le) h2
  · obtain ⟨x, hx2, hx1⟩ := exists_padicFrac_between 2 (by norm_num) hlam₂.1 hlt hlam₁.2
    have h2 : x ∈ (padicAcceptor 2 (by norm_num)).acceptedLanguage lam₂ := by
      rw [padicAcceptor_acceptedLanguage]; exact hx2
    have h1 : x ∈ (padicAcceptor 2 (by norm_num)).acceptedLanguage lam₁ := heq.symm ▸ h2
    rw [padicAcceptor_acceptedLanguage] at h1; exact (not_lt.2 hx1.le) h1

/-- The class of stochastic languages over `Fin 2` is uncountable. -/
theorem uncountable_stochasticLanguage :
    Uncountable { L : Language (Fin 2) // IsStochasticLanguage L } := by
  rw [uncountable_iff_not_countable, ← Cardinal.mk_le_aleph0_iff, not_le]
  let g : Set.Icc (0 : ℝ) 1 → { L : Language (Fin 2) // IsStochasticLanguage L } := fun lam ↦
    ⟨(padicAcceptor 2 (by norm_num)).acceptedLanguage lam.1,
      lam.1, lam.2.1, lam.2.2, Fin 2, inferInstance, padicAcceptor 2 (by norm_num), rfl⟩
  have hinj : Function.Injective g := fun lam₁ lam₂ h ↦ Subtype.ext <|
    padicAcceptor_acceptedLanguage_injOn lam₁.2 lam₂.2 (congrArg Subtype.val h)
  calc Cardinal.aleph0 < Cardinal.continuum := Cardinal.aleph0_lt_continuum
    _ = Cardinal.mk (Set.Icc (0 : ℝ) 1) := (Cardinal.mk_Icc_real zero_lt_one).symm
    _ ≤ Cardinal.mk { L : Language (Fin 2) // IsStochasticLanguage L } :=
        Cardinal.mk_le_of_injective hinj

end PadicAcceptors

section ExampleRat

/-- Five-state rational stochastic acceptor over `Bool` (`false` = `a`, `true` = `b`) recognizing
the non-regular context-free language `\{a^i b^j \mid i \ge 0,\, j \ge i + 2\}` at cut point
`1 / 2`. -/
noncomputable def exampleRatAcceptor : StochasticAcceptor (Fin 5) Bool where
  nonempty := ⟨0⟩
  P b :=
    if b then Matrix.of
      ![![(0 : ℝ), 0, 1 / 2, 1 / 2, 0], ![0, 0, 1 / 2, 0, 1 / 2],
        ![0, 0, 1 / 2, 1 / 2, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]
    else Matrix.of
      ![![(1 / 2 : ℝ), 1 / 2, 0, 0, 0], ![0, 1, 0, 0, 0],
        ![0, 0, 0, 0, 1], ![0, 0, 0, 0, 1], ![0, 0, 0, 0, 1]]
  stochastic b := by
    cases b <;> refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩ <;>
      · fin_cases i <;>
          first
          | (fin_cases j <;> norm_num)
          | (simp only [Fin.sum_univ_five, Fin.isValue]; norm_num)
  init := StateDistribution.single 0
  final s := s == 3

@[simp] theorem exampleRatAcceptor_P (b : Bool) :
    exampleRatAcceptor.P b =
      if b then Matrix.of
        ![![(0 : ℝ), 0, 1 / 2, 1 / 2, 0], ![0, 0, 1 / 2, 0, 1 / 2],
          ![0, 0, 1 / 2, 1 / 2, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]
      else Matrix.of
        ![![(1 / 2 : ℝ), 1 / 2, 0, 0, 0], ![0, 1, 0, 0, 0],
          ![0, 0, 0, 0, 1], ![0, 0, 0, 0, 1], ![0, 0, 0, 0, 1]] := rfl
@[simp] theorem exampleRatAcceptor_init :
    exampleRatAcceptor.init = StateDistribution.single 0 := rfl
@[simp] theorem exampleRatAcceptor_final (s : Fin 5) :
    exampleRatAcceptor.final s = (s == 3) := rfl

/-- Witness for the `i = 0` erratum in the displayed `P(a^i)` matrix:
`P(\epsilon)_{2, 2} = 1 \ne 0`. -/
theorem exampleRatAcceptor_wordMatrix_zero_ne :
    exampleRatAcceptor.wordMatrix [] 2 2 ≠ 0 := by simp

/-- Closed-form transition matrix `P(a^{i+1})` for `i \ge 0` in `exampleRatAcceptor`. -/
theorem exampleRatAcceptor_wordMatrix_false_succ (i : ℕ) :
    exampleRatAcceptor.wordMatrix (List.replicate (i + 1) false) = Matrix.of
      ![![(1 / 2 : ℝ) ^ (i + 1), 1 - (1 / 2 : ℝ) ^ (i + 1), 0, 0, 0],
        ![0, 1, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 0, 1], ![0, 0, 0, 0, 1]] := by
  induction i with
  | zero => ext r c; (fin_cases r <;> fin_cases c <;> simp); norm_num
  | succ i ih =>
    rw [List.replicate_succ, StochasticAcceptor.wordMatrix_cons, ih]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five] <;> ring

/-- Row `0` of `P(a^i)` in `exampleRatAcceptor` for all `i \ge 0`. -/
theorem exampleRatAcceptor_wordMatrix_false_row0 (i : ℕ) (c : Fin 5) :
    exampleRatAcceptor.wordMatrix (List.replicate i false) 0 c =
      if c = 0 then (1 / 2 : ℝ) ^ i else if c = 1 then 1 - (1 / 2 : ℝ) ^ i else 0 := by
  cases i with
  | zero => fin_cases c <;> simp
  | succ i => rw [exampleRatAcceptor_wordMatrix_false_succ]; fin_cases c <;> simp

/-- Closed-form transition matrix `P(b^{j+1})` for `j \ge 0` in `exampleRatAcceptor`. -/
theorem exampleRatAcceptor_wordMatrix_true_succ (j : ℕ) :
    exampleRatAcceptor.wordMatrix (List.replicate (j + 1) true) = Matrix.of
      ![![0, 0, (1 / 2 : ℝ) ^ (j + 1), 1 - (1 / 2 : ℝ) ^ (j + 1), 0],
        ![0, 0, (1 / 2 : ℝ) ^ (j + 1), 1 / 2 - (1 / 2 : ℝ) ^ (j + 1), 1 / 2],
        ![0, 0, (1 / 2 : ℝ) ^ (j + 1), 1 - (1 / 2 : ℝ) ^ (j + 1), 0],
        ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]] := by
  induction j with
  | zero => ext r c; fin_cases r <;> fin_cases c <;> simp <;> norm_num
  | succ j ih =>
    rw [List.replicate_succ, StochasticAcceptor.wordMatrix_cons, ih]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five] <;> ring

/-- Closed-form acceptance probability of `a^i b^{j+1}` in `exampleRatAcceptor`. -/
theorem exampleRatAcceptor_acceptProb_false_pow_append_true_pow (i j : ℕ) :
    exampleRatAcceptor.acceptProb
        (List.replicate i false ++ List.replicate (j + 1) true) =
      1 / 2 + (1 / 2 : ℝ) ^ (i + 1) - (1 / 2 : ℝ) ^ (j + 1) := by
  rw [StochasticAcceptor.acceptProb_def, StochasticAcceptor.wordMatrix_append]
  simp only [exampleRatAcceptor_init, StochasticAcceptor.finalVec_apply,
    exampleRatAcceptor_final, Fin.sum_univ_five, StateDistribution.single_apply,
    Matrix.mul_apply, exampleRatAcceptor_wordMatrix_false_row0,
    exampleRatAcceptor_wordMatrix_true_succ]
  norm_num; ring

private theorem exampleRatAcceptor_wordMatrix_row4 (w : List Bool) (c : Fin 5) :
    exampleRatAcceptor.wordMatrix w 4 c = if c = 4 then 1 else 0 := by
  induction w generalizing c with
  | nil => fin_cases c <;> simp
  | cons b w' ih =>
    rw [StochasticAcceptor.wordMatrix_cons, Matrix.mul_apply, Fin.sum_univ_five]
    cases b <;> fin_cases c <;> simp [ih]

private theorem exampleRatAcceptor_wordMatrix_false_cons_sink (w : List Bool)
    (s : Fin 5) (hs : s = 2 ∨ s = 3 ∨ s = 4) (c : Fin 5) :
    exampleRatAcceptor.wordMatrix (false :: w) s c = if c = 4 then 1 else 0 := by
  rw [StochasticAcceptor.wordMatrix_cons, Matrix.mul_apply, Fin.sum_univ_five]
  rcases hs with rfl | rfl | rfl <;> fin_cases c <;> simp [exampleRatAcceptor_wordMatrix_row4]

private theorem list_bool_trichotomy (x : List Bool) :
    (∃ i : ℕ, x = List.replicate i false) ∨
      (∃ i j : ℕ, x = List.replicate i false ++ List.replicate (j + 1) true) ∨
      (∃ i j : ℕ, ∃ w : List Bool,
        x = List.replicate i false ++ List.replicate (j + 1) true ++ (false :: w)) := by
  induction x using List.reverseRecOn with
  | nil => exact Or.inl ⟨0, rfl⟩
  | append_singleton x' b ih =>
    rcases ih with ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, w, rfl⟩
    · cases b
      · exact Or.inl ⟨i + 1, List.replicate_succ'.symm⟩
      · exact Or.inr (Or.inl ⟨i, 0, rfl⟩)
    · cases b
      · exact Or.inr (Or.inr ⟨i, j, [], rfl⟩)
      · exact Or.inr (Or.inl ⟨i, j + 1, by rw [List.append_assoc, ← List.replicate_succ']⟩)
    · exact Or.inr (Or.inr ⟨i, j, w ++ [b], by simp [List.append_assoc]⟩)

/-- Acceptance probability of `exampleRatAcceptor` vanishes on every word not of the form
`a^i b^j` with `j \ge 1`. -/
theorem exampleRatAcceptor_acceptProb_eq_zero_of_not_form (x : List Bool)
    (hx : ¬ ∃ i j : ℕ, x = List.replicate i false ++ List.replicate (j + 1) true) :
    exampleRatAcceptor.acceptProb x = 0 := by
  rcases list_bool_trichotomy x with ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, w, rfl⟩
  · rw [StochasticAcceptor.acceptProb_def]
    simp [StateDistribution.single_apply, exampleRatAcceptor_wordMatrix_false_row0]
  · exact (hx ⟨i, j, rfl⟩).elim
  · rw [StochasticAcceptor.acceptProb_def, StochasticAcceptor.wordMatrix_append]
    have hcol : ∀ c : Fin 5, c = 0 ∨ c = 1 →
        (exampleRatAcceptor.wordMatrix (List.replicate i false ++ List.replicate (j + 1) true))
          0 c = 0 := by
      intro c hc; rw [StochasticAcceptor.wordMatrix_append, Matrix.mul_apply, Fin.sum_univ_five]
      rcases hc with rfl | rfl <;>
        simp [exampleRatAcceptor_wordMatrix_false_row0, exampleRatAcceptor_wordMatrix_true_succ]
    simp only [StateDistribution.single_apply, exampleRatAcceptor_init,
      StochasticAcceptor.finalVec_apply, exampleRatAcceptor_final, Fin.sum_univ_five,
      Matrix.mul_apply, hcol 0 (Or.inl rfl), hcol 1 (Or.inr rfl),
      exampleRatAcceptor_wordMatrix_false_cons_sink w 2 (Or.inl rfl) 3,
      exampleRatAcceptor_wordMatrix_false_cons_sink w 3 (Or.inr (Or.inl rfl)) 3,
      exampleRatAcceptor_wordMatrix_false_cons_sink w 4 (Or.inr (Or.inr rfl)) 3]
    norm_num

/-- At cut point `1 / 2`, `exampleRatAcceptor` recognizes
`\{a^i b^j \mid i \ge 0,\, j \ge i + 2\}`. -/
theorem exampleRatAcceptor_acceptedLanguage_half :
    exampleRatAcceptor.acceptedLanguage (1 / 2) =
      ({ x : List Bool | ∃ i j : ℕ, i + 2 ≤ j ∧
        x = List.replicate i false ++ List.replicate j true } : Language Bool) := by
  ext x; change 1 / 2 < exampleRatAcceptor.acceptProb x ↔
    ∃ i j : ℕ, i + 2 ≤ j ∧ x = List.replicate i false ++ List.replicate j true
  by_cases hform : ∃ i j : ℕ, x = List.replicate i false ++ List.replicate (j + 1) true
  · obtain ⟨i, j, rfl⟩ := hform
    rw [exampleRatAcceptor_acceptProb_false_pow_append_true_pow]
    refine ⟨fun hlt ↦ ⟨i, j + 1, ?_, rfl⟩, fun ⟨i', j', hij, heq⟩ ↦ ?_⟩
    · have hpow : (1 / 2 : ℝ) ^ (j + 1) < (1 / 2 : ℝ) ^ (i + 1) := by linarith
      have hlt_exp : i + 1 < j + 1 :=
        (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).1 hpow
      omega
    · have hfalse := congrArg (List.count false) heq
      have htrue := congrArg (List.count true) heq
      simp [List.count_replicate] at hfalse htrue
      have hpow : (1 / 2 : ℝ) ^ (j + 1) < (1 / 2 : ℝ) ^ (i + 1) :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
      linarith
  · rw [exampleRatAcceptor_acceptProb_eq_zero_of_not_form x hform]
    refine ⟨fun hlt ↦ by linarith, fun ⟨i, j, hij, hx⟩ ↦ False.elim (hform ?_)⟩
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact ⟨i, j', hx⟩

/-- The language recognized by `exampleRatAcceptor` at cut point `1 / 2` is not regular. -/
theorem exampleRatAcceptor_not_isRegular :
    ¬ (exampleRatAcceptor.acceptedLanguage (1 / 2)).IsRegular := by
  rw [exampleRatAcceptor_acceptedLanguage_half]
  set L : Language Bool :=
    { x : List Bool | ∃ i j : ℕ, i + 2 ≤ j ∧ x = List.replicate i false ++ List.replicate j true }
  rw [Language.isRegular_iff_finite_range_leftQuotient]
  have hlt_ne : ∀ a b : ℕ, a < b →
      L.leftQuotient (List.replicate a false) ≠ L.leftQuotient (List.replicate b false) := by
    intro a b hab heq
    have hz₁ : List.replicate (a + 2) true ∈ L.leftQuotient (List.replicate a false) :=
      ⟨a, a + 2, le_rfl, rfl⟩
    have hz₂ : List.replicate (a + 2) true ∈ L.leftQuotient (List.replicate b false) := heq ▸ hz₁
    obtain ⟨i', j', hij', hrep⟩ := hz₂
    have hfalse := congrArg (List.count false) hrep
    have htrue := congrArg (List.count true) hrep
    simp [List.count_replicate] at hfalse htrue; omega
  have hinj : Function.Injective (fun i : ℕ ↦ L.leftQuotient (List.replicate i false)) := by
    intro i₁ i₂ heq
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hlt
    · exact (hlt_ne i₁ i₂ hlt heq).elim
    · rfl
    · exact (hlt_ne i₂ i₁ hlt heq.symm).elim
  exact (Set.infinite_range_of_injective hinj).mono
    (by rintro _ ⟨i, rfl⟩; exact ⟨List.replicate i false, rfl⟩)

end ExampleRat

end Papers.arxiv_2103_14423
