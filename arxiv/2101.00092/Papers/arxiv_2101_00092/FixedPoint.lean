module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijin Zhang, Honggang Li, Maoming Jin,
   Zongbing Lin, "Fuzzy Rate Analysis of Operators and its Applications in Linear Spaces",
   arXiv:2101.00092 (v1), https://arxiv.org/abs/2101.00092. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2101_00092.Defs

import Mathlib.Tactic.Linarith

/-!
# Section 4: Refutation of Lemma 4.1 and Theorem 4.3 (Fixed Point Existence)

This module formalizes the analysis of Section 4 (`main.tex:444-540`, `arXiv:2101.00092v1`):

1. **Lemma 4.1 (`main.tex:450-465`)**: formally disproved under standard Lean axioms (retaining all
   standing and local hypotheses, even for a linear operator `x ↦ 2 * x` on `ℝ`, a singleton
   family of strictly positive injective membership functions, `δ = 1`, and finite fuzzy rates
   everywhere), together with a joint non-vacuity witness.
2. **Definition 4.2 (`main.tex:516-519`)**: quasi-fixed point API imported from `Defs.lean`,
   bridged to `Function.IsFixedPt`.
3. **Theorem 4.3 (`main.tex:528-539`)**:
   - The sound first conclusion (`Function.IsFixedPt B (B^[n - 1] y)` assuming `Injective F₀`,
     `1 ≤ n`, and `F₀ (B^[n] y) = F₀ (B^[n - 1] y)`) is proved unconditionally.
   - The literal second conclusion (`Function.IsFixedPt (B^[n]) y`) is formally disproved under
     standard Lean axioms (witnessed by `B = 0` at `y = -1`, `N = 2`, `δ = 1`).
   - The proof-intended unconditioned fixed-point existence claim (without pre-assuming
     `F₀ (B^[n] y) = F₀ (B^[n - 1] y)`, relying on Lemma 4.1) is also formally disproved under
     standard Lean axioms (both for fixed-point-free `x ↦ x + 1` and for linear `x ↦ 2 * x`).

## Main declarations

- `Papers.«arxiv-2101.00092».strictIncMembership`: strictly increasing injective membership
  function `ℝ → unitInterval` bounded in `(1 / 2, 1)`.
- `Papers.«arxiv-2101.00092».lemma_4_1_hypotheses_nonvacuous`,
  `Papers.«arxiv-2101.00092».lemma_4_1_counterexample`,
  `Papers.«arxiv-2101.00092».not_lemma_4_1`.
- `Papers.«arxiv-2101.00092».theorem_4_3_first_conclusion`,
  `Papers.«arxiv-2101.00092».theorem_4_3_hypotheses_nonvacuous`,
  `Papers.«arxiv-2101.00092».not_theorem_4_3_second_conclusion`,
  `Papers.«arxiv-2101.00092».not_theorem_4_3_without_eq`.

## Source correspondence

- Lemma 4.1 (`main.tex:450-465`): `lemma_4_1_counterexample`, `not_lemma_4_1`,
  `lemma_4_1_hypotheses_nonvacuous`.
- Definition 4.2 (`main.tex:516-519`): `IsQuasiFixedPt` (from `Defs.lean`).
- Theorem 4.3 (`main.tex:528-539`): `theorem_4_3_first_conclusion`,
  `not_theorem_4_3_second_conclusion`, `not_theorem_4_3_without_eq`,
  `theorem_4_3_hypotheses_nonvacuous`.

## Formalization notes

Lemma 4.1 and Theorem 4.3 fail irreconcilably as stated; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2101_00092

open unitInterval

section WitnessMembership

private noncomputable def strictIncVal (x : ℝ) : ℝ :=
  3 / 4 + x / (4 * (|x| + 1))

private lemma strictIncVal_bounds (x : ℝ) : 1 / 2 < strictIncVal x ∧ strictIncVal x < 1 := by
  have hden : 0 < 4 * (|x| + 1) := by positivity
  have h1 : -(4 * (|x| + 1)) < 4 * x := by
    have := neg_abs_le x
    linarith
  have h2 : 4 * x < 4 * (|x| + 1) := by
    have := le_abs_self x
    linarith
  have hlow : -(1 / 4 : ℝ) < x / (4 * (|x| + 1)) := by
    rw [lt_div_iff₀ hden]
    linarith
  have hhigh : x / (4 * (|x| + 1)) < 1 / 4 := by
    rw [div_lt_iff₀ hden]
    linarith
  rw [strictIncVal]
  exact ⟨by linarith, by linarith⟩

private lemma strictMono_strictIncVal : StrictMono strictIncVal := by
  intro x y hxy
  rw [strictIncVal, strictIncVal]
  have hx : 0 < 4 * (|x| + 1) := by positivity
  have hy : 0 < 4 * (|y| + 1) := by positivity
  suffices h : x / (4 * (|x| + 1)) < y / (4 * (|y| + 1)) by linarith
  rw [div_lt_div_iff₀ hx hy]
  have hmain : x * (|y| + 1) < y * (|x| + 1) := by
    rcases lt_or_ge x 0 with hx0 | hx0 <;> rcases lt_or_ge y 0 with hy0 | hy0
    · rw [abs_of_neg hx0, abs_of_neg hy0]
      linarith
    · rw [abs_of_neg hx0, abs_of_nonneg hy0]
      nlinarith
    · exfalso; linarith
    · rw [abs_of_nonneg hx0, abs_of_nonneg hy0]
      nlinarith
  nlinarith

/-- A strictly increasing, injective membership function `ℝ → unitInterval` taking values strictly
inside `(1 / 2, 1)`. -/
noncomputable def strictIncMembership (x : ℝ) : unitInterval :=
  ⟨strictIncVal x, ⟨by linarith [(strictIncVal_bounds x).1], (strictIncVal_bounds x).2.le⟩⟩

/-- Real-valued coercion of `strictIncMembership x`. -/
lemma coe_strictIncMembership (x : ℝ) :
    (strictIncMembership x : ℝ) = 3 / 4 + x / (4 * (|x| + 1)) := by
  unfold strictIncMembership strictIncVal
  rfl

/-- `strictIncMembership` is strictly positive everywhere on `ℝ`. -/
theorem strictIncMembership_pos (x : ℝ) : 0 < strictIncMembership x := by
  rw [← unitInterval.coe_pos]
  change 0 < strictIncVal x
  linarith [(strictIncVal_bounds x).1]

/-- `strictIncMembership` takes values strictly above `1 / 2` and below `1`. -/
theorem strictIncMembership_bounds (x : ℝ) :
    1 / 2 < (strictIncMembership x : ℝ) ∧ (strictIncMembership x : ℝ) < 1 :=
  strictIncVal_bounds x

/-- `strictIncMembership` is strictly monotone on `ℝ`. -/
theorem strictMono_strictIncMembership : StrictMono strictIncMembership := by
  intro x y hxy
  rw [← Subtype.coe_lt_coe]
  exact strictMono_strictIncVal hxy

/-- `strictIncMembership` is injective on `ℝ`. -/
theorem injective_strictIncMembership : Function.Injective strictIncMembership :=
  strictMono_strictIncMembership.injective

end WitnessMembership

section Lemma41

/-- Concrete counterexample showing that finite fuzzy rates everywhere together with uniform
lower bounds `1 ≤ fuzzyRateReal (B^[n]) FSet 1` do not force stabilization of any membership
function along the orbit: for the linear operator `B(x) = 2x` on `ℝ`, `y = 1`, and the singleton
family `{strictIncMembership}`, every rate is finite and `≥ 1`, yet `F (B^[n] 1) ≠ F (B^[n - 1] 1)`
for every `n ≥ 1`. -/
theorem lemma_4_1_counterexample :
    let B : ℝ →ₗ[ℝ] ℝ := 2 • LinearMap.id
    let FSet : Set (ℝ → unitInterval) := {strictIncMembership}
    FSet.Nonempty ∧
      (∀ F ∈ FSet, ∀ x : ℝ, 0 < F x) ∧
      (∀ z : ℝ, HasFuzzyRate B FSet z) ∧
      (∀ n : ℕ, HasFuzzyRate (B^[n]) FSet 1 ∧ 1 ≤ fuzzyRateReal (B^[n]) FSet 1) ∧
      (∀ F ∈ FSet, ∀ n : ℕ, 1 ≤ n → F (B^[n] 1) ≠ F (B^[n - 1] 1)) := by
  intro B FSet
  have hBiter : ∀ n : ℕ, B^[n] 1 = (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [B, two_mul, pow_succ']
  refine ⟨Set.singleton_nonempty _, ?_, ?_, ?_, ?_⟩
  · intro F hF x
    rw [Set.mem_singleton_iff.mp hF]
    exact strictIncMembership_pos x
  · intro z
    exact hasFuzzyRate_singleton (strictIncMembership_pos z)
  · intro n
    refine ⟨hasFuzzyRate_singleton (strictIncMembership_pos 1), ?_⟩
    rw [fuzzyRateReal_singleton (strictIncMembership_pos 1), hBiter n]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hmono : (strictIncMembership 1 : ℝ) ≤ (strictIncMembership ((2 : ℝ) ^ n) : ℝ) :=
      Subtype.coe_le_coe.mpr (strictMono_strictIncMembership.monotone hpow)
    have hpos : 0 < (strictIncMembership 1 : ℝ) :=
      unitInterval.coe_pos.mpr (strictIncMembership_pos 1)
    exact (one_le_div hpos).mpr hmono
  · intro F hF n hn
    rw [Set.mem_singleton_iff.mp hF, hBiter n, hBiter (n - 1)]
    have hlt : (2 : ℝ) ^ (n - 1) < (2 : ℝ) ^ n := by
      apply pow_lt_pow_right₀ (by norm_num)
      omega
    exact (strictMono_strictIncMembership hlt).ne'

/-- Non-vacuity witness showing that the orbit-rate hypotheses (`0 < δ ≤ 1`, `1 ≤ N`, finite fuzzy
rates everywhere, and `δ ≤ fuzzyRateReal (B^[n]) FSet y` for `n ≥ N`) are jointly inhabited on a
nontrivial real linear space with a linear operator and strictly positive membership functions. -/
theorem lemma_4_1_hypotheses_nonvacuous :
    ∃ (B : ℝ →ₗ[ℝ] ℝ) (FSet : Set (ℝ → unitInterval)) (y δ : ℝ) (N : ℕ),
      FSet.Nonempty ∧ (∀ F ∈ FSet, ∀ x : ℝ, 0 < F x) ∧ 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ N ∧
        (∀ z : ℝ, HasFuzzyRate B FSet z) ∧
        (∀ n : ℕ, N ≤ n → HasFuzzyRate (B^[n]) FSet y ∧ δ ≤ fuzzyRateReal (B^[n]) FSet y) := by
  refine ⟨2 • LinearMap.id, {strictIncMembership}, 1, 1, 1, ?_⟩
  rcases lemma_4_1_counterexample with ⟨hne, hpos, hrate, hiter, _⟩
  exact ⟨hne, hpos, zero_lt_one, le_rfl, le_rfl, hrate, fun n _ ↦ hiter n⟩

/-- Formal disproof under standard Lean axioms showing that finite fuzzy rates and uniform lower
bounds `δ ≤ fuzzyRateReal (B^[n]) FSet y` (`0 < δ ≤ 1`, `1 ≤ N`) do not imply the existence of
`F₀ ∈ FSet` satisfying `F₀ (B^[n] y) = F₀ (B^[n - 1] y)` for all `n ≥ N` (even when `B` is
linear and every `F ∈ FSet` is strictly positive everywhere). -/
theorem not_lemma_4_1 :
    ¬ (∀ (X : Type) [AddCommGroup X] [Module ℝ X] [Nontrivial X]
        (B : X →ₗ[ℝ] X) (FSet : Set (X → unitInterval)) (y : X) (δ : ℝ) (N : ℕ),
        FSet.Nonempty →
        (∀ F ∈ FSet, ∀ x : X, 0 < F x) →
        0 < δ → δ ≤ 1 → 1 ≤ N →
        (∀ z : X, HasFuzzyRate B FSet z) →
        (∀ n : ℕ, N ≤ n → HasFuzzyRate (B^[n]) FSet y ∧ δ ≤ fuzzyRateReal (B^[n]) FSet y) →
        ∃ F₀ ∈ FSet, ∀ n : ℕ, N ≤ n → F₀ (B^[n] y) = F₀ (B^[n - 1] y)) := by
  intro h
  rcases lemma_4_1_counterexample with ⟨hne, hpos, hrate, hiter, hne_eq⟩
  obtain ⟨F₀, hF₀, hstab⟩ := h ℝ (2 • LinearMap.id) {strictIncMembership} 1 1 1 hne hpos
    zero_lt_one le_rfl le_rfl hrate (fun n _ ↦ hiter n)
  exact hne_eq F₀ hF₀ 1 le_rfl (hstab 1 le_rfl)

/-- Even weakening the orbit stabilization target to require `F₀ (B^[n] y) = F₀ (B^[n - 1] y)` for
only a single index `n ≥ N` remains false under the same hypotheses. -/
theorem not_lemma_4_1_exists :
    ¬ (∀ (X : Type) [AddCommGroup X] [Module ℝ X] [Nontrivial X]
        (B : X →ₗ[ℝ] X) (FSet : Set (X → unitInterval)) (y : X) (δ : ℝ) (N : ℕ),
        FSet.Nonempty →
        (∀ F ∈ FSet, ∀ x : X, 0 < F x) →
        0 < δ → δ ≤ 1 → 1 ≤ N →
        (∀ z : X, HasFuzzyRate B FSet z) →
        (∀ n : ℕ, N ≤ n → HasFuzzyRate (B^[n]) FSet y ∧ δ ≤ fuzzyRateReal (B^[n]) FSet y) →
        ∃ F₀ ∈ FSet, ∃ n : ℕ, N ≤ n ∧ F₀ (B^[n] y) = F₀ (B^[n - 1] y)) := by
  intro h
  rcases lemma_4_1_counterexample with ⟨hne, hpos, hrate, hiter, hne_eq⟩
  obtain ⟨F₀, hF₀, n, hn, hstab⟩ := h ℝ (2 • LinearMap.id) {strictIncMembership} 1 1 1 hne hpos
    zero_lt_one le_rfl le_rfl hrate (fun n _ ↦ hiter n)
  exact hne_eq F₀ hF₀ n hn hstab

end Lemma41

section Theorem43

/-- If `F₀` is injective and `F₀ (B^[n] y) = F₀ (B^[n - 1] y)` with `1 ≤ n`, then `B^[n - 1] y`
is a fixed point of `B`. -/
theorem theorem_4_3_first_conclusion {X : Type*} {B : X → X} {F₀ : X → unitInterval}
    {y : X} {n : ℕ} (hn : 1 ≤ n) (hinj : Function.Injective F₀)
    (heq : F₀ (B^[n] y) = F₀ (B^[n - 1] y)) :
    Function.IsFixedPt B (B^[n - 1] y) := by
  have hiter : B^[n] y = B (B^[n - 1] y) := by
    have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel hn
    conv_lhs => rw [← hsucc, Function.iterate_succ_apply']
  exact hinj (hiter ▸ heq)

/-- Non-vacuity witness showing that the orbit-rate hypotheses together with an injective
`F₀ ∈ FSet` stabilizing `F₀ (B^[n] y) = F₀ (B^[n - 1] y)` for `n ≥ N` (`1 ≤ N`) are jointly
inhabited on a nontrivial real linear space. -/
theorem theorem_4_3_hypotheses_nonvacuous :
    ∃ (B : ℝ →ₗ[ℝ] ℝ) (FSet : Set (ℝ → unitInterval)) (y δ : ℝ) (N : ℕ),
      FSet.Nonempty ∧ (∀ F ∈ FSet, ∀ x : ℝ, 0 < F x) ∧ 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ N ∧
        (∀ z : ℝ, HasFuzzyRate B FSet z) ∧
        (∀ n : ℕ, N ≤ n → HasFuzzyRate (B^[n]) FSet y ∧ δ ≤ fuzzyRateReal (B^[n]) FSet y) ∧
        (∃ F₀ ∈ FSet, Function.Injective F₀ ∧
          ∀ n : ℕ, N ≤ n → F₀ (B^[n] y) = F₀ (B^[n - 1] y)) := by
  refine ⟨0, {strictIncMembership}, -1, 1, 2, Set.singleton_nonempty _, ?_, zero_lt_one, le_rfl,
    by decide, ?_, ?_, strictIncMembership, Set.mem_singleton _, injective_strictIncMembership, ?_⟩
  · intro F hF x
    rw [Set.mem_singleton_iff.mp hF]
    exact strictIncMembership_pos x
  · intro z
    exact hasFuzzyRate_singleton (strictIncMembership_pos z)
  · intro n hn
    have hn0 : n ≠ 0 := by omega
    have hzero : ((0 : ℝ →ₗ[ℝ] ℝ)^[n]) (-1) = 0 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      rw [Function.iterate_succ_apply']
      simp
    refine ⟨hasFuzzyRate_singleton (strictIncMembership_pos (-1)), ?_⟩
    rw [fuzzyRateReal_singleton (strictIncMembership_pos (-1)), hzero]
    have hmono : (strictIncMembership (-1) : ℝ) ≤ (strictIncMembership 0 : ℝ) :=
      Subtype.coe_le_coe.mpr (strictMono_strictIncMembership.monotone (by norm_num))
    have hpos : 0 < (strictIncMembership (-1) : ℝ) :=
      unitInterval.coe_pos.mpr (strictIncMembership_pos (-1))
    exact (one_le_div hpos).mpr hmono
  · intro n hn
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 1 ≠ 0)
    have hn1 : n = k + 2 := by omega
    rw [hn1]
    simp [Function.iterate_succ_apply']

/-- Formal disproof showing that even when `B = 0` is linear, `1 ≤ N = 2`, `δ = 1`, `F₀` is
injective and strictly positive everywhere, all fuzzy rates are finite and `≥ δ`, and
`F₀ (B^[n] y) = F₀ (B^[n - 1] y)` holds for all `n ≥ N`, `y` need not be a fixed point of
`B^[n]`. -/
theorem not_theorem_4_3_second_conclusion :
    ¬ (∀ (X : Type) [AddCommGroup X] [Module ℝ X] [Nontrivial X]
        (B : X →ₗ[ℝ] X) (FSet : Set (X → unitInterval)) (y : X) (δ : ℝ) (N : ℕ),
        FSet.Nonempty →
        (∀ F ∈ FSet, ∀ x : X, 0 < F x) →
        0 < δ → δ ≤ 1 → 1 ≤ N →
        (∀ z : X, HasFuzzyRate B FSet z) →
        (∀ n : ℕ, N ≤ n → HasFuzzyRate (B^[n]) FSet y ∧ δ ≤ fuzzyRateReal (B^[n]) FSet y) →
        (∃ F₀ ∈ FSet, Function.Injective F₀ ∧
          ∀ n : ℕ, N ≤ n → F₀ (B^[n] y) = F₀ (B^[n - 1] y)) →
        ∀ n : ℕ, N ≤ n → Function.IsFixedPt (B^[n]) y) := by
  intro h
  have hzero : ((0 : ℝ →ₗ[ℝ] ℝ)^[2]) (-1) = 0 := by
    simp [Function.iterate_succ_apply']
  have hrate0 : ∀ z : ℝ, HasFuzzyRate (0 : ℝ →ₗ[ℝ] ℝ) {strictIncMembership} z := fun z ↦
    hasFuzzyRate_singleton (strictIncMembership_pos z)
  have hiter0 : ∀ n : ℕ, 2 ≤ n →
      HasFuzzyRate ((0 : ℝ →ₗ[ℝ] ℝ)^[n]) {strictIncMembership} (-1) ∧
        (1 : ℝ) ≤ fuzzyRateReal ((0 : ℝ →ₗ[ℝ] ℝ)^[n]) {strictIncMembership} (-1) := by
    intro n hn
    have hzn : ((0 : ℝ →ₗ[ℝ] ℝ)^[n]) (-1) = 0 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [hk, Function.iterate_succ_apply']
      simp
    refine ⟨hasFuzzyRate_singleton (strictIncMembership_pos (-1)), ?_⟩
    rw [fuzzyRateReal_singleton (strictIncMembership_pos (-1)), hzn]
    have hmono : (strictIncMembership (-1) : ℝ) ≤ (strictIncMembership 0 : ℝ) :=
      Subtype.coe_le_coe.mpr (strictMono_strictIncMembership.monotone (by norm_num))
    have hp : 0 < (strictIncMembership (-1) : ℝ) :=
      unitInterval.coe_pos.mpr (strictIncMembership_pos (-1))
    exact (one_le_div hp).mpr hmono
  have heq0 : ∀ n : ℕ, 2 ≤ n →
      strictIncMembership (((0 : ℝ →ₗ[ℝ] ℝ)^[n]) (-1)) =
        strictIncMembership (((0 : ℝ →ₗ[ℝ] ℝ)^[n - 1]) (-1)) := by
    intro n hn
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 1 ≠ 0)
    have hn2 : n = k + 2 := by omega
    rw [hn2]
    simp [Function.iterate_succ_apply']
  have hfix := h ℝ 0 {strictIncMembership} (-1) 1 2 (Set.singleton_nonempty _)
    (fun F hF x ↦ by rw [Set.mem_singleton_iff.mp hF]; exact strictIncMembership_pos x)
    zero_lt_one le_rfl (by decide) hrate0 hiter0
    ⟨strictIncMembership, Set.mem_singleton _, injective_strictIncMembership, heq0⟩ 2 le_rfl
  rw [Function.IsFixedPt, hzero] at hfix
  norm_num at hfix

/-- Formal disproof showing that without pre-assuming `F₀ (B^[n] y) = F₀ (B^[n - 1] y)`, the
orbit-rate hypotheses together with an injective `F₀ ∈ FSet` do not guarantee a fixed point of
`B`: the translation operator `x ↦ x + 1` on `ℝ` satisfies all rate hypotheses with
`strictIncMembership` and `δ = 1`, yet admits no fixed point anywhere in `ℝ`. -/
theorem not_theorem_4_3_without_eq :
    ¬ (∀ (X : Type) [AddCommGroup X] [Module ℝ X] [Nontrivial X]
        (B : X → X) (FSet : Set (X → unitInterval)) (y : X) (δ : ℝ) (N : ℕ),
        FSet.Nonempty →
        (∀ F ∈ FSet, ∀ x : X, 0 < F x) →
        0 < δ → δ ≤ 1 → 1 ≤ N →
        (∀ z : X, HasFuzzyRate B FSet z) →
        (∀ n : ℕ, N ≤ n → HasFuzzyRate (B^[n]) FSet y ∧ δ ≤ fuzzyRateReal (B^[n]) FSet y) →
        (∃ F₀ ∈ FSet, Function.Injective F₀) →
        ∃ z : X, Function.IsFixedPt B z) := by
  intro h
  let B : ℝ → ℝ := fun x ↦ x + 1
  have hBiter : ∀ n : ℕ, B^[n] 0 = (n : ℝ) := by
    intro n
    induction n with
    | zero => simp [B]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [B, Nat.cast_succ]
  have hiter : ∀ n : ℕ, 1 ≤ n →
      HasFuzzyRate (B^[n]) {strictIncMembership} 0 ∧
        (1 : ℝ) ≤ fuzzyRateReal (B^[n]) {strictIncMembership} 0 := by
    intro n _
    refine ⟨hasFuzzyRate_singleton (strictIncMembership_pos 0), ?_⟩
    rw [fuzzyRateReal_singleton (strictIncMembership_pos 0), hBiter n]
    have hmono : (strictIncMembership 0 : ℝ) ≤ (strictIncMembership (n : ℝ) : ℝ) :=
      Subtype.coe_le_coe.mpr (strictMono_strictIncMembership.monotone (Nat.cast_nonneg n))
    have hp : 0 < (strictIncMembership 0 : ℝ) :=
      unitInterval.coe_pos.mpr (strictIncMembership_pos 0)
    exact (one_le_div hp).mpr hmono
  obtain ⟨z, hz⟩ := h ℝ B {strictIncMembership} 0 1 1 (Set.singleton_nonempty _)
    (fun F hF x ↦ by rw [Set.mem_singleton_iff.mp hF]; exact strictIncMembership_pos x)
    zero_lt_one le_rfl le_rfl (fun x ↦ hasFuzzyRate_singleton (strictIncMembership_pos x))
    hiter ⟨strictIncMembership, Set.mem_singleton _, injective_strictIncMembership⟩
  rw [Function.IsFixedPt] at hz
  dsimp only [B] at hz
  linarith

/-- Even restricted to linear operators `B : X →ₗ[ℝ] X`, the orbit-rate hypotheses together with
an injective `F₀ ∈ FSet` (without pre-assuming `F₀ (B^[n] y) = F₀ (B^[n - 1] y)`) fail to produce
a fixed point on the orbit `{B^[k] y}`. -/
theorem not_theorem_4_3_linear_orbit_without_eq :
    ¬ (∀ (X : Type) [AddCommGroup X] [Module ℝ X] [Nontrivial X]
        (B : X →ₗ[ℝ] X) (FSet : Set (X → unitInterval)) (y : X) (δ : ℝ) (N : ℕ),
        FSet.Nonempty →
        (∀ F ∈ FSet, ∀ x : X, 0 < F x) →
        0 < δ → δ ≤ 1 → 1 ≤ N →
        (∀ z : X, HasFuzzyRate B FSet z) →
        (∀ n : ℕ, N ≤ n → HasFuzzyRate (B^[n]) FSet y ∧ δ ≤ fuzzyRateReal (B^[n]) FSet y) →
        (∃ F₀ ∈ FSet, Function.Injective F₀) →
        ∃ n : ℕ, N ≤ n ∧ Function.IsFixedPt B (B^[n - 1] y)) := by
  intro h
  rcases lemma_4_1_counterexample with ⟨hne, hpos, hrate, hiter, _⟩
  obtain ⟨n, hn, hfix⟩ := h ℝ (2 • LinearMap.id) {strictIncMembership} 1 1 1 hne hpos
    zero_lt_one le_rfl le_rfl hrate (fun k _ ↦ hiter k)
    ⟨strictIncMembership, Set.mem_singleton _, injective_strictIncMembership⟩
  have hBiter : ∀ k : ℕ, ((2 • LinearMap.id : ℝ →ₗ[ℝ] ℝ)^[k]) 1 = (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [two_mul, pow_succ']
  rw [Function.IsFixedPt, hBiter (n - 1)] at hfix
  simp only [two_smul, LinearMap.add_apply, LinearMap.id_apply] at hfix
  have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  linarith

end Theorem43

end Papers.arxiv_2101_00092
