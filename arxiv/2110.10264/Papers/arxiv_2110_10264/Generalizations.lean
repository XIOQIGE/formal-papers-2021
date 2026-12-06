module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Xu, Melis Bolat, Elif Kaya, Serkan
   Onar, Bayram Ali Ersoy, Kostaq Hila, "$r$-Hyperideals and Generalizations of $r$-Hyperideals
   in Krasner Hyperrings", arXiv:2110.10264 (v2), https://arxiv.org/abs/2110.10264. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_10264.Defs
public import Mathlib.RingTheory.Ideal.Span

/-!
# Generalizations of $r$-Hyperideals in Commutative Krasner Hyperrings

This module formalizes Section 4 of Xu, Bolat, Kaya, Onar, Ersoy, and Hila (`arXiv:2110.10264v2`),
developing $\phi$-prime, $\phi$-primary, $\phi$-$r$-, $\phi$-$pr$-, $\phi$-pure, $\phi$-von
Neumann regular, and strongly $\phi$-$r$-hyperideals in commutative Krasner hyperrings, under
standard Lean axioms:

1. **Definitions 9–12 and standard $\phi$-specializations**:
   hyperideal powers `hyperidealPow`, underlying sets `phiSet`, specializations `phiEmpty`,
   `phiZero`, `phiOne`, `phiPow`, and `phiOmega`, and predicates `IsPhiPrime`, `IsPhiPrimary`,
   `IsPhiRHyperideal`, `IsPhiPRHyperideal`, `IsPhiPure`, `IsPhiVNRegular`, and
   `IsStronglyPhiRHyperideal`.
2. **Comparison and colon characterizations (Theorems 9–10 and Erratum 2)**:
   monotone dependence on $\phi$, implication to $\phi$-$pr$-hyperideals, the hierarchy from
   $r$-hyperideals to weakly, $\omega$-, $(n+1)$-almost, $n$-almost, and almost $r$-hyperideals,
   implications from $\phi$-pure and $\phi$-von Neumann regular hyperideals, the colon
   characterization over regular elements, and a counterexample on `DiscreteHyper ℤ` showing that
   restricting Theorem 10(iii) to `r(R) \ N` fails.
3. **Strong $\phi$-$r$-hyperideals, zero divisors, and quotients (Theorems 11–18)**:
   relation between strongly $\phi$-$r$- and $\phi$-$r$-hyperideals (including under the strong
   annihilator condition), containment in `zd(R)` when $\phi(N)$ is an $r$-hyperideal, collapse
   to $r$-hyperideals when $\phi(N) \subseteq N$ is an $r$-hyperideal, and quotient transfer
   along `phiQuot`.
4. **Colon hyperideals and directed unions (Theorem 19, Erratum 6, and Corollary 4)**:
   preservation of $\phi$-$r$-hyperideals under colon `(N : A)` with the necessary bridge
   hypothesis, a counterexample on `DiscreteHyper ℤ` without that bridge hypothesis, and stability
   under directed unions.

## Main declarations
- `Papers.arxiv_2110_10264.hyperidealPow`, `Papers.arxiv_2110_10264.hyperidealPow_succ_le`,
  `Papers.arxiv_2110_10264.phiSet`, `Papers.arxiv_2110_10264.phiEmpty`,
  `Papers.arxiv_2110_10264.phiZero`, `Papers.arxiv_2110_10264.phiOne`,
  `Papers.arxiv_2110_10264.phiPow`, `Papers.arxiv_2110_10264.phiOmega`: hyperideal powers,
  $\phi$-operators, and their carrier sets.
- `Papers.arxiv_2110_10264.IsPhiPrime`, `Papers.arxiv_2110_10264.IsPhiPrimary`,
  `Papers.arxiv_2110_10264.IsPhiRHyperideal`, `Papers.arxiv_2110_10264.IsPhiPRHyperideal`,
  `Papers.arxiv_2110_10264.IsPhiPure`, `Papers.arxiv_2110_10264.IsPhiVNRegular`,
  `Papers.arxiv_2110_10264.IsStronglyPhiRHyperideal`: generalized hyperideal predicates.
- `Papers.arxiv_2110_10264.theorem_9_i`, `Papers.arxiv_2110_10264.theorem_9_ii`,
  `Papers.arxiv_2110_10264.theorem_9_iii`, `Papers.arxiv_2110_10264.theorem_9_iv`,
  `Papers.arxiv_2110_10264.theorem_9_v`: comparison and hierarchy theorems.
- `Papers.arxiv_2110_10264.theorem_10`,
  `Papers.arxiv_2110_10264.theorem_10_counterexample`: colon characterization and counterexample.
- `Papers.arxiv_2110_10264.theorem_11`, `Papers.arxiv_2110_10264.theorem_12`,
  `Papers.arxiv_2110_10264.theorem_13`, `Papers.arxiv_2110_10264.theorem_14`,
  `Papers.arxiv_2110_10264.theorem_15`, `Papers.arxiv_2110_10264.theorem_16`:
  strong $\phi$-$r$-hyperideals and zero-divisor characterizations.
- `Papers.arxiv_2110_10264.phiQuot`, `Papers.arxiv_2110_10264.theorem_17`,
  `Papers.arxiv_2110_10264.theorem_18`: quotient $\phi$-operator and quotient transfer theorems.
- `Papers.arxiv_2110_10264.theorem_19`,
  `Papers.arxiv_2110_10264.theorem_19_counterexample`, `Papers.arxiv_2110_10264.corollary_4`:
  colon stability, counterexample, and directed-union stability.

## Source correspondence
- Paper: Peng Xu, Melis Bolat, Elif Kaya, Serkan Onar, Bayram Ali Ersoy, Kostaq Hila,
  "$r$-Hyperideals and Generalizations of $r$-Hyperideals in Krasner Hyperrings",
  `arXiv:2110.10264v2`, Section 4 (`main.tex:768-1026`).

## Formalization Notes
- Theorem 10 (`main.tex:845-854`): restricting `r` in (ii)–(iii) to `r(R) \ N` breaks `(iii) → (i)`
  (witnessed by `theorem_10_counterexample` over `DiscreteHyper ℤ`); see
  `README.md#formalization-notes`.
- Theorem 19 (`main.tex:1004-1007`): requires the compatibility condition
  `(∀ c ∈ A, x * c ∈ ϕ(N)) → x ∈ ϕ(N : A)` (witnessed by `theorem_19_counterexample` over
  `DiscreteHyper ℤ`); see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2110_10264

public section

/-! ### Section 1: Hyperideal Powers and $\phi$-Operators -/

section HyperidealPowers
variable {R : Type*} [NonUnitalKrasnerHyperring R]

/-- The `n`-th power `J ^ n` of a hyperideal `J`, with `J ^ 0 = ⊤` and `J ^ (n + 1) = J ^ n * J`. -/
@[expose] def hyperidealPow (J : Hyperideal R) : ℕ → Hyperideal R
  | 0 => ⊤
  | n + 1 => hyperidealPow J n * J

/-- Scoped natural-number power notation `J ^ n` on `Hyperideal R`. -/
scoped instance instPowHyperideal : Pow (Hyperideal R) ℕ :=
  ⟨hyperidealPow⟩

/-- Zeroth power of a hyperideal is `⊤`. -/
@[simp] theorem hyperidealPow_zero (J : Hyperideal R) : J ^ (0 : ℕ) = ⊤ := rfl

/-- Successor power of a hyperideal satisfies `J ^ (n + 1) = J ^ n * J`. -/
@[simp] theorem hyperidealPow_succ (J : Hyperideal R) (n : ℕ) : J ^ (n + 1) = J ^ n * J := rfl

/-- Successive powers of a hyperideal decrease: `J ^ (n + 1) ≤ J ^ n`. -/
theorem hyperidealPow_succ_le (J : Hyperideal R) (n : ℕ) : J ^ (n + 1) ≤ J ^ n := by
  rw [hyperidealPow_succ]; exact Hyperideal.mul_le_left

/-- Powers of a hyperideal are antitone in the exponent: `m ≤ n → J ^ n ≤ J ^ m`. -/
theorem hyperidealPow_antitone (J : Hyperideal R) {m n : ℕ} (hmn : m ≤ n) :
    J ^ n ≤ J ^ m := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    exact le_rfl
  | succ k ih =>
    rcases Nat.of_le_succ hmn with hmk | rfl
    · exact (hyperidealPow_succ_le J k).trans (ih hmk)
    · exact le_rfl

/-- Every power `J ^ n` with `n ≥ 2` is contained in `J ^ 2`. -/
theorem hyperidealPow_le_two (J : Hyperideal R) {n : ℕ} (hn : 2 ≤ n) : J ^ n ≤ J ^ 2 :=
  hyperidealPow_antitone J hn

end HyperidealPowers

section PhiOperators
variable {R : Type*} [NonUnitalKrasnerHyperring R]

/-- Underlying subset `phiSet ϕ N ⊆ R` associated to `ϕ : Hyperideal R → WithBot (Hyperideal R)`
at `N : Hyperideal R`, returning `∅` when `ϕ N = ⊥` and `(K : Set R)` when
`ϕ N = WithBot.some K`. -/
@[expose] def phiSet (ϕ : Hyperideal R → WithBot (Hyperideal R)) (N : Hyperideal R) : Set R :=
  match ϕ N with
  | ⊥ => ∅
  | WithBot.some K => (K : Set R)

/-- Unfolding lemma for `phiSet`. -/
lemma phiSet_def (ϕ : Hyperideal R → WithBot (Hyperideal R)) (N : Hyperideal R) :
    phiSet ϕ N = match ϕ N with | ⊥ => ∅ | WithBot.some K => (K : Set R) := rfl

/-- When `ϕ N = ⊥`, `phiSet ϕ N` is empty. -/
@[simp] theorem phiSet_bot {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N : Hyperideal R}
    (h : ϕ N = ⊥) : phiSet ϕ N = ∅ := by
  simp [phiSet, h]

/-- When `ϕ N = WithBot.some K`, `phiSet ϕ N` is `(K : Set R)`. -/
@[simp] theorem phiSet_coe {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N K : Hyperideal R}
    (h : ϕ N = WithBot.some K) : phiSet ϕ N = (K : Set R) := by
  simp [phiSet, h]

/-- Pointwise inequality `ψ₁ ≤ ψ₂` implies `phiSet ψ₁ N ⊆ phiSet ψ₂ N`. -/
theorem phiSet_mono {ψ₁ ψ₂ : Hyperideal R → WithBot (Hyperideal R)} (h : ψ₁ ≤ ψ₂)
    (N : Hyperideal R) : phiSet ψ₁ N ⊆ phiSet ψ₂ N := by
  have hN : ψ₁ N ≤ ψ₂ N := h N
  unfold phiSet
  cases h₁ : ψ₁ N with
  | bot => exact Set.empty_subset _
  | coe K₁ =>
    rw [h₁] at hN
    cases h₂ : ψ₂ N with
    | bot =>
      simp [h₂] at hN
    | coe K₂ =>
      rw [h₂, WithBot.coe_le_coe] at hN
      exact hN

/-- Monotonicity of `ϕ` implies `phiSet ϕ N₁ ⊆ phiSet ϕ N₂` whenever `N₁ ≤ N₂`. -/
theorem phiSet_mono_of_monotone {ϕ : Hyperideal R → WithBot (Hyperideal R)} (hϕ : Monotone ϕ)
    {N₁ N₂ : Hyperideal R} (hN : N₁ ≤ N₂) : phiSet ϕ N₁ ⊆ phiSet ϕ N₂ :=
  phiSet_mono (fun _ ↦ hϕ hN) N₁

/-- If `x ∈ phiSet ϕ N`, then `ϕ N = WithBot.some K` for some hyperideal `K` with `x ∈ K`. -/
theorem exists_eq_some_of_mem_phiSet {ϕ : Hyperideal R → WithBot (Hyperideal R)}
    {N : Hyperideal R} {x : R} (hx : x ∈ phiSet ϕ N) :
    ∃ K : Hyperideal R, ϕ N = WithBot.some K ∧ x ∈ K := by
  unfold phiSet at hx
  cases h : ϕ N with
  | bot => simp [h] at hx
  | coe K =>
    rw [h] at hx
    exact ⟨K, rfl, hx⟩

/-- The constant empty operator `ϕ_∅(J) = ∅`. -/
@[expose] def phiEmpty : Hyperideal R → WithBot (Hyperideal R) := fun _ ↦ ⊥

/-- Evaluation of `phiEmpty`. -/
@[simp] theorem phiEmpty_apply (J : Hyperideal R) : (phiEmpty J : WithBot (Hyperideal R)) = ⊥ := rfl

/-- Underlying set of `phiEmpty` is `∅`. -/
@[simp] theorem phiSet_phiEmpty (N : Hyperideal R) : phiSet phiEmpty N = ∅ := rfl

/-- The constant zero-hyperideal operator `ϕ_0(J) = ⊥`. -/
@[expose] def phiZero : Hyperideal R → WithBot (Hyperideal R) := fun _ ↦ (⊥ : Hyperideal R)

/-- Evaluation of `phiZero`. -/
@[simp] theorem phiZero_apply (J : Hyperideal R) :
    (phiZero J : WithBot (Hyperideal R)) = ((⊥ : Hyperideal R) : WithBot (Hyperideal R)) := rfl

/-- Underlying set of `phiZero` is `{0}`. -/
@[simp] theorem phiSet_phiZero (N : Hyperideal R) : phiSet phiZero N = {0} := rfl

/-- The identity operator `ϕ_1(J) = J`. -/
@[expose] def phiOne : Hyperideal R → WithBot (Hyperideal R) := fun J ↦ (J : WithBot (Hyperideal R))

/-- Evaluation of `phiOne`. -/
@[simp] theorem phiOne_apply (J : Hyperideal R) :
    (phiOne J : WithBot (Hyperideal R)) = (J : WithBot (Hyperideal R)) := rfl

/-- Underlying set of `phiOne` is `(N : Set R)`. -/
@[simp] theorem phiSet_phiOne (N : Hyperideal R) : phiSet phiOne N = (N : Set R) := rfl

/-- The `n`-th power operator `ϕ_n(J) = J ^ n`. -/
@[expose] def phiPow (n : ℕ) : Hyperideal R → WithBot (Hyperideal R) :=
  fun J ↦ (J ^ n : Hyperideal R)

/-- Evaluation of `phiPow n`. -/
@[simp] theorem phiPow_apply (n : ℕ) (J : Hyperideal R) :
    (phiPow n J : WithBot (Hyperideal R)) = ((J ^ n : Hyperideal R) : WithBot (Hyperideal R)) :=
  rfl

/-- Underlying set of `phiPow n` is `((N ^ n : Hyperideal R) : Set R)`. -/
@[simp] theorem phiSet_phiPow (n : ℕ) (N : Hyperideal R) :
    phiSet (phiPow n) N = ((N ^ n : Hyperideal R) : Set R) := rfl

/-- The `ω`-intersection operator `ϕ_ω(J) = ⨅ i : ℕ, J ^ (i + 1)`. -/
@[expose] def phiOmega : Hyperideal R → WithBot (Hyperideal R) :=
  fun J ↦ ((⨅ i : ℕ, J ^ (i + 1)) : Hyperideal R)

/-- Evaluation of `phiOmega`. -/
@[simp] theorem phiOmega_apply (J : Hyperideal R) :
    (phiOmega J : WithBot (Hyperideal R)) =
      (((⨅ i : ℕ, J ^ (i + 1)) : Hyperideal R) : WithBot (Hyperideal R)) := rfl

/-- Underlying set of `phiOmega` is `((⨅ i : ℕ, N ^ (i + 1) : Hyperideal R) : Set R)`. -/
@[simp] theorem phiSet_phiOmega (N : Hyperideal R) :
    phiSet phiOmega N = (((⨅ i : ℕ, N ^ (i + 1)) : Hyperideal R) : Set R) := rfl

/-- `phiEmpty ≤ phiZero`. -/
theorem phiEmpty_le_phiZero : (phiEmpty : Hyperideal R → WithBot (Hyperideal R)) ≤ phiZero :=
  fun _ ↦ bot_le

/-- `phiZero ≤ phiOmega`. -/
theorem phiZero_le_phiOmega : (phiZero : Hyperideal R → WithBot (Hyperideal R)) ≤ phiOmega :=
  fun _ ↦ WithBot.coe_le_coe.mpr bot_le

/-- `phiOmega ≤ phiPow (n + 1)` for every `n : ℕ`. -/
theorem phiOmega_le_phiPow_succ (n : ℕ) :
    (phiOmega : Hyperideal R → WithBot (Hyperideal R)) ≤ phiPow (n + 1) :=
  fun J ↦ WithBot.coe_le_coe.mpr (iInf_le (fun i : ℕ ↦ J ^ (i + 1)) n)

/-- `phiPow (n + 1) ≤ phiPow n` for every `n : ℕ`. -/
theorem phiPow_succ_le_phiPow (n : ℕ) :
    (phiPow (n + 1) : Hyperideal R → WithBot (Hyperideal R)) ≤ phiPow n :=
  fun J ↦ WithBot.coe_le_coe.mpr (hyperidealPow_succ_le J n)

/-- `phiPow n ≤ phiPow 2` whenever `2 ≤ n`. -/
theorem phiPow_le_phiPow_two {n : ℕ} (hn : 2 ≤ n) :
    (phiPow n : Hyperideal R → WithBot (Hyperideal R)) ≤ phiPow 2 :=
  fun J ↦ WithBot.coe_le_coe.mpr (hyperidealPow_le_two J hn)

end PhiOperators

/-! ### Section 2: Definitions 9–12 (`IsPhiPrime`, `IsPhiPrimary`, `IsPhiRHyperideal`,
`IsPhiPRHyperideal`, `IsPhiPure`, `IsPhiVNRegular`, `IsStronglyPhiRHyperideal`) -/

section Definitions
variable {R : Type*} [CommKrasnerHyperring R]

/-- Definition 9(1): a proper hyperideal `N` of `R` is `ϕ`-prime if `r * s ∈ N \ phiSet ϕ N`
implies `r ∈ N ∨ s ∈ N`. -/
@[expose] def IsPhiPrime (ϕ : Hyperideal R → WithBot (Hyperideal R)) (N : Hyperideal R) : Prop :=
  N ≠ ⊤ ∧ ∀ r s : R, r * s ∈ N → r * s ∉ phiSet ϕ N → r ∈ N ∨ s ∈ N

/-- Unfolding lemma for `IsPhiPrime`. -/
lemma isPhiPrime_def (ϕ : Hyperideal R → WithBot (Hyperideal R)) (N : Hyperideal R) :
    IsPhiPrime ϕ N =
      (N ≠ ⊤ ∧ ∀ r s : R, r * s ∈ N → r * s ∉ phiSet ϕ N → r ∈ N ∨ s ∈ N) := rfl

/-- Characterization of `IsPhiPrime`. -/
@[grind =] theorem isPhiPrime_iff {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N : Hyperideal R} :
    IsPhiPrime ϕ N ↔
      N ≠ ⊤ ∧ ∀ r s : R, r * s ∈ N → r * s ∉ phiSet ϕ N → r ∈ N ∨ s ∈ N := Iff.rfl

/-- A `ϕ`-prime hyperideal is proper (`N ≠ ⊤`). -/
theorem IsPhiPrime.ne_top {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N : Hyperideal R}
    (hN : IsPhiPrime ϕ N) : N ≠ ⊤ := hN.1

/-- Definition 9(2): a proper hyperideal `N` of `R` is `ϕ`-primary if `r * s ∈ N \ phiSet ϕ N`
implies `r ∈ N ∨ s ∈ N.radical` (equivalently `r ∈ N ∨ ∃ n : ℕ, s ^ n ∈ N`). -/
@[expose] def IsPhiPrimary (ϕ : Hyperideal R → WithBot (Hyperideal R)) (N : Hyperideal R) : Prop :=
  N ≠ ⊤ ∧ ∀ r s : R, r * s ∈ N → r * s ∉ phiSet ϕ N → r ∈ N ∨ s ∈ N.radical

/-- Unfolding lemma for `IsPhiPrimary`. -/
lemma isPhiPrimary_def (ϕ : Hyperideal R → WithBot (Hyperideal R)) (N : Hyperideal R) :
    IsPhiPrimary ϕ N =
      (N ≠ ⊤ ∧ ∀ r s : R, r * s ∈ N → r * s ∉ phiSet ϕ N → r ∈ N ∨ s ∈ N.radical) := rfl

/-- Characterization of `IsPhiPrimary` in terms of powers `s ^ n ∈ N`. -/
theorem isPhiPrimary_iff {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N : Hyperideal R} :
    IsPhiPrimary ϕ N ↔
      N ≠ ⊤ ∧ ∀ r s : R, r * s ∈ N → r * s ∉ phiSet ϕ N → r ∈ N ∨ ∃ n : ℕ, s ^ n ∈ N := by
  simp [IsPhiPrimary, Hyperideal.mem_radical_iff]

/-- Every `ϕ`-prime hyperideal is `ϕ`-primary. -/
theorem IsPhiPrime.isPhiPrimary {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N : Hyperideal R}
    (hN : IsPhiPrime ϕ N) : IsPhiPrimary ϕ N :=
  ⟨hN.1, fun r s hrs hrs_not ↦ (hN.2 r s hrs hrs_not).imp id (fun hs ↦ Hyperideal.le_radical hs)⟩

/-- Definition 10(1): a proper hyperideal `N` of `R` is a `ϕ`-`r`-hyperideal if
`a * b ∈ N \ phiSet ϕ N` with `ann(a) = ⊥` implies `b ∈ N`. -/
@[expose] def IsPhiRHyperideal (ϕ : Hyperideal R → WithBot (Hyperideal R)) (N : Hyperideal R) :
    Prop :=
  N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → a * b ∉ phiSet ϕ N → ann a = ⊥ → b ∈ N

/-- Unfolding lemma for `IsPhiRHyperideal`. -/
lemma isPhiRHyperideal_def (ϕ : Hyperideal R → WithBot (Hyperideal R)) (N : Hyperideal R) :
    IsPhiRHyperideal ϕ N =
      (N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → a * b ∉ phiSet ϕ N → ann a = ⊥ → b ∈ N) := rfl

/-- Characterization of `IsPhiRHyperideal`. -/
@[grind =] theorem isPhiRHyperideal_iff {ϕ : Hyperideal R → WithBot (Hyperideal R)}
    {N : Hyperideal R} :
    IsPhiRHyperideal ϕ N ↔
      N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → a * b ∉ phiSet ϕ N → ann a = ⊥ → b ∈ N := Iff.rfl

/-- A `ϕ`-`r`-hyperideal is proper (`N ≠ ⊤`). -/
theorem IsPhiRHyperideal.ne_top {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N : Hyperideal R}
    (hN : IsPhiRHyperideal ϕ N) : N ≠ ⊤ := hN.1

/-- Elimination rule for `IsPhiRHyperideal`. -/
theorem IsPhiRHyperideal.mem_of_mul_mem {ϕ : Hyperideal R → WithBot (Hyperideal R)}
    {N : Hyperideal R} (hN : IsPhiRHyperideal ϕ N) {a b : R}
    (hab : a * b ∈ N) (hab_not : a * b ∉ phiSet ϕ N) (ha : ann a = ⊥) : b ∈ N :=
  hN.2 a b hab hab_not ha

/-- Definition 10(2): a proper hyperideal `N` of `R` is a `ϕ`-`pr`-hyperideal if
`a * b ∈ N \ phiSet ϕ N` with `ann(a) = ⊥` implies `b ∈ N.radical` (equivalently
`∃ n : ℕ, b ^ n ∈ N`). -/
@[expose] def IsPhiPRHyperideal (ϕ : Hyperideal R → WithBot (Hyperideal R)) (N : Hyperideal R) :
    Prop :=
  N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → a * b ∉ phiSet ϕ N → ann a = ⊥ → b ∈ N.radical

/-- Unfolding lemma for `IsPhiPRHyperideal`. -/
lemma isPhiPRHyperideal_def (ϕ : Hyperideal R → WithBot (Hyperideal R)) (N : Hyperideal R) :
    IsPhiPRHyperideal ϕ N =
      (N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → a * b ∉ phiSet ϕ N → ann a = ⊥ → b ∈ N.radical) := rfl

/-- Characterization of `IsPhiPRHyperideal` using powers `b ^ n ∈ N`. -/
theorem isPhiPRHyperideal_iff {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N : Hyperideal R} :
    IsPhiPRHyperideal ϕ N ↔
      N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → a * b ∉ phiSet ϕ N → ann a = ⊥ → ∃ n : ℕ, b ^ n ∈ N := by
  simp [IsPhiPRHyperideal, Hyperideal.mem_radical_iff]

/-- A `ϕ`-`pr`-hyperideal is proper (`N ≠ ⊤`). -/
theorem IsPhiPRHyperideal.ne_top {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N : Hyperideal R}
    (hN : IsPhiPRHyperideal ϕ N) : N ≠ ⊤ := hN.1

/-- Elimination rule for `IsPhiPRHyperideal`. -/
theorem IsPhiPRHyperideal.mem_radical_of_mul_mem {ϕ : Hyperideal R → WithBot (Hyperideal R)}
    {N : Hyperideal R} (hN : IsPhiPRHyperideal ϕ N) {a b : R}
    (hab : a * b ∈ N) (hab_not : a * b ∉ phiSet ϕ N) (ha : ann a = ⊥) : b ∈ N.radical :=
  hN.2 a b hab hab_not ha

/-- Specialization (i): `ϕ_∅`-`r`-hyperideals coincide with `$r$-hyperideals`. -/
theorem isPhiRHyperideal_phiEmpty_iff {N : Hyperideal R} :
    IsPhiRHyperideal phiEmpty N ↔ IsRHyperideal N := by
  simp [isPhiRHyperideal_iff, isRHyperideal_iff]

/-- Specialization (ii): characterization of weakly `$r$-hyperideals (`ϕ_0`-`r`-hyperideals). -/
theorem isPhiRHyperideal_phiZero_iff {N : Hyperideal R} :
    IsPhiRHyperideal phiZero N ↔
      N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → a * b ≠ 0 → ann a = ⊥ → b ∈ N := by
  simp [isPhiRHyperideal_iff]

/-- Specialization (iii): every proper hyperideal `N ≠ ⊤` is a `ϕ_1`-`r`-hyperideal. -/
theorem isPhiRHyperideal_phiOne {N : Hyperideal R} (hN : N ≠ ⊤) :
    IsPhiRHyperideal phiOne N :=
  ⟨hN, fun _ _ hab hab_not _ ↦ absurd hab hab_not⟩

/-- Specialization (iv): characterization of `n`-almost `$r$-hyperideals (`ϕ_n`-`r`-hyperideals). -/
theorem isPhiRHyperideal_phiPow_iff {n : ℕ} {N : Hyperideal R} :
    IsPhiRHyperideal (phiPow n) N ↔
      N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → a * b ∉ N ^ n → ann a = ⊥ → b ∈ N := by
  simp [isPhiRHyperideal_iff]

/-- Specialization (v): characterization of `ω`-`$r$-hyperideals (`ϕ_ω`-`r`-hyperideals). -/
theorem isPhiRHyperideal_phiOmega_iff {N : Hyperideal R} :
    IsPhiRHyperideal phiOmega N ↔
      N ≠ ⊤ ∧ ∀ a b : R, a * b ∈ N → a * b ∉ (⨅ i : ℕ, N ^ (i + 1)) → ann a = ⊥ → b ∈ N := by
  simp [isPhiRHyperideal_iff]

/-- Definition 11(1): a proper hyperideal `N` of `R` is `ϕ`-pure if for every
`a ∈ N \ phiSet ϕ N`, there exists `b ∈ N` such that `a = a * b`. -/
@[expose] def IsPhiPure (ϕ : Hyperideal R → WithBot (Hyperideal R)) (N : Hyperideal R) : Prop :=
  N ≠ ⊤ ∧ ∀ a ∈ N, a ∉ phiSet ϕ N → ∃ b ∈ N, a = a * b

/-- Unfolding lemma for `IsPhiPure`. -/
lemma isPhiPure_def (ϕ : Hyperideal R → WithBot (Hyperideal R)) (N : Hyperideal R) :
    IsPhiPure ϕ N = (N ≠ ⊤ ∧ ∀ a ∈ N, a ∉ phiSet ϕ N → ∃ b ∈ N, a = a * b) := rfl

/-- Characterization of `IsPhiPure`. -/
@[grind =] theorem isPhiPure_iff {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N : Hyperideal R} :
    IsPhiPure ϕ N ↔ N ≠ ⊤ ∧ ∀ a ∈ N, a ∉ phiSet ϕ N → ∃ b ∈ N, a = a * b := Iff.rfl

/-- Definition 11(2): a proper hyperideal `N` of `R` is `ϕ`-von Neumann regular if for every
`a ∈ N \ phiSet ϕ N`, there exists `b ∈ N` such that `a = a ^ 2 * b`. -/
@[expose] def IsPhiVNRegular (ϕ : Hyperideal R → WithBot (Hyperideal R)) (N : Hyperideal R) :
    Prop :=
  N ≠ ⊤ ∧ ∀ a ∈ N, a ∉ phiSet ϕ N → ∃ b ∈ N, a = a ^ 2 * b

/-- Unfolding lemma for `IsPhiVNRegular`. -/
lemma isPhiVNRegular_def (ϕ : Hyperideal R → WithBot (Hyperideal R)) (N : Hyperideal R) :
    IsPhiVNRegular ϕ N = (N ≠ ⊤ ∧ ∀ a ∈ N, a ∉ phiSet ϕ N → ∃ b ∈ N, a = a ^ 2 * b) := rfl

/-- Characterization of `IsPhiVNRegular`. -/
@[grind =] theorem isPhiVNRegular_iff {ϕ : Hyperideal R → WithBot (Hyperideal R)}
    {N : Hyperideal R} :
    IsPhiVNRegular ϕ N ↔ N ≠ ⊤ ∧ ∀ a ∈ N, a ∉ phiSet ϕ N → ∃ b ∈ N, a = a ^ 2 * b := Iff.rfl

/-- Definition 12: a proper hyperideal `N` of `R` is a strongly `ϕ`-`r`-hyperideal if for all
hyperideals `J, K` of `R`, `J * K ≤ N`, `¬ ((J * K : Set R) ⊆ phiSet ϕ N)`, and `annSet J = ⊥`
imply `K ≤ N`. -/
@[expose] def IsStronglyPhiRHyperideal (ϕ : Hyperideal R → WithBot (Hyperideal R))
    (N : Hyperideal R) : Prop :=
  N ≠ ⊤ ∧ ∀ J K : Hyperideal R,
    J * K ≤ N → ¬ ((J * K : Set R) ⊆ phiSet ϕ N) → annSet (J : Set R) = ⊥ → K ≤ N

/-- Unfolding lemma for `IsStronglyPhiRHyperideal`. -/
lemma isStronglyPhiRHyperideal_def (ϕ : Hyperideal R → WithBot (Hyperideal R))
    (N : Hyperideal R) :
    IsStronglyPhiRHyperideal ϕ N = (N ≠ ⊤ ∧ ∀ J K : Hyperideal R,
      J * K ≤ N → ¬ ((J * K : Set R) ⊆ phiSet ϕ N) → annSet (J : Set R) = ⊥ → K ≤ N) := rfl

/-- Characterization of `IsStronglyPhiRHyperideal`. -/
@[grind =] theorem isStronglyPhiRHyperideal_iff {ϕ : Hyperideal R → WithBot (Hyperideal R)}
    {N : Hyperideal R} :
    IsStronglyPhiRHyperideal ϕ N ↔ N ≠ ⊤ ∧ ∀ J K : Hyperideal R,
      J * K ≤ N → ¬ ((J * K : Set R) ⊆ phiSet ϕ N) → annSet (J : Set R) = ⊥ → K ≤ N := Iff.rfl

end Definitions

/-! ### Section 3: Theorem 9 (`main.tex:822-843`) -/

section Theorem9
variable {R : Type*} [CommKrasnerHyperring R]

/-- Theorem 9(i): if `ψ₁ ≤ ψ₂` and `N` is a `ψ₁`-`r`-hyperideal, then `N` is a
`ψ₂`-`r`-hyperideal. -/
theorem theorem_9_i {ψ₁ ψ₂ : Hyperideal R → WithBot (Hyperideal R)} {N : Hyperideal R}
    (hψ : ψ₁ ≤ ψ₂) (hN : IsPhiRHyperideal ψ₁ N) : IsPhiRHyperideal ψ₂ N :=
  ⟨hN.1, fun a b hab hab_not ha ↦
    hN.2 a b hab (fun hmem ↦ hab_not (phiSet_mono hψ N hmem)) ha⟩

/-- Theorem 9(ii): every `ϕ`-`r`-hyperideal is a `ϕ`-`pr`-hyperideal. -/
theorem theorem_9_ii {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N : Hyperideal R}
    (hN : IsPhiRHyperideal ϕ N) : IsPhiPRHyperideal ϕ N :=
  ⟨hN.1, fun a b hab hab_not ha ↦ Hyperideal.le_radical (hN.2 a b hab hab_not ha)⟩

/-- Theorem 9(iii), step 1: every `$r$-hyperideal` is a weakly `$r$-hyperideal`
(`ϕ_0`-`r`-hyperideal). -/
theorem theorem_9_iii_r_to_weak {N : Hyperideal R} (hN : IsRHyperideal N) :
    IsPhiRHyperideal phiZero N :=
  theorem_9_i phiEmpty_le_phiZero (isPhiRHyperideal_phiEmpty_iff.mpr hN)

/-- Theorem 9(iii), step 2: every weakly `$r$-hyperideal` is an `ω`-`$r$-hyperideal`. -/
theorem theorem_9_iii_weak_to_omega {N : Hyperideal R} (hN : IsPhiRHyperideal phiZero N) :
    IsPhiRHyperideal phiOmega N :=
  theorem_9_i phiZero_le_phiOmega hN

/-- Theorem 9(iii), step 3: every `ω`-`$r$-hyperideal` is an `(n + 1)`-almost `$r$-hyperideal`. -/
theorem theorem_9_iii_omega_to_pow_succ {N : Hyperideal R} (hN : IsPhiRHyperideal phiOmega N)
    (n : ℕ) : IsPhiRHyperideal (phiPow (n + 1)) N :=
  theorem_9_i (phiOmega_le_phiPow_succ n) hN

/-- Theorem 9(iii), step 4: every `(n + 1)`-almost `$r$-hyperideal` is an `n`-almost
`$r$-hyperideal`. -/
theorem theorem_9_iii_pow_succ_to_pow {N : Hyperideal R} (n : ℕ)
    (hN : IsPhiRHyperideal (phiPow (n + 1)) N) : IsPhiRHyperideal (phiPow n) N :=
  theorem_9_i (phiPow_succ_le_phiPow n) hN

/-- Theorem 9(iii), step 5: for `n ≥ 2`, every `n`-almost `$r$-hyperideal` is an almost
`$r$-hyperideal` (`2`-almost `$r$-hyperideal`). -/
theorem theorem_9_iii_pow_to_almost {N : Hyperideal R} {n : ℕ} (hn : 2 ≤ n)
    (hN : IsPhiRHyperideal (phiPow n) N) : IsPhiRHyperideal (phiPow 2) N :=
  theorem_9_i (phiPow_le_phiPow_two hn) hN

/-- Theorem 9(iii): full chain of implications from `$r$-hyperideal` through weakly, `ω`-,
`(n + 1)`-almost, `n`-almost, and almost `$r$-hyperideals`. -/
theorem theorem_9_iii {N : Hyperideal R} (n : ℕ) :
    (IsRHyperideal N → IsPhiRHyperideal phiZero N) ∧
    (IsPhiRHyperideal phiZero N → IsPhiRHyperideal phiOmega N) ∧
    (IsPhiRHyperideal phiOmega N → IsPhiRHyperideal (phiPow (n + 1)) N) ∧
    (IsPhiRHyperideal (phiPow (n + 1)) N → IsPhiRHyperideal (phiPow n) N) ∧
    (2 ≤ n → IsPhiRHyperideal (phiPow n) N → IsPhiRHyperideal (phiPow 2) N) :=
  ⟨theorem_9_iii_r_to_weak, theorem_9_iii_weak_to_omega,
    fun h ↦ theorem_9_iii_omega_to_pow_succ h n, theorem_9_iii_pow_succ_to_pow n,
    fun hn h ↦ theorem_9_iii_pow_to_almost hn h⟩

/-- Theorem 9(iv): every `ϕ`-pure hyperideal is a `ϕ`-`r`-hyperideal. -/
theorem theorem_9_iv {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N : Hyperideal R}
    (hN : IsPhiPure ϕ N) : IsPhiRHyperideal ϕ N := by
  refine ⟨hN.1, fun a b hab hab_not ha ↦ ?_⟩
  obtain ⟨c, hcN, habc⟩ := hN.2 (a * b) hab hab_not
  have hmul : a * b = a * (b * c) := by
    calc
      a * b = (a * b) * c := habc
      _ = a * (b * c) := mul_assoc a b c
  have hby : b = b * c := eq_of_mul_eq_of_ann_eq_bot ha hmul
  rw [hby]
  exact N.mul_left_mem b hcN

/-- Theorem 9(v): every `ϕ`-von Neumann regular hyperideal is a `ϕ`-`r`-hyperideal. -/
theorem theorem_9_v {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N : Hyperideal R}
    (hN : IsPhiVNRegular ϕ N) : IsPhiRHyperideal ϕ N := by
  refine ⟨hN.1, fun a b hab hab_not ha ↦ ?_⟩
  obtain ⟨c, hcN, habc⟩ := hN.2 (a * b) hab hab_not
  have hmul : a * b = a * (b * (a * b) * c) := by
    calc
      a * b = (a * b) ^ 2 * c := habc
      _ = ((a * b) * (a * b)) * c := by rw [sq]
      _ = a * (b * (a * b) * c) := by rw [mul_assoc a b (a * b), mul_assoc a (b * (a * b)) c]
  have hby : b = b * (a * b) * c := eq_of_mul_eq_of_ann_eq_bot ha hmul
  rw [hby]
  exact N.mul_left_mem (b * (a * b)) hcN

end Theorem9

/-! ### Section 4: Theorem 10 (`main.tex:845-871`) and Erratum 2 Counterexample -/

section Theorem10
variable {R : Type*} [CommKrasnerHyperring R]

/-- Underlying set of the colon hyperideal `(ϕ(N) : r)`, equal to `∅` when `ϕ N = ⊥` and
`((colonElem K r : Hyperideal R) : Set R)` when `ϕ N = WithBot.some K`. -/
@[expose] def phiColonSet (ϕ : Hyperideal R → WithBot (Hyperideal R)) (N : Hyperideal R) (r : R) :
    Set R :=
  match ϕ N with
  | ⊥ => ∅
  | WithBot.some K => (colonElem K r : Set R)

/-- When `ϕ N = ⊥`, `phiColonSet ϕ N r` is empty. -/
@[simp] theorem phiColonSet_bot {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N : Hyperideal R}
    (h : ϕ N = ⊥) (r : R) : phiColonSet ϕ N r = ∅ := by
  simp [phiColonSet, h]

/-- When `ϕ N = WithBot.some K`, `phiColonSet ϕ N r` is `(colonElem K r : Set R)`. -/
@[simp] theorem phiColonSet_coe {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N K : Hyperideal R}
    (h : ϕ N = WithBot.some K) (r : R) :
    phiColonSet ϕ N r = (colonElem K r : Set R) := by
  simp [phiColonSet, h]

private lemma hyperideal_eq_or_eq_of_coe_eq_union {H A B : Hyperideal R}
    (h : (H : Set R) = (A : Set R) ∪ (B : Set R)) : H = A ∨ H = B := by
  by_cases hHA : H = A
  · exact Or.inl hHA
  · right
    have hAH : (A : Set R) ⊆ (H : Set R) := by rw [h]; exact Set.subset_union_left
    have hBH : (B : Set R) ⊆ (H : Set R) := by rw [h]; exact Set.subset_union_right
    have hnot : ¬ ∀ x ∈ H, x ∈ A := fun hall ↦
      hHA (le_antisymm (fun x hx ↦ hall x hx) hAH)
    push Not at hnot
    obtain ⟨x, hxH, hxA⟩ := hnot
    have hxB : x ∈ B := by
      have hxU : x ∈ (A : Set R) ∪ (B : Set R) := h ▸ hxH
      exact hxU.resolve_left hxA
    refine le_antisymm (fun y hyH ↦ ?_) hBH
    by_cases hyB : y ∈ B
    · exact hyB
    · have hyA : y ∈ A := by
        have hyU : y ∈ (A : Set R) ∪ (B : Set R) := h ▸ hyH
        exact hyU.resolve_right hyB
      obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty x y
      have hzH : z ∈ H := H.hadd_subset hxH hyH hz
      have hzU : z ∈ (A : Set R) ∪ (B : Set R) := h ▸ hzH
      rcases hzU with hzA | hzB
      · have hx_mem : x ∈ HyperAdd.hadd z (-y) := (Polygroup.mem_hadd_rev hz).1
        exact absurd (A.hadd_subset hzA (A.neg_mem hyA) hx_mem) hxA
      · have hy_mem : y ∈ HyperAdd.hadd (-x) z := (Polygroup.mem_hadd_rev hz).2
        exact absurd (B.hadd_subset (B.neg_mem hxB) hzB hy_mem) hyB

/-- Theorem 10: for a proper hyperideal `N ≠ ⊤` with `phiSet ϕ N ⊆ (N : Set R)`, the following
conditions are equivalent:
(i) `N` is a `ϕ`-`r`-hyperideal;
(ii) `(N : r) = N ∪ (ϕ(N) : r)` for every regular element `r ∈ r(R)`;
(iii) `(N : r) = N` or `(N : r) = (ϕ(N) : r)` for every regular element `r ∈ r(R)`. -/
theorem theorem_10 {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N : Hyperideal R}
    (hN : N ≠ ⊤) (hϕ : phiSet ϕ N ⊆ (N : Set R)) :
    (IsPhiRHyperideal ϕ N ↔
      ∀ r ∈ regularSet R, (colonElem N r : Set R) = (N : Set R) ∪ phiColonSet ϕ N r) ∧
    ((∀ r ∈ regularSet R, (colonElem N r : Set R) = (N : Set R) ∪ phiColonSet ϕ N r) ↔
      ∀ r ∈ regularSet R,
        (colonElem N r : Set R) = (N : Set R) ∨ (colonElem N r : Set R) = phiColonSet ϕ N r) := by
  refine ⟨⟨fun hPhi r hr ↦ ?_, fun hUnion ↦ ?_⟩, ⟨fun hUnion r hr ↦ ?_, fun hOr r hr ↦ ?_⟩⟩
  · ext s
    simp only [SetLike.mem_coe, mem_colonElem, Set.mem_union]
    refine ⟨fun hsr ↦ ?_, fun hs ↦ ?_⟩
    · have hrs : r * s ∈ N := mul_comm r s ▸ hsr
      by_cases hrs_phi : r * s ∈ phiSet ϕ N
      · right
        obtain ⟨K, hϕK, hrsK⟩ := exists_eq_some_of_mem_phiSet hrs_phi
        rw [phiColonSet_coe hϕK, SetLike.mem_coe, mem_colonElem, mul_comm]
        exact hrsK
      · left
        exact hPhi.mem_of_mul_mem hrs hrs_phi (mem_regularSet.mp hr)
    · rcases hs with hsN | hsPhi
      · exact N.mul_right_mem r hsN
      · unfold phiColonSet at hsPhi
        cases hϕN : ϕ N with
        | bot => simp [hϕN] at hsPhi
        | coe K =>
          rw [hϕN] at hsPhi
          have hsK : s * r ∈ K := mem_colonElem.mp hsPhi
          have hKN : (K : Set R) ⊆ (N : Set R) := by simpa [phiSet, hϕN] using hϕ
          exact hKN hsK
  · refine ⟨hN, fun a b hab hab_not ha ↦ ?_⟩
    have hu := hUnion a (mem_regularSet.mpr ha)
    have hb_colon : b ∈ (colonElem N a : Set R) := by
      rw [SetLike.mem_coe, mem_colonElem, mul_comm]; exact hab
    rw [hu, Set.mem_union] at hb_colon
    rcases hb_colon with hbN | hbPhi
    · exact hbN
    · unfold phiColonSet at hbPhi
      cases hϕN : ϕ N with
      | bot => simp [hϕN] at hbPhi
      | coe K =>
        rw [hϕN] at hbPhi
        have hsK : b * a ∈ K := mem_colonElem.mp hbPhi
        have habK : a * b ∈ phiSet ϕ N := by
          rw [phiSet_coe hϕN, mul_comm]
          exact hsK
        exact absurd habK hab_not
  · have hu := hUnion r hr
    unfold phiColonSet at hu ⊢
    cases hϕN : ϕ N with
    | bot =>
      rw [hϕN] at hu
      simp only [Set.union_empty] at hu
      exact Or.inl hu
    | coe K =>
      rw [hϕN] at hu
      exact (hyperideal_eq_or_eq_of_coe_eq_union hu).imp
        (congrArg SetLike.coe) (congrArg SetLike.coe)
  · rcases hOr r hr with h1 | h2
    · rw [h1]
      refine Set.Subset.antisymm Set.subset_union_left (Set.union_subset Set.Subset.rfl ?_)
      rw [← h1]
      unfold phiColonSet
      cases hϕN : ϕ N with
      | bot => exact Set.empty_subset _
      | coe K =>
        have hKN : (K : Set R) ⊆ (N : Set R) := by simpa [phiSet, hϕN] using hϕ
        intro s hs
        rw [SetLike.mem_coe, mem_colonElem]
        exact hKN (mem_colonElem.mp hs)
    · rw [h2]
      refine Set.Subset.antisymm Set.subset_union_right (Set.union_subset ?_ Set.Subset.rfl)
      rw [← h2]
      intro s hs
      rw [SetLike.mem_coe, mem_colonElem]
      exact N.mul_right_mem r hs

/-- Erratum 2 counterexample: over `DiscreteHyper ℤ` with `N = 2ℤ` and `ϕ = phiEmpty`, condition
(iii) of Theorem 10 restricted to `r ∈ regularSet (DiscreteHyper ℤ) \ (N : Set _)` holds, yet
`N` is not a `phiEmpty`-`r`-hyperideal (`2 * 1 ∈ 2ℤ \ ∅` with `ann(2) = ⊥`, while `1 ∉ 2ℤ`). -/
theorem theorem_10_counterexample :
    let N : Hyperideal (DiscreteHyper ℤ) :=
      DiscreteHyper.hyperidealOrderIso (Ideal.span {(2 : ℤ)})
    (∀ r ∈ regularSet (DiscreteHyper ℤ) \ (N : Set (DiscreteHyper ℤ)),
      (colonElem N r : Set (DiscreteHyper ℤ)) = (N : Set (DiscreteHyper ℤ)) ∨
        (colonElem N r : Set (DiscreteHyper ℤ)) = phiColonSet phiEmpty N r) ∧
      ¬ IsPhiRHyperideal phiEmpty N := by
  intro N
  have hmemN : ∀ z : ℤ, (⟨z⟩ : DiscreteHyper ℤ) ∈ N ↔ (2 : ℤ) ∣ z := fun z ↦ by
    simp [N, DiscreteHyper.mem_hyperidealOrderIso, Ideal.mem_span_singleton]
  refine ⟨fun ⟨r⟩ ⟨_, hrN⟩ ↦ Or.inl ?_, fun hPhi ↦ ?_⟩
  · ext ⟨x⟩
    simp only [SetLike.mem_coe, mem_colonElem]
    change (⟨x * r⟩ : DiscreteHyper ℤ) ∈ N ↔ (⟨x⟩ : DiscreteHyper ℤ) ∈ N
    rw [hmemN, hmemN]
    have hr2 : ¬ ((2 : ℤ) ∣ r) := fun h ↦ hrN ((hmemN r).mpr h)
    refine ⟨fun hxr ↦ ?_, fun hx ↦ dvd_mul_of_dvd_left hx r⟩
    rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, (two_mul k).symm⟩
    · rcases hxr with ⟨m, hm⟩
      refine absurd ⟨m - k * r, ?_⟩ hr2
      calc
        r = (2 * k + 1) * r - 2 * (k * r) := by ring
        _ = 2 * m - 2 * (k * r) := by rw [hm]
        _ = 2 * (m - k * r) := by ring
  · have h21 : (⟨2⟩ : DiscreteHyper ℤ) * ⟨1⟩ ∈ N := (hmemN (2 * 1)).mpr (by decide)
    have h21_not : (⟨2⟩ : DiscreteHyper ℤ) * ⟨1⟩ ∉ phiSet phiEmpty N := by simp
    have hann2 : ann (⟨2⟩ : DiscreteHyper ℤ) = ⊥ :=
      (discrete_ann_eq_bot_iff (2 : ℤ)).mpr fun z hz ↦
        (mul_eq_zero.mp hz).resolve_right (by decide)
    have h1N : (⟨1⟩ : DiscreteHyper ℤ) ∈ N := hPhi.mem_of_mul_mem h21 h21_not hann2
    exact absurd ((hmemN 1).mp h1N) (by decide)

end Theorem10

/-! ### Section 5: Theorems 11 and 12 (`main.tex:879-909`) -/

section Theorems11And12
variable {R : Type*} [CommKrasnerHyperring R]

private lemma span_singleton_mul_span_singleton_le {N : Hyperideal R} {a b : R}
    (hab : a * b ∈ N) :
    Hyperideal.span ({a} : Set R) * Hyperideal.span ({b} : Set R) ≤ N := by
  rintro z ⟨l, _, hl, hz⟩
  refine N.haddList_subset (fun w hw ↦ ?_) hz
  rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
  obtain ⟨r₁, hr₁⟩ := Hyperideal.mem_span_singleton.mp (hl p hp).1
  obtain ⟨r₂, hr₂⟩ := Hyperideal.mem_span_singleton.mp (hl p hp).2
  have heq : p.1 * p.2 = (r₁ * r₂) * (a * b) := by
    calc
      p.1 * p.2 = (r₁ * a) * (r₂ * b) := by rw [hr₁, hr₂]
      _ = (r₁ * r₂) * (a * b) := by ac_rfl
  rw [heq]
  exact N.mul_left_mem (r₁ * r₂) hab

private lemma mul_mem_mul_of_mem {I J : Hyperideal R} {a b : R} (ha : a ∈ I) (hb : b ∈ J) :
    a * b ∈ I * J :=
  Hyperideal.mem_mul_iff.mpr ⟨[(a, b)], List.cons_ne_nil _ _, fun p hp ↦ by
    rw [List.mem_singleton] at hp; subst hp; exact ⟨ha, hb⟩, by simp⟩

/-- Theorem 11: every strongly `ϕ`-`r`-hyperideal is a `ϕ`-`r`-hyperideal. -/
theorem theorem_11 {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N : Hyperideal R}
    (hN : IsStronglyPhiRHyperideal ϕ N) : IsPhiRHyperideal ϕ N := by
  refine ⟨hN.1, fun a b hab hab_not ha ↦ ?_⟩
  let J := Hyperideal.span ({a} : Set R)
  let K := Hyperideal.span ({b} : Set R)
  have hJK_le : J * K ≤ N := span_singleton_mul_span_singleton_le hab
  have hJK_not : ¬ ((J * K : Set R) ⊆ phiSet ϕ N) := by
    intro hsub
    have habJK : a * b ∈ J * K :=
      mul_mem_mul_of_mem (Hyperideal.subset_span (Set.mem_singleton a))
        (Hyperideal.subset_span (Set.mem_singleton b))
    exact hab_not (hsub habJK)
  have hannJ : annSet (J : Set R) = ⊥ := by
    simp [J, ha]
  exact hN.2 J K hJK_le hJK_not hannJ (Hyperideal.subset_span (Set.mem_singleton b))

/-- Theorem 12: when `R` satisfies the strong annihilator condition (`SatisfiesSAC R`), `N ≠ ⊤`,
and `ϕ N = WithBot.some L` for an `$r$-hyperideal` `L`, `N` is a `ϕ`-`r`-hyperideal if and only
if `J * K ≤ N`, `¬ (J * K ⊆ ϕ(N))`, and `ann(J) = ⊥` imply `K ≤ N` for every finitely generated
hyperideal `J` and hyperideal `K`. -/
theorem theorem_12 {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N : Hyperideal R}
    (hsac : ∀ I : Hyperideal R,
      (∃ F : Finset R, Hyperideal.span (F : Set R) = I) →
        ∃ a ∈ I, annSet (I : Set R) = ann a)
    (hN : N ≠ ⊤)
    (hϕ : ∃ L : Hyperideal R, ϕ N = WithBot.some L ∧ IsRHyperideal L) :
    IsPhiRHyperideal ϕ N ↔
      ∀ J K : Hyperideal R, (∃ F : Finset R, Hyperideal.span (F : Set R) = J) →
        J * K ≤ N → ¬ ((J * K : Set R) ⊆ phiSet ϕ N) → annSet (J : Set R) = ⊥ → K ≤ N := by
  obtain ⟨L, hϕL, hLr⟩ := hϕ
  refine ⟨fun hPhi J K hJ_fg hJK_le hJK_not hannJ b hbK ↦ ?_, fun hFG ↦ ?_⟩
  · by_contra hbN
    obtain ⟨a, haJ, hanna⟩ := hsac J hJ_fg
    have ha_bot : ann a = ⊥ := hanna.symm.trans hannJ
    have habN : a * b ∈ N := hJK_le (mul_mem_mul_of_mem haJ hbK)
    have hbL : b ∈ L := by
      by_contra hbL
      have hab_not : a * b ∉ phiSet ϕ N := by
        rw [phiSet_coe hϕL]
        intro habL
        exact hbL (hLr.mem_of_mul_mem habL ha_bot)
      exact hbN (hPhi.mem_of_mul_mem habN hab_not ha_bot)
    have hex_not : ∃ j ∈ J, ∃ k ∈ K, j * k ∉ L := by
      by_contra hall
      push Not at hall
      apply hJK_not
      rw [phiSet_coe hϕL]
      intro x hx
      obtain ⟨l, _, hl, hxl⟩ := Hyperideal.mem_mul_iff.mp hx
      refine L.haddList_subset (fun y hy ↦ ?_) hxl
      rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
      exact hall p.1 (hl p hp).1 p.2 (hl p hp).2
    obtain ⟨j, _, k, hkK, hjkL⟩ := hex_not
    have hkL : k ∉ L := fun hk ↦ hjkL (L.mul_left_mem j hk)
    have hkN : k ∈ N := by
      have hakN : a * k ∈ N := hJK_le (mul_mem_mul_of_mem haJ hkK)
      have hak_not : a * k ∉ phiSet ϕ N := by
        rw [phiSet_coe hϕL]
        intro hakL
        exact hkL (hLr.mem_of_mul_mem hakL ha_bot)
      exact hPhi.mem_of_mul_mem hakN hak_not ha_bot
    obtain ⟨c, hc⟩ := Polygroup.hadd_nonempty b k
    have hcK : c ∈ K := K.hadd_subset hbK hkK hc
    have hcL : c ∉ L := fun hcL_mem ↦
      hkL (L.hadd_subset (L.neg_mem hbL) hcL_mem (Polygroup.mem_hadd_rev hc).2)
    have hcN : c ∈ N := by
      have hacN : a * c ∈ N := hJK_le (mul_mem_mul_of_mem haJ hcK)
      have hac_not : a * c ∉ phiSet ϕ N := by
        rw [phiSet_coe hϕL]
        intro hacL
        exact hcL (hLr.mem_of_mul_mem hacL ha_bot)
      exact hPhi.mem_of_mul_mem hacN hac_not ha_bot
    exact hbN (N.hadd_subset hcN (N.neg_mem hkN) (Polygroup.mem_hadd_rev hc).1)
  · refine ⟨hN, fun a b hab hab_not ha ↦ ?_⟩
    let J := Hyperideal.span ({a} : Set R)
    let K := Hyperideal.span ({b} : Set R)
    have hJ_fg : ∃ F : Finset R, Hyperideal.span (F : Set R) = J := ⟨{a}, by simp [J]⟩
    have hJK_le : J * K ≤ N := span_singleton_mul_span_singleton_le hab
    have hJK_not : ¬ ((J * K : Set R) ⊆ phiSet ϕ N) := by
      intro hsub
      exact hab_not (hsub (mul_mem_mul_of_mem
        (Hyperideal.subset_span (Set.mem_singleton a))
        (Hyperideal.subset_span (Set.mem_singleton b))))
    have hannJ : annSet (J : Set R) = ⊥ := by simp [J, ha]
    exact hFG J K hJ_fg hJK_le hJK_not hannJ (Hyperideal.subset_span (Set.mem_singleton b))

end Theorems11And12

/-! ### Section 6: Theorems 13, 14, 15, and 16 (`main.tex:914-966`) -/

section Theorems13To16
variable {R : Type*} [CommKrasnerHyperring R]

/-- Theorem 13: if `ϕ N = WithBot.some K` for an `$r$-hyperideal` `K` and `N` is a
`ϕ`-`r`-hyperideal, then `N ⊆ zd(R)`. -/
theorem theorem_13 {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N : Hyperideal R}
    (hϕ : ∃ K : Hyperideal R, ϕ N = WithBot.some K ∧ IsRHyperideal K)
    (hN : IsPhiRHyperideal ϕ N) : (N : Set R) ⊆ zeroDivisorSet R := by
  obtain ⟨K, hϕK, hKr⟩ := hϕ
  intro a haN
  rw [SetLike.mem_coe] at haN
  rw [mem_zeroDivisorSet]
  intro ha_bot
  have ha1N : a * 1 ∈ N := by simpa using haN
  by_cases ha1_phi : a * 1 ∈ phiSet ϕ N
  · rw [phiSet_coe hϕK] at ha1_phi
    have h1K : (1 : R) ∈ K := hKr.mem_of_mul_mem ha1_phi ha_bot
    exact hKr.ne_top (Hyperideal.eq_top_iff_one_mem.mpr h1K)
  · have h1N : (1 : R) ∈ N := hN.mem_of_mul_mem ha1N ha1_phi ha_bot
    exact hN.ne_top (Hyperideal.eq_top_iff_one_mem.mpr h1N)

/-- Theorem 14: if `ϕ N = WithBot.some K` for an `$r$-hyperideal` `K` and `N` is a prime
hyperideal, then `N` is a `ϕ`-`r`-hyperideal if and only if `N ⊆ zd(R)`. -/
theorem theorem_14 {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N : Hyperideal R}
    (hϕ : ∃ K : Hyperideal R, ϕ N = WithBot.some K ∧ IsRHyperideal K)
    (hP : N.IsPrime) :
    IsPhiRHyperideal ϕ N ↔ (N : Set R) ⊆ zeroDivisorSet R := by
  refine ⟨theorem_13 hϕ, fun hzd ↦ ⟨hP.ne_top, fun a b hab _ ha ↦ ?_⟩⟩
  rcases (Hyperideal.isPrime_iff_mem_mul.mp hP).2 a b hab with haN | hbN
  · exact absurd ha (mem_zeroDivisorSet.mp (hzd haN))
  · exact hbN

/-- Theorem 15: if `N` is a `ϕ`-`r`-hyperideal, then `N \ phiSet ϕ N ⊆ zd(R)`. -/
theorem theorem_15 {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N : Hyperideal R}
    (hN : IsPhiRHyperideal ϕ N) : (N : Set R) \ phiSet ϕ N ⊆ zeroDivisorSet R := by
  rintro a ⟨haN, ha_not⟩
  rw [SetLike.mem_coe] at haN
  rw [mem_zeroDivisorSet]
  intro ha_bot
  have ha1N : a * 1 ∈ N := by simpa using haN
  have ha1_not : a * 1 ∉ phiSet ϕ N := by simpa using ha_not
  have h1N : (1 : R) ∈ N := hN.mem_of_mul_mem ha1N ha1_not ha_bot
  exact hN.ne_top (Hyperideal.eq_top_iff_one_mem.mpr h1N)

/-- Theorem 16: if `ϕ N = WithBot.some K` for an `$r$-hyperideal` `K` with `K ≤ N`, then `N` is a
`ϕ`-`r`-hyperideal if and only if `N` is an `$r$-hyperideal`. -/
theorem theorem_16 {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N : Hyperideal R}
    (hϕ : ∃ K : Hyperideal R, ϕ N = WithBot.some K ∧ IsRHyperideal K ∧ (K : Set R) ⊆ (N : Set R)) :
    IsPhiRHyperideal ϕ N ↔ IsRHyperideal N := by
  obtain ⟨K, hϕK, hKr, hKN⟩ := hϕ
  refine ⟨fun hN ↦ isRHyperideal_iff.mpr ⟨hN.ne_top, fun a b hab ha ↦ ?_⟩,
    fun hNr ↦ ⟨hNr.ne_top, fun a b hab _ ha ↦ hNr.mem_of_mul_mem hab ha⟩⟩
  by_cases hab_phi : a * b ∈ phiSet ϕ N
  · rw [phiSet_coe hϕK] at hab_phi
    exact hKN (hKr.mem_of_mul_mem hab_phi ha)
  · exact hN.mem_of_mul_mem hab hab_phi ha

end Theorems13To16

/-! ### Section 7: Quotient Operator `phiQuot` and Theorems 17–18 (`main.tex:968-998`) -/

section QuotientTheorems
variable {R : Type*} [CommKrasnerHyperring R]

/-- Induced quotient operator `ϕ_N : Hyperideal (R ⧸ N) → WithBot (Hyperideal (R ⧸ N))` sending
`Q` to `⊥` if `ϕ(comap (mkQ N) Q) = ⊥` and to `map (mkQ N) K` if `ϕ(comap (mkQ N) Q) = K`. -/
@[expose] def phiQuot (ϕ : Hyperideal R → WithBot (Hyperideal R)) (N : Hyperideal R)
    (Q : Hyperideal (R ⧸ N)) : WithBot (Hyperideal (R ⧸ N)) :=
  match ϕ (Hyperideal.comap (Hyperideal.mkQ N) Q) with
  | ⊥ => ⊥
  | WithBot.some K => WithBot.some (Hyperideal.map (Hyperideal.mkQ N) K)

/-- Evaluation of `phiQuot ϕ N` on `Hyperideal.map (Hyperideal.mkQ N) M` when `N ≤ M`. -/
theorem phiQuot_map_of_le (ϕ : Hyperideal R → WithBot (Hyperideal R)) {N M : Hyperideal R}
    (hNM : N ≤ M) :
    phiQuot ϕ N (Hyperideal.map (Hyperideal.mkQ N) M) =
      match ϕ M with
      | ⊥ => ⊥
      | WithBot.some K => WithBot.some (Hyperideal.map (Hyperideal.mkQ N) K) := by
  have hcomap : Hyperideal.comap (Hyperideal.mkQ N) (Hyperideal.map (Hyperideal.mkQ N) M) = M :=
    Hyperideal.comap_map_of_ker_le (Hyperideal.mkQ_surjective N)
      ((Hyperideal.ker_mkQ N).symm ▸ hNM)
  dsimp only [phiQuot]
  rw [hcomap]

/-- Theorem 17: if every nonzero element of `N` is regular, `N ≤ M`, and `M` is a
`ϕ`-`r`-hyperideal of `R`, then `M / N` is a `ϕ_N`-`r`-hyperideal of `R ⧸ N`. -/
theorem theorem_17 {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N M : Hyperideal R}
    (hN_reg : ∀ x ∈ N, x ≠ 0 → x ∈ regularSet R) (hNM : N ≤ M) (hM : IsPhiRHyperideal ϕ M) :
    IsPhiRHyperideal (phiQuot ϕ N) (Hyperideal.map (Hyperideal.mkQ N) M) := by
  have hsurj := Hyperideal.mkQ_surjective N
  have hcomap : Hyperideal.comap (Hyperideal.mkQ N) (Hyperideal.map (Hyperideal.mkQ N) M) = M :=
    Hyperideal.comap_map_of_ker_le hsurj ((Hyperideal.ker_mkQ N).symm ▸ hNM)
  refine ⟨fun htop ↦ hM.ne_top ?_, fun qr qs hqrqs hqrqs_not hann_qr ↦ ?_⟩
  · have h := congrArg (Hyperideal.comap (Hyperideal.mkQ N)) htop
    rw [hcomap] at h
    exact h
  · obtain ⟨r, rfl⟩ := hsurj qr
    obtain ⟨s, rfl⟩ := hsurj qs
    have hrs_mem : Hyperideal.mkQ N (r * s) ∈ Hyperideal.map (Hyperideal.mkQ N) M := by
      simpa only [(Hyperideal.mkQ N).map_mul] using hqrqs
    have hrsM : r * s ∈ M := by
      rw [← hcomap]
      exact hrs_mem
    have hrs_not : r * s ∉ phiSet ϕ M := by
      intro hrs_phi
      obtain ⟨K, hϕK, hrsK⟩ := exists_eq_some_of_mem_phiSet hrs_phi
      have hq_phi : phiQuot ϕ N (Hyperideal.map (Hyperideal.mkQ N) M) =
          WithBot.some (Hyperideal.map (Hyperideal.mkQ N) K) := by
        rw [phiQuot_map_of_le ϕ hNM, hϕK]
      have hrs_mapK : Hyperideal.mkQ N (r * s) ∈ Hyperideal.map (Hyperideal.mkQ N) K :=
        (Hyperideal.gc_map_comap (Hyperideal.mkQ N)).le_u_l K hrsK
      apply hqrqs_not
      rw [phiSet_coe hq_phi, ← (Hyperideal.mkQ N).map_mul]
      exact hrs_mapK
    have hann_r : ann r = ⊥ := by
      rw [ann_eq_bot_iff]
      intro x hxr
      have hqx : Hyperideal.mkQ N x * Hyperideal.mkQ N r = 0 := by
        rw [← (Hyperideal.mkQ N).map_mul, hxr, (Hyperideal.mkQ N).map_zero]
      have hxN : x ∈ N :=
        (Hyperideal.mkQ_eq_zero_iff).mp ((ann_eq_bot_iff.mp hann_qr) (Hyperideal.mkQ N x) hqx)
      by_contra hx0
      have hx_reg : ann x = ⊥ := mem_regularSet.mp (hN_reg x hxN hx0)
      have hr0 : r = 0 := (ann_eq_bot_iff.mp hx_reg) r (mul_comm r x ▸ hxr)
      have hq0 : Hyperideal.mkQ N r = 0 := by rw [hr0, (Hyperideal.mkQ N).map_zero]
      have hbot_top : (⊥ : Hyperideal (R ⧸ N)) = ⊤ := by
        rw [← hann_qr, hq0, ann_zero]
      have h1_zero : (1 : R ⧸ N) = 0 :=
        Hyperideal.mem_bot.mp (hbot_top ▸ trivial : (1 : R ⧸ N) ∈ (⊥ : Hyperideal (R ⧸ N)))
      have h1N : (1 : R) ∈ N := (Hyperideal.mkQ_eq_zero_iff).mp h1_zero
      exact hM.ne_top (Hyperideal.eq_top_iff_one_mem.mpr (hNM h1N))
    have hsM : s ∈ M := hM.mem_of_mul_mem hrsM hrs_not hann_r
    exact (Hyperideal.gc_map_comap (Hyperideal.mkQ N)).le_u_l M hsM

/-- Theorem 17 (literal specialization): when `(N : Set R) ⊆ regularSet R`, `N ≤ M`, and `M` is
a `ϕ`-`r`-hyperideal of `R`, `M / N` is a `ϕ_N`-`r`-hyperideal of `R ⧸ N`. -/
theorem theorem_17_of_subset_regularSet {ϕ : Hyperideal R → WithBot (Hyperideal R)}
    {N M : Hyperideal R} (hN_reg : (N : Set R) ⊆ regularSet R) (hNM : N ≤ M)
    (hM : IsPhiRHyperideal ϕ M) :
    IsPhiRHyperideal (phiQuot ϕ N) (Hyperideal.map (Hyperideal.mkQ N) M) :=
  theorem_17 (fun _ hx _ ↦ hN_reg hx) hNM hM

/-- Theorem 18: if `N` is an `$r$-hyperideal`, `N ≤ M`, and `M / N` is an `$r$-hyperideal` of
`R ⧸ N`, then `M` is a `ϕ`-`r`-hyperideal of `R`. -/
theorem theorem_18 {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N M : Hyperideal R}
    (hN : IsRHyperideal N) (hNM : N ≤ M)
    (hMN : IsRHyperideal (Hyperideal.map (Hyperideal.mkQ N) M)) :
    IsPhiRHyperideal ϕ M := by
  have hsurj := Hyperideal.mkQ_surjective N
  have hcomap : Hyperideal.comap (Hyperideal.mkQ N) (Hyperideal.map (Hyperideal.mkQ N) M) = M :=
    Hyperideal.comap_map_of_ker_le hsurj ((Hyperideal.ker_mkQ N).symm ▸ hNM)
  refine ⟨fun htop ↦ hMN.ne_top ?_, fun r s hrs _ hr ↦ ?_⟩
  · subst htop
    refine le_antisymm le_top fun q _ ↦ ?_
    obtain ⟨_, rfl⟩ := hsurj q
    exact (Hyperideal.gc_map_comap (Hyperideal.mkQ N)).le_u_l ⊤ trivial
  · by_cases hrsN : r * s ∈ N
    · exact hNM (hN.mem_of_mul_mem hrsN hr)
    · have hq_mem : Hyperideal.mkQ N r * Hyperideal.mkQ N s ∈
          Hyperideal.map (Hyperideal.mkQ N) M := by
        rw [← (Hyperideal.mkQ N).map_mul]
        exact (Hyperideal.gc_map_comap (Hyperideal.mkQ N)).le_u_l M hrs
      have hann_qr : ann (Hyperideal.mkQ N r) = ⊥ := by
        rw [ann_eq_bot_iff]
        refine Hyperideal.mkQ_surjective N |>.forall.mpr fun x hx ↦ ?_
        have hxrN : r * x ∈ N := by
          rw [mul_comm, ← Hyperideal.mkQ_eq_zero_iff, (Hyperideal.mkQ N).map_mul]
          exact hx
        have hxN : x ∈ N := hN.mem_of_mul_mem hxrN hr
        exact (Hyperideal.mkQ_eq_zero_iff).mpr hxN
      have hqs : Hyperideal.mkQ N s ∈ Hyperideal.map (Hyperideal.mkQ N) M :=
        hMN.mem_of_mul_mem hq_mem hann_qr
      rw [← hcomap]
      exact hqs

end QuotientTheorems

/-! ### Section 8: Theorem 19, Erratum 6 Counterexample, and Corollary 4 (`main.tex:1004-1026`) -/

section Theorem19AndCorollary4
variable {R : Type*} [CommKrasnerHyperring R]

/-- Theorem 19 (repaired with colon compatibility `(∀ c ∈ A, x * c ∈ ϕ(N)) → x ∈ ϕ(N : A)`,
which already suffices without separate nonemptiness or monotonicity hypotheses): if `¬ (A ⊆ N)`,
`(∀ c ∈ A, x * c ∈ phiSet ϕ N) → x ∈ phiSet ϕ (colonSet N A)` holds for all `x : R`, and `N` is a
`ϕ`-`r`-hyperideal, then `(N : A)` is a `ϕ`-`r`-hyperideal. -/
theorem theorem_19 {ϕ : Hyperideal R → WithBot (Hyperideal R)} {N : Hyperideal R} {A : Set R}
    (hAN : ¬ (A ⊆ (N : Set R)))
    (hcompat : ∀ x : R, (∀ c ∈ A, x * c ∈ phiSet ϕ N) → x ∈ phiSet ϕ (colonSet N A))
    (hN : IsPhiRHyperideal ϕ N) :
    IsPhiRHyperideal ϕ (colonSet N A) := by
  refine ⟨fun htop ↦ hAN fun c hcA ↦ ?_, fun a b hab hab_not ha ↦ ?_⟩
  · have h1 : (1 : R) ∈ colonSet N A := htop ▸ trivial
    have hc : c ∈ N := by simpa only [one_mul] using mem_colonSet.mp h1 c hcA
    exact SetLike.mem_coe.mpr hc
  · have hex : ∃ c₀ ∈ A, (a * b) * c₀ ∉ phiSet ϕ N := by
      by_contra hall
      push Not at hall
      exact hab_not (hcompat (a * b) hall)
    obtain ⟨c₀, hc₀A, hc₀_not⟩ := hex
    have hbc₀ : b * c₀ ∈ N := by
      have habc₀N : a * (b * c₀) ∈ N := by
        rw [← mul_assoc]
        exact mem_colonSet.mp hab c₀ hc₀A
      have habc₀_not : a * (b * c₀) ∉ phiSet ϕ N := by
        rwa [← mul_assoc]
      exact hN.mem_of_mul_mem habc₀N habc₀_not ha
    rw [mem_colonSet]
    intro c hcA
    have habcN : a * (b * c) ∈ N := by
      rw [← mul_assoc]
      exact mem_colonSet.mp hab c hcA
    by_cases habc_phi : (a * b) * c ∈ phiSet ϕ N
    · obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty c c₀
      have hbz_mem : b * z ∈ (b * ·) '' HyperAdd.hadd c c₀ := ⟨z, hz, rfl⟩
      rw [NonUnitalKrasnerHyperring.mul_hadd] at hbz_mem
      have habzN : a * (b * z) ∈ N := by
        have habz_mem : (a * b) * z ∈ ((a * b) * ·) '' HyperAdd.hadd c c₀ := ⟨z, hz, rfl⟩
        rw [NonUnitalKrasnerHyperring.mul_hadd] at habz_mem
        have habcN' : (a * b) * c ∈ N := mem_colonSet.mp hab c hcA
        have habc₀N' : (a * b) * c₀ ∈ N := mem_colonSet.mp hab c₀ hc₀A
        rw [← mul_assoc]
        exact N.hadd_subset habcN' habc₀N' habz_mem
      have habz_not : a * (b * z) ∉ phiSet ϕ N := by
        intro habz_phi
        obtain ⟨K, hϕK, habzK⟩ := exists_eq_some_of_mem_phiSet habz_phi
        have habcK : (a * b) * c ∈ K := by
          rwa [phiSet_coe hϕK] at habc_phi
        have habzK' : (a * b) * z ∈ K := by
          rwa [← mul_assoc] at habzK
        have hz' : z ∈ HyperAdd.hadd c₀ c := AddCanonicalHypergroup.hadd_comm c c₀ ▸ hz
        have habc₀_mem : (a * b) * c₀ ∈ ((a * b) * ·) '' HyperAdd.hadd z (-c) :=
          ⟨c₀, (Polygroup.mem_hadd_rev hz').1, rfl⟩
        rw [NonUnitalKrasnerHyperring.mul_hadd, NonUnitalKrasnerHyperring.mul_neg] at habc₀_mem
        have habc₀K : (a * b) * c₀ ∈ K := K.hadd_subset habzK' (K.neg_mem habcK) habc₀_mem
        exact hc₀_not (by rw [phiSet_coe hϕK]; exact habc₀K)
      have hbzN : b * z ∈ N := hN.mem_of_mul_mem habzN habz_not ha
      have hbc_mem : b * c ∈ HyperAdd.hadd (b * z) (-(b * c₀)) :=
        (Polygroup.mem_hadd_rev hbz_mem).1
      exact N.hadd_subset hbzN (N.neg_mem hbc₀) hbc_mem
    · have habc_not : a * (b * c) ∉ phiSet ϕ N := by rwa [← mul_assoc]
      exact hN.mem_of_mul_mem habcN habc_not ha

/-- Erratum 6 counterexample: over `DiscreteHyper ℤ` with constant `ϕ := fun _ ↦ WithBot.some (6ℤ)`,
`N = 6ℤ`, and `A = {⟨2⟩}`, `A.Nonempty`, `Monotone ϕ`, `¬ (A ⊆ N)`, and `IsPhiRHyperideal ϕ N` all
hold, yet `(N : A) = 3ℤ` is not a `ϕ`-`r`-hyperideal (`3 * 1 ∈ 3ℤ \ 6ℤ` with `ann(3) = ⊥`, while
`1 ∉ 3ℤ`). -/
theorem theorem_19_counterexample :
    let N : Hyperideal (DiscreteHyper ℤ) :=
      DiscreteHyper.hyperidealOrderIso (Ideal.span {(6 : ℤ)})
    let ϕ : Hyperideal (DiscreteHyper ℤ) → WithBot (Hyperideal (DiscreteHyper ℤ)) :=
      fun _ ↦ WithBot.some N
    let A : Set (DiscreteHyper ℤ) := {(⟨2⟩ : DiscreteHyper ℤ)}
    A.Nonempty ∧ Monotone ϕ ∧ ¬ (A ⊆ (N : Set (DiscreteHyper ℤ))) ∧
      IsPhiRHyperideal ϕ N ∧ ¬ IsPhiRHyperideal ϕ (colonSet N A) := by
  intro N ϕ A
  have hmemN : ∀ z : ℤ, (⟨z⟩ : DiscreteHyper ℤ) ∈ N ↔ (6 : ℤ) ∣ z := fun z ↦ by
    simp [N, DiscreteHyper.mem_hyperidealOrderIso, Ideal.mem_span_singleton]
  refine ⟨⟨⟨2⟩, rfl⟩, fun _ _ _ ↦ le_rfl, fun hsub ↦ ?_,
    ⟨fun htop ↦ ?_, fun _ _ hab hab_not _ ↦ absurd hab (by simpa [ϕ] using hab_not)⟩, fun hCol ↦ ?_⟩
  · have h2N : (⟨2⟩ : DiscreteHyper ℤ) ∈ N := hsub rfl
    exact absurd ((hmemN 2).mp h2N) (by decide)
  · have h1N : (⟨1⟩ : DiscreteHyper ℤ) ∈ N := htop ▸ trivial
    exact absurd ((hmemN 1).mp h1N) (by decide)
  · have h31 : (⟨3⟩ : DiscreteHyper ℤ) * ⟨1⟩ ∈ colonSet N A := by
      rw [mem_colonSet]
      rintro x rfl
      exact (hmemN (3 * 1 * 2)).mpr (by decide)
    have h31_not : (⟨3⟩ : DiscreteHyper ℤ) * ⟨1⟩ ∉ phiSet ϕ (colonSet N A) := by
      simp only [ϕ]
      change (⟨3 * 1⟩ : DiscreteHyper ℤ) ∈ N → False
      rw [hmemN]
      decide
    have hann3 : ann (⟨3⟩ : DiscreteHyper ℤ) = ⊥ :=
      (discrete_ann_eq_bot_iff (3 : ℤ)).mpr fun z hz ↦
        (mul_eq_zero.mp hz).resolve_right (by decide)
    have h1Col : (⟨1⟩ : DiscreteHyper ℤ) ∈ colonSet N A := hCol.mem_of_mul_mem h31 h31_not hann3
    have h12N : (⟨1⟩ : DiscreteHyper ℤ) * ⟨2⟩ ∈ N := mem_colonSet.mp h1Col ⟨2⟩ rfl
    exact absurd ((hmemN (1 * 2)).mp h12N) (by decide)

private lemma exists_upper_bound_of_list {ι : Sort*} [Nonempty ι] {N : ι → Hyperideal R}
    (hdir : Directed (· ≤ ·) N) :
    ∀ l : List R, (∀ y ∈ l, ∃ i, y ∈ N i) → ∃ k : ι, ∀ y ∈ l, y ∈ N k
  | [], _ => ⟨Classical.arbitrary ι, fun _ hy ↦ absurd hy List.not_mem_nil⟩
  | x :: xs, hl => by
    obtain ⟨i₁, hx₁⟩ := hl x List.mem_cons_self
    obtain ⟨i₂, hxs⟩ := exists_upper_bound_of_list hdir xs fun y hy ↦
      hl y (List.mem_cons_of_mem x hy)
    obtain ⟨k, hik₁, hik₂⟩ := hdir i₁ i₂
    refine ⟨k, fun y hy ↦ ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hik₁ hx₁
    · exact hik₂ (hxs y hy')

/-- Corollary 4: if `{N_i}_{i ∈ ι}` is a nonempty directed family of `ϕ`-`r`-hyperideals and `ϕ`
is monotone, then `⨆ i, N i` is a `ϕ`-`r`-hyperideal. -/
theorem corollary_4 {ϕ : Hyperideal R → WithBot (Hyperideal R)} {ι : Sort*} [Nonempty ι]
    {N : ι → Hyperideal R} (hdir : Directed (· ≤ ·) N) (hϕ : Monotone ϕ)
    (hN : ∀ i, IsPhiRHyperideal ϕ (N i)) :
    IsPhiRHyperideal ϕ (⨆ i, N i) := by
  refine ⟨fun htop ↦ ?_, fun a b hab hab_not ha ↦ ?_⟩
  · have h1 : (1 : R) ∈ ⨆ i, N i := htop ▸ trivial
    obtain ⟨l, hl, h1l⟩ := Hyperideal.mem_iSup_iff.mp h1
    obtain ⟨k, hlk⟩ := exists_upper_bound_of_list hdir l hl
    have h1Nk : (1 : R) ∈ N k := (N k).haddList_subset hlk h1l
    exact (hN k).ne_top (Hyperideal.eq_top_iff_one_mem.mpr h1Nk)
  · obtain ⟨l, hl, habl⟩ := Hyperideal.mem_iSup_iff.mp hab
    obtain ⟨k, hlk⟩ := exists_upper_bound_of_list hdir l hl
    have habNk : a * b ∈ N k := (N k).haddList_subset hlk habl
    have hab_not_Nk : a * b ∉ phiSet ϕ (N k) := fun hmem ↦
      hab_not (phiSet_mono_of_monotone hϕ (le_iSup N k) hmem)
    have hbNk : b ∈ N k := (hN k).mem_of_mul_mem habNk hab_not_Nk ha
    exact (le_iSup N k) hbNk

end Theorem19AndCorollary4

end

end Papers.arxiv_2110_10264
