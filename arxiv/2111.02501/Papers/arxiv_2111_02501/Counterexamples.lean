module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elif Kaya, Melis Bolat, Serkan Onar, Bayram
   Ali Ersoy, Kostaq Hila, "$\phi$-$\delta$-Primary Hyperideals in Krasner Hyperrings",
   arXiv:2111.02501 (v2), https://arxiv.org/abs/2111.02501. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_02501.Defs
public import PaperLib.Algebra.Hyperstructure.KrasnerQuotient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Multivalued Non-Vacuity Witnesses

This module formalizes compiling Lean 4 counterexamples on genuine commutative unital Krasner
hyperrings (`DiscreteHyper ℤ`, `DiscreteHyper (ZMod 2 × ZMod 8)`,
`KrasnerProd (DiscreteHyper ℤ) (DiscreteHyper ℤ)`, and the five-element multivalued Krasner
quotient hyperring `(ZMod 3 × ZMod 3) / {±1}`) demonstrating the necessity of the hypotheses
added in `PrimeHyperideals.lean`, `PrimaryHyperideals.lean`, and `PhiDeltaPrimary.lean` for
`arXiv:2111.02501v2`, together with concrete non-vacuity witnesses on the genuinely multivalued
commutative Krasner hyperring `NatSignHyper` and its Cartesian square
`KrasnerProd NatSignHyper NatSignHyper`, proved under standard Lean axioms.

## Main declarations
- `counterexample_thmchar_without_subset`: counterexample to Section 2 Theorem `\label{Thmchar}`
  (`main.tex` lines 327–340) when $\phi(N) \subseteq N$ is omitted.
- `counterexample_thmchar2_without_subset`: counterexample to Section 3 Theorem `\label{Thmchar2}`
  (`main.tex` lines 676–689) when $\phi(N) \subseteq N$ is omitted.
- `counterexample_prime_prod_without_subset`: counterexample to Section 2 Proposition (`main.tex`
  lines 474–490) on `KrasnerProd (DiscreteHyper ℤ) (DiscreteHyper ℤ)` when
  $\varphi_i(N_i) \subseteq N_i$ is omitted.
- `counterexample_primary_prod_without_subset`: counterexample to Section 3 Proposition
  (`main.tex` lines 824–841) on `KrasnerProd (DiscreteHyper ℤ) (DiscreteHyper ℤ)` when
  $\varphi_i(N_i) \subseteq N_i$ is omitted.
- `counterexample_fg_decomp_multivalued_non_equiv`: counterexample on the five-element multivalued
  Krasner quotient `(ZMod 3 × ZMod 3) / {±1}` showing that in Section 2 Theorem part (ii)
  (`main.tex` lines 434–440) and Section 3 Theorem part (ii) (`main.tex` lines 774–780),
  $\Re \not\cong X \times Y$ as Krasner hyperrings without single-valued hyperaddition.
- `counterexample_colonElem_improper_when_mem`: counterexample to Section 4 Theorem part (i)
  (`main.tex` lines 1157–1159) when $a \notin T$ is omitted.
- `counterexample_deltaPrimary_of_not_mul_le`: counterexample to Section 4 Theorem (`main.tex`
  lines 1196–1200) on `DiscreteHyper (ZMod 2 × ZMod 8)` when $\delta(T) \cdot \Re \nsubseteq T$.
- `counterexample_phiDeltaPrimary_prod_without_proper_gamma`: counterexample to Section 4 Theorem
  `\label{thcart}` (`main.tex` lines 1399–1412) when $\gamma_i$ does not preserve properness.
- `exists_multivalued_phiDeltaPrimary_witness`: concrete non-vacuity witnesses on the genuinely
  multivalued commutative Krasner hyperring `NatSignHyper` and on
  `KrasnerProd NatSignHyper NatSignHyper`.

## Source correspondence
- Compiled source: `main.tex` (`arXiv:2111.02501v2`)
  - Section 2, Theorem `\label{Thmchar}` (lines 327–340): `counterexample_thmchar_without_subset`.
  - Section 2, Theorem part (ii) (lines 434–440) & Section 3, Theorem part (ii) (lines 774–780):
    `counterexample_fg_decomp_multivalued_non_equiv`.
  - Section 2, Proposition (lines 474–490): `counterexample_prime_prod_without_subset`.
  - Section 3, Theorem `\label{Thmchar2}` (lines 676–689):
    `counterexample_thmchar2_without_subset`.
  - Section 3, Proposition (lines 824–841): `counterexample_primary_prod_without_subset`.
  - Section 4, Theorem part (i) (lines 1157–1159): `counterexample_colonElem_improper_when_mem`.
  - Section 4, Theorem (lines 1196–1200): `counterexample_deltaPrimary_of_not_mul_le`.
  - Section 4, Theorem `\label{thcart}` (lines 1399–1412):
    `counterexample_phiDeltaPrimary_prod_without_proper_gamma`.

## Formalization notes
See `README.md#formalization-notes` for full prose explanations and repaired theorem pointers
corresponding to each counterexample in this module (together with `not_isGlobalReduction_phiZero`
in `PhiDeltaPrimary.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2111_02501

/-! ### Private Helpers on `DiscreteHyper ℤ` and `NatSignHyper` -/

private theorem discreteHyperInt_nontrivial : Nontrivial (DiscreteHyper ℤ) :=
  ⟨⟨0⟩, ⟨1⟩, fun h ↦ absurd (congrArg DiscreteHyper.val h) (by decide)⟩

private lemma mem_span_singleton_discreteInt_iff {d x : DiscreteHyper ℤ} :
    x ∈ Hyperideal.span ({d} : Set (DiscreteHyper ℤ)) ↔ d.val ∣ x.val := by
  rw [Hyperideal.mem_span_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r.val, mul_comm r.val d.val⟩
  · rintro ⟨r, hr⟩
    exact ⟨⟨r⟩, DiscreteHyper.ext ((mul_comm r d.val).trans hr.symm)⟩

private lemma span_two_ne_top_discreteInt :
    Hyperideal.span ({(⟨2⟩ : DiscreteHyper ℤ)} : Set (DiscreteHyper ℤ)) ≠ ⊤ := by
  intro h
  have h1 : (1 : DiscreteHyper ℤ) ∈
      Hyperideal.span ({(⟨2⟩ : DiscreteHyper ℤ)} : Set (DiscreteHyper ℤ)) := h ▸ trivial
  rw [mem_span_singleton_discreteInt_iff] at h1
  exact absurd h1 (by decide)

private lemma one_not_mem_span_two_discreteInt :
    (1 : DiscreteHyper ℤ) ∉
      Hyperideal.span ({(⟨2⟩ : DiscreteHyper ℤ)} : Set (DiscreteHyper ℤ)) := by
  rw [mem_span_singleton_discreteInt_iff]
  decide

private lemma span_two_isPrime_discreteInt :
    (Hyperideal.span ({(⟨2⟩ : DiscreteHyper ℤ)} : Set (DiscreteHyper ℤ))).IsPrime := by
  rw [Hyperideal.isPrime_iff_mem]
  refine ⟨span_two_ne_top_discreteInt, fun a b hab ↦ ?_⟩
  simp only [mem_span_singleton_discreteInt_iff] at hab ⊢
  change (2 : ℤ) ∣ a.val * b.val at hab
  rw [Int.dvd_iff_emod_eq_zero, Int.mul_emod] at hab
  rcases Int.emod_two_eq_zero_or_one a.val with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one b.val with hb | hb <;>
    simp [ha, hb, Int.dvd_iff_emod_eq_zero] at hab ⊢

private lemma span_four_ne_top_discreteInt :
    Hyperideal.span ({(⟨4⟩ : DiscreteHyper ℤ)} : Set (DiscreteHyper ℤ)) ≠ ⊤ := by
  intro h
  have h1 : (1 : DiscreteHyper ℤ) ∈
      Hyperideal.span ({(⟨4⟩ : DiscreteHyper ℤ)} : Set (DiscreteHyper ℤ)) := h ▸ trivial
  rw [mem_span_singleton_discreteInt_iff] at h1
  exact absurd h1 (by decide)

private lemma one_not_mem_span_four_discreteInt :
    (1 : DiscreteHyper ℤ) ∉
      Hyperideal.span ({(⟨4⟩ : DiscreteHyper ℤ)} : Set (DiscreteHyper ℤ)) := by
  rw [mem_span_singleton_discreteInt_iff]
  decide

private lemma not_isPrime_span_four_discreteInt :
    ¬ (Hyperideal.span ({(⟨4⟩ : DiscreteHyper ℤ)} : Set (DiscreteHyper ℤ))).IsPrime := by
  intro hP
  rw [Hyperideal.isPrime_iff_mem] at hP
  have hmem : (⟨2⟩ : DiscreteHyper ℤ) * ⟨2⟩ ∈
      Hyperideal.span ({(⟨4⟩ : DiscreteHyper ℤ)} : Set (DiscreteHyper ℤ)) :=
    mem_span_singleton_discreteInt_iff.mpr (by decide)
  rcases hP.2 ⟨2⟩ ⟨2⟩ hmem with h2 | h2 <;>
    exact absurd (mem_span_singleton_discreteInt_iff.mp h2) (by decide)

private def fourNatHyperideal : Hyperideal NatSignHyper where
  carrier := {x : NatSignHyper | 4 ∣ x.val}
  zero_mem' := Nat.dvd_zero 4
  hadd_subset' {a b} ha hb z hz := by
    change z ∈ ({⟨a.val + b.val⟩, ⟨Nat.dist a.val b.val⟩} : Set NatSignHyper) at hz
    rcases hz with rfl | rfl
    · exact Nat.dvd_add ha hb
    · rcases le_total a.val b.val with hle | hle
      · have hdist : Nat.dist a.val b.val = b.val - a.val := by
          rw [Nat.dist]
          omega
        change 4 ∣ Nat.dist a.val b.val
        rw [hdist]
        exact Nat.dvd_sub hb ha
      · have hdist : Nat.dist a.val b.val = a.val - b.val := by
          rw [Nat.dist]
          omega
        change 4 ∣ Nat.dist a.val b.val
        rw [hdist]
        exact Nat.dvd_sub ha hb
  neg_mem' ha := ha
  mul_left_mem' r {_} ha := dvd_mul_of_dvd_right ha r.val
  mul_right_mem' {_} r ha := dvd_mul_of_dvd_left ha r.val

private lemma fourNatHyperideal_ne_top : fourNatHyperideal ≠ ⊤ := by
  intro h
  have h1 : (1 : NatSignHyper) ∈ fourNatHyperideal := h ▸ trivial
  change 4 ∣ 1 at h1
  exact absurd h1 (by decide)

private lemma fourNatHyperideal_not_isPrime : ¬ fourNatHyperideal.IsPrime := by
  intro hP
  rw [Hyperideal.isPrime_iff_mem] at hP
  have hmem : (⟨2⟩ : NatSignHyper) * ⟨2⟩ ∈ fourNatHyperideal := by
    change 4 ∣ 2 * 2
    decide
  rcases hP.2 ⟨2⟩ ⟨2⟩ hmem with h2 | h2
  · change 4 ∣ 2 at h2
    exact absurd h2 (by decide)
  · change 4 ∣ 2 at h2
    exact absurd h2 (by decide)

private lemma four_dvd_or_four_dvd_sq {a b : ℕ} (hab : 4 ∣ a * b) :
    4 ∣ a ∨ 4 ∣ b ^ 2 := by
  rcases hab with ⟨k, hk⟩
  by_cases hb : 2 ∣ b
  · rcases hb with ⟨m, rfl⟩
    refine .inr ⟨m ^ 2, ?_⟩
    calc
      (2 * m) ^ 2 = (2 * m) * (2 * m) := sq (2 * m)
      _ = 4 * (m * m) := by ac_rfl
      _ = 4 * m ^ 2 := by rw [← sq]
  · left
    have hb_eq : b = 2 * (b / 2) + 1 := by omega
    have h4 : ∀ n : ℕ, 4 * n = 2 * (2 * n) := fun n ↦ by omega
    have hmul : 4 * (a * (b / 2)) + 2 * a = 8 * k := by
      calc
        4 * (a * (b / 2)) + 2 * a = 2 * (2 * (a * (b / 2))) + 2 * a := by rw [h4]
        _ = 2 * (a * (2 * (b / 2)) + a * 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          congr 1
          ac_rfl
        _ = 2 * (a * (2 * (b / 2) + 1)) := by rw [← Nat.mul_add]
        _ = 2 * (4 * k) := by rw [← hb_eq, hk]
        _ = 8 * k := by rw [← Nat.mul_assoc]
    have ha_even : 2 ∣ a := ⟨2 * k - a * (b / 2), by omega⟩
    rcases ha_even with ⟨r, rfl⟩
    refine ⟨k - r * (b / 2), ?_⟩
    have hmul2 : 4 * (r * (b / 2)) + 2 * r = 4 * k := by
      calc
        4 * (r * (b / 2)) + 2 * r = 2 * (2 * (r * (b / 2))) + 2 * r := by rw [h4]
        _ = (2 * r) * (2 * (b / 2)) + (2 * r) * 1 := by
          rw [Nat.mul_one]
          congr 1
          ac_rfl
        _ = (2 * r) * (2 * (b / 2) + 1) := by rw [← Nat.mul_add]
        _ = 4 * k := by rw [← hb_eq, hk]
    omega

private lemma fourNatHyperideal_isPrimary : fourNatHyperideal.IsPrimary := by
  refine ⟨fourNatHyperideal_ne_top, fun a b hab ↦ ?_⟩
  change 4 ∣ a.val * b.val at hab
  rcases four_dvd_or_four_dvd_sq hab with ha | hb2
  · exact .inl ha
  · exact .inr ⟨2, hb2⟩

/-! ### Counterexamples on Commutative Krasner Hyperrings -/

/-- Counterexample to Section 2 Theorem `\label{Thmchar}` (`main.tex` lines 327–340) when
$\phi(N) \subseteq N$ is omitted: in `R := DiscreteHyper ℤ`, taking `N = (2)` and `ϕ(I) = ⊤`
makes `N` `ϕ`-prime with `1 ∉ N`, yet
`(N.colonElem 1 : Set R) ≠ (N : Set R) ∪ colonOptionElem (ϕ N) 1` because `1` belongs to the
right-hand side (`Set.univ`) but not to `(N.colonElem 1 : Set R) = (N : Set R)`. -/
theorem counterexample_thmchar_without_subset :
    let R := DiscreteHyper ℤ
    let N : Hyperideal R := Hyperideal.span ({(⟨2⟩ : DiscreteHyper ℤ)} : Set (DiscreteHyper ℤ))
    let ϕ : Hyperideal R → Option (Hyperideal R) := fun _ ↦ some ⊤
    Nontrivial R ∧ N ≠ ⊤ ∧ IsPhiPrime ϕ N ∧ (1 : DiscreteHyper ℤ) ∉ N ∧
      (N.colonElem (1 : DiscreteHyper ℤ) : Set R) ≠
        (N : Set R) ∪ colonOptionElem (ϕ N) (1 : DiscreteHyper ℤ) := by
  intro R N ϕ
  refine ⟨discreteHyperInt_nontrivial, span_two_ne_top_discreteInt,
    ⟨span_two_ne_top_discreteInt, fun _ _ _ hnot ↦ False.elim (hnot trivial)⟩,
    one_not_mem_span_two_discreteInt, fun heq ↦ ?_⟩
  have hrhs : (1 : R) ∈ (N : Set R) ∪ colonOptionElem (ϕ N) (1 : R) :=
    Or.inr (by simp [ϕ])
  rw [← heq] at hrhs
  change (1 : R) * 1 ∈ N at hrhs
  rw [one_mul] at hrhs
  exact one_not_mem_span_two_discreteInt hrhs

/-- Counterexample to Section 3 Theorem `\label{Thmchar2}` (`main.tex` lines 676–689) when
$\phi(N) \subseteq N$ is omitted: in `R := DiscreteHyper ℤ`, taking `N = (2)` and `ϕ(I) = ⊤`
makes `N` `ϕ`-primary with `1 ∉ N.radical`, yet
`(N.colonElem 1 : Set R) ≠ (N : Set R) ∪ colonOptionElem (ϕ N) 1`. -/
theorem counterexample_thmchar2_without_subset :
    let R := DiscreteHyper ℤ
    let N : Hyperideal R := Hyperideal.span ({(⟨2⟩ : DiscreteHyper ℤ)} : Set (DiscreteHyper ℤ))
    let ϕ : Hyperideal R → Option (Hyperideal R) := fun _ ↦ some ⊤
    Nontrivial R ∧ N ≠ ⊤ ∧ IsPhiPrimary ϕ N ∧ (1 : DiscreteHyper ℤ) ∉ N.radical ∧
      (N.colonElem (1 : DiscreteHyper ℤ) : Set R) ≠
        (N : Set R) ∪ colonOptionElem (ϕ N) (1 : DiscreteHyper ℤ) := by
  intro R N ϕ
  have hnot_rad : (1 : DiscreteHyper ℤ) ∉ N.radical := by
    rintro ⟨n, hn⟩
    rw [one_pow] at hn
    exact one_not_mem_span_two_discreteInt hn
  refine ⟨discreteHyperInt_nontrivial, span_two_ne_top_discreteInt,
    ⟨span_two_ne_top_discreteInt, fun _ _ _ hnot ↦ False.elim (hnot trivial)⟩,
    hnot_rad, fun heq ↦ ?_⟩
  have hrhs : (1 : R) ∈ (N : Set R) ∪ colonOptionElem (ϕ N) (1 : R) :=
    Or.inr (by simp [ϕ])
  rw [← heq] at hrhs
  change (1 : R) * 1 ∈ N at hrhs
  rw [one_mul] at hrhs
  exact one_not_mem_span_two_discreteInt hrhs

/-- Counterexample to Section 2 Proposition (`main.tex` lines 474–490) when
$\varphi_i(N_i) \subseteq N_i$ is omitted: in `KrasnerProd (DiscreteHyper ℤ) (DiscreteHyper ℤ)`,
with `N₁ = (4)`, `N = Hyperideal.prod N₁ N₁`, and `φ₁ = φ₂ = fun _ ↦ some ⊤`, `N` is
`(φ₁ × φ₂)`-prime, yet `N` fails all three classification branches because both factors are proper
while `reductionSet (φ₁ N₁) = Set.univ ≠ (N₁ : Set R)`. -/
theorem counterexample_prime_prod_without_subset :
    let R := DiscreteHyper ℤ
    let N₁ : Hyperideal R := Hyperideal.span ({(⟨4⟩ : DiscreteHyper ℤ)} : Set (DiscreteHyper ℤ))
    let N : Hyperideal (KrasnerProd R R) := Hyperideal.prod N₁ N₁
    let φ₁ : Hyperideal R → Option (Hyperideal R) := fun _ ↦ some ⊤
    let φ₂ : Hyperideal R → Option (Hyperideal R) := fun _ ↦ some ⊤
    N ≠ ⊤ ∧ N₁ ≠ ⊤ ∧ ¬ N₁.IsPrime ∧
      reductionSet (φ₁ N₁) ≠ (N₁ : Set R) ∧
      IsPhiPrime (prodReduction φ₁ φ₂) N ∧
      ¬ ((∃ (M₁ M₂ : Hyperideal R), M₁ ≠ ⊤ ∧ M₂ ≠ ⊤ ∧
          reductionSet (φ₁ M₁) = (M₁ : Set R) ∧ reductionSet (φ₂ M₂) = (M₂ : Set R) ∧
          N = Hyperideal.prod M₁ M₂) ∨
        (∃ M₁ : Hyperideal R, IsPhiPrime φ₁ M₁ ∧
          (reductionSet (φ₂ ⊤) ≠ (⊤ : Set R) → M₁.IsPrime) ∧ N = Hyperideal.prod M₁ ⊤) ∨
        (∃ M₂ : Hyperideal R, IsPhiPrime φ₂ M₂ ∧
          (reductionSet (φ₁ ⊤) ≠ (⊤ : Set R) → M₂.IsPrime) ∧ N = Hyperideal.prod ⊤ M₂)) := by
  intro R N₁ N φ₁ φ₂
  have hN : N ≠ ⊤ := fun h ↦ span_four_ne_top_discreteInt (Hyperideal.prod_eq_top_iff.mp h).1
  have hred : reductionSet (φ₁ N₁) ≠ (N₁ : Set R) := by
    intro h
    have h1 : (1 : R) ∈ (N₁ : Set R) := h ▸ trivial
    exact one_not_mem_span_four_discreteInt h1
  have hphi : IsPhiPrime (prodReduction φ₁ φ₂) N := by
    refine ⟨hN, fun _ _ _ hnot ↦ False.elim (hnot ?_)⟩
    rw [mem_reductionSet_prodReduction]
    exact ⟨trivial, trivial⟩
  refine ⟨hN, span_four_ne_top_discreteInt, not_isPrime_span_four_discreteInt, hred, hphi, ?_⟩
  rintro (⟨M₁, M₂, _, _, hM₁, _, hEq⟩ | ⟨M₁, _, _, hEq⟩ | ⟨M₂, _, _, hEq⟩)
  · obtain ⟨rfl, _⟩ := Hyperideal.prod_inj.mp hEq
    exact hred hM₁
  · obtain ⟨_, htop⟩ := Hyperideal.prod_inj.mp hEq
    exact span_four_ne_top_discreteInt htop
  · obtain ⟨htop, _⟩ := Hyperideal.prod_inj.mp hEq
    exact span_four_ne_top_discreteInt htop

/-- Counterexample to Section 3 Proposition (`main.tex` lines 824–841) when
$\varphi_i(N_i) \subseteq N_i$ is omitted: in `KrasnerProd (DiscreteHyper ℤ) (DiscreteHyper ℤ)`,
with `N₁ = (4)`, `N = Hyperideal.prod N₁ N₁`, and `φ₁ = φ₂ = fun _ ↦ some ⊤`, `N` is
`(φ₁ × φ₂)`-primary, yet `N` fails all three classification branches. -/
theorem counterexample_primary_prod_without_subset :
    let R := DiscreteHyper ℤ
    let N₁ : Hyperideal R := Hyperideal.span ({(⟨4⟩ : DiscreteHyper ℤ)} : Set (DiscreteHyper ℤ))
    let N : Hyperideal (KrasnerProd R R) := Hyperideal.prod N₁ N₁
    let φ₁ : Hyperideal R → Option (Hyperideal R) := fun _ ↦ some ⊤
    let φ₂ : Hyperideal R → Option (Hyperideal R) := fun _ ↦ some ⊤
    N ≠ ⊤ ∧ N₁ ≠ ⊤ ∧ ¬ N₁.IsPrime ∧
      reductionSet (φ₁ N₁) ≠ (N₁ : Set R) ∧
      IsPhiPrimary (prodReduction φ₁ φ₂) N ∧
      ¬ ((∃ (M₁ M₂ : Hyperideal R), M₁ ≠ ⊤ ∧ M₂ ≠ ⊤ ∧
          reductionSet (φ₁ M₁) = (M₁ : Set R) ∧ reductionSet (φ₂ M₂) = (M₂ : Set R) ∧
          N = Hyperideal.prod M₁ M₂) ∨
        (∃ M₁ : Hyperideal R, IsPhiPrimary φ₁ M₁ ∧
          (reductionSet (φ₂ ⊤) ≠ (⊤ : Set R) → M₁.IsPrimary) ∧ N = Hyperideal.prod M₁ ⊤) ∨
        (∃ M₂ : Hyperideal R, IsPhiPrimary φ₂ M₂ ∧
          (reductionSet (φ₁ ⊤) ≠ (⊤ : Set R) → M₂.IsPrimary) ∧ N = Hyperideal.prod ⊤ M₂)) := by
  intro R N₁ N φ₁ φ₂
  have hN : N ≠ ⊤ := fun h ↦ span_four_ne_top_discreteInt (Hyperideal.prod_eq_top_iff.mp h).1
  have hred : reductionSet (φ₁ N₁) ≠ (N₁ : Set R) := by
    intro h
    have h1 : (1 : R) ∈ (N₁ : Set R) := h ▸ trivial
    exact one_not_mem_span_four_discreteInt h1
  have hphi : IsPhiPrimary (prodReduction φ₁ φ₂) N := by
    refine ⟨hN, fun _ _ _ hnot ↦ False.elim (hnot ?_)⟩
    rw [mem_reductionSet_prodReduction]
    exact ⟨trivial, trivial⟩
  refine ⟨hN, span_four_ne_top_discreteInt, not_isPrime_span_four_discreteInt, hred, hphi, ?_⟩
  rintro (⟨M₁, M₂, _, _, hM₁, _, hEq⟩ | ⟨M₁, _, _, hEq⟩ | ⟨M₂, _, _, hEq⟩)
  · obtain ⟨rfl, _⟩ := Hyperideal.prod_inj.mp hEq
    exact hred hM₁
  · obtain ⟨_, htop⟩ := Hyperideal.prod_inj.mp hEq
    exact span_four_ne_top_discreteInt htop
  · obtain ⟨htop, _⟩ := Hyperideal.prod_inj.mp hEq
    exact span_four_ne_top_discreteInt htop

/-- Counterexample to Section 4 Theorem part (i) (`main.tex` lines 1157–1159) when $a \notin T$ is
omitted: in `R := DiscreteHyper ℤ`, taking `T = (2)`, `ϕ = phiEmpty R`, `δ = deltaZero R`, and
`a = 0 ∈ T` satisfies all hypotheses of part (i), yet `T.colonElem a = ⊤` is improper and
therefore not `ϕ`-`δ`-primary. -/
theorem counterexample_colonElem_improper_when_mem :
    let R := DiscreteHyper ℤ
    let T : Hyperideal R := Hyperideal.span ({(⟨2⟩ : DiscreteHyper ℤ)} : Set (DiscreteHyper ℤ))
    let ϕ := phiEmpty R
    let δ := deltaZero R
    let a : R := 0
    a ∈ T ∧ IsPhiDeltaPrimary ϕ δ T ∧
      (∀ x : R, colonOptionElem (ϕ T) x = reductionSet (ϕ (T.colonElem x))) ∧
      T.colonElem a = ⊤ ∧ ¬ IsPhiDeltaPrimary ϕ δ (T.colonElem a) := by
  intro R T ϕ δ a
  have hT : IsPhiDeltaPrimary ϕ δ T :=
    (isPrime_iff_isPhiDeltaPrimary_phiEmpty_deltaZero T).mp span_two_isPrime_discreteInt
  have htop : T.colonElem a = ⊤ := Hyperideal.colonElem_eq_top_iff.mpr T.zero_mem
  refine ⟨T.zero_mem, hT, fun x ↦ by simp [ϕ], htop, fun hcolon ↦ hcolon.1 htop⟩

/-- The commutative ring $\mathbb{Z}[X, Y]/(3 X, X^2, X Y)$ represented by elements
$c_0 + c_x X + Y p(Y)$ with $c_0 \in \mathbb{Z}$, $c_x \in \mathbb{F}_3$, and
$p \in \mathbb{Z}[Y]$. -/
structure ZXYMod3Ring where
  /-- Constant integer term. -/
  c0 : ℤ
  /-- Coefficient of $X$ modulo $3$. -/
  cx : ZMod 3
  /-- Coefficient polynomial in $Y$, representing $Y p(Y)$. -/
  p : Polynomial ℤ
  deriving DecidableEq

theorem ZXYMod3Ring.ext {a b : ZXYMod3Ring} (h0 : a.c0 = b.c0) (hx : a.cx = b.cx)
    (hp : a.p = b.p) : a = b := by
  cases a; cases b; simp_all

noncomputable instance : Zero ZXYMod3Ring := ⟨⟨0, 0, 0⟩⟩
noncomputable instance : One ZXYMod3Ring := ⟨⟨1, 0, 0⟩⟩
noncomputable instance : Add ZXYMod3Ring := ⟨fun a b ↦ ⟨a.c0 + b.c0, a.cx + b.cx, a.p + b.p⟩⟩
noncomputable instance : Neg ZXYMod3Ring := ⟨fun a ↦ ⟨-a.c0, -a.cx, -a.p⟩⟩
noncomputable instance : Sub ZXYMod3Ring := ⟨fun a b ↦ ⟨a.c0 - b.c0, a.cx - b.cx, a.p - b.p⟩⟩
noncomputable instance : Mul ZXYMod3Ring :=
  ⟨fun a b ↦ ⟨a.c0 * b.c0, (a.c0 : ZMod 3) * b.cx + a.cx * (b.c0 : ZMod 3),
    Polynomial.C a.c0 * b.p + Polynomial.C b.c0 * a.p + Polynomial.X * a.p * b.p⟩⟩
noncomputable instance : NatCast ZXYMod3Ring := ⟨fun n ↦ ⟨n, 0, 0⟩⟩
noncomputable instance : IntCast ZXYMod3Ring := ⟨fun z ↦ ⟨z, 0, 0⟩⟩

noncomputable instance : CommRing ZXYMod3Ring where
  add_assoc a b c := ZXYMod3Ring.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := ZXYMod3Ring.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero a := ZXYMod3Ring.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a :=
    ZXYMod3Ring.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := ZXYMod3Ring.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b :=
    ZXYMod3Ring.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  left_distrib a b c := by
    apply ZXYMod3Ring.ext
    · exact mul_add _ _ _
    · change (a.c0 : ZMod 3) * (b.cx + c.cx) + a.cx * ((b.c0 + c.c0 : ℤ) : ZMod 3) =
        ((a.c0 : ZMod 3) * b.cx + a.cx * (b.c0 : ZMod 3)) +
          ((a.c0 : ZMod 3) * c.cx + a.cx * (c.c0 : ZMod 3))
      push_cast; ring
    · change Polynomial.C a.c0 * (b.p + c.p) + Polynomial.C (b.c0 + c.c0) * a.p +
          Polynomial.X * a.p * (b.p + c.p) =
        (Polynomial.C a.c0 * b.p + Polynomial.C b.c0 * a.p + Polynomial.X * a.p * b.p) +
          (Polynomial.C a.c0 * c.p + Polynomial.C c.c0 * a.p + Polynomial.X * a.p * c.p)
      simp only [map_add]; ring
  right_distrib a b c := by
    apply ZXYMod3Ring.ext
    · exact add_mul _ _ _
    · change ((a.c0 + b.c0 : ℤ) : ZMod 3) * c.cx + (a.cx + b.cx) * (c.c0 : ZMod 3) =
        ((a.c0 : ZMod 3) * c.cx + a.cx * (c.c0 : ZMod 3)) +
          ((b.c0 : ZMod 3) * c.cx + b.cx * (c.c0 : ZMod 3))
      push_cast; ring
    · change Polynomial.C (a.c0 + b.c0) * c.p + Polynomial.C c.c0 * (a.p + b.p) +
          Polynomial.X * (a.p + b.p) * c.p =
        (Polynomial.C a.c0 * c.p + Polynomial.C c.c0 * a.p + Polynomial.X * a.p * c.p) +
          (Polynomial.C b.c0 * c.p + Polynomial.C c.c0 * b.p + Polynomial.X * b.p * c.p)
      simp only [map_add]; ring
  zero_mul a := by
    apply ZXYMod3Ring.ext
    · exact zero_mul _
    · change ((0 : ℤ) : ZMod 3) * a.cx + (0 : ZMod 3) * (a.c0 : ZMod 3) = 0
      simp
    · change Polynomial.C (0 : ℤ) * a.p + Polynomial.C a.c0 * 0 + Polynomial.X * 0 * a.p = 0
      simp
  mul_zero a := by
    apply ZXYMod3Ring.ext
    · exact mul_zero _
    · change (a.c0 : ZMod 3) * (0 : ZMod 3) + a.cx * ((0 : ℤ) : ZMod 3) = 0
      simp
    · change Polynomial.C a.c0 * 0 + Polynomial.C (0 : ℤ) * a.p + Polynomial.X * a.p * 0 = 0
      simp
  mul_assoc a b c := by
    apply ZXYMod3Ring.ext
    · exact mul_assoc _ _ _
    · change ((a.c0 * b.c0 : ℤ) : ZMod 3) * c.cx +
          ((a.c0 : ZMod 3) * b.cx + a.cx * (b.c0 : ZMod 3)) * (c.c0 : ZMod 3) =
        (a.c0 : ZMod 3) * ((b.c0 : ZMod 3) * c.cx + b.cx * (c.c0 : ZMod 3)) +
          a.cx * ((b.c0 * c.c0 : ℤ) : ZMod 3)
      push_cast; ring
    · change Polynomial.C (a.c0 * b.c0) * c.p +
          Polynomial.C c.c0 *
            (Polynomial.C a.c0 * b.p + Polynomial.C b.c0 * a.p + Polynomial.X * a.p * b.p) +
          Polynomial.X *
            (Polynomial.C a.c0 * b.p + Polynomial.C b.c0 * a.p + Polynomial.X * a.p * b.p) * c.p =
        Polynomial.C a.c0 *
            (Polynomial.C b.c0 * c.p + Polynomial.C c.c0 * b.p + Polynomial.X * b.p * c.p) +
          Polynomial.C (b.c0 * c.c0) * a.p +
          Polynomial.X * a.p *
            (Polynomial.C b.c0 * c.p + Polynomial.C c.c0 * b.p + Polynomial.X * b.p * c.p)
      simp only [map_mul]; ring
  one_mul a := by
    apply ZXYMod3Ring.ext
    · exact one_mul _
    · change ((1 : ℤ) : ZMod 3) * a.cx + (0 : ZMod 3) * (a.c0 : ZMod 3) = a.cx
      simp
    · change Polynomial.C (1 : ℤ) * a.p + Polynomial.C a.c0 * 0 + Polynomial.X * 0 * a.p = a.p
      simp
  mul_one a := by
    apply ZXYMod3Ring.ext
    · exact mul_one _
    · change (a.c0 : ZMod 3) * (0 : ZMod 3) + a.cx * ((1 : ℤ) : ZMod 3) = a.cx
      simp
    · change Polynomial.C a.c0 * 0 + Polynomial.C (1 : ℤ) * a.p + Polynomial.X * a.p * 0 = a.p
      simp
  mul_comm a b := by
    apply ZXYMod3Ring.ext
    · exact mul_comm _ _
    · change (a.c0 : ZMod 3) * b.cx + a.cx * (b.c0 : ZMod 3) =
        (b.c0 : ZMod 3) * a.cx + b.cx * (a.c0 : ZMod 3)
      ring
    · change Polynomial.C a.c0 * b.p + Polynomial.C b.c0 * a.p + Polynomial.X * a.p * b.p =
        Polynomial.C b.c0 * a.p + Polynomial.C a.c0 * b.p + Polynomial.X * b.p * a.p
      ring
  natCast_zero := ZXYMod3Ring.ext rfl rfl rfl
  natCast_succ n :=
    ZXYMod3Ring.ext (Nat.cast_succ n) (zero_add 0).symm (zero_add 0).symm
  intCast_ofNat n := ZXYMod3Ring.ext rfl rfl rfl
  intCast_negSucc n :=
    ZXYMod3Ring.ext rfl (neg_zero : -(0 : ZMod 3) = 0).symm
      (neg_zero : -(0 : Polynomial ℤ) = 0).symm

/-- Counterexample to Section 4 Theorem (`main.tex` lines 1196–1200) when `δ(T) * R ⊈ T`:
in `R := DiscreteHyper (ℤ[X, Y]/(3 X, X^2, X Y))`, let `T = Hyperideal.span {Y^2}`,
`ϕ(I) = if Y^2 ∈ I then some (3 Y^2, Y^3) else some ⊥`, and
`δ = deltaAdd R (Hyperideal.span {2, X, Y})`. Then `T` is `ϕ`-`δ`-primary and
`δ(T) * T ⊈ ϕ(T)` (`2 * Y^2 = 2 Y^2 ∉ (3 Y^2, Y^3)`), yet `T` is not `δ`-primary because
`X * 3 = 0 ∈ T` while `X ∉ T` and `3 ∉ δ(T)`. -/
theorem counterexample_deltaPrimary_of_not_mul_le :
    let R := DiscreteHyper ZXYMod3Ring
    let twoElem : R := ⟨⟨2, 0, 0⟩⟩
    let xElem : R := ⟨⟨0, 1, 0⟩⟩
    let yElem : R := ⟨⟨0, 0, 1⟩⟩
    let y2Elem : R := ⟨⟨0, 0, Polynomial.X⟩⟩
    let threeY2Elem : R := ⟨⟨0, 0, 3 * Polynomial.X⟩⟩
    let y3Elem : R := ⟨⟨0, 0, Polynomial.X ^ 2⟩⟩
    let T : Hyperideal R := Hyperideal.span ({y2Elem} : Set R)
    let M : Hyperideal R := Hyperideal.span ({twoElem, xElem, yElem} : Set R)
    let ϕ : HyperidealReduction R :=
      { toFun := fun I ↦ @ite _ (y2Elem ∈ I) (Classical.propDecidable _)
          (some (Hyperideal.span ({threeY2Elem, y3Elem} : Set R))) (some ⊥)
        apply_le' := fun I ↦ by
          split_ifs with hy2
          · rw [reductionSet_some, SetLike.coe_subset_coe, Hyperideal.span_le]
            rintro w (rfl | rfl)
            · rw [SetLike.mem_coe]
              have hmul := I.mul_left_mem ⟨⟨3, 0, 0⟩⟩ hy2
              convert hmul using 1
              apply DiscreteHyper.ext
              apply ZXYMod3Ring.ext
              · change (0 : ℤ) = 3 * 0
                ring
              · change (0 : ZMod 3) = ((3 : ℤ) : ZMod 3) * 0 + 0 * 0
                simp
              · change 3 * Polynomial.X =
                  Polynomial.C (3 : ℤ) * Polynomial.X + Polynomial.C (0 : ℤ) * 0 +
                    Polynomial.X * 0 * Polynomial.X
                simp
            · rw [SetLike.mem_coe]
              have hmul := I.mul_left_mem yElem hy2
              convert hmul using 1
              apply DiscreteHyper.ext
              apply ZXYMod3Ring.ext
              · change (0 : ℤ) = 0 * 0
                ring
              · change (0 : ZMod 3) = ((0 : ℤ) : ZMod 3) * 0 + 0 * 0
                simp
              · change Polynomial.X ^ 2 =
                  Polynomial.C (0 : ℤ) * Polynomial.X + Polynomial.C (0 : ℤ) * 1 +
                    Polynomial.X * 1 * Polynomial.X
                simp [pow_two]
          · rw [reductionSet_some, SetLike.coe_subset_coe]
            exact bot_le
        mono' := fun I J hIJ ↦ by
          split_ifs with hy hyJ
          · exact le_rfl
          · exact absurd (hIJ hy) hyJ
          · change (⊥ : Hyperideal R) ≤ _
            exact bot_le
          · exact le_rfl }
    let δ := deltaAdd R M
    T ≠ ⊤ ∧ IsPhiDeltaPrimary ϕ δ T ∧
      ¬ leReductionVal (some (δ T * T)) (ϕ T) ∧
      ¬ IsDeltaPrimary δ T := by
  intro R twoElem xElem yElem y2Elem threeY2Elem y3Elem T M ϕ δ
  have hpolyY : ∀ q : Polynomial ℤ, (⟨⟨0, 0, q⟩⟩ : R) ∈ Hyperideal.span ({yElem} : Set R) := by
    intro q
    let Iy := Hyperideal.span ({yElem} : Set R)
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      have hadd := Iy.hadd_subset ih₁ ih₂
      apply hadd
      rw [DiscreteHyper.hadd_mk, Set.mem_singleton_iff]
      apply DiscreteHyper.ext
      apply ZXYMod3Ring.ext
      · rfl
      · rfl
      · change p₁ + p₂ = p₁ + p₂
        rfl
    | monomial n c =>
      rcases n with _ | n
      · have hmul := Iy.mul_left_mem ⟨⟨c, 0, 0⟩⟩
          (Hyperideal.subset_span (Set.mem_singleton yElem))
        convert hmul using 1
        apply DiscreteHyper.ext
        apply ZXYMod3Ring.ext
        · change (0 : ℤ) = c * 0
          ring
        · change (0 : ZMod 3) = (c : ZMod 3) * 0 + 0 * 0
          simp
        · change Polynomial.monomial 0 c =
            Polynomial.C c * 1 + Polynomial.C (0 : ℤ) * 0 + Polynomial.X * 0 * 1
          simp [Polynomial.monomial_zero_left]
      · have hmul := Iy.mul_left_mem ⟨⟨0, 0, Polynomial.monomial n c⟩⟩
          (Hyperideal.subset_span (Set.mem_singleton yElem))
        convert hmul using 1
        apply DiscreteHyper.ext
        apply ZXYMod3Ring.ext
        · change (0 : ℤ) = 0 * 0
          ring
        · change (0 : ZMod 3) = ((0 : ℤ) : ZMod 3) * 0 + 0 * 0
          simp
        · change Polynomial.monomial (n + 1) c =
            Polynomial.C (0 : ℤ) * 1 + Polynomial.C (0 : ℤ) * Polynomial.monomial n c +
              Polynomial.X * Polynomial.monomial n c * 1
          simp [Polynomial.X_mul_monomial]
  have hpolyT : ∀ q : Polynomial ℤ, (⟨⟨0, 0, Polynomial.X * q⟩⟩ : R) ∈ T := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      have hadd := T.hadd_subset ih₁ ih₂
      apply hadd
      rw [DiscreteHyper.hadd_mk, Set.mem_singleton_iff]
      apply DiscreteHyper.ext
      apply ZXYMod3Ring.ext
      · rfl
      · rfl
      · change Polynomial.X * (p₁ + p₂) = Polynomial.X * p₁ + Polynomial.X * p₂
        exact mul_add _ _ _
    | monomial n c =>
      rcases n with _ | n
      · have hmul := T.mul_left_mem ⟨⟨c, 0, 0⟩⟩
          (Hyperideal.subset_span (Set.mem_singleton y2Elem))
        convert hmul using 1
        apply DiscreteHyper.ext
        apply ZXYMod3Ring.ext
        · change (0 : ℤ) = c * 0
          ring
        · change (0 : ZMod 3) = (c : ZMod 3) * 0 + 0 * 0
          simp
        · change Polynomial.X * Polynomial.monomial 0 c =
            Polynomial.C c * Polynomial.X + Polynomial.C (0 : ℤ) * 0 +
              Polynomial.X * 0 * Polynomial.X
          simp [Polynomial.monomial_zero_left, mul_comm]
      · have hmul := T.mul_left_mem ⟨⟨0, 0, Polynomial.monomial n c⟩⟩
          (Hyperideal.subset_span (Set.mem_singleton y2Elem))
        convert hmul using 1
        apply DiscreteHyper.ext
        apply ZXYMod3Ring.ext
        · change (0 : ℤ) = 0 * 0
          ring
        · change (0 : ZMod 3) = ((0 : ℤ) : ZMod 3) * 0 + 0 * 0
          simp
        · change Polynomial.X * Polynomial.monomial (n + 1) c =
            Polynomial.C (0 : ℤ) * Polynomial.X +
              Polynomial.C (0 : ℤ) * Polynomial.monomial n c +
              Polynomial.X * Polynomial.monomial n c * Polynomial.X
          simp only [map_zero, zero_mul, zero_add, Polynomial.X_mul_monomial]
          rw [mul_comm, Polynomial.X_mul_monomial]
  have hmemT : ∀ w : R, w ∈ T ↔ w.val.c0 = 0 ∧ w.val.cx = 0 ∧ w.val.p.coeff 0 = 0 := by
    intro w
    refine ⟨fun hw ↦ ?_, fun ⟨h0, hx, hp0⟩ ↦ ?_⟩
    · obtain ⟨⟨⟨r0, rx, rp⟩⟩, hr⟩ := Hyperideal.mem_span_singleton_iff.mp hw
      rw [← hr]
      refine ⟨mul_zero r0, ?_, ?_⟩
      · change (r0 : ZMod 3) * 0 + rx * 0 = 0
        simp
      · change (Polynomial.C r0 * Polynomial.X + Polynomial.C (0 : ℤ) * rp +
            Polynomial.X * rp * Polynomial.X).coeff 0 = 0
        simp [mul_assoc]
    · have htrunc : ∀ p : Polynomial ℤ,
          (⟨⟨0, 0, p - Polynomial.C (p.coeff 0)⟩⟩ : R) ∈ T := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ =>
          have hadd := T.hadd_subset ih₁ ih₂
          apply hadd
          rw [DiscreteHyper.hadd_mk, Set.mem_singleton_iff]
          apply DiscreteHyper.ext
          apply ZXYMod3Ring.ext
          · rfl
          · rfl
          · change (p₁ + p₂) - Polynomial.C ((p₁ + p₂).coeff 0) =
              (p₁ - Polynomial.C (p₁.coeff 0)) + (p₂ - Polynomial.C (p₂.coeff 0))
            simp only [Polynomial.coeff_add, map_add]
            ring
        | monomial n c =>
          rcases n with _ | n
          · convert T.zero_mem using 1
            apply DiscreteHyper.ext
            apply ZXYMod3Ring.ext
            · rfl
            · rfl
            · change Polynomial.monomial 0 c -
                Polynomial.C ((Polynomial.monomial 0 c).coeff 0) = 0
              simp [Polynomial.monomial_zero_left]
          · convert hpolyT (Polynomial.monomial n c) using 1
            apply DiscreteHyper.ext
            apply ZXYMod3Ring.ext
            · rfl
            · rfl
            · change Polynomial.monomial (n + 1) c -
                  Polynomial.C ((Polynomial.monomial (n + 1) c).coeff 0) =
                Polynomial.X * Polynomial.monomial n c
              simp [Polynomial.X_mul_monomial]
      convert htrunc w.val.p using 1
      apply DiscreteHyper.ext
      apply ZXYMod3Ring.ext h0 hx
      change w.val.p = w.val.p - Polynomial.C (w.val.p.coeff 0)
      simp [hp0]
  have hmemM : ∀ w : R, w ∈ M ↔ 2 ∣ w.val.c0 := by
    intro w
    refine ⟨fun hw ↦ ?_, ?_⟩
    · have hle : M ≤
          { carrier := {u : R | 2 ∣ u.val.c0}
            zero_mem' := dvd_zero 2
            hadd_subset' := by
              rintro a b ha hb u hu
              rw [DiscreteHyper.hadd_mk, Set.mem_singleton_iff] at hu
              subst hu
              exact dvd_add ha hb
            neg_mem' := fun ha ↦ dvd_neg.mpr ha
            mul_left_mem' := fun r {a} ha ↦ dvd_mul_of_dvd_right ha r.val.c0
            mul_right_mem' := fun {a} r ha ↦ dvd_mul_of_dvd_left ha r.val.c0 } := by
        rw [Hyperideal.span_le]
        rintro u (rfl | rfl | rfl)
        · exact dvd_rfl
        · exact dvd_zero 2
        · exact dvd_zero 2
      exact hle hw
    · rintro ⟨k, hk⟩
      have h2M : twoElem ∈ M := Hyperideal.subset_span (Set.mem_insert _ _)
      have hxM : xElem ∈ M :=
        Hyperideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have hyM : yElem ∈ M :=
        Hyperideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_singleton _)))
      have h1 : ⟨⟨w.val.c0, 0, 0⟩⟩ ∈ M := by
        have hmul := M.mul_left_mem ⟨⟨k, 0, 0⟩⟩ h2M
        convert hmul using 1
        apply DiscreteHyper.ext
        apply ZXYMod3Ring.ext
        · change w.val.c0 = k * 2
          rw [hk, mul_comm]
        · change (0 : ZMod 3) = (k : ZMod 3) * 0 + 0 * ((2 : ℤ) : ZMod 3)
          simp
        · change (0 : Polynomial ℤ) =
            Polynomial.C k * 0 + Polynomial.C (2 : ℤ) * 0 + Polynomial.X * 0 * 0
          simp
      have h2 : ⟨⟨0, w.val.cx, 0⟩⟩ ∈ M := by
        have hadd := M.hadd_subset hxM hxM
        have hx2 : ⟨⟨0, 2, 0⟩⟩ ∈ M := by
          apply hadd
          rw [DiscreteHyper.hadd_mk, Set.mem_singleton_iff]
          apply DiscreteHyper.ext
          apply ZXYMod3Ring.ext
          · rfl
          · decide
          · change (0 : Polynomial ℤ) = 0 + 0
            simp
        rcases w with ⟨⟨wc0, wcx, wp⟩⟩
        fin_cases wcx
        · exact M.zero_mem
        · exact hxM
        · exact hx2
      have h3 : ⟨⟨0, 0, w.val.p⟩⟩ ∈ M := by
        have hyM_le : Hyperideal.span ({yElem} : Set R) ≤ M := by
          rw [Hyperideal.span_le]
          rintro u rfl
          exact hyM
        exact hyM_le (hpolyY w.val.p)
      have hsum12 := M.hadd_subset h1 h2
      have h12 : ⟨⟨w.val.c0, w.val.cx, 0⟩⟩ ∈ M := by
        apply hsum12
        rw [DiscreteHyper.hadd_mk, Set.mem_singleton_iff]
        apply DiscreteHyper.ext
        apply ZXYMod3Ring.ext
        · change w.val.c0 = w.val.c0 + 0
          exact (add_zero _).symm
        · change w.val.cx = 0 + w.val.cx
          exact (zero_add _).symm
        · change (0 : Polynomial ℤ) = 0 + 0
          simp
      have hsum := M.hadd_subset h12 h3
      apply hsum
      rw [DiscreteHyper.hadd_mk, Set.mem_singleton_iff]
      apply DiscreteHyper.ext
      apply ZXYMod3Ring.ext
      · change w.val.c0 = w.val.c0 + 0
        exact (add_zero _).symm
      · change w.val.cx = w.val.cx + 0
        exact (add_zero _).symm
      · change w.val.p = (0 : Polynomial ℤ) + w.val.p
        exact (zero_add _).symm
  have hmemδT : ∀ w : R, w ∈ δ T ↔ 2 ∣ w.val.c0 := by
    intro w
    change w ∈ T ⊔ M ↔ _
    rw [Hyperideal.mem_sup_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, b, hb, hw⟩
      rw [DiscreteHyper.hadd_mk, Set.mem_singleton_iff] at hw
      subst hw
      change 2 ∣ a.val.c0 + b.val.c0
      rw [((hmemT a).mp ha).1, zero_add]
      exact (hmemM b).mp hb
    · intro h2
      refine ⟨0, T.zero_mem, w, (hmemM w).mpr h2, ?_⟩
      rw [DiscreteHyper.hadd_mk, Set.mem_singleton_iff]
      apply DiscreteHyper.ext
      apply ZXYMod3Ring.ext
      · change w.val.c0 = (0 : ℤ) + w.val.c0
        exact (zero_add _).symm
      · change w.val.cx = (0 : ZMod 3) + w.val.cx
        exact (zero_add _).symm
      · change w.val.p = (0 : Polynomial ℤ) + w.val.p
        exact (zero_add _).symm
  have hy2T : y2Elem ∈ T := (hmemT y2Elem).mpr ⟨rfl, rfl, Polynomial.coeff_X_zero⟩
  have hϕT : ϕ T = some (Hyperideal.span ({threeY2Elem, y3Elem} : Set R)) := by
    change @ite _ (y2Elem ∈ T) (Classical.propDecidable _) _ _ = _
    simp only [hy2T, ↓reduceIte]
  have hmemϕT : ∀ w : R, w ∈ Hyperideal.span ({threeY2Elem, y3Elem} : Set R) ↔
      w.val.c0 = 0 ∧ w.val.cx = 0 ∧ w.val.p.coeff 0 = 0 ∧ 3 ∣ w.val.p.coeff 1 := by
    intro w
    refine ⟨fun hw ↦ ?_, fun ⟨h0, hx, hp0, hp1⟩ ↦ ?_⟩
    · have hle : Hyperideal.span ({threeY2Elem, y3Elem} : Set R) ≤
          { carrier := {u : R | u.val.c0 = 0 ∧ u.val.cx = 0 ∧
              u.val.p.coeff 0 = 0 ∧ 3 ∣ u.val.p.coeff 1}
            zero_mem' := ⟨rfl, rfl, rfl, dvd_zero 3⟩
            hadd_subset' := by
              rintro a b ha hb u hu
              rw [DiscreteHyper.hadd_mk, Set.mem_singleton_iff] at hu
              subst hu
              refine ⟨?_, ?_, ?_, ?_⟩
              · change a.val.c0 + b.val.c0 = 0
                rw [ha.1, hb.1, add_zero]
              · change a.val.cx + b.val.cx = 0
                rw [ha.2.1, hb.2.1, add_zero]
              · change (a.val.p + b.val.p).coeff 0 = 0
                rw [Polynomial.coeff_add, ha.2.2.1, hb.2.2.1, add_zero]
              · change 3 ∣ (a.val.p + b.val.p).coeff 1
                rw [Polynomial.coeff_add]
                exact dvd_add ha.2.2.2 hb.2.2.2
            neg_mem' := by
              rintro a ha
              refine ⟨?_, ?_, ?_, ?_⟩
              · change -a.val.c0 = 0
                rw [ha.1, neg_zero]
              · change -a.val.cx = 0
                rw [ha.2.1, neg_zero]
              · change (-a.val.p).coeff 0 = 0
                rw [Polynomial.coeff_neg, ha.2.2.1, neg_zero]
              · change 3 ∣ (-a.val.p).coeff 1
                rw [Polynomial.coeff_neg]
                exact dvd_neg.mpr ha.2.2.2
            mul_left_mem' := by
              rintro r a ha
              refine ⟨?_, ?_, ?_, ?_⟩
              · change r.val.c0 * a.val.c0 = 0
                rw [ha.1, mul_zero]
              · change (r.val.c0 : ZMod 3) * a.val.cx + r.val.cx * (a.val.c0 : ZMod 3) = 0
                rw [ha.1, ha.2.1]
                simp
              · change (Polynomial.C r.val.c0 * a.val.p + Polynomial.C a.val.c0 * r.val.p +
                    Polynomial.X * r.val.p * a.val.p).coeff 0 = 0
                rw [ha.1]
                simp [ha.2.2.1, mul_assoc]
              · change 3 ∣ (Polynomial.C r.val.c0 * a.val.p + Polynomial.C a.val.c0 * r.val.p +
                    Polynomial.X * r.val.p * a.val.p).coeff 1
                rw [ha.1]
                simp only [map_zero, zero_mul, add_zero, Polynomial.coeff_add,
                  Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_X_mul]
                rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
                  ha.2.2.1, mul_zero, add_zero]
                exact dvd_mul_of_dvd_right ha.2.2.2 r.val.c0
            mul_right_mem' := by
              rintro a r ha
              refine ⟨?_, ?_, ?_, ?_⟩
              · change a.val.c0 * r.val.c0 = 0
                rw [ha.1, zero_mul]
              · change (a.val.c0 : ZMod 3) * r.val.cx + a.val.cx * (r.val.c0 : ZMod 3) = 0
                rw [ha.1, ha.2.1]
                simp
              · change (Polynomial.C a.val.c0 * r.val.p + Polynomial.C r.val.c0 * a.val.p +
                    Polynomial.X * a.val.p * r.val.p).coeff 0 = 0
                rw [ha.1]
                simp [ha.2.2.1, mul_assoc]
              · change 3 ∣ (Polynomial.C a.val.c0 * r.val.p + Polynomial.C r.val.c0 * a.val.p +
                    Polynomial.X * a.val.p * r.val.p).coeff 1
                rw [ha.1]
                simp only [map_zero, zero_mul, zero_add, Polynomial.coeff_add,
                  Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_X_mul]
                rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
                  ha.2.2.1, zero_mul, add_zero]
                exact dvd_mul_of_dvd_right ha.2.2.2 r.val.c0 } := by
        rw [Hyperideal.span_le]
        rintro u (rfl | rfl)
        · refine ⟨rfl, rfl, ?_, ?_⟩
          · change (3 * Polynomial.X).coeff 0 = 0
            simp
          · change 3 ∣ (3 * Polynomial.X).coeff 1
            simp
        · refine ⟨rfl, rfl, ?_, ?_⟩
          · change (Polynomial.X ^ 2).coeff 0 = 0
            simp [pow_two]
          · change 3 ∣ (Polynomial.X ^ 2).coeff 1
            simp [pow_two]
      exact hle hw
    · obtain ⟨k, hk⟩ := hp1
      let Iϕ := Hyperideal.span ({threeY2Elem, y3Elem} : Set R)
      have h1 : ⟨⟨0, 0, Polynomial.C (3 * k) * Polynomial.X⟩⟩ ∈ Iϕ := by
        have hmul := Iϕ.mul_left_mem ⟨⟨k, 0, 0⟩⟩
          (Hyperideal.subset_span (Set.mem_insert _ _))
        convert hmul using 1
        apply DiscreteHyper.ext
        apply ZXYMod3Ring.ext
        · change (0 : ℤ) = k * 0
          ring
        · change (0 : ZMod 3) = (k : ZMod 3) * 0 + 0 * 0
          simp
        · change Polynomial.C (3 * k) * Polynomial.X =
            Polynomial.C k * (3 * Polynomial.X) + Polynomial.C (0 : ℤ) * 0 +
              Polynomial.X * 0 * (3 * Polynomial.X)
          simp only [map_mul, map_ofNat, map_zero, zero_mul, mul_zero, add_zero]
          ring
      have h2 : ∀ q : Polynomial ℤ,
          (⟨⟨0, 0, Polynomial.X ^ 2 * q⟩⟩ : R) ∈ Iϕ := by
        intro q
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ =>
          have hadd := Iϕ.hadd_subset ih₁ ih₂
          apply hadd
          rw [DiscreteHyper.hadd_mk, Set.mem_singleton_iff]
          apply DiscreteHyper.ext
          apply ZXYMod3Ring.ext
          · rfl
          · rfl
          · change Polynomial.X ^ 2 * (p₁ + p₂) = Polynomial.X ^ 2 * p₁ + Polynomial.X ^ 2 * p₂
            exact mul_add _ _ _
        | monomial n c =>
          rcases n with _ | n
          · have hmul := Iϕ.mul_left_mem ⟨⟨c, 0, 0⟩⟩
              (Hyperideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            convert hmul using 1
            apply DiscreteHyper.ext
            apply ZXYMod3Ring.ext
            · change (0 : ℤ) = c * 0
              ring
            · change (0 : ZMod 3) = (c : ZMod 3) * 0 + 0 * 0
              simp
            · change Polynomial.X ^ 2 * Polynomial.monomial 0 c =
                Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C (0 : ℤ) * 0 +
                  Polynomial.X * 0 * Polynomial.X ^ 2
              simp [Polynomial.monomial_zero_left, mul_comm]
          · have hmul := Iϕ.mul_left_mem ⟨⟨0, 0, Polynomial.monomial n c⟩⟩
              (Hyperideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            convert hmul using 1
            apply DiscreteHyper.ext
            apply ZXYMod3Ring.ext
            · change (0 : ℤ) = 0 * 0
              ring
            · change (0 : ZMod 3) = ((0 : ℤ) : ZMod 3) * 0 + 0 * 0
              simp
            · change Polynomial.X ^ 2 * Polynomial.monomial (n + 1) c =
                Polynomial.C (0 : ℤ) * Polynomial.X ^ 2 +
                  Polynomial.C (0 : ℤ) * Polynomial.monomial n c +
                  Polynomial.X * Polynomial.monomial n c * Polynomial.X ^ 2
              simp only [map_zero, zero_mul, zero_add, Polynomial.X_mul_monomial]
              exact mul_comm _ _
      have htrunc : ∀ p : Polynomial ℤ,
          (⟨⟨0, 0, p - Polynomial.C (p.coeff 0) - Polynomial.C (p.coeff 1) * Polynomial.X⟩⟩ : R) ∈
            Iϕ := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ =>
          have hadd := Iϕ.hadd_subset ih₁ ih₂
          apply hadd
          rw [DiscreteHyper.hadd_mk, Set.mem_singleton_iff]
          apply DiscreteHyper.ext
          apply ZXYMod3Ring.ext
          · rfl
          · rfl
          · change (p₁ + p₂) - Polynomial.C ((p₁ + p₂).coeff 0) -
                Polynomial.C ((p₁ + p₂).coeff 1) * Polynomial.X =
              (p₁ - Polynomial.C (p₁.coeff 0) - Polynomial.C (p₁.coeff 1) * Polynomial.X) +
                (p₂ - Polynomial.C (p₂.coeff 0) - Polynomial.C (p₂.coeff 1) * Polynomial.X)
            simp only [Polynomial.coeff_add, map_add]
            ring
        | monomial n c =>
          rcases n with _ | _ | n
          · convert Iϕ.zero_mem using 1
            apply DiscreteHyper.ext
            apply ZXYMod3Ring.ext
            · rfl
            · rfl
            · change Polynomial.monomial 0 c -
                  Polynomial.C ((Polynomial.monomial 0 c).coeff 0) -
                  Polynomial.C ((Polynomial.monomial 0 c).coeff 1) * Polynomial.X = 0
              simp only [Polynomial.monomial_zero_left, sub_self, Polynomial.coeff_C, one_ne_zero,
                ↓reduceIte, map_zero, zero_mul]
          · convert Iϕ.zero_mem using 1
            apply DiscreteHyper.ext
            apply ZXYMod3Ring.ext
            · rfl
            · rfl
            · change Polynomial.monomial 1 c -
                  Polynomial.C ((Polynomial.monomial 1 c).coeff 0) -
                  Polynomial.C ((Polynomial.monomial 1 c).coeff 1) * Polynomial.X = 0
              simp [← Polynomial.C_mul_X_pow_eq_monomial]
          · convert h2 (Polynomial.monomial n c) using 1
            apply DiscreteHyper.ext
            apply ZXYMod3Ring.ext
            · rfl
            · rfl
            · change Polynomial.monomial (n + 2) c -
                  Polynomial.C ((Polynomial.monomial (n + 2) c).coeff 0) -
                  Polynomial.C ((Polynomial.monomial (n + 2) c).coeff 1) * Polynomial.X =
                Polynomial.X ^ 2 * Polynomial.monomial n c
              simp [Polynomial.X_pow_mul_monomial, Polynomial.coeff_monomial]
      have hsum := Iϕ.hadd_subset h1 (htrunc w.val.p)
      apply hsum
      rw [DiscreteHyper.hadd_mk, Set.mem_singleton_iff]
      apply DiscreteHyper.ext
      apply ZXYMod3Ring.ext
      · change w.val.c0 = (0 : ℤ) + 0
        rw [add_zero, h0]
      · change w.val.cx = (0 : ZMod 3) + 0
        rw [add_zero, hx]
      · change w.val.p = Polynomial.C (3 * k) * Polynomial.X +
          (w.val.p - Polynomial.C (w.val.p.coeff 0) - Polynomial.C (w.val.p.coeff 1) * Polynomial.X)
        rw [hp0, hk]
        simp only [map_zero, sub_zero]
        ring
  have hT_ne : T ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ T := htop ▸ trivial
    have h10 : (1 : ℤ) = 0 := ((hmemT 1).mp h1).1
    exact one_ne_zero h10
  refine ⟨hT_ne, ⟨hT_ne, fun a b hab hnot ↦ ?_⟩, ?_, ?_⟩
  · have hnotϕ : a * b ∉ Hyperideal.span ({threeY2Elem, y3Elem} : Set R) := by
      intro hm
      apply hnot
      rw [hϕT]
      exact hm
    obtain ⟨hab0, habx, habp0⟩ := (hmemT (a * b)).mp hab
    change a.val.c0 * b.val.c0 = 0 at hab0
    change (a.val.c0 : ZMod 3) * b.val.cx + a.val.cx * (b.val.c0 : ZMod 3) = 0 at habx
    rcases mul_eq_zero.mp hab0 with ha0 | hb0
    · rcases eq_or_ne b.val.c0 0 with hb0 | hb0'
      · exact .inr ((hmemδT b).mpr (hb0 ▸ dvd_zero 2))
      · have hp0 : a.val.p.coeff 0 = 0 := by
          have habp0' : b.val.c0 * a.val.p.coeff 0 = 0 := by
            change (Polynomial.C a.val.c0 * b.val.p + Polynomial.C b.val.c0 * a.val.p +
              Polynomial.X * a.val.p * b.val.p).coeff 0 = 0 at habp0
            simpa [ha0] using habp0
          exact (mul_eq_zero.mp habp0').resolve_left hb0'
        have hnot3 : ¬ (3 : ℤ) ∣ b.val.c0 := by
          intro h3
          apply hnotϕ
          rw [hmemϕT]
          refine ⟨hab0, habx, habp0, ?_⟩
          change 3 ∣ (Polynomial.C a.val.c0 * b.val.p + Polynomial.C b.val.c0 * a.val.p +
            Polynomial.X * a.val.p * b.val.p).coeff 1
          simp only [ha0, map_zero, zero_mul, zero_add, Polynomial.coeff_add,
            Polynomial.coeff_C_mul]
          rw [mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_mul,
            Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hp0, zero_mul, add_zero]
          exact dvd_mul_of_dvd_left h3 _
        have hbmod3 : (b.val.c0 : ZMod 3) ≠ 0 := by
          intro hmod
          exact hnot3 ((ZMod.intCast_zmod_eq_zero_iff_dvd b.val.c0 3).mp hmod)
        have hax : a.val.cx = 0 := by
          have habx' : a.val.cx * (b.val.c0 : ZMod 3) = 0 := by simpa [ha0] using habx
          have hmul3 : ∀ x y : ZMod 3, x * y = 0 → y ≠ 0 → x = 0 := by decide
          exact hmul3 a.val.cx (b.val.c0 : ZMod 3) habx' hbmod3
        exact .inl ((hmemT a).mpr ⟨ha0, hax, hp0⟩)
    · exact .inr ((hmemδT b).mpr (hb0 ▸ dvd_zero 2))
  · intro hle
    have hm_mem : twoElem ∈ δ T := (hmemδT twoElem).mpr dvd_rfl
    have hprod : twoElem * y2Elem ∈ δ T * T := Hyperideal.mul_mem_mul hm_mem hy2T
    have hmem := hle hprod
    rw [hϕT, reductionSet_some, SetLike.mem_coe, hmemϕT] at hmem
    have h3 : (3 : ℤ) ∣ 2 := by
      have h1 := hmem.2.2.2
      change 3 ∣ (Polynomial.C (2 : ℤ) * Polynomial.X + Polynomial.C (0 : ℤ) * 0 +
        Polynomial.X * 0 * Polynomial.X).coeff 1 at h1
      simp at h1
    omega
  · intro hδP
    let threeElem : R := ⟨⟨3, 0, 0⟩⟩
    have hmul0 : xElem * threeElem = 0 := by
      apply DiscreteHyper.ext
      apply ZXYMod3Ring.ext
      · change (0 : ℤ) * 3 = 0
        ring
      · change ((0 : ℤ) : ZMod 3) * 0 + (1 : ZMod 3) * ((3 : ℤ) : ZMod 3) = 0
        decide
      · change Polynomial.C (0 : ℤ) * 0 + Polynomial.C (3 : ℤ) * 0 + Polynomial.X * 0 * 0 = 0
        simp
    have hab : xElem * threeElem ∈ T := by
      rw [hmul0]
      exact T.zero_mem
    rcases hδP.2 xElem threeElem hab with ha | hb
    · exact absurd ((hmemT xElem).mp ha).2.1 (by decide)
    · have h23 : (2 : ℤ) ∣ 3 := (hmemδT threeElem).mp hb
      omega

/-- Counterexample to Section 4 Theorem `\label{thcart}` (`main.tex` lines 1399–1412) when
`γᵢ` does not preserve properness: in `KrasnerProd (DiscreteHyper ℤ) (DiscreteHyper ℤ)`, taking
`N₁ = N₂ = (2)`, `N = Hyperideal.prod N₁ N₂`, `φ₁ = φ₂ = phiZero`, and `γ₁ = γ₂ = const ⊤`
makes `N` `(φ₁ × φ₂)`-`(γ₁ × γ₂)`-primary with `φᵢ(Nᵢ) ≠ Nᵢ`, yet neither factor is `⊤`. -/
theorem counterexample_phiDeltaPrimary_prod_without_proper_gamma :
    let R := DiscreteHyper ℤ
    let N₁ : Hyperideal R := Hyperideal.span ({(⟨2⟩ : DiscreteHyper ℤ)} : Set (DiscreteHyper ℤ))
    let N : Hyperideal (KrasnerProd R R) := Hyperideal.prod N₁ N₁
    let φ₁ : HyperidealReduction R := phiZero R
    let γ₁ : HyperidealExpansion R :=
      { toFun := fun _ ↦ ⊤, le_apply' := fun _ ↦ le_top, mono' := fun _ _ _ ↦ le_rfl }
    N ≠ ⊤ ∧ reductionSet (φ₁ N₁) ≠ (N₁ : Set R) ∧
      IsPhiDeltaPrimary (prodHyperidealReduction φ₁ φ₁) (prodHyperidealExpansion γ₁ γ₁) N ∧
      ¬ ((∃ M₁ : Hyperideal R, IsPhiDeltaPrimary φ₁ γ₁ M₁ ∧
          (reductionSet (φ₁ ⊤) ≠ (⊤ : Set R) → IsDeltaPrimary γ₁ M₁) ∧
          N = Hyperideal.prod M₁ ⊤) ∨
        (∃ M₂ : Hyperideal R, IsPhiDeltaPrimary φ₁ γ₁ M₂ ∧
          (reductionSet (φ₁ ⊤) ≠ (⊤ : Set R) → IsDeltaPrimary γ₁ M₂) ∧
          N = Hyperideal.prod ⊤ M₂)) := by
  intro R N₁ N φ₁ γ₁
  have hN : N ≠ ⊤ := fun h ↦ span_two_ne_top_discreteInt (Hyperideal.prod_eq_top_iff.mp h).1
  have hred : reductionSet (φ₁ N₁) ≠ (N₁ : Set R) := by
    intro h
    have h2 : (⟨2⟩ : R) ∈ (N₁ : Set R) := Hyperideal.subset_span (Set.mem_singleton _)
    rw [← h] at h2
    have h20 : (⟨2⟩ : R) = 0 := Hyperideal.mem_bot.mp h2
    exact absurd (congrArg DiscreteHyper.val h20) (by decide)
  have hpd :
      IsPhiDeltaPrimary (prodHyperidealReduction φ₁ φ₁) (prodHyperidealExpansion γ₁ γ₁) N := by
    refine ⟨hN, fun _ b _ _ ↦ .inr ?_⟩
    change b ∈ Hyperideal.prod (γ₁ (Hyperideal.prodFst N)) (γ₁ (Hyperideal.prodSnd N))
    exact ⟨trivial, trivial⟩
  refine ⟨hN, hred, hpd, ?_⟩
  rintro (⟨M₁, _, _, hEq⟩ | ⟨M₂, _, _, hEq⟩)
  · obtain ⟨_, htop⟩ := Hyperideal.prod_inj.mp hEq
    exact span_two_ne_top_discreteInt htop
  · obtain ⟨htop, _⟩ := Hyperideal.prod_inj.mp hEq
    exact span_two_ne_top_discreteInt htop

/-- Counterexample on a genuinely multivalued commutative Krasner hyperring showing that in
Section 2 Theorem part (ii) (`main.tex` lines 434–440) and Section 3 Theorem part (ii)
(`main.tex` lines 774–780), $\Re$ is not isomorphic to `span {e} × span {m}` without
single-valued hyperaddition: in `R := KrasnerQuotient U` for `U = {±1} ≤ (ZMod 3 × ZMod 3)ˣ`,
`m = mk U (0, 1)` and `e = mk U (1, 0)` are orthogonal idempotents with `1 ∈ e + m`,
`M = span {m}` is finitely generated `phiTwo`-prime and `phiTwo`-primary with `M ^ 2 = M ≠ ⊥`,
yet `|R| = 5 ≠ 4 = |span {e} × span {m}|`, so `IsEmpty (KrasnerEquiv R (KrasnerProd _ _))`. -/
theorem counterexample_fg_decomp_multivalued_non_equiv :
    let A := ZMod 3 × ZMod 3
    let U : Subgroup Aˣ := Subgroup.closure {(-1 : Aˣ)}
    let R := KrasnerQuotient U
    let m : R := KrasnerQuotient.mk U (0, 1)
    let e : R := KrasnerQuotient.mk U (1, 0)
    let M : Hyperideal R := Hyperideal.span ({m} : Set R)
    (∃ x y : R, (HyperAdd.hadd x y).Nontrivial) ∧
    m * m = m ∧ e ∈ HyperAdd.hadd 1 (-m) ∧ m * e = 0 ∧
    M.FG ∧ M ≠ ⊤ ∧ M ^ 2 ≠ ⊥ ∧ M ^ 2 = M ∧
    IsPhiPrime (phiTwo R) M ∧ IsPhiPrimary (phiTwo R) M ∧
    IsEmpty (KrasnerEquiv R
      (KrasnerProd (Hyperideal.span ({e} : Set R)) (Hyperideal.span ({m} : Set R)))) := by
  intro A U R m e M
  have hU_mem : ∀ u : Aˣ, u ∈ U ↔ u = 1 ∨ u = -1 := by
    intro u
    refine ⟨fun hu ↦ ?_, ?_⟩
    · refine Subgroup.closure_induction (fun x hx ↦ .inr (Set.mem_singleton_iff.mp hx))
        (.inl rfl) (fun _ _ _ _ h1 h2 ↦ ?_) (fun _ _ h1 ↦ ?_) hu
      · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp
      · rcases h1 with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact U.one_mem
      · exact Subgroup.subset_closure (Set.mem_singleton _)
  have hmk_eq : ∀ a b : A, KrasnerQuotient.mk U a = KrasnerQuotient.mk U b ↔
      a = b ∨ a = -b := by
    intro a b
    rw [KrasnerQuotient.mk_eq_mk_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, hab⟩
      rcases (hU_mem u).mp hu with rfl | rfl
      · simp only [Units.val_one, mul_one] at hab
        exact .inl hab.symm
      · simp only [Units.val_neg, Units.val_one, mul_neg, mul_one] at hab
        exact .inr (neg_eq_iff_eq_neg.mp hab.symm)
    · rintro (rfl | rfl)
      · exact ⟨1, U.one_mem, by simp⟩
      · exact ⟨-1, (hU_mem (-1)).mpr (.inr rfl), by simp⟩
  have hm2 : m * m = m := by
    change KrasnerQuotient.mk U ((0, 1) * (0, 1)) = KrasnerQuotient.mk U (0, 1)
    rw [hmk_eq]
    exact .inl (by decide)
  have he_orth : e ∈ HyperAdd.hadd 1 (-m) := by
    change KrasnerQuotient.mk U (1, 0) ∈
      HyperAdd.hadd (KrasnerQuotient.mk U (1, 1)) (KrasnerQuotient.mk U (-(0, 1)))
    rw [KrasnerQuotient.mem_hadd_mk_iff]
    exact ⟨1, U.one_mem, 1, U.one_mem, by decide⟩
  have hme0 : m * e = 0 := by
    change KrasnerQuotient.mk U ((0, 1) * (1, 0)) = KrasnerQuotient.mk U (0, 0)
    rw [hmk_eq]
    exact .inl (by decide)
  have hspan_e : ∀ x : R, x ∈ Hyperideal.span ({e} : Set R) ↔ x = 0 ∨ x = e := by
    intro x
    rw [Hyperideal.mem_span_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨r, rfl⟩
      obtain ⟨a, rfl⟩ := KrasnerQuotient.mk_surjective U r
      change KrasnerQuotient.mk U (a * (1, 0)) = KrasnerQuotient.mk U (0, 0) ∨
        KrasnerQuotient.mk U (a * (1, 0)) = KrasnerQuotient.mk U (1, 0)
      rw [hmk_eq, hmk_eq]
      rcases a with ⟨a1, a2⟩
      fin_cases a1 <;> fin_cases a2 <;> decide
    · rintro (rfl | rfl)
      · exact ⟨0, zero_mul e⟩
      · exact ⟨1, one_mul e⟩
  have hspan_m : ∀ x : R, x ∈ M ↔ x = 0 ∨ x = m := by
    intro x
    rw [Hyperideal.mem_span_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨r, rfl⟩
      obtain ⟨a, rfl⟩ := KrasnerQuotient.mk_surjective U r
      change KrasnerQuotient.mk U (a * (0, 1)) = KrasnerQuotient.mk U (0, 0) ∨
        KrasnerQuotient.mk U (a * (0, 1)) = KrasnerQuotient.mk U (0, 1)
      rw [hmk_eq, hmk_eq]
      rcases a with ⟨a1, a2⟩
      fin_cases a1 <;> fin_cases a2 <;> decide
    · rintro (rfl | rfl)
      · exact ⟨0, zero_mul m⟩
      · exact ⟨1, one_mul m⟩
  have hM_ne_top : M ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ M := htop ▸ trivial
    rcases (hspan_m 1).mp h1 with h10 | h1m
    · exact absurd ((hmk_eq (1, 1) (0, 0)).mp h10) (by decide)
    · exact absurd ((hmk_eq (1, 1) (0, 1)).mp h1m) (by decide)
  have hM2_eq : M ^ 2 = M := by
    rw [sq, Hyperideal.span_singleton_mul_span_singleton]
    have hmul : m * m = m := hm2
    rw [hmul]
  have hM2_ne_bot : M ^ 2 ≠ ⊥ := by
    rw [hM2_eq]
    intro hbot
    have hm_bot : m = 0 :=
      Hyperideal.mem_bot.mp (hbot ▸ Hyperideal.subset_span (Set.mem_singleton m))
    exact absurd ((hmk_eq (0, 1) (0, 0)).mp hm_bot) (by decide)
  have hmult : ∃ x y : R, (HyperAdd.hadd x y).Nontrivial := by
    refine ⟨1, 1, 0, ?_, 1, ?_, fun h01 ↦ ?_⟩
    · change KrasnerQuotient.mk U (0, 0) ∈
        HyperAdd.hadd (KrasnerQuotient.mk U (1, 1)) (KrasnerQuotient.mk U (1, 1))
      rw [KrasnerQuotient.mem_hadd_mk_iff]
      exact ⟨1, U.one_mem, -1, (hU_mem (-1)).mpr (.inr rfl), by decide⟩
    · have h1neg : (1 : R) = KrasnerQuotient.mk U (-(1, 1)) :=
        (hmk_eq (1, 1) (-(1, 1))).mpr (.inr (neg_neg _).symm)
      have hmem_neg :
          KrasnerQuotient.mk U (-(1, 1)) ∈ HyperAdd.hadd (1 : R) (1 : R) := by
        change KrasnerQuotient.mk U (-(1, 1)) ∈
          HyperAdd.hadd (KrasnerQuotient.mk U (1, 1)) (KrasnerQuotient.mk U (1, 1))
        rw [KrasnerQuotient.mem_hadd_mk_iff]
        exact ⟨1, U.one_mem, 1, U.one_mem, by decide⟩
      exact h1neg ▸ hmem_neg
    · exact absurd ((hmk_eq (0, 0) (1, 1)).mp h01) (by decide)
  refine ⟨hmult, hm2, he_orth, hme0, Hyperideal.fg_span_singleton m, hM_ne_top,
    hM2_ne_bot, hM2_eq,
    ⟨hM_ne_top, fun _ _ hab hnot ↦ False.elim (hnot (by simpa [phiTwo_apply, hM2_eq] using hab))⟩,
    ⟨hM_ne_top, fun _ _ hab hnot ↦ False.elim (hnot (by simpa [phiTwo_apply, hM2_eq] using hab))⟩,
    ⟨fun Φ ↦ ?_⟩⟩
  classical
  let q : Fin 5 → R
    | 0 => 0
    | 1 => 1
    | 2 => e
    | 3 => m
    | 4 => KrasnerQuotient.mk U (1, 2)
  have hdistinct : Function.Injective q := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [q] at hij ⊢
    all_goals exact absurd ((hmk_eq _ _).mp hij) (by decide)
  let enumProd : Bool × Bool →
      KrasnerProd (Hyperideal.span ({e} : Set R)) (Hyperideal.span ({m} : Set R)) :=
    fun p ↦ ⟨⟨if p.1 then e else 0, by split_ifs <;> simp [hspan_e]⟩,
      ⟨if p.2 then m else 0, by split_ifs <;> simp [M, hspan_m]⟩⟩
  have himage : Finset.univ.image (fun i : Fin 5 ↦ Φ (q i)) ⊆
      (Finset.univ : Finset (Bool × Bool)).image enumProd := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    rcases (hspan_e (Φ (q i)).fst.1).mp (Φ (q i)).fst.2 with hf | hf <;>
    rcases (hspan_m (Φ (q i)).snd.1).mp (Φ (q i)).snd.2 with hs | hs
    · exact Finset.mem_image.mpr ⟨(false, false), Finset.mem_univ _,
        KrasnerProd.ext (Subtype.ext hf.symm) (Subtype.ext hs.symm)⟩
    · exact Finset.mem_image.mpr ⟨(false, true), Finset.mem_univ _,
        KrasnerProd.ext (Subtype.ext hf.symm) (Subtype.ext hs.symm)⟩
    · exact Finset.mem_image.mpr ⟨(true, false), Finset.mem_univ _,
        KrasnerProd.ext (Subtype.ext hf.symm) (Subtype.ext hs.symm)⟩
    · exact Finset.mem_image.mpr ⟨(true, true), Finset.mem_univ _,
        KrasnerProd.ext (Subtype.ext hf.symm) (Subtype.ext hs.symm)⟩
  have hcard : (Finset.univ.image (fun i : Fin 5 ↦ Φ (q i))).card ≤
      ((Finset.univ : Finset (Bool × Bool)).image enumProd).card :=
    Finset.card_le_card himage
  have hinj : Function.Injective (fun i : Fin 5 ↦ Φ (q i)) :=
    fun _ _ h ↦ hdistinct (Φ.injective h)
  rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin] at hcard
  have hcard_rhs : ((Finset.univ : Finset (Bool × Bool)).image enumProd).card ≤ 4 :=
    Finset.card_image_le.trans (by decide)
  omega

/-! ### Multivalued Non-Vacuity Witnesses on `NatSignHyper` -/

/-- Non-vacuity witness on the genuinely multivalued commutative Krasner hyperring `NatSignHyper`
(`1 + 1 = {⟨2⟩, 0}`):
1. `(⊥ : Hyperideal NatSignHyper)` is prime, primary, and `ϕ`-`δ`-primary for every reduction `ϕ`
   and expansion `δ`.
2. `4ℕ` (`fourNatHyperideal`) is a proper non-prime primary hyperideal that is almost primary
   (`phiTwo`-primary) and `phiTwo`-`deltaOne`-primary.
3. In `KrasnerProd NatSignHyper NatSignHyper`, `Hyperideal.prod ⊥ ⊤` is a nontrivial proper
   `phiOmega`-prime and `phiOmega`-`deltaZero`-primary hyperideal. -/
theorem exists_multivalued_phiDeltaPrimary_witness :
    Nontrivial NatSignHyper ∧
    (∃ x y : NatSignHyper, (HyperAdd.hadd x y).Nontrivial) ∧
    (⊥ : Hyperideal NatSignHyper).IsPrime ∧
    (⊥ : Hyperideal NatSignHyper).IsPrimary ∧
    (∀ (ϕ : HyperidealReduction NatSignHyper) (δ : HyperidealExpansion NatSignHyper),
      IsPhiDeltaPrimary ϕ δ (⊥ : Hyperideal NatSignHyper)) ∧
    (∃ M : Hyperideal NatSignHyper,
      M ≠ ⊤ ∧ ¬ M.IsPrime ∧ M.IsPrimary ∧
      IsAlmostPrimary M ∧ IsAlmostDeltaPrimary (deltaOne NatSignHyper) M) ∧
    (let P := Hyperideal.prod (⊥ : Hyperideal NatSignHyper) (⊤ : Hyperideal NatSignHyper)
     P ≠ ⊥ ∧ P ≠ ⊤ ∧ IsOmegaPrime P ∧
       IsOmegaDeltaPrimary (deltaZero (KrasnerProd NatSignHyper NatSignHyper)) P) := by
  have hbot_ne_top : (⊥ : Hyperideal NatSignHyper) ≠ ⊤ := by
    intro h
    have h1 : (1 : NatSignHyper) ∈ (⊥ : Hyperideal NatSignHyper) := h ▸ trivial
    exact one_ne_zero (Hyperideal.mem_bot.mp h1)
  have hbot_prime : (⊥ : Hyperideal NatSignHyper).IsPrime := by
    rw [Hyperideal.isPrime_iff_mem]
    refine ⟨hbot_ne_top, fun a b hab ↦ ?_⟩
    rw [Hyperideal.mem_bot] at hab ⊢
    rcases Nat.mul_eq_zero.mp (congrArg NatSignHyper.val hab) with ha | hb
    · exact .inl (NatSignHyper.ext ha)
    · exact .inr (NatSignHyper.ext hb)
  have hbot_phi_delta :
      ∀ (ϕ : HyperidealReduction NatSignHyper) (δ : HyperidealExpansion NatSignHyper),
        IsPhiDeltaPrimary ϕ δ (⊥ : Hyperideal NatSignHyper) := by
    intro ϕ δ
    refine ⟨hbot_ne_top, fun a b hab _ ↦ ?_⟩
    rcases (Hyperideal.isPrime_iff_mem.mp hbot_prime).2 a b hab with ha | hb
    · exact .inl ha
    · exact .inr (δ.le_apply ⊥ hb)
  have h4_almost_primary : IsAlmostPrimary fourNatHyperideal :=
    ⟨fourNatHyperideal_ne_top, fun a b hab _ ↦ fourNatHyperideal_isPrimary.2 a b hab⟩
  have h4_almost_delta : IsAlmostDeltaPrimary (deltaOne NatSignHyper) fourNatHyperideal :=
    (isPhiPrimary_iff_isPhiDeltaPrimary_deltaOne (phiTwo NatSignHyper) fourNatHyperideal).mp
      h4_almost_primary
  refine ⟨inferInstance, ⟨1, 1, NatSignHyper.nontrivial_hadd_one_one⟩,
    hbot_prime, hbot_prime.isPrimary, hbot_phi_delta,
    ⟨fourNatHyperideal, fourNatHyperideal_ne_top, fourNatHyperideal_not_isPrime,
      fourNatHyperideal_isPrimary, h4_almost_primary, h4_almost_delta⟩, ?_⟩
  intro P
  have hP_ne_bot : P ≠ ⊥ := by
    intro h
    have h01 : (⟨0, 1⟩ : KrasnerProd NatSignHyper NatSignHyper) ∈ P := ⟨rfl, trivial⟩
    rw [h, Hyperideal.mem_bot] at h01
    exact one_ne_zero (congrArg KrasnerProd.snd h01)
  have hP_ne_top : P ≠ ⊤ := by
    intro h
    exact hbot_ne_top (Hyperideal.prod_eq_top_iff.mp h).1
  have hP_omega : IsOmegaPrime P := by
    refine ⟨hP_ne_top, fun p q hpq hnot ↦ ?_⟩
    have h0_mem : (0 : KrasnerProd NatSignHyper NatSignHyper) ∈
        reductionSet (phiOmega (KrasnerProd NatSignHyper NatSignHyper) P) :=
      (⨅ n : ℕ, P ^ (n + 1)).zero_mem
    have hpq_ne_zero : p * q ≠ 0 := fun h0 ↦ hnot (h0 ▸ h0_mem)
    have hfst_zero : p.fst * q.fst = 0 := Hyperideal.mem_bot.mp hpq.1
    rcases Nat.mul_eq_zero.mp (congrArg NatSignHyper.val hfst_zero) with hp | hq
    · exact .inl ⟨NatSignHyper.ext hp, trivial⟩
    · exact .inr ⟨NatSignHyper.ext hq, trivial⟩
  exact ⟨hP_ne_bot, hP_ne_top, hP_omega, hP_omega⟩

end Papers.arxiv_2111_02501

end
