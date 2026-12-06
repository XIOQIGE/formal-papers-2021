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
import Mathlib.Algebra.Polynomial.Coeff
import Papers.arxiv_2111_02501.PhiDeltaPrimary
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Multivalued Non-Vacuity Witnesses

This module formalizes compiling Lean 4 counterexamples on genuine commutative unital Krasner
hyperrings (`DiscreteHyper ℤ`, `DiscreteHyper ZXYMod3Ring`,
`KrasnerProd (DiscreteHyper ℤ) (DiscreteHyper ℤ)`, and the ten-element multivalued Krasner
quotient hyperring `(ZMod 6 × ZMod 3) / {±1}`) demonstrating the necessity of the hypotheses
added in `PrimeHyperideals.lean`, `PrimaryHyperideals.lean`, and `PhiDeltaPrimary.lean` for
`arXiv:2111.02501v2`, together with concrete non-vacuity and non-collapse witnesses on the
genuinely multivalued commutative Krasner hyperring `NatSignHyper` and its Cartesian square
`KrasnerProd NatSignHyper NatSignHyper`, proved under standard Lean axioms.

## Main declarations
- `counterexample_thmchar_without_subset`: counterexample to Section 2 Theorem 2
  (`main.tex` lines 316–329) when $\phi(N) \subseteq N$ is omitted (falsifying both `(i) ⟹ (ii)`
  and `(i) ⟹ (iii)`).
- `counterexample_thmchar2_without_subset`: counterexample to Section 3 Theorem 5
  (`main.tex` lines 662–675) when $\phi(N) \subseteq N$ is omitted.
- `counterexample_prime_prod_without_subset`: counterexample to Section 2 Proposition 3
  (`main.tex` lines 461–477) on `KrasnerProd (DiscreteHyper ℤ) (DiscreteHyper ℤ)` when
  $\varphi_i(N_i) \subseteq N_i$ is omitted.
- `counterexample_primary_prod_without_subset`: counterexample to Section 3 Proposition 6
  (`main.tex` lines 810–827) on `KrasnerProd (DiscreteHyper ℤ) (DiscreteHyper ℤ)` when
  $\varphi_i(N_i) \subseteq N_i$ is omitted.
- `counterexample_fg_decomp_multivalued_non_equiv`: counterexample on the ten-element multivalued
  Krasner quotient `(ZMod 6 × ZMod 3) / {±1}` showing that in Section 2 Theorem 3(ii)
  (`main.tex` lines 422–428) and Section 3 Theorem 6(ii) (`main.tex` lines 760–766),
  even when $M$ is finitely generated, $\phi_3$-prime and $\phi_3$-primary, $M^2 = M \neq 0$,
  and $M$ is neither weakly prime nor weakly primary, $\Re \not\cong X \times M^2$ without
  single-valued hyperaddition.
- `counterexample_colonElem_improper_when_mem`: counterexample to Section 4 Theorem 8(i)
  (`main.tex` lines 1140–1142) when $a \notin T$ is omitted.
- `counterexample_deltaPrimary_of_not_mul_le`: counterexample to Section 4 Theorem 9 (`main.tex`
  lines 1179–1183) on `DiscreteHyper ZXYMod3Ring` when $\delta(T) \cdot T \nsubseteq \phi(T)$
  while $T^2 \subseteq \phi(T)$.
- `counterexample_phiDeltaPrimary_prod_without_proper_gamma`: counterexample to Section 4
  Theorem 12 (`main.tex` lines 1381–1394) when $\gamma_i$ does not preserve properness.
- `exists_multivalued_phiDeltaPrimary_witness`,
  `exists_nonCollapse_isDeltaPrimary_of_not_mul_le_witness`: concrete non-vacuity and
  non-collapse witnesses on the genuinely multivalued commutative Krasner hyperring
  `NatSignHyper` and on `KrasnerProd NatSignHyper NatSignHyper`.

## Source correspondence
- Compiled source: `main.tex` (`arXiv:2111.02501v2`)
  - Section 2, Theorem 2 (lines 316–329): `counterexample_thmchar_without_subset`.
  - Section 2, Theorem 3(ii) (lines 422–428) & Section 3, Theorem 6(ii) (lines 760–766):
    `counterexample_fg_decomp_multivalued_non_equiv`.
  - Section 2, Proposition 3 (lines 461–477): `counterexample_prime_prod_without_subset`.
  - Section 3, Theorem 5 (lines 662–675): `counterexample_thmchar2_without_subset`.
  - Section 3, Proposition 6 (lines 810–827): `counterexample_primary_prod_without_subset`.
  - Section 4, Theorem 8(i) (lines 1140–1142): `counterexample_colonElem_improper_when_mem`.
  - Section 4, Theorem 9 (lines 1179–1183): `counterexample_deltaPrimary_of_not_mul_le`.
  - Section 4, Theorem 12 (lines 1381–1394):
    `counterexample_phiDeltaPrimary_prod_without_proper_gamma`.

## Formalization notes
See `README.md#formalization-notes` for full prose explanations and repaired theorem pointers
corresponding to each counterexample in this module (together with
`not_isGlobalCommReduction_phiZero_witness`, `not_isGlobalCommReduction_phiZero`, and
`not_isGlobalReduction_phiZero` in `PhiDeltaPrimary.lean`).
-/

public section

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
  by_cases hb : 2 ∣ b
  · rcases hb with ⟨m, rfl⟩
    exact .inr ⟨m ^ 2, by rw [sq, show 2 * m * (2 * m) = 4 * (m * m) by ring, ← sq]⟩
  · left
    rw [Nat.dvd_iff_mod_eq_zero] at hab hb ⊢
    have hmul := hab
    rw [Nat.mul_mod] at hmul
    have hlt : a % 4 < 4 := Nat.mod_lt a (by decide)
    have hblt : b % 4 < 4 := Nat.mod_lt b (by decide)
    have hb13 : b % 4 = 1 ∨ b % 4 = 3 := by omega
    rcases hb13 with hb1 | hb3
    · rw [hb1] at hmul; omega
    · rw [hb3] at hmul; omega

private lemma fourNatHyperideal_isPrimary : fourNatHyperideal.IsPrimary := by
  refine ⟨fourNatHyperideal_ne_top, fun a b hab ↦ ?_⟩
  change 4 ∣ a.val * b.val at hab
  rcases four_dvd_or_four_dvd_sq hab with ha | hb2
  · exact .inl ha
  · exact .inr ⟨2, hb2⟩

/-! ### Counterexamples on Commutative Krasner Hyperrings -/

/-- Counterexample to Section 2 Theorem 2 (`main.tex` lines 316–329) when
$\phi(N) \subseteq N$ is omitted: in `R := DiscreteHyper ℤ`, taking `N = (4)` and `ϕ(I) = ⊤`
makes `N` `ϕ`-prime with `2 ∉ N`, yet `(N.colonElem 2 : Set R) = (2)` equals neither
`(N : Set R) ∪ colonOptionElem (ϕ N) 2` (`Set.univ`), nor `(N : Set R)` (`(4)`), nor
`colonOptionElem (ϕ N) 2` (`Set.univ`), falsifying both `(i) ⟹ (ii)` and `(i) ⟹ (iii)`. -/
theorem counterexample_thmchar_without_subset :
    let R := DiscreteHyper ℤ
    let N : Hyperideal R := Hyperideal.span ({(⟨4⟩ : DiscreteHyper ℤ)} : Set (DiscreteHyper ℤ))
    let ϕ : Hyperideal R → Option (Hyperideal R) := fun _ ↦ some ⊤
    let a : R := ⟨2⟩
    Nontrivial R ∧ N ≠ ⊤ ∧ IsPhiPrime ϕ N ∧ a ∉ N ∧
      (N.colonElem a : Set R) ≠ (N : Set R) ∪ colonOptionElem (ϕ N) a ∧
      (N.colonElem a : Set R) ≠ (N : Set R) ∧
      (N.colonElem a : Set R) ≠ colonOptionElem (ϕ N) a := by
  intro R N ϕ a
  have ha_not : a ∉ N := by
    rw [mem_span_singleton_discreteInt_iff]
    decide
  have h1_not_col : (1 : R) ∉ (N.colonElem a : Set R) := by
    intro h1
    change (1 : R) * a ∈ N at h1
    rw [one_mul] at h1
    exact ha_not h1
  refine ⟨discreteHyperInt_nontrivial, span_four_ne_top_discreteInt,
    ⟨span_four_ne_top_discreteInt, fun _ _ _ hnot ↦ False.elim (hnot trivial)⟩,
    ha_not, fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hrhs : (1 : R) ∈ (N : Set R) ∪ colonOptionElem (ϕ N) a := Or.inr (by simp [ϕ])
    rw [← heq] at hrhs
    exact h1_not_col hrhs
  · have ha_col : a ∈ (N.colonElem a : Set R) := by
      change a * a ∈ N
      exact mem_span_singleton_discreteInt_iff.mpr (by decide)
    rw [heq] at ha_col
    exact ha_not ha_col
  · have hrhs : (1 : R) ∈ colonOptionElem (ϕ N) a := by simp [ϕ]
    rw [← heq] at hrhs
    exact h1_not_col hrhs

/-- Counterexample to Section 3 Theorem 5 (`main.tex` lines 662–675) when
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

/-- Counterexample to Section 2 Proposition 3 (`main.tex` lines 461–477) when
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

/-- Counterexample to Section 3 Proposition 6 (`main.tex` lines 810–827) when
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

/-- Counterexample to Section 4 Theorem 8(i) (`main.tex` lines 1140–1142) when $a \notin T$ is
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
    refine ZXYMod3Ring.ext (mul_add _ _ _) ?_ ?_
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
    refine ZXYMod3Ring.ext (add_mul _ _ _) ?_ ?_
    · change ((a.c0 + b.c0 : ℤ) : ZMod 3) * c.cx + (a.cx + b.cx) * (c.c0 : ZMod 3) =
        ((a.c0 : ZMod 3) * c.cx + a.cx * (c.c0 : ZMod 3)) +
          ((b.c0 : ZMod 3) * c.cx + b.cx * (c.c0 : ZMod 3))
      push_cast; ring
    · change Polynomial.C (a.c0 + b.c0) * c.p + Polynomial.C c.c0 * (a.p + b.p) +
          Polynomial.X * (a.p + b.p) * c.p =
        (Polynomial.C a.c0 * c.p + Polynomial.C c.c0 * a.p + Polynomial.X * a.p * c.p) +
          (Polynomial.C b.c0 * c.p + Polynomial.C c.c0 * b.p + Polynomial.X * b.p * c.p)
      simp only [map_add]; ring
  zero_mul a := ZXYMod3Ring.ext (zero_mul _)
    (by change ((0 : ℤ) : ZMod 3) * a.cx + (0 : ZMod 3) * (a.c0 : ZMod 3) = 0; simp)
    (by change Polynomial.C (0 : ℤ) * a.p + Polynomial.C a.c0 * 0 +
          Polynomial.X * 0 * a.p = 0; simp)
  mul_zero a := ZXYMod3Ring.ext (mul_zero _)
    (by change (a.c0 : ZMod 3) * (0 : ZMod 3) + a.cx * ((0 : ℤ) : ZMod 3) = 0; simp)
    (by change Polynomial.C a.c0 * 0 + Polynomial.C (0 : ℤ) * a.p +
          Polynomial.X * a.p * 0 = 0; simp)
  mul_assoc a b c := by
    refine ZXYMod3Ring.ext (mul_assoc _ _ _) ?_ ?_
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
  one_mul a := ZXYMod3Ring.ext (one_mul _)
    (by change ((1 : ℤ) : ZMod 3) * a.cx + (0 : ZMod 3) * (a.c0 : ZMod 3) = a.cx; simp)
    (by change Polynomial.C (1 : ℤ) * a.p + Polynomial.C a.c0 * 0 +
          Polynomial.X * 0 * a.p = a.p; simp)
  mul_one a := ZXYMod3Ring.ext (mul_one _)
    (by change (a.c0 : ZMod 3) * (0 : ZMod 3) + a.cx * ((1 : ℤ) : ZMod 3) = a.cx; simp)
    (by change Polynomial.C a.c0 * 0 + Polynomial.C (1 : ℤ) * a.p +
          Polynomial.X * a.p * 0 = a.p; simp)
  mul_comm a b := ZXYMod3Ring.ext (mul_comm _ _)
    (by change (a.c0 : ZMod 3) * b.cx + a.cx * (b.c0 : ZMod 3) =
          (b.c0 : ZMod 3) * a.cx + b.cx * (a.c0 : ZMod 3); ring)
    (by change Polynomial.C a.c0 * b.p + Polynomial.C b.c0 * a.p + Polynomial.X * a.p * b.p =
          Polynomial.C b.c0 * a.p + Polynomial.C a.c0 * b.p + Polynomial.X * b.p * a.p; ring)
  natCast_zero := ZXYMod3Ring.ext rfl rfl rfl
  natCast_succ n :=
    ZXYMod3Ring.ext (Nat.cast_succ n) (zero_add 0).symm (zero_add 0).symm
  intCast_ofNat n := ZXYMod3Ring.ext rfl rfl rfl
  intCast_negSucc n :=
    ZXYMod3Ring.ext rfl (neg_zero : -(0 : ZMod 3) = 0).symm
      (neg_zero : -(0 : Polynomial ℤ) = 0).symm

/-- Counterexample to Section 4 Theorem 9 (`main.tex` lines 1179–1183) when `δ(T) * T ⊈ ϕ(T)`
while `T * T ⊆ ϕ(T)`: in `R := DiscreteHyper ZXYMod3Ring`, let `T = Hyperideal.span {Y^2}`,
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
              convert I.mul_left_mem ⟨⟨3, 0, 0⟩⟩ hy2 using 1
              apply DiscreteHyper.ext; apply ZXYMod3Ring.ext
              · change (0 : ℤ) = 3 * 0; ring
              · change (0 : ZMod 3) = ((3 : ℤ) : ZMod 3) * 0 + 0 * 0; simp
              · change 3 * Polynomial.X = Polynomial.C (3 : ℤ) * Polynomial.X +
                  Polynomial.C (0 : ℤ) * 0 + Polynomial.X * 0 * Polynomial.X; simp
            · rw [SetLike.mem_coe]
              convert I.mul_left_mem yElem hy2 using 1
              apply DiscreteHyper.ext; apply ZXYMod3Ring.ext
              · change (0 : ℤ) = 0 * 0; ring
              · change (0 : ZMod 3) = ((0 : ℤ) : ZMod 3) * 0 + 0 * 0; simp
              · change Polynomial.X ^ 2 = Polynomial.C (0 : ℤ) * Polynomial.X +
                  Polynomial.C (0 : ℤ) * 1 + Polynomial.X * 1 * Polynomial.X; simp [pow_two]
          · rw [reductionSet_some, SetLike.coe_subset_coe]; exact bot_le
        mono' := fun I J hIJ ↦ by
          split_ifs with hy hyJ
          · exact le_rfl
          · exact absurd (hIJ hy) hyJ
          · change (⊥ : Hyperideal R) ≤ _; exact bot_le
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
      apply Iy.hadd_subset ih₁ ih₂
      rw [DiscreteHyper.hadd_mk, Set.mem_singleton_iff]
      apply DiscreteHyper.ext; apply ZXYMod3Ring.ext
      · rfl
      · rfl
      · change p₁ + p₂ = p₁ + p₂; rfl
    | monomial n c =>
      rcases n with _ | n
      · convert Iy.mul_left_mem ⟨⟨c, 0, 0⟩⟩ (Hyperideal.subset_span (Set.mem_singleton yElem))
          using 1
        apply DiscreteHyper.ext; apply ZXYMod3Ring.ext
        · change (0 : ℤ) = c * 0; ring
        · change (0 : ZMod 3) = (c : ZMod 3) * 0 + 0 * 0; simp
        · change Polynomial.monomial 0 c = Polynomial.C c * 1 + Polynomial.C (0 : ℤ) * 0 +
            Polynomial.X * 0 * 1; simp [Polynomial.monomial_zero_left]
      · convert Iy.mul_left_mem ⟨⟨0, 0, Polynomial.monomial n c⟩⟩
            (Hyperideal.subset_span (Set.mem_singleton yElem)) using 1
        apply DiscreteHyper.ext; apply ZXYMod3Ring.ext
        · change (0 : ℤ) = 0 * 0; ring
        · change (0 : ZMod 3) = ((0 : ℤ) : ZMod 3) * 0 + 0 * 0; simp
        · change Polynomial.monomial (n + 1) c = Polynomial.C (0 : ℤ) * 1 +
            Polynomial.C (0 : ℤ) * Polynomial.monomial n c +
            Polynomial.X * Polynomial.monomial n c * 1; simp [Polynomial.X_mul_monomial]
  have hpolyT : ∀ q : Polynomial ℤ, (⟨⟨0, 0, Polynomial.X * q⟩⟩ : R) ∈ T := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      apply T.hadd_subset ih₁ ih₂
      rw [DiscreteHyper.hadd_mk, Set.mem_singleton_iff]
      apply DiscreteHyper.ext; apply ZXYMod3Ring.ext
      · rfl
      · rfl
      · change Polynomial.X * (p₁ + p₂) = Polynomial.X * p₁ + Polynomial.X * p₂
        exact mul_add _ _ _
    | monomial n c =>
      rcases n with _ | n
      · convert T.mul_left_mem ⟨⟨c, 0, 0⟩⟩ (Hyperideal.subset_span (Set.mem_singleton y2Elem))
          using 1
        apply DiscreteHyper.ext; apply ZXYMod3Ring.ext
        · change (0 : ℤ) = c * 0; ring
        · change (0 : ZMod 3) = (c : ZMod 3) * 0 + 0 * 0; simp
        · change Polynomial.X * Polynomial.monomial 0 c = Polynomial.C c * Polynomial.X +
            Polynomial.C (0 : ℤ) * 0 + Polynomial.X * 0 * Polynomial.X
          simp [Polynomial.monomial_zero_left, mul_comm]
      · convert T.mul_left_mem ⟨⟨0, 0, Polynomial.monomial n c⟩⟩
            (Hyperideal.subset_span (Set.mem_singleton y2Elem)) using 1
        apply DiscreteHyper.ext; apply ZXYMod3Ring.ext
        · change (0 : ℤ) = 0 * 0; ring
        · change (0 : ZMod 3) = ((0 : ℤ) : ZMod 3) * 0 + 0 * 0; simp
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
          apply DiscreteHyper.ext; apply ZXYMod3Ring.ext
          · rfl
          · decide
          · change (0 : Polynomial ℤ) = 0 + 0; simp
        rcases w with ⟨⟨wc0, wcx, wp⟩⟩
        fin_cases wcx
        · exact M.zero_mem
        · exact hxM
        · exact hx2
      have h3 : ⟨⟨0, 0, w.val.p⟩⟩ ∈ M := by
        have hyM_le : Hyperideal.span ({yElem} : Set R) ≤ M :=
          Hyperideal.span_le.mpr (fun _ h ↦ h ▸ hyM)
        exact hyM_le (hpolyY w.val.p)
      have h12 : ⟨⟨w.val.c0, w.val.cx, 0⟩⟩ ∈ M := by
        apply M.hadd_subset h1 h2
        rw [DiscreteHyper.hadd_mk, Set.mem_singleton_iff]
        apply DiscreteHyper.ext; apply ZXYMod3Ring.ext
        · change w.val.c0 = w.val.c0 + 0; exact (add_zero _).symm
        · change w.val.cx = 0 + w.val.cx; exact (zero_add _).symm
        · change (0 : Polynomial ℤ) = 0 + 0; simp
      apply M.hadd_subset h12 h3
      rw [DiscreteHyper.hadd_mk, Set.mem_singleton_iff]
      apply DiscreteHyper.ext; apply ZXYMod3Ring.ext
      · change w.val.c0 = w.val.c0 + 0; exact (add_zero _).symm
      · change w.val.cx = w.val.cx + 0; exact (add_zero _).symm
      · change w.val.p = (0 : Polynomial ℤ) + w.val.p; exact (zero_add _).symm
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
      apply DiscreteHyper.ext; apply ZXYMod3Ring.ext
      · change w.val.c0 = (0 : ℤ) + w.val.c0; exact (zero_add _).symm
      · change w.val.cx = (0 : ZMod 3) + w.val.cx; exact (zero_add _).symm
      · change w.val.p = (0 : Polynomial ℤ) + w.val.p; exact (zero_add _).symm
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
              rw [DiscreteHyper.hadd_mk, Set.mem_singleton_iff] at hu; subst hu
              refine ⟨?_, ?_, ?_, ?_⟩
              · change a.val.c0 + b.val.c0 = 0; rw [ha.1, hb.1, add_zero]
              · change a.val.cx + b.val.cx = 0; rw [ha.2.1, hb.2.1, add_zero]
              · change (a.val.p + b.val.p).coeff 0 = 0
                rw [Polynomial.coeff_add, ha.2.2.1, hb.2.2.1, add_zero]
              · change 3 ∣ (a.val.p + b.val.p).coeff 1
                rw [Polynomial.coeff_add]; exact dvd_add ha.2.2.2 hb.2.2.2
            neg_mem' := by
              rintro a ha
              refine ⟨?_, ?_, ?_, ?_⟩
              · change -a.val.c0 = 0; rw [ha.1, neg_zero]
              · change -a.val.cx = 0; rw [ha.2.1, neg_zero]
              · change (-a.val.p).coeff 0 = 0; rw [Polynomial.coeff_neg, ha.2.2.1, neg_zero]
              · change 3 ∣ (-a.val.p).coeff 1
                rw [Polynomial.coeff_neg]; exact dvd_neg.mpr ha.2.2.2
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

/-- Counterexample to Section 4 Theorem 12 (`main.tex` lines 1381–1394) when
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
Section 2 Theorem 3(ii) (`main.tex` lines 422–428) and Section 3 Theorem 6(ii)
(`main.tex` lines 760–766), even when `M` is finitely generated, `ϕ_3`-prime and `ϕ_3`-primary,
`M ^ 2 = M ≠ ⊥`, and `M` is neither weakly prime nor weakly primary, `R` does not decompose as
`X × M ^ 2` without single-valued hyperaddition: in `R := KrasnerQuotient U` (`|R| = 10`) for
`U = {±1} ≤ (ZMod 6 × ZMod 3)ˣ`, `m = mk U (0, 1)` and `e = mk U (1, 0)` are orthogonal
idempotents with `1 ∈ e + m`, `M = span {m}` satisfies `M ^ 2 = M ≠ ⊥`,
`IsPhiPrime (phiPow R 3 _) M`, `IsPhiPrimary (phiPow R 3 _) M`, `¬ IsWeaklyPrime M`, and
`¬ IsWeaklyPrimary M` (witnessed by `[(2, 1)] * [(3, 1)] = m ∈ M \ {0}`), yet
`|R| = 10 ≠ 8 = |span {e} × span {m}|`, and no commutative Krasner hyperring `X` satisfies
`R ≃ X × M ^ 2`. -/
theorem counterexample_fg_decomp_multivalued_non_equiv :
    let A := ZMod 6 × ZMod 3
    let U : Subgroup Aˣ := Subgroup.closure {(-1 : Aˣ)}
    let R := KrasnerQuotient U
    let m : R := KrasnerQuotient.mk U (0, 1)
    let e : R := KrasnerQuotient.mk U (1, 0)
    let M : Hyperideal R := Hyperideal.span ({m} : Set R)
    (∃ x y : R, (HyperAdd.hadd x y).Nontrivial) ∧
    m * m = m ∧ e ∈ HyperAdd.hadd 1 (-m) ∧ m * e = 0 ∧
    M.FG ∧ M ≠ ⊤ ∧ M ^ 2 ≠ ⊥ ∧ M ^ 2 = M ∧
    IsPhiPrime (phiPow R 3 (by decide)) M ∧ IsPhiPrimary (phiPow R 3 (by decide)) M ∧
    ¬ IsWeaklyPrime M ∧ ¬ IsWeaklyPrimary M ∧
    IsEmpty (KrasnerEquiv R
      (KrasnerProd (Hyperideal.span ({e} : Set R)) (Hyperideal.span ({m} : Set R)))) ∧
    (∀ (X : Type) [CommKrasnerHyperring X],
      IsEmpty (KrasnerEquiv R (KrasnerProd X (Hyperideal.span ({m} : Set R))))) := by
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
  have hspan_m : ∀ x : R, x ∈ M ↔ x = 0 ∨ x = m := by
    intro x
    rw [Hyperideal.mem_span_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨r, rfl⟩
      obtain ⟨⟨a1, a2⟩, rfl⟩ := KrasnerQuotient.mk_surjective U r
      change KrasnerQuotient.mk U ((a1, a2) * (0, 1)) = KrasnerQuotient.mk U (0, 0) ∨
        KrasnerQuotient.mk U ((a1, a2) * (0, 1)) = KrasnerQuotient.mk U (0, 1)
      rw [hmk_eq, hmk_eq]
      rcases (by revert a2; decide : a2 = 0 ∨ a2 = 1 ∨ a2 = 2) with rfl | rfl | rfl
      · left; left; exact Prod.ext (mul_zero a1) (zero_mul 1)
      · right; left; exact Prod.ext (mul_zero a1) (one_mul 1)
      · right; right; exact Prod.ext (mul_zero a1)
          (by change (2 : ZMod 3) * 1 = -(1 : ZMod 3); decide)
    · rintro (rfl | rfl)
      · exact ⟨0, zero_mul m⟩
      · exact ⟨1, one_mul m⟩
  have hM_ne_top : M ≠ ⊤ := fun htop ↦
    ((hspan_m 1).mp (htop ▸ trivial)).elim
      (fun h0 ↦ absurd ((hmk_eq (1, 1) (0, 0)).mp h0) (by decide))
      (fun hm ↦ absurd ((hmk_eq (1, 1) (0, 1)).mp hm) (by decide))
  have hM2_eq : M ^ 2 = M := by
    rw [sq, Hyperideal.span_singleton_mul_span_singleton, hm2]
  have hM3_eq : M ^ 3 = M := by
    rw [pow_succ, hM2_eq, ← sq, hM2_eq]
  have hm_ne_zero : m ≠ 0 := fun hm0 ↦ absurd ((hmk_eq (0, 1) (0, 0)).mp hm0) (by decide)
  have hM2_ne_bot : M ^ 2 ≠ ⊥ := fun hbot ↦
    hm_ne_zero (Hyperideal.mem_bot.mp
      ((hM2_eq ▸ hbot) ▸ Hyperideal.subset_span (Set.mem_singleton m)))
  have hmult : ∃ x y : R, (HyperAdd.hadd x y).Nontrivial := by
    refine ⟨1, 1, 0, ?_, KrasnerQuotient.mk U (2, 2), ?_, fun h02 ↦
      absurd ((hmk_eq (0, 0) (2, 2)).mp h02) (by decide)⟩
    · change KrasnerQuotient.mk U (0, 0) ∈
        HyperAdd.hadd (KrasnerQuotient.mk U (1, 1)) (KrasnerQuotient.mk U (1, 1))
      rw [KrasnerQuotient.mem_hadd_mk_iff]
      exact ⟨1, U.one_mem, -1, (hU_mem (-1)).mpr (.inr rfl), by decide⟩
    · change KrasnerQuotient.mk U (2, 2) ∈
        HyperAdd.hadd (KrasnerQuotient.mk U (1, 1)) (KrasnerQuotient.mk U (1, 1))
      rw [KrasnerQuotient.mem_hadd_mk_iff]
      exact ⟨1, U.one_mem, 1, U.one_mem, by decide⟩
  let x : R := KrasnerQuotient.mk U (2, 1)
  let y : R := KrasnerQuotient.mk U (3, 1)
  have hxy_eq_m : x * y = m := by
    change KrasnerQuotient.mk U ((2, 1) * (3, 1)) = KrasnerQuotient.mk U (0, 1)
    rw [hmk_eq]; exact .inl (by decide)
  have hx_not : x ∉ M := fun h ↦ ((hspan_m x).mp h).elim
    (fun h0 ↦ absurd ((hmk_eq (2, 1) (0, 0)).mp h0) (by decide))
    (fun hm ↦ absurd ((hmk_eq (2, 1) (0, 1)).mp hm) (by decide))
  have hy_not : y ∉ M := fun h ↦ ((hspan_m y).mp h).elim
    (fun h0 ↦ absurd ((hmk_eq (3, 1) (0, 0)).mp h0) (by decide))
    (fun hm ↦ absurd ((hmk_eq (3, 1) (0, 1)).mp hm) (by decide))
  have hy_sq : y * y = y := by
    change KrasnerQuotient.mk U ((3, 1) * (3, 1)) = KrasnerQuotient.mk U (3, 1)
    rw [hmk_eq]; exact .inl (by decide)
  have hy_pow_not : ∀ k : ℕ, y ^ k ∉ M := by
    rintro (_ | k) hk
    · rw [pow_zero] at hk
      exact ((hspan_m 1).mp hk).elim
        (fun h0 ↦ absurd ((hmk_eq (1, 1) (0, 0)).mp h0) (by decide))
        (fun hm ↦ absurd ((hmk_eq (1, 1) (0, 1)).mp hm) (by decide))
    · have hpow : ∀ n : ℕ, y ^ (n + 1) = y :=
        Nat.rec (pow_one y) (fun _ ih ↦ by rw [pow_succ, ih, hy_sq])
      exact hy_not (hpow k ▸ hk)
  have hnot_wp : ¬ IsWeaklyPrime M :=
    fun hwp ↦ (hwp.2 x y (hxy_eq_m ▸ Hyperideal.subset_span (Set.mem_singleton m))
      (hxy_eq_m ▸ hm_ne_zero)).elim hx_not hy_not
  have hnot_wprim : ¬ IsWeaklyPrimary M :=
    fun hwprim ↦ (hwprim.2 x y (hxy_eq_m ▸ Hyperideal.subset_span (Set.mem_singleton m))
      (hxy_eq_m ▸ hm_ne_zero)).elim hx_not (fun ⟨k, hk⟩ ↦ hy_pow_not k hk)
  have hz6 : ∀ c1 : ZMod 6, c1 = 0 ∨ c1 = 1 ∨ c1 = 2 ∨ c1 = 3 ∨ c1 = 4 ∨ c1 = 5 := by decide
  have hz3 : ∀ c2 : ZMod 3, c2 = 0 ∨ c2 = 1 ∨ c2 = 2 := by decide
  have ha_filter : ∀ c : A, c ≠ (0, 0) → (c * c = c ∨ c * c = -c) →
      (c * (1, 0) = (0, 0) ∨ c * (1, 0) = c ∨ c * (1, 0) = -c) →
      (c * (2, 0) = (0, 0) ∨ c * (2, 0) = c ∨ c * (2, 0) = -c) →
      (c * (0, 1) = (0, 0) ∨ c * (0, 1) = c ∨ c * (0, 1) = -c) →
      (c ≠ (3, 0) ∧ c ≠ -(3, 0)) →
      (c = (2, 0) ∨ c = -(2, 0)) ∨ (c = (0, 1) ∨ c = -(0, 1)) := by
    rintro ⟨c1, c2⟩ h0 h1 h2 h3 h4 h5
    rcases hz6 c1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hz3 c2 with rfl | rfl | rfl
    all_goals first
      | (exfalso; apply h0; decide)
      | (exfalso; apply h5.1; decide)
      | (exfalso; revert h1; decide)
      | (exfalso; revert h2; decide)
      | (exfalso; revert h3; decide)
      | decide
  have hb_20 : ∀ y : A,
      ((1, 1) = y + (2, 0) ∨ (1, 1) = y - (2, 0) ∨
        (1, 1) = -y + (2, 0) ∨ (1, 1) = -y - (2, 0)) → (2, 0) * y = (0, 0) →
      y * (1, 1) = y * (5, 1) ∨ y * (1, 1) = -(y * (5, 1)) := by
    rintro ⟨y1, y2⟩; revert y1 y2; decide
  have hb_01 : ∀ y : A,
      ((1, 1) = y + (0, 1) ∨ (1, 1) = y - (0, 1) ∨
        (1, 1) = -y + (0, 1) ∨ (1, 1) = -y - (0, 1)) → (0, 1) * y = (0, 0) →
      y * (1, 1) = y * (5, 1) ∨ y * (1, 1) = -(y * (5, 1)) := by
    rintro ⟨y1, y2⟩; revert y1 y2; decide
  have hno_prod : ∀ (X : Type) [CommKrasnerHyperring X],
      IsEmpty (KrasnerEquiv R (KrasnerProd X (Hyperideal.span ({m} : Set R)))) := by
    intro X _
    refine ⟨fun Φ ↦ ?_⟩
    let m₀ : Hyperideal.span ({m} : Set R) := ⟨m, Hyperideal.subset_span (Set.mem_singleton m)⟩
    have hm₀_mul : ∀ z : Hyperideal.span ({m} : Set R), m₀ * z = z := fun z ↦
      Subtype.ext (((hspan_m z.1).mp z.2).elim
        (fun h0 ↦ by change m * z.1 = z.1; rw [h0, mul_zero])
        (fun hm ↦ by change m * z.1 = z.1; rw [hm, hm2]))
    let m' : R := Φ.symm ⟨0, m₀⟩
    let e' : R := Φ.symm ⟨1, 0⟩
    have hm'_ne : m' ≠ 0 := fun hm0 ↦ hm_ne_zero (congrArg Subtype.val
      (congrArg KrasnerProd.snd (by simpa [m'] using congrArg Φ hm0)))
    have hm'_idem : m' * m' = m' := EquivLike.injective Φ <| by
      rw [Φ.map_mul]; simp only [m', Φ.apply_symm_apply]
      exact KrasnerProd.ext (mul_zero 0) (hm₀_mul m₀)
    have hm'_hadd : m' ∈ HyperAdd.hadd m' m' := by
      have hm_hadd : m ∈ HyperAdd.hadd m m := by
        change KrasnerQuotient.mk U (0, 1) ∈
          HyperAdd.hadd (KrasnerQuotient.mk U (0, 1)) (KrasnerQuotient.mk U (0, 1))
        rw [KrasnerQuotient.mem_hadd_mk_iff]
        exact ⟨-1, (hU_mem (-1)).mpr (.inr rfl), -1, (hU_mem (-1)).mpr (.inr rfl), by decide⟩
      have h01_mem : (⟨0, m₀⟩ : KrasnerProd X (Hyperideal.span ({m} : Set R))) ∈
          HyperAdd.hadd (⟨0, m₀⟩ : KrasnerProd X (Hyperideal.span ({m} : Set R))) ⟨0, m₀⟩ :=
        ⟨by simp, hm_hadd⟩
      exact (Φ.symm.image_hadd (⟨0, m₀⟩ : KrasnerProd X (Hyperideal.span ({m} : Set R))) ⟨0, m₀⟩) ▸
        ⟨⟨0, m₀⟩, h01_mem, rfl⟩
    have hm'_mul_range : ∀ r : R, m' * r = 0 ∨ m' * r = m' := fun r ↦
      ((hspan_m (Φ r).snd.1).mp (Φ r).snd.2).imp
        (fun hr0 ↦ EquivLike.injective Φ <| by
          change Φ (Φ.symm ⟨0, m₀⟩ * r) = Φ 0
          rw [Φ.map_mul, Φ.apply_symm_apply, Φ.map_zero]
          exact KrasnerProd.ext (zero_mul _) (Subtype.ext (by
            change m * (Φ r).snd.1 = 0; rw [hr0, mul_zero])))
        (fun hrm ↦ EquivLike.injective Φ <| by
          change Φ (Φ.symm ⟨0, m₀⟩ * r) = Φ (Φ.symm ⟨0, m₀⟩)
          rw [Φ.map_mul, Φ.apply_symm_apply]
          exact KrasnerProd.ext (zero_mul _) (Subtype.ext (by
            change m * (Φ r).snd.1 = m; rw [hrm, hm2])))
    have hΦ1 : Φ 1 = ⟨1, m₀⟩ := by
      refine KrasnerProd.ext ?_ ?_
      · have h := congrArg (fun z ↦ (Φ z).fst) (one_mul e')
        rw [Φ.map_mul] at h; simpa [e'] using h
      · rcases (hspan_m (Φ 1).snd.1).mp (Φ 1).snd.2 with h0 | hm1
        · exfalso
          have h := congrArg (fun z ↦ (Φ z).snd.1) (one_mul m')
          rw [Φ.map_mul] at h
          simp only [m', Φ.apply_symm_apply, KrasnerProd.snd_mul, Hyperideal.coe_mul,
            h0, zero_mul] at h
          exact hm_ne_zero h.symm
        · exact Subtype.ext hm1
    have he'_orth : (1 : R) ∈ HyperAdd.hadd e' m' := by
      have h1_prod : (⟨1, m₀⟩ : KrasnerProd X (Hyperideal.span ({m} : Set R))) ∈
          HyperAdd.hadd (⟨1, 0⟩ : KrasnerProd X (Hyperideal.span ({m} : Set R))) ⟨0, m₀⟩ :=
        ⟨by change (1 : X) ∈ HyperAdd.hadd 1 0; simp,
          by change m₀ ∈ HyperAdd.hadd 0 m₀; simp⟩
      have h1_symm : Φ.symm ⟨1, m₀⟩ ∈ HyperAdd.hadd e' m' :=
        (Φ.symm.image_hadd (⟨1, 0⟩ : KrasnerProd X (Hyperideal.span ({m} : Set R))) ⟨0, m₀⟩) ▸
          ⟨⟨1, m₀⟩, h1_prod, rfl⟩
      simpa [← hΦ1] using h1_symm
    have hm'_e' : m' * e' = 0 := EquivLike.injective Φ <| by
      rw [Φ.map_mul, Φ.apply_symm_apply, Φ.apply_symm_apply, Φ.map_zero]
      exact KrasnerProd.ext (zero_mul 1) (Subtype.ext (mul_zero m))
    have hsep : ∀ r₁ r₂ : R, e' * r₁ = e' * r₂ → m' * r₁ = m' * r₂ → r₁ = r₂ := by
      intro r₁ r₂ he_eq hm_eq
      refine EquivLike.injective Φ (KrasnerProd.ext ?_ ?_)
      · have he' := congrArg (fun z ↦ (Φ z).fst) he_eq
        rw [Φ.map_mul, Φ.map_mul] at he'; simpa [e'] using he'
      · have hm' := congrArg (fun z ↦ (Φ z).snd) hm_eq
        rw [Φ.map_mul, Φ.map_mul] at hm'; simpa [m', hm₀_mul] using hm'
    have hq3_hadd : KrasnerQuotient.mk U (3, 0) ∉
        HyperAdd.hadd (KrasnerQuotient.mk U (3, 0)) (KrasnerQuotient.mk U (3, 0)) := by
      rw [KrasnerQuotient.mem_hadd_mk_iff]
      rintro ⟨u, hu, v, hv, huv⟩
      rcases (hU_mem u).mp hu with rfl | rfl <;> rcases (hU_mem v).mp hv with rfl | rfl <;>
        exact absurd huv (by decide)
    obtain ⟨a, ha⟩ := KrasnerQuotient.mk_surjective U m'
    obtain ⟨b, hb⟩ := KrasnerQuotient.mk_surjective U e'
    have ha_ne0 : a ≠ (0, 0) := fun h0 ↦ hm'_ne (by rw [← ha, h0]; rfl)
    have ha_idem : a * a = a ∨ a * a = -a := by
      rw [← hmk_eq, ← KrasnerQuotient.mk_mul, ha]; exact hm'_idem
    have ha_mul : ∀ t : A, a * t = (0, 0) ∨ a * t = a ∨ a * t = -a := fun t ↦
      (hm'_mul_range (KrasnerQuotient.mk U t)).elim
        (fun h0 ↦ .inl (((hmk_eq (a * t) (0, 0)).mp (by
          rw [← KrasnerQuotient.mk_mul, ha]; exact h0)).elim id (fun h ↦ h.trans (by decide))))
        (fun hm_eq ↦ .inr ((hmk_eq (a * t) a).mp (by
          rw [← KrasnerQuotient.mk_mul, ha]; exact hm_eq)))
    have ha_ne3 : a ≠ (3, 0) ∧ a ≠ -(3, 0) :=
      ⟨fun h3 ↦ hq3_hadd (by rw [← ha, h3] at hm'_hadd; exact hm'_hadd),
       fun h3 ↦ hq3_hadd (by
         have hmk3 : KrasnerQuotient.mk U (-(3, 0)) = KrasnerQuotient.mk U (3, 0) :=
           (hmk_eq _ _).mpr (.inr rfl)
         rw [← ha, h3, hmk3] at hm'_hadd; exact hm'_hadd)⟩
    have ha_split : m' = KrasnerQuotient.mk U (2, 0) ∨ m' = KrasnerQuotient.mk U (0, 1) := by
      rcases ha_filter a ha_ne0 ha_idem (ha_mul (1, 0)) (ha_mul (2, 0)) (ha_mul (0, 1)) ha_ne3
        with h2 | h01
      · left; rw [← ha, hmk_eq]; exact h2
      · right; rw [← ha, hmk_eq]; exact h01
    have horth_ab : ∀ a₀ : A, m' = KrasnerQuotient.mk U a₀ →
        ((1, 1) = b + a₀ ∨ (1, 1) = b - a₀ ∨ (1, 1) = -b + a₀ ∨ (1, 1) = -b - a₀) ∧
        a₀ * b = (0, 0) := by
      intro a₀ ha₀
      refine ⟨?_, ?_⟩
      · rw [ha₀, ← hb] at he'_orth
        change KrasnerQuotient.mk U (1, 1) ∈
          HyperAdd.hadd (KrasnerQuotient.mk U b) (KrasnerQuotient.mk U a₀) at he'_orth
        rw [KrasnerQuotient.mem_hadd_mk_iff] at he'_orth
        rcases he'_orth with ⟨u, hu, v, hv, huv⟩
        rcases (hU_mem u).mp hu with rfl | rfl <;> rcases (hU_mem v).mp hv with rfl | rfl
        · left; simpa [Units.val_one, one_mul] using huv
        · right; left; simpa [Units.val_one, Units.val_neg, sub_eq_add_neg] using huv
        · right; right; left; simpa [Units.val_neg, Units.val_one] using huv
        · right; right; right; simpa [Units.val_neg, Units.val_one, sub_eq_add_neg] using huv
      · have h0 : KrasnerQuotient.mk U (a₀ * b) = KrasnerQuotient.mk U (0, 0) := by
          rw [← KrasnerQuotient.mk_mul, ← ha₀, hb]; exact hm'_e'
        exact ((hmk_eq _ _).mp h0).elim id (fun h ↦ h.trans (by decide))
    have h15 : KrasnerQuotient.mk U (1, 1) = KrasnerQuotient.mk U (5, 1) := by
      rcases ha_split with ha₀ | ha₀
      · obtain ⟨hb_o, hab0⟩ := horth_ab (2, 0) ha₀
        refine hsep _ _ ?_ ?_
        · rw [← hb, KrasnerQuotient.mk_mul, KrasnerQuotient.mk_mul, hmk_eq]
          exact hb_20 b hb_o hab0
        · rw [ha₀, KrasnerQuotient.mk_mul, KrasnerQuotient.mk_mul, hmk_eq]
          right; decide
      · obtain ⟨hb_o, hab0⟩ := horth_ab (0, 1) ha₀
        refine hsep _ _ ?_ ?_
        · rw [← hb, KrasnerQuotient.mk_mul, KrasnerQuotient.mk_mul, hmk_eq]
          exact hb_01 b hb_o hab0
        · rw [ha₀, KrasnerQuotient.mk_mul, KrasnerQuotient.mk_mul, hmk_eq]
          left; decide
    exact absurd ((hmk_eq (1, 1) (5, 1)).mp h15) (by decide)
  have he_idem : e * e = e := (CommKrasnerHyperring.idempotent_of_mem_hadd_one_neg he_orth hme0).1
  refine ⟨hmult, hm2, he_orth, hme0, Hyperideal.fg_span_singleton m, hM_ne_top,
    hM2_ne_bot, hM2_eq,
    ⟨hM_ne_top, fun _ _ hab hnot ↦ False.elim (hnot (by simpa [phiPow_apply, hM3_eq] using hab))⟩,
    ⟨hM_ne_top, fun _ _ hab hnot ↦ False.elim (hnot (by simpa [phiPow_apply, hM3_eq] using hab))⟩,
    hnot_wp, hnot_wprim,
    @hno_prod (Hyperideal.span ({e} : Set R))
      (CommKrasnerHyperring.idempotentSpanHyperring he_idem),
    hno_prod⟩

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

/-- Non-collapse multivalued witness for the repaired Section 4 Theorem 9
(`isDeltaPrimary_of_isPhiDeltaPrimary_of_not_mul_le`): on `NatSignHyper`, taking
`T = fourNatHyperideal`, `ϕ = phiZero NatSignHyper`, and `δ = deltaOne NatSignHyper`,
we have `ϕ T ≠ none` (`ϕ T = some ⊥`), `T ≠ δ T` (`2 ∈ δ T \ T`),
`IsPhiDeltaPrimary ϕ δ T`, `¬ leReductionVal (some (T * T)) (ϕ T)`, and
`IsDeltaPrimary δ T`. -/
theorem exists_nonCollapse_isDeltaPrimary_of_not_mul_le_witness :
    ∃ (R : Type) (_ : CommKrasnerHyperring R) (ϕ : HyperidealReduction R)
      (δ : HyperidealExpansion R) (T : Hyperideal R),
      (∃ x y : R, (HyperAdd.hadd x y).Nontrivial) ∧
      (ϕ T).isSome ∧ T ≠ δ T ∧
      IsPhiDeltaPrimary ϕ δ T ∧
      ¬ leReductionVal (some (T * T)) (ϕ T) ∧
      IsDeltaPrimary δ T := by
  let ϕ := phiZero NatSignHyper
  let δ := deltaOne NatSignHyper
  let T := fourNatHyperideal
  have hphi_some : (ϕ T).isSome := rfl
  have h2_mem_δ : (⟨2⟩ : NatSignHyper) ∈ δ T := by
    refine (Hyperideal.mem_radical_iff_of_ne_top fourNatHyperideal_ne_top).mpr ⟨2, by decide, ?_⟩
    change 4 ∣ (2 : ℕ) ^ 2
    decide
  have h2_not_T : (⟨2⟩ : NatSignHyper) ∉ T := by
    change ¬ (4 ∣ 2)
    decide
  have hT_ne_δ : T ≠ δ T := fun h ↦ h2_not_T (h ▸ h2_mem_δ)
  have hphi_delta : IsPhiDeltaPrimary ϕ δ T :=
    (isPhiPrimary_iff_isPhiDeltaPrimary_deltaOne ϕ T).mp
      ⟨fourNatHyperideal_ne_top, fun a b hab _ ↦ fourNatHyperideal_isPrimary.2 a b hab⟩
  have hnot_mul : ¬ leReductionVal (some (T * T)) (ϕ T) := by
    intro hle
    have h4 : (⟨4⟩ : NatSignHyper) ∈ T := by
      change 4 ∣ 4
      decide
    have h16 : (⟨4⟩ : NatSignHyper) * ⟨4⟩ ∈ T * T := Hyperideal.mul_mem_mul h4 h4
    have hbot := hle h16
    change (⟨4⟩ : NatSignHyper) * ⟨4⟩ ∈ (⊥ : Hyperideal NatSignHyper) at hbot
    rw [Hyperideal.mem_bot] at hbot
    exact absurd (congrArg NatSignHyper.val hbot) (by decide)
  exact ⟨NatSignHyper, inferInstance, ϕ, δ, T,
    ⟨1, 1, NatSignHyper.nontrivial_hadd_one_one⟩, hphi_some, hT_ne_δ, hphi_delta, hnot_mul,
    isDeltaPrimary_of_isPhiDeltaPrimary_of_not_mul_le hphi_delta hnot_mul⟩

end Papers.arxiv_2111_02501

end
