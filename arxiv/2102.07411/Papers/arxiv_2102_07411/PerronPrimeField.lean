module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Elia, "On the Fiber Characters of
   $\mathbb F^*_{p^m}$ and related Polynomial Algebras", arXiv:2102.07411,
   https://arxiv.org/abs/2102.07411. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import Mathlib.Combinatorics.Additive.Convolution

import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Perron's Theorem on Sums of Quadratic Residues and Non-Residues in Prime Fields

This module formalizes Perron's 1952 theorem on the additive representation counts of nonzero
quadratic residues and quadratic non-residues in a prime field $\mathbb{F}_p$ ($p$ an odd prime),
as recalled in Section 1 of Michele Elia, *"On the Fiber Characters of $\mathbb{F}^*_{p^m}$ and
related Polynomial Algebras"* (`arXiv:2102.07411v1`).

We reuse the canonical finite-field residue finsets
`FiniteField.quadraticResidues (ZMod p)` ($\mathfrak{A}$) and
`FiniteField.quadraticNonResidues (ZMod p)` ($\mathfrak{B}$) from
`PaperLib.Combinatorics.BlockDesign.DifferenceSet`, the additive set convolution
`Finset.addConvolution` from `Mathlib.Combinatorics.Additive.Convolution`, and the quadratic Jacobi
sum evaluation `TauCeti.sum_quadraticChar_mul_sub` from
`TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic`.

For an odd prime $p$, let $\mathfrak{A}, \mathfrak{B} \subset \mathbb{F}_p$ denote
`FiniteField.quadraticResidues (ZMod p)` and `FiniteField.quadraticNonResidues (ZMod p)`, each of
cardinality $(p - 1) / 2$, and set `Papers.arxiv_2102_07411.perronConst p` to be
$d_p = (p - 1) / 4$ when $p \equiv 1 \pmod{4}$ and $d_p = (p + 1) / 4$ when
$p \equiv 3 \pmod{4}$. Perron's theorem states that:

1. Every $a \in \mathfrak{A}$ (respectively $b \in \mathfrak{B}$) can be written as $x + y$ with
   $x, y \in \mathfrak{A}$ (respectively $x, y \in \mathfrak{B}$) in exactly $d_p - 1$ ways.
2. Every $a \in \mathfrak{A}$ (respectively $b \in \mathfrak{B}$) can be written as $x + y$ with
   $x, y \in \mathfrak{B}$ (respectively $x, y \in \mathfrak{A}$) in exactly $d_p$ ways.

We also establish the complementary mixed $\mathfrak{A} + \mathfrak{B}$ and zero-sum counts,
completing the cyclotomic numbers of order $2$ on $\mathbb{F}_p$, together with explicit checks on
$\mathbb{F}_3$, $\mathbb{F}_5$, and $\mathbb{F}_7$.

## Main declarations

* `Papers.arxiv_2102_07411.perronConst`: Perron's constant $d_p$, with
  `Papers.arxiv_2102_07411.perronConst_def`,
  `Papers.arxiv_2102_07411.perronConst_of_mod_four_eq_one`,
  `Papers.arxiv_2102_07411.four_mul_perronConst_of_mod_four_eq_one`,
  `Papers.arxiv_2102_07411.perronConst_of_mod_four_eq_three`,
  `Papers.arxiv_2102_07411.four_mul_perronConst_of_mod_four_eq_three`,
  `Papers.arxiv_2102_07411.one_le_perronConst`,
  `Papers.arxiv_2102_07411.one_le_perronConst_of_odd`, and
  `Papers.arxiv_2102_07411.four_mul_perronConst_eq_sub_quadraticChar_neg_one`.
* `Papers.arxiv_2102_07411.sumPairCount_quadraticResidue_self_of_mem_residue`,
  `Papers.arxiv_2102_07411.sumPairCount_quadraticNonresidue_self_of_mem_nonresidue`,
  `Papers.arxiv_2102_07411.sumPairCount_quadraticNonresidue_self_of_mem_residue`,
  `Papers.arxiv_2102_07411.sumPairCount_quadraticResidue_self_of_mem_nonresidue`: Perron's 1952
  theorem on $\mathfrak{A} + \mathfrak{A}$ and $\mathfrak{B} + \mathfrak{B}$ over $\mathbb{F}_p$,
  stated via `Finset.addConvolution`.
* `Papers.arxiv_2102_07411.sumPairCount_quadraticResidue_quadraticNonresidue_of_ne_zero`,
  `Papers.arxiv_2102_07411.sumPairCount_quadraticNonresidue_quadraticResidue_of_ne_zero`,
  `Papers.arxiv_2102_07411.sumPairCount_quadraticResidue_self_zero`,
  `Papers.arxiv_2102_07411.sumPairCount_quadraticNonresidue_self_zero`,
  `Papers.arxiv_2102_07411.sumPairCount_quadraticResidue_quadraticNonresidue_zero`: mixed and
  zero-sum cyclotomic counts of order $2$ on $\mathbb{F}_p$.
* `Papers.arxiv_2102_07411.perron_check_mod_three`,
  `Papers.arxiv_2102_07411.quadraticResidueFinset_five`,
  `Papers.arxiv_2102_07411.quadraticNonresidueFinset_five`,
  `Papers.arxiv_2102_07411.perron_check_mod_five`,
  `Papers.arxiv_2102_07411.quadraticResidueFinset_seven`,
  `Papers.arxiv_2102_07411.quadraticNonresidueFinset_seven`,
  `Papers.arxiv_2102_07411.perron_check_mod_seven`: concrete benchmark verifications for
  $p = 3, 5, 7$.

## Source correspondence

* Section 1 (Introduction, `main.tex` lines 95–108): subsets $\mathfrak{A}, \mathfrak{B} \subset
  \mathbb{F}_p$, constant $d_p$, and Claims 1–2 of Perron's 1952 theorem.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_07411

/-! ### Perron's constant $d_p$ and arithmetic guards -/

section PerronConst

/-- Perron's constant $d_p$: $(p - 1) / 4$ when $p \equiv 1 \pmod 4$, and $(p + 1) / 4$ otherwise
(in particular $(p + 1) / 4$ when $p \equiv 3 \pmod 4$). -/
def perronConst (p : ℕ) : ℕ :=
  if p % 4 = 1 then (p - 1) / 4 else (p + 1) / 4

/-- Defining conditional expression for `Papers.arxiv_2102_07411.perronConst`. -/
theorem perronConst_def (p : ℕ) :
    perronConst p = if p % 4 = 1 then (p - 1) / 4 else (p + 1) / 4 := by
  rfl

/-- When $p \equiv 1 \pmod 4$, `perronConst p = (p - 1) / 4`. -/
theorem perronConst_of_mod_four_eq_one {p : ℕ} (h : p % 4 = 1) :
    perronConst p = (p - 1) / 4 := by
  simp [perronConst_def, h]

/-- Exact divisibility guard when $p \equiv 1 \pmod 4$: `4 * perronConst p = p - 1`. -/
theorem four_mul_perronConst_of_mod_four_eq_one {p : ℕ} (h : p % 4 = 1) :
    4 * perronConst p = p - 1 := by
  rw [perronConst_of_mod_four_eq_one h]
  omega

/-- When $p \equiv 3 \pmod 4$, `perronConst p = (p + 1) / 4`. -/
theorem perronConst_of_mod_four_eq_three {p : ℕ} (h : p % 4 = 3) :
    perronConst p = (p + 1) / 4 := by
  simp [perronConst_def, h]

/-- Exact divisibility guard when $p \equiv 3 \pmod 4$: `4 * perronConst p = p + 1`. -/
theorem four_mul_perronConst_of_mod_four_eq_three {p : ℕ} (h : p % 4 = 3) :
    4 * perronConst p = p + 1 := by
  rw [perronConst_of_mod_four_eq_three h]
  omega

/-- For every odd prime `p` (`p ≠ 2`), `1 ≤ perronConst p`, ensuring that `perronConst p - 1`
never suffers truncated subtraction underflow in `ℕ` (including at $p = 3$, where $d_3 = 1$). -/
theorem one_le_perronConst {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    1 ≤ perronConst p := by
  have hp3 : 3 ≤ p := Nat.lt_of_le_of_ne (Fact.out : p.Prime).two_le hp.symm
  have hodd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp)
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
  · have := four_mul_perronConst_of_mod_four_eq_one h1
    omega
  · have := four_mul_perronConst_of_mod_four_eq_three h3
    omega

/-- Variant of `Papers.arxiv_2102_07411.one_le_perronConst` phrased with `Odd p`. -/
theorem one_le_perronConst_of_odd {p : ℕ} [Fact p.Prime] (hp : Odd p) :
    1 ≤ perronConst p :=
  one_le_perronConst (by rintro rfl; exact absurd hp (by decide))

/-- Unified integer identity for Perron's constant at any odd prime `p`:
$4 d_p = p - \chi_p(-1)$, simultaneously encoding $4 d_p = p - 1$ for $p \equiv 1 \pmod 4$ and
$4 d_p = p + 1$ for $p \equiv 3 \pmod 4$. -/
theorem four_mul_perronConst_eq_sub_quadraticChar_neg_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    4 * (perronConst p : ℤ) = (p : ℤ) - quadraticChar (ZMod p) (-1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hodd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp)
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  rw [quadraticChar_neg_one hchar, ZMod.card p, ZMod.χ₄_nat_eq_if_mod_four]
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
  · have h4 := four_mul_perronConst_of_mod_four_eq_one h1
    simp only [hodd, one_ne_zero, ↓reduceIte, h1]
    omega
  · have h4 := four_mul_perronConst_of_mod_four_eq_three h3
    simp only [hodd, one_ne_zero, ↓reduceIte, h3, Nat.reduceEqDiff]
    omega

end PerronConst

/-! ### Additive pair representation counts and Perron's 1952 theorem -/

section SumPairCount

private lemma prime_ne_two_of_odd {p : ℕ} (hp : Odd p) : p ≠ 2 := by
  rintro rfl
  exact absurd hp (by decide)

private lemma addConvolution_comm {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (a : G) :
    S.addConvolution T a = T.addConvolution S a := by
  rw [← Finset.card_add_eq, ← Finset.card_add_eq]
  refine Finset.card_bij (fun xy _ ↦ (xy.2, xy.1)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, Finset.mem_product] at hxy ⊢
    exact ⟨⟨hxy.1.2, hxy.1.1⟩, by rw [add_comm, hxy.2]⟩
  · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
    simpa [Prod.mk.injEq, and_comm] using h
  · intro ⟨y, x⟩ hyx
    refine ⟨(x, y), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hyx ⊢
    exact ⟨⟨hyx.1.2, hyx.1.1⟩, by rw [add_comm, hyx.2]⟩

private lemma addConvolution_eq_card_filter {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (a : G) :
    S.addConvolution T a = (S.filter fun x ↦ a - x ∈ T).card := by
  rw [← Finset.card_add_eq]
  refine Finset.card_bij (fun xy _ ↦ xy.1) ?_ ?_ ?_
  · intro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, Finset.mem_product] at hxy ⊢
    exact ⟨hxy.1.1, by rw [← hxy.2, add_sub_cancel_left]; exact hxy.1.2⟩
  · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ (hx : x₁ = x₂)
    simp only [Finset.mem_filter, Finset.mem_product] at h₁ h₂
    subst hx
    exact Prod.ext rfl (add_left_cancel (h₁.2.trans h₂.2.symm))
  · intro x hx
    simp only [Finset.mem_filter] at hx
    refine ⟨(x, a - x), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hx.1, hx.2⟩, add_sub_cancel x a⟩

private lemma quadraticResidues_eq_filter_quadraticChar (p : ℕ) [Fact p.Prime] :
    FiniteField.quadraticResidues (ZMod p) =
      Finset.univ.filter fun x : ZMod p ↦ quadraticChar (ZMod p) x = 1 := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    FiniteField.mem_quadraticResidues_iff_quadraticChar_eq_one]

private lemma quadraticNonResidues_eq_filter_quadraticChar (p : ℕ) [Fact p.Prime] :
    FiniteField.quadraticNonResidues (ZMod p) =
      Finset.univ.filter fun x : ZMod p ↦ quadraticChar (ZMod p) x = -1 := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    FiniteField.mem_quadraticNonResidues_iff_quadraticChar_eq_neg_one]

private lemma four_mul_card_filter_quadraticChar {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {ε₁ ε₂ : ℤ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) {c : ZMod p} (hc : c ≠ 0) :
    4 * (((Finset.univ.filter fun x : ZMod p ↦ quadraticChar (ZMod p) x = ε₁).filter fun x ↦
          c - x ∈ Finset.univ.filter fun y : ZMod p ↦ quadraticChar (ZMod p) y = ε₂).card : ℤ) =
      (p : ℤ) - 2 - (ε₁ + ε₂) * quadraticChar (ZMod p) c -
        ε₁ * ε₂ * quadraticChar (ZMod p) (-1) := by
  let χ := quadraticChar (ZMod p)
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  let U : Finset (ZMod p) := (Finset.univ.erase 0).erase c
  let F : Finset (ZMod p) :=
    (Finset.univ.filter fun x : ZMod p ↦ χ x = ε₁).filter fun x ↦
      c - x ∈ Finset.univ.filter fun y : ZMod p ↦ χ y = ε₂
  have hε₁_ne : ε₁ ≠ 0 := by rcases hε₁ with rfl | rfl <;> decide
  have hε₂_ne : ε₂ ≠ 0 := by rcases hε₂ with rfl | rfl <;> decide
  have hFU : F = U.filter fun x ↦ χ x = ε₁ ∧ χ (c - x) = ε₂ := by
    ext x
    simp only [F, U, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, ne_eq, true_and,
      and_true]
    refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨⟨?_, ?_⟩, h₁, h₂⟩, fun ⟨_, h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩
    · rintro rfl
      rw [sub_self, MulChar.map_zero] at h₂
      exact hε₂_ne h₂.symm
    · rintro rfl
      rw [MulChar.map_zero] at h₁
      exact hε₁_ne h₁.symm
  let g : ZMod p → ℤ := fun x ↦ (1 + ε₁ * χ x) * (1 + ε₂ * χ (c - x))
  have hg_on_U : ∀ x ∈ U, g x = if χ x = ε₁ ∧ χ (c - x) = ε₂ then 4 else 0 := by
    intro x hx
    simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hx
    have hcx : c - x ≠ 0 := sub_ne_zero.mpr hx.1.symm
    dsimp [g]
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;>
      rcases quadraticChar_dichotomy hx.2 with hx' | hx' <;>
      rcases quadraticChar_dichotomy hcx with hcx' | hcx' <;>
      simp [χ, hx', hcx']
  have hsum_U_card : ∑ x ∈ U, g x = 4 * (F.card : ℤ) := by
    rw [Finset.sum_congr rfl hg_on_U, Finset.sum_ite, Finset.sum_const_zero, add_zero, hFU,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hg_expand : ∀ x : ZMod p,
      g x = 1 + ε₁ * χ x + ε₂ * χ (c - x) + ε₁ * ε₂ * χ (x * (c - x)) := fun x ↦ by
    dsimp [g, χ]
    rw [map_mul]
    ring
  have hsum_sub : ∑ x : ZMod p, χ (c - x) = 0 := by
    calc
      ∑ x : ZMod p, χ (c - x) = ∑ x : ZMod p, χ (Equiv.subLeft c x) := rfl
      _ = ∑ x : ZMod p, χ x := (Equiv.subLeft c).sum_comp χ
      _ = 0 := quadraticChar_sum_zero hchar
  have hsum_univ : ∑ x : ZMod p, g x = (p : ℤ) - ε₁ * ε₂ * χ (-1) := by
    simp_rw [hg_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
      quadraticChar_sum_zero hchar, hsum_sub, TauCeti.sum_quadraticChar_mul_sub hchar c,
      ite_eq_right_iff.mpr fun h ↦ (hc h).elim]
    ring
  have hc_mem : c ∈ (Finset.univ.erase 0 : Finset (ZMod p)) :=
    Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩
  have hsum_U : ∑ x ∈ U, g x = (∑ x : ZMod p, g x) - g 0 - g c := by
    dsimp [U]
    rw [Finset.sum_erase_eq_sub hc_mem, Finset.sum_erase_eq_sub (Finset.mem_univ (0 : ZMod p))]
  have hg0 : g 0 = 1 + ε₂ * χ c := by simp [g, χ]
  have hgc : g c = 1 + ε₁ * χ c := by simp [g, χ]
  rw [hsum_U_card, hsum_univ, hg0, hgc] at hsum_U
  linarith

/-- For every odd prime $p$ and every nonzero quadratic residue
$a \in \mathfrak{A} \subset \mathbb{F}_p$, there are exactly $d_p - 1$ ordered pairs
$(x, y) \in \mathfrak{A} \times \mathfrak{A}$ with $x + y = a$. -/
theorem sumPairCount_quadraticResidue_self_of_mem_residue {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {a : ZMod p} (ha : a ∈ FiniteField.quadraticResidues (ZMod p)) :
    (FiniteField.quadraticResidues (ZMod p)).addConvolution
      (FiniteField.quadraticResidues (ZMod p)) a = perronConst p - 1 := by
  have hp2 : p ≠ 2 := prime_ne_two_of_odd hp
  have ha0 : a ≠ 0 := (FiniteField.mem_quadraticResidues_iff.mp ha).1
  have hχa : quadraticChar (ZMod p) a = 1 :=
    FiniteField.mem_quadraticResidues_iff_quadraticChar_eq_one.mp ha
  have h1le : 1 ≤ perronConst p := one_le_perronConst hp2
  have h4d := four_mul_perronConst_eq_sub_quadraticChar_neg_one hp2
  have h4 := four_mul_card_filter_quadraticChar hp2 (Or.inl rfl) (Or.inl rfl) ha0
  rw [addConvolution_eq_card_filter, quadraticResidues_eq_filter_quadraticChar]
  omega

/-- For every odd prime $p$ and every quadratic non-residue
$b \in \mathfrak{B} \subset \mathbb{F}_p$, there are exactly $d_p - 1$ ordered pairs
$(x, y) \in \mathfrak{B} \times \mathfrak{B}$ with $x + y = b$. -/
theorem sumPairCount_quadraticNonresidue_self_of_mem_nonresidue {p : ℕ} [Fact p.Prime]
    (hp : Odd p) {b : ZMod p} (hb : b ∈ FiniteField.quadraticNonResidues (ZMod p)) :
    (FiniteField.quadraticNonResidues (ZMod p)).addConvolution
      (FiniteField.quadraticNonResidues (ZMod p)) b = perronConst p - 1 := by
  have hp2 : p ≠ 2 := prime_ne_two_of_odd hp
  have hb0 : b ≠ 0 := (FiniteField.mem_quadraticNonResidues_iff.mp hb).1
  have hχb : quadraticChar (ZMod p) b = -1 :=
    FiniteField.mem_quadraticNonResidues_iff_quadraticChar_eq_neg_one.mp hb
  have h1le : 1 ≤ perronConst p := one_le_perronConst hp2
  have h4d := four_mul_perronConst_eq_sub_quadraticChar_neg_one hp2
  have h4 := four_mul_card_filter_quadraticChar hp2 (Or.inr rfl) (Or.inr rfl) hb0
  rw [addConvolution_eq_card_filter, quadraticNonResidues_eq_filter_quadraticChar]
  omega

/-- For every odd prime $p$ and every nonzero quadratic residue
$a \in \mathfrak{A} \subset \mathbb{F}_p$, there are exactly $d_p$ ordered pairs
$(x, y) \in \mathfrak{B} \times \mathfrak{B}$ with $x + y = a$. -/
theorem sumPairCount_quadraticNonresidue_self_of_mem_residue {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {a : ZMod p} (ha : a ∈ FiniteField.quadraticResidues (ZMod p)) :
    (FiniteField.quadraticNonResidues (ZMod p)).addConvolution
      (FiniteField.quadraticNonResidues (ZMod p)) a = perronConst p := by
  have hp2 : p ≠ 2 := prime_ne_two_of_odd hp
  have ha0 : a ≠ 0 := (FiniteField.mem_quadraticResidues_iff.mp ha).1
  have hχa : quadraticChar (ZMod p) a = 1 :=
    FiniteField.mem_quadraticResidues_iff_quadraticChar_eq_one.mp ha
  have h4d := four_mul_perronConst_eq_sub_quadraticChar_neg_one hp2
  have h4 := four_mul_card_filter_quadraticChar hp2 (Or.inr rfl) (Or.inr rfl) ha0
  rw [addConvolution_eq_card_filter, quadraticNonResidues_eq_filter_quadraticChar]
  omega

/-- For every odd prime $p$ and every quadratic non-residue
$b \in \mathfrak{B} \subset \mathbb{F}_p$, there are exactly $d_p$ ordered pairs
$(x, y) \in \mathfrak{A} \times \mathfrak{A}$ with $x + y = b$. -/
theorem sumPairCount_quadraticResidue_self_of_mem_nonresidue {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {b : ZMod p} (hb : b ∈ FiniteField.quadraticNonResidues (ZMod p)) :
    (FiniteField.quadraticResidues (ZMod p)).addConvolution
      (FiniteField.quadraticResidues (ZMod p)) b = perronConst p := by
  have hp2 : p ≠ 2 := prime_ne_two_of_odd hp
  have hb0 : b ≠ 0 := (FiniteField.mem_quadraticNonResidues_iff.mp hb).1
  have hχb : quadraticChar (ZMod p) b = -1 :=
    FiniteField.mem_quadraticNonResidues_iff_quadraticChar_eq_neg_one.mp hb
  have h4d := four_mul_perronConst_eq_sub_quadraticChar_neg_one hp2
  have h4 := four_mul_card_filter_quadraticChar hp2 (Or.inl rfl) (Or.inl rfl) hb0
  rw [addConvolution_eq_card_filter, quadraticResidues_eq_filter_quadraticChar]
  omega

/-- Complementary mixed cyclotomic count on $\mathbb{F}_p$: for every odd prime $p$ and every
nonzero $c \in \mathbb{F}_p$, the number of ordered pairs $(x, y) \in \mathfrak{A} \times
\mathfrak{B}$ with $x + y = c$ equals $d_p$ when $p \equiv 1 \pmod 4$ and $d_p - 1$ when
$p \equiv 3 \pmod 4$. -/
theorem sumPairCount_quadraticResidue_quadraticNonresidue_of_ne_zero {p : ℕ} [Fact p.Prime]
    (hp : Odd p) {c : ZMod p} (hc : c ≠ 0) :
    (FiniteField.quadraticResidues (ZMod p)).addConvolution
      (FiniteField.quadraticNonResidues (ZMod p)) c =
      if p % 4 = 1 then perronConst p else perronConst p - 1 := by
  have hp2 : p ≠ 2 := prime_ne_two_of_odd hp
  have hodd : p % 2 = 1 := Nat.odd_iff.mp hp
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h1le : 1 ≤ perronConst p := one_le_perronConst hp2
  have h4d := four_mul_perronConst_eq_sub_quadraticChar_neg_one hp2
  have h4 := four_mul_card_filter_quadraticChar hp2 (Or.inl rfl) (Or.inr rfl) hc
  have hχneg1 : quadraticChar (ZMod p) (-1) = if p % 4 = 1 then 1 else -1 := by
    rw [quadraticChar_neg_one hchar, ZMod.card p, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hodd]
  rw [addConvolution_eq_card_filter, quadraticResidues_eq_filter_quadraticChar,
    quadraticNonResidues_eq_filter_quadraticChar]
  split_ifs with hmod <;> simp only [hχneg1, hmod, ↓reduceIte] at h4 h4d <;> omega

/-- Symmetric mixed cyclotomic count for $\mathfrak{B} \times \mathfrak{A}$ at any nonzero
$c \in \mathbb{F}_p$. -/
theorem sumPairCount_quadraticNonresidue_quadraticResidue_of_ne_zero {p : ℕ} [Fact p.Prime]
    (hp : Odd p) {c : ZMod p} (hc : c ≠ 0) :
    (FiniteField.quadraticNonResidues (ZMod p)).addConvolution
      (FiniteField.quadraticResidues (ZMod p)) c =
      if p % 4 = 1 then perronConst p else perronConst p - 1 := by
  rw [addConvolution_comm, sumPairCount_quadraticResidue_quadraticNonresidue_of_ne_zero hp hc]

private lemma quadraticChar_neg_apply {p : ℕ} [Fact p.Prime] (hp : Odd p) (x : ZMod p) :
    quadraticChar (ZMod p) (-x) =
      (if p % 4 = 1 then 1 else -1) * quadraticChar (ZMod p) x := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp hp
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact prime_ne_two_of_odd hp
  calc
    quadraticChar (ZMod p) (-x) = quadraticChar (ZMod p) (-1 * x) := by rw [neg_one_mul]
    _ = quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) x := map_mul _ _ _
    _ = (if p % 4 = 1 then 1 else -1) * quadraticChar (ZMod p) x := by
      rw [quadraticChar_neg_one hchar, ZMod.card p, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hodd]

/-- Zero-sum pair count in $\mathfrak{A} \times \mathfrak{A}$: equals $(p - 1) / 2$ when
$p \equiv 1 \pmod 4$ and $0$ when $p \equiv 3 \pmod 4$. -/
theorem sumPairCount_quadraticResidue_self_zero {p : ℕ} [Fact p.Prime] (hp : Odd p) :
    (FiniteField.quadraticResidues (ZMod p)).addConvolution
      (FiniteField.quadraticResidues (ZMod p)) 0 =
      if p % 4 = 1 then (p - 1) / 2 else 0 := by
  rw [addConvolution_eq_card_filter]
  split_ifs with hmod
  · suffices (FiniteField.quadraticResidues (ZMod p)).filter
        (fun x ↦ 0 - x ∈ FiniteField.quadraticResidues (ZMod p)) =
        FiniteField.quadraticResidues (ZMod p) by
      rw [this, FiniteField.card_quadraticResidues_zmod (prime_ne_two_of_odd hp)]
    refine Finset.filter_eq_self.mpr fun x hx ↦ ?_
    rw [zero_sub, FiniteField.mem_quadraticResidues_iff_quadraticChar_eq_one,
      quadraticChar_neg_apply hp x]
    simp only [hmod, ↓reduceIte, one_mul]
    exact FiniteField.mem_quadraticResidues_iff_quadraticChar_eq_one.mp hx
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    rw [zero_sub, FiniteField.mem_quadraticResidues_iff_quadraticChar_eq_one,
      quadraticChar_neg_apply hp x,
      FiniteField.mem_quadraticResidues_iff_quadraticChar_eq_one.mp hx]
    simp [hmod]

/-- Zero-sum pair count in $\mathfrak{B} \times \mathfrak{B}$: equals $(p - 1) / 2$ when
$p \equiv 1 \pmod 4$ and $0$ when $p \equiv 3 \pmod 4$. -/
theorem sumPairCount_quadraticNonresidue_self_zero {p : ℕ} [Fact p.Prime] (hp : Odd p) :
    (FiniteField.quadraticNonResidues (ZMod p)).addConvolution
      (FiniteField.quadraticNonResidues (ZMod p)) 0 =
      if p % 4 = 1 then (p - 1) / 2 else 0 := by
  rw [addConvolution_eq_card_filter]
  split_ifs with hmod
  · suffices (FiniteField.quadraticNonResidues (ZMod p)).filter
        (fun x ↦ 0 - x ∈ FiniteField.quadraticNonResidues (ZMod p)) =
        FiniteField.quadraticNonResidues (ZMod p) by
      rw [this, FiniteField.card_quadraticNonResidues_zmod (prime_ne_two_of_odd hp)]
    refine Finset.filter_eq_self.mpr fun x hx ↦ ?_
    rw [zero_sub, FiniteField.mem_quadraticNonResidues_iff_quadraticChar_eq_neg_one,
      quadraticChar_neg_apply hp x]
    simp only [hmod, ↓reduceIte, one_mul]
    exact FiniteField.mem_quadraticNonResidues_iff_quadraticChar_eq_neg_one.mp hx
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    rw [zero_sub, FiniteField.mem_quadraticNonResidues_iff_quadraticChar_eq_neg_one,
      quadraticChar_neg_apply hp x,
      FiniteField.mem_quadraticNonResidues_iff_quadraticChar_eq_neg_one.mp hx]
    simp [hmod]

/-- Zero-sum pair count in $\mathfrak{A} \times \mathfrak{B}$: equals $0$ when
$p \equiv 1 \pmod 4$ and $(p - 1) / 2$ when $p \equiv 3 \pmod 4$. -/
theorem sumPairCount_quadraticResidue_quadraticNonresidue_zero {p : ℕ} [Fact p.Prime]
    (hp : Odd p) :
    (FiniteField.quadraticResidues (ZMod p)).addConvolution
      (FiniteField.quadraticNonResidues (ZMod p)) 0 =
      if p % 4 = 1 then 0 else (p - 1) / 2 := by
  rw [addConvolution_eq_card_filter]
  split_ifs with hmod
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    rw [zero_sub, FiniteField.mem_quadraticNonResidues_iff_quadraticChar_eq_neg_one,
      quadraticChar_neg_apply hp x,
      FiniteField.mem_quadraticResidues_iff_quadraticChar_eq_one.mp hx]
    simp [hmod]
  · suffices (FiniteField.quadraticResidues (ZMod p)).filter
        (fun x ↦ 0 - x ∈ FiniteField.quadraticNonResidues (ZMod p)) =
        FiniteField.quadraticResidues (ZMod p) by
      rw [this, FiniteField.card_quadraticResidues_zmod (prime_ne_two_of_odd hp)]
    refine Finset.filter_eq_self.mpr fun x hx ↦ ?_
    rw [zero_sub, FiniteField.mem_quadraticNonResidues_iff_quadraticChar_eq_neg_one,
      quadraticChar_neg_apply hp x,
      FiniteField.mem_quadraticResidues_iff_quadraticChar_eq_one.mp hx]
    simp [hmod]

end SumPairCount

/-! ### Concrete benchmarks on $\mathbb{F}_3$, $\mathbb{F}_5$, and $\mathbb{F}_7$ -/

section Benchmarks

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Boundary prime $p = 3 \equiv 3 \pmod 4$: $d_3 = 1$, $\mathfrak{A} = \{1\}$,
$\mathfrak{B} = \{2\}$, $N_{\mathfrak{A}\mathfrak{A}}(1) = N_{\mathfrak{B}\mathfrak{B}}(2) = 0$,
and $N_{\mathfrak{B}\mathfrak{B}}(1) = N_{\mathfrak{A}\mathfrak{A}}(2) = 1$. -/
theorem perron_check_mod_three :
    perronConst 3 = 1 ∧
      FiniteField.quadraticResidues (ZMod 3) = {1} ∧
      FiniteField.quadraticNonResidues (ZMod 3) = {2} ∧
      (FiniteField.quadraticResidues (ZMod 3)).addConvolution
        (FiniteField.quadraticResidues (ZMod 3)) 1 = 0 ∧
      (FiniteField.quadraticNonResidues (ZMod 3)).addConvolution
        (FiniteField.quadraticNonResidues (ZMod 3)) 2 = 0 ∧
      (FiniteField.quadraticNonResidues (ZMod 3)).addConvolution
        (FiniteField.quadraticNonResidues (ZMod 3)) 1 = 1 ∧
      (FiniteField.quadraticResidues (ZMod 3)).addConvolution
        (FiniteField.quadraticResidues (ZMod 3)) 2 = 1 := by
  decide

/-- In $\mathbb{F}_5$, the nonzero quadratic residues are $\{1, 4\}$. -/
theorem quadraticResidueFinset_five :
    FiniteField.quadraticResidues (ZMod 5) = ({1, 4} : Finset (ZMod 5)) := by
  decide

/-- In $\mathbb{F}_5$, the quadratic non-residues are $\{2, 3\}$. -/
theorem quadraticNonresidueFinset_five :
    FiniteField.quadraticNonResidues (ZMod 5) = ({2, 3} : Finset (ZMod 5)) := by
  decide

/-- Concrete check of Perron's theorem for $p = 5 \equiv 1 \pmod 4$ ($d_5 = 1$, $d_5 - 1 = 0$). -/
theorem perron_check_mod_five :
    perronConst 5 = 1 ∧
      (∀ a ∈ FiniteField.quadraticResidues (ZMod 5),
        (FiniteField.quadraticResidues (ZMod 5)).addConvolution
          (FiniteField.quadraticResidues (ZMod 5)) a = 0 ∧
        (FiniteField.quadraticNonResidues (ZMod 5)).addConvolution
          (FiniteField.quadraticNonResidues (ZMod 5)) a = 1) ∧
      (∀ b ∈ FiniteField.quadraticNonResidues (ZMod 5),
        (FiniteField.quadraticNonResidues (ZMod 5)).addConvolution
          (FiniteField.quadraticNonResidues (ZMod 5)) b = 0 ∧
        (FiniteField.quadraticResidues (ZMod 5)).addConvolution
          (FiniteField.quadraticResidues (ZMod 5)) b = 1) := by
  decide

/-- In $\mathbb{F}_7$, the nonzero quadratic residues are $\{1, 2, 4\}$. -/
theorem quadraticResidueFinset_seven :
    FiniteField.quadraticResidues (ZMod 7) = ({1, 2, 4} : Finset (ZMod 7)) := by
  decide

/-- In $\mathbb{F}_7$, the quadratic non-residues are $\{3, 5, 6\}$. -/
theorem quadraticNonresidueFinset_seven :
    FiniteField.quadraticNonResidues (ZMod 7) = ({3, 5, 6} : Finset (ZMod 7)) := by
  decide

/-- Concrete check of Perron's theorem for $p = 7 \equiv 3 \pmod 4$ ($d_7 = 2$, $d_7 - 1 = 1$). -/
theorem perron_check_mod_seven :
    perronConst 7 = 2 ∧
      (∀ a ∈ FiniteField.quadraticResidues (ZMod 7),
        (FiniteField.quadraticResidues (ZMod 7)).addConvolution
          (FiniteField.quadraticResidues (ZMod 7)) a = 1 ∧
        (FiniteField.quadraticNonResidues (ZMod 7)).addConvolution
          (FiniteField.quadraticNonResidues (ZMod 7)) a = 2) ∧
      (∀ b ∈ FiniteField.quadraticNonResidues (ZMod 7),
        (FiniteField.quadraticNonResidues (ZMod 7)).addConvolution
          (FiniteField.quadraticNonResidues (ZMod 7)) b = 1 ∧
        (FiniteField.quadraticResidues (ZMod 7)).addConvolution
          (FiniteField.quadraticResidues (ZMod 7)) b = 2) := by
  decide

end Benchmarks

end Papers.arxiv_2102_07411

end
