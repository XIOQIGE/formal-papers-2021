module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Besfort Shala, "The Probabilistic Zeta
   Function of a Finite Lattice", arXiv:2112.13766, https://arxiv.org/abs/2112.13766, DOI:
   https://doi.org/10.1216/rmj.2024.54.1511. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import PaperLib.Order.MobiusInversion.Inversion
public import PaperLib.Order.MobiusInversion.ZetaPolynomial
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2112_13766.ProbabilisticZeta

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Divisibility Lattice, Boolean Lattice, and Stirling Numbers of the Second Kind

Formalization of Section 4.1 of Besfort Shala, *"The Probabilistic Zeta Function of a Finite
Lattice"* (Rocky Mountain J. Math. 54 (5), 1511–1526, 2024; `arXiv:2112.13766`):

* the divisibility lattice `DivisorLattice n` on positive divisors of `n` (`paper.tex:152`), with
  order, lattice (`lcm`/`gcd`), bounded-order (`[NeZero n]`), and finiteness API;
* order isomorphisms `divisorLatticeOrderIsoFinsetPrimeFactors` and
  `divisorLatticeOrderIsoFinsetFin` identifying squarefree `DivisorLattice n` with the Boolean
  lattice `Finset (Fin (ω n))`;
* characterization of join-irreducibles (`supIrred_divisorLattice_iff`:
  `SupIrred d ↔ IsPrimePow d.val`) and counts `|J_d| = Ω d.val`, `|J| = Ω n`
  (`card_joinIrredsBelow_divisorLattice`, `card_joinIrreds_divisorLattice`);
* interval Möbius function `μ(d, ⊤) = μ_arith(n / d)` (`mu_divisorLattice_top`,
  `paper.tex:154–156`) and squarefree support characterization
  (`mu_divisorLattice_top_ne_zero_iff`, `paper.tex:158`);
* closed formulas Eq. (6) (`probZeta_divisorLattice`, `probZeta_divisorLattice_of_ne_zero`,
  `probZeta_divisorLattice_of_not_squarefree`, `paper.tex:160–161`) and Eq. (7) (`probZeta_finset`,
  `probZeta_divisorLattice_of_squarefree`, `paper.tex:163`);
* Stirling numbers of the second kind on `Finset (Fin r)` (`probGenUpTo_finset_eq_stirling`,
  `genUpToCount_finset_top_eq_card_surjective`, `paper.tex:165–169`) and the generalized Stirling
  tuple interpretation on `DivisorLattice n` (`genUpToCount_divisorLattice_top_eq_card_filter`,
  `cardFactors_pow_mul_probZeta_divisorLattice`, `paper.tex:171`).

## Main declarations

- `DivisorLattice`, `divisorLatticeOrderIsoFinsetPrimeFactors`, `divisorLatticeOrderIsoFinsetFin`
- `supIrred_divisorLattice_iff`, `card_joinIrredsBelow_divisorLattice`,
  `card_joinIrreds_divisorLattice`, `indexJoinIrreds_divisorLattice`
- `divisorLatticeOrderIsoIicFactorization`, `mu_divisorLattice`, `mu_divisorLattice_top`,
  `mu_divisorLattice_top_ne_zero_iff`, `mu_divisorLattice_top_of_squarefree`
- `card_filter_squarefree_div_and_cardFactors_eq`, `probZeta_divisorLattice`,
  `probZeta_divisorLattice_of_ne_zero`, `probZeta_divisorLattice_of_not_squarefree`
- `probZeta_finset`, `probZeta_divisorLattice_of_squarefree`
- `genUpToCount_finset_top_eq_card_surjective`, `genUpToCount_finset_top_eq_stirling`,
  `probGenUpTo_finset_eq_stirling`
- `maximalPrimePowers`, `genUpToCount_divisorLattice_top_eq_card_filter`,
  `genUpToCount_divisorLattice_top_eq_card_contains_maximal`,
  `cardFactors_pow_mul_probZeta_divisorLattice`, `divisorLattice_twelve_witness`

## Source correspondence

- `paper.tex`, Section 4.1 (`lines 150–172`):
  - Lattice and join-irreducibles (`paper.tex:152`): `DivisorLattice`,
    `supIrred_divisorLattice_iff`, `card_joinIrredsBelow_divisorLattice`,
    `card_joinIrreds_divisorLattice`
  - Proposition (`paper.tex:154–156`): `divisorLatticeOrderIsoIicFactorization`,
    `mu_divisorLattice_top`
  - Corollary/Remark (`paper.tex:158`): `mu_divisorLattice_top_ne_zero_iff`,
    `mu_divisorLattice_top_of_squarefree`,
    `cardFactors_ge_sub_cardDistinctFactors_of_squarefree_div`
  - Eq. (6) (`paper.tex:160–161`):
    `card_filter_squarefree_div_and_cardFactors_eq`, `probZeta_divisorLattice`,
    `probZeta_divisorLattice_of_ne_zero`, `probZeta_divisorLattice_of_not_squarefree`
  - Eq. (7) (`paper.tex:163`): `divisorLatticeOrderIsoFinsetPrimeFactors`,
    `divisorLatticeOrderIsoFinsetFin`, `probZeta_finset`, `probZeta_divisorLattice_of_squarefree`
  - Combinatorial tuple count & Corollary (`paper.tex:165–169`):
    `genUpToCount_finset_top_eq_card_surjective`, `genUpToCount_finset_top_eq_stirling`,
    `probGenUpTo_finset_eq_stirling`
  - Generalized Stirling interpretation (`paper.tex:171`): `maximalPrimePowers`,
    `genUpToCount_divisorLattice_top_eq_card_filter`,
    `genUpToCount_divisorLattice_top_eq_card_contains_maximal`,
    `cardFactors_pow_mul_probZeta_divisorLattice`

## Formalization Notes

None (in Eq. (6) at `s = 0` when `n` is squarefree, the `1 < d` condition excludes `d = 1` so the
lower summation limit is `max 1 (Ω n - ω n)`, matching Eq. (7); the unguarded lower index
`Ω n - ω n` holds whenever `s ≠ 0` or `¬ Squarefree n`).
-/

namespace Papers.arxiv_2112_13766

open Finset
open scoped ArithmeticFunction.Omega ArithmeticFunction.omega

public section

/-! ### 1. The Divisibility Lattice and Boolean Equivalence -/

section DivisorLatticeAPI

/-- The divisibility lattice `𝒪_n` of positive divisors of `n : ℕ`. -/
@[ext]
structure DivisorLattice (n : ℕ) where
  /-- Underlying natural-number divisor. -/
  val : ℕ
  /-- Membership in `n.divisors` (`val ∣ n` and `n ≠ 0`). -/
  mem_divisors : val ∈ n.divisors

/-- Every element of `DivisorLattice n` has `d.val ∣ n`. -/
theorem DivisorLattice.dvd {n : ℕ} (d : DivisorLattice n) : d.val ∣ n :=
  (Nat.mem_divisors.mp d.mem_divisors).1

/-- Any element `d : DivisorLattice n` witnesses `n ≠ 0`. -/
theorem DivisorLattice.ambient_ne_zero {n : ℕ} (d : DivisorLattice n) : n ≠ 0 :=
  (Nat.mem_divisors.mp d.mem_divisors).2

/-- Every element of `DivisorLattice n` has positive underlying value. -/
theorem DivisorLattice.val_pos {n : ℕ} (d : DivisorLattice n) : 0 < d.val :=
  Nat.pos_of_dvd_of_pos d.dvd d.ambient_ne_zero.bot_lt

/-- Every element of `DivisorLattice n` has nonzero underlying value. -/
theorem DivisorLattice.val_ne_zero {n : ℕ} (d : DivisorLattice n) : d.val ≠ 0 :=
  d.val_pos.ne'

/-- Every element of `DivisorLattice n` satisfies `d.val ≤ n`. -/
theorem DivisorLattice.val_le {n : ℕ} (d : DivisorLattice n) : d.val ≤ n :=
  Nat.divisor_le d.mem_divisors

/-- The coercion `DivisorLattice.val` is injective. -/
theorem DivisorLattice.val_injective (n : ℕ) :
    Function.Injective (DivisorLattice.val : DivisorLattice n → ℕ) :=
  fun _ _ h ↦ DivisorLattice.ext h

/-- Construct an element of `DivisorLattice n` from a divisor proof and `n ≠ 0`. -/
def DivisorLattice.mkOfDvd {n : ℕ} (hn : n ≠ 0) {d : ℕ} (hd : d ∣ n) : DivisorLattice n :=
  ⟨d, Nat.mem_divisors.mpr ⟨hd, hn⟩⟩

/-- Definitional unfolding of `DivisorLattice.mkOfDvd`. -/
theorem DivisorLattice.mkOfDvd_def {n : ℕ} (hn : n ≠ 0) {d : ℕ} (hd : d ∣ n) :
    DivisorLattice.mkOfDvd hn hd = ⟨d, Nat.mem_divisors.mpr ⟨hd, hn⟩⟩ := by
  rfl

/-- Underlying value of `DivisorLattice.mkOfDvd`. -/
@[simp]
theorem DivisorLattice.val_mkOfDvd {n : ℕ} (hn : n ≠ 0) {d : ℕ} (hd : d ∣ n) :
    (DivisorLattice.mkOfDvd hn hd).val = d := by
  rfl

/-- Decidable equality on `DivisorLattice n`. -/
instance instDecidableEqDivisorLattice (n : ℕ) : DecidableEq (DivisorLattice n) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) (DivisorLattice.ext_iff.symm)

/-- Fintype instance on `DivisorLattice n` via equivalence with `{d // d ∈ n.divisors}`. -/
instance instFintypeDivisorLattice (n : ℕ) : Fintype (DivisorLattice n) :=
  Fintype.ofEquiv {d : ℕ // d ∈ n.divisors}
    { toFun := fun d ↦ ⟨d.1, d.2⟩
      invFun := fun d ↦ ⟨d.val, d.mem_divisors⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Cardinality of `DivisorLattice n` equals `#n.divisors`. -/
theorem DivisorLattice.card_eq_card_divisors (n : ℕ) :
    Fintype.card (DivisorLattice n) = #n.divisors := by
  let e : DivisorLattice n ≃ {d : ℕ // d ∈ n.divisors} :=
    ⟨fun d ↦ ⟨d.val, d.mem_divisors⟩, fun d ↦ ⟨d.1, d.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe]

/-- Divisibility lattice structure on `DivisorLattice n` with `sup := lcm` and `inf := gcd`. -/
instance instLatticeDivisorLattice (n : ℕ) : Lattice (DivisorLattice n) where
  le a b := a.val ∣ b.val
  le_refl _ := dvd_rfl
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ hab hba := DivisorLattice.ext (Nat.dvd_antisymm hab hba)
  sup a b := ⟨Nat.lcm a.val b.val,
    Nat.mem_divisors.mpr ⟨Nat.lcm_dvd a.dvd b.dvd, a.ambient_ne_zero⟩⟩
  le_sup_left a b := Nat.dvd_lcm_left a.val b.val
  le_sup_right a b := Nat.dvd_lcm_right a.val b.val
  sup_le _ _ _ hac hbc := Nat.lcm_dvd hac hbc
  inf a b := ⟨Nat.gcd a.val b.val,
    Nat.mem_divisors.mpr ⟨dvd_trans (Nat.gcd_dvd_left _ _) a.dvd, a.ambient_ne_zero⟩⟩
  inf_le_left a b := Nat.gcd_dvd_left a.val b.val
  inf_le_right a b := Nat.gcd_dvd_right a.val b.val
  le_inf _ _ _ hab hac := Nat.dvd_gcd hab hac

/-- Divisibility characterization of `≤` in `DivisorLattice n`. -/
@[simp]
theorem DivisorLattice.le_iff {n : ℕ} (a b : DivisorLattice n) : a ≤ b ↔ a.val ∣ b.val := by
  rfl

/-- Strict order characterization in `DivisorLattice n`. -/
theorem DivisorLattice.lt_iff {n : ℕ} (a b : DivisorLattice n) :
    a < b ↔ a.val ∣ b.val ∧ a.val ≠ b.val := by
  rw [lt_iff_le_and_ne]
  simp only [DivisorLattice.le_iff, ne_eq, DivisorLattice.ext_iff]

/-- Decidable `≤` relation on `DivisorLattice n`. -/
instance instDecidableLEDivisorLattice (n : ℕ) : DecidableLE (DivisorLattice n) :=
  fun a b ↦ decidable_of_iff (a.val ∣ b.val) (DivisorLattice.le_iff a b).symm

/-- Decidable `<` relation on `DivisorLattice n`. -/
instance instDecidableLTDivisorLattice (n : ℕ) : DecidableLT (DivisorLattice n) :=
  fun a b ↦ decidable_of_iff (a.val ∣ b.val ∧ ¬ b.val ∣ a.val) (by
    change (a.val ∣ b.val ∧ ¬ b.val ∣ a.val) ↔ a ≤ b ∧ ¬ b ≤ a
    simp only [DivisorLattice.le_iff])

/-- Locally finite order instance on `DivisorLattice n`. -/
instance instLocallyFiniteOrderDivisorLattice (n : ℕ) : LocallyFiniteOrder (DivisorLattice n) :=
  Fintype.toLocallyFiniteOrder

/-- Join in `DivisorLattice n` is `Nat.lcm`. -/
@[simp]
theorem DivisorLattice.val_sup {n : ℕ} (a b : DivisorLattice n) :
    (a ⊔ b).val = Nat.lcm a.val b.val := by
  rfl

/-- Meet in `DivisorLattice n` is `Nat.gcd`. -/
@[simp]
theorem DivisorLattice.val_inf {n : ℕ} (a b : DivisorLattice n) :
    (a ⊓ b).val = Nat.gcd a.val b.val := by
  rfl

/-- Bounded order on `DivisorLattice n` for `[NeZero n]`, with `⊥ = 1` and `⊤ = n`. -/
instance instBoundedOrderDivisorLattice (n : ℕ) [NeZero n] :
    BoundedOrder (DivisorLattice n) where
  top := ⟨n, Nat.mem_divisors_self n (NeZero.ne n)⟩
  le_top a := (DivisorLattice.le_iff a _).mpr a.dvd
  bot := ⟨1, Nat.one_mem_divisors.mpr (NeZero.ne n)⟩
  bot_le a := (DivisorLattice.le_iff _ a).mpr (one_dvd a.val)

/-- Bottom element of `DivisorLattice n` has underlying value `1`. -/
@[simp]
theorem DivisorLattice.val_bot (n : ℕ) [NeZero n] : (⊥ : DivisorLattice n).val = 1 := by
  rfl

/-- Top element of `DivisorLattice n` has underlying value `n`. -/
@[simp]
theorem DivisorLattice.val_top (n : ℕ) [NeZero n] : (⊤ : DivisorLattice n).val = n := by
  rfl

/-- Finite supremum in `DivisorLattice n` has underlying value equal to `Finset.lcm`. -/
@[simp]
theorem DivisorLattice.val_finset_sup {ι : Type*} {n : ℕ} [NeZero n]
    (s : Finset ι) (f : ι → DivisorLattice n) :
    (s.sup f).val = s.lcm (fun i ↦ (f i).val) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, DivisorLattice.val_sup, ih, Finset.lcm_insert, lcm_eq_nat_lcm]

/-- For `1 < n`, `⊥ ≠ ⊤` in `DivisorLattice n`. -/
theorem bot_ne_top_divisorLattice {n : ℕ} [NeZero n] (hn : 1 < n) :
    (⊥ : DivisorLattice n) ≠ ⊤ := by
  intro h
  have hv := congrArg DivisorLattice.val h
  simp only [DivisorLattice.val_bot, DivisorLattice.val_top] at hv
  omega

/-- For `1 < n`, `DivisorLattice n` is nontrivial. -/
theorem nontrivial_divisorLattice {n : ℕ} (hn : 1 < n) : Nontrivial (DivisorLattice n) := by
  let _ : NeZero n := ⟨by omega⟩
  exact ⟨⟨⊥, ⊤, bot_ne_top_divisorLattice hn⟩⟩

private lemma primeFactors_prod_of_prime {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert p S hp ih =>
    have hpp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hprod_ne : ∏ q ∈ S, q ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hS' q hq).ne_zero
    rw [Finset.prod_insert hp, Nat.primeFactors_mul hpp.ne_zero hprod_ne, hpp.primeFactors,
      ih hS', Finset.insert_eq]

private lemma mem_of_prime_dvd_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty] at hdvd; exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact ⟨a, Finset.mem_insert_self a s, h⟩
    · obtain ⟨x, hx, hxp⟩ := ih h
      exact ⟨x, Finset.mem_insert_of_mem hx, hxp⟩

private lemma prod_filter_primeFactors_eq_of_squarefree {n : ℕ} (hsq : Squarefree n)
    (hn : n ≠ 0) (d : DivisorLattice n) :
    ∏ p ∈ Finset.univ.filter (fun p : n.primeFactors ↦ p.1 ∣ d.val), (p : ℕ) = d.val := by
  have heq : (Finset.univ.filter fun p : n.primeFactors ↦ p.1 ∣ d.val).map
      (Function.Embedding.subtype _) = d.val.primeFactors := by
    ext p
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, Subtype.exists]
    refine ⟨fun ⟨_, hqn, hqd, rfl⟩ ↦ Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hqn, hqd, d.val_ne_zero⟩, fun hp_mem ↦ ?_⟩
    obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hp_mem
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd.trans d.dvd, hn⟩, hpd, rfl⟩
  calc
    ∏ p ∈ Finset.univ.filter (fun p : n.primeFactors ↦ p.1 ∣ d.val), (p : ℕ)
        = ∏ p ∈ (Finset.univ.filter (fun p : n.primeFactors ↦ p.1 ∣ d.val)).map
            (Function.Embedding.subtype _), p := by rw [Finset.prod_map]; rfl
    _ = ∏ p ∈ d.val.primeFactors, p := by rw [heq]
    _ = d.val := Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd d.dvd)

/-- When `n ≠ 0` is squarefree, `DivisorLattice n` is order-isomorphic to the Boolean lattice
`Finset {p : ℕ // p ∈ n.primeFactors}` (`paper.tex:163`). -/
noncomputable def divisorLatticeOrderIsoFinsetPrimeFactors {n : ℕ} (hsq : Squarefree n)
    (hn : n ≠ 0) : DivisorLattice n ≃o Finset {p : ℕ // p ∈ n.primeFactors} where
  toFun d := Finset.univ.filter fun p ↦ p.1 ∣ d.val
  invFun s := DivisorLattice.mkOfDvd hn (by
    have hsub : s.map (Function.Embedding.subtype _) ⊆ n.primeFactors := by
      intro p hp
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
      exact q.2
    have hdvd := Finset.prod_dvd_prod_of_subset _ _ (fun x ↦ x) hsub
    simpa [Finset.prod_map] using hdvd.trans (Nat.prod_primeFactors_dvd n))
  left_inv d := by
    ext
    exact prod_filter_primeFactors_eq_of_squarefree hsq hn d
  right_inv s := by
    classical
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, DivisorLattice.val_mkOfDvd]
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    refine ⟨fun hdvd ↦ ?_, fun hps ↦ Finset.dvd_prod_of_mem _ hps⟩
    obtain ⟨q, hqs, hqp⟩ := mem_of_prime_dvd_prod hp hdvd
    have hq : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
    have heq : p.1 = q.1 := (Nat.prime_dvd_prime_iff_eq hp hq).mp hqp
    exact Subtype.ext heq ▸ hqs
  map_rel_iff' := by
    intro a b
    refine ⟨fun hsub ↦ ?_, fun hab p hp ↦ ?_⟩
    · rw [DivisorLattice.le_iff, ← prod_filter_primeFactors_eq_of_squarefree hsq hn a,
        ← prod_filter_primeFactors_eq_of_squarefree hsq hn b]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    · change p ∈ Finset.univ.filter (fun q : n.primeFactors ↦ q.1 ∣ a.val) at hp
      change p ∈ Finset.univ.filter (fun q : n.primeFactors ↦ q.1 ∣ b.val)
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ p, hp.2.trans ((DivisorLattice.le_iff a b).mp hab)⟩

@[simp]
theorem divisorLatticeOrderIsoFinsetPrimeFactors_apply {n : ℕ} (hsq : Squarefree n)
    (hn : n ≠ 0) (d : DivisorLattice n) :
    divisorLatticeOrderIsoFinsetPrimeFactors hsq hn d =
      Finset.univ.filter (fun p : n.primeFactors ↦ p.1 ∣ d.val) := by
  rfl

@[simp]
theorem divisorLatticeOrderIsoFinsetPrimeFactors_symm_apply {n : ℕ} (hsq : Squarefree n)
    (hn : n ≠ 0) (s : Finset {p : ℕ // p ∈ n.primeFactors}) :
    ((divisorLatticeOrderIsoFinsetPrimeFactors hsq hn).symm s).val = ∏ p ∈ s, (p : ℕ) := by
  rfl

/-- When `n ≠ 0` is squarefree, `DivisorLattice n` is order-isomorphic to `Finset (Fin (ω n))`
(`paper.tex:163`). -/
noncomputable def divisorLatticeOrderIsoFinsetFin {n : ℕ} (hsq : Squarefree n) (hn : n ≠ 0) :
    DivisorLattice n ≃o Finset (Fin (ω n)) :=
  let e : {p : ℕ // p ∈ n.primeFactors} ≃ Fin (ω n) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors])
  (divisorLatticeOrderIsoFinsetPrimeFactors hsq hn).trans
    { toFun := Finset.map e.toEmbedding
      invFun := Finset.map e.symm.toEmbedding
      left_inv := fun s ↦ by
        ext p
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        refine ⟨?_, fun hp ↦ ⟨e p, ⟨p, hp, rfl⟩, e.symm_apply_apply p⟩⟩
        rintro ⟨b, ⟨a, ha, rfl⟩, hba⟩
        rw [e.symm_apply_apply] at hba
        exact hba ▸ ha
      right_inv := fun s ↦ by
        ext p
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        refine ⟨?_, fun hp ↦ ⟨e.symm p, ⟨p, hp, rfl⟩, e.apply_symm_apply p⟩⟩
        rintro ⟨b, ⟨a, ha, rfl⟩, hba⟩
        rw [e.apply_symm_apply] at hba
        exact hba ▸ ha
      map_rel_iff' := by
        intro s t
        change s.map e.toEmbedding ⊆ t.map e.toEmbedding ↔ s ⊆ t
        exact Finset.map_subset_map }

end DivisorLatticeAPI

/-! ### 2. Join-Irreducibles of `DivisorLattice n` -/

section DivisorJoinIrreds

/-- Join-irreducible elements of `DivisorLattice n` are precisely the prime powers dividing `n`
(`paper.tex:152`). -/
theorem supIrred_divisorLattice_iff {n : ℕ} (d : DivisorLattice n) :
    SupIrred d ↔ IsPrimePow d.val := by
  refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
  · have hd1 : d.val ≠ 1 := by
      intro h1
      apply hd.not_isMin
      intro a _
      rw [DivisorLattice.le_iff, h1]
      exact one_dvd a.val
    by_contra hnot
    let p := d.val.minFac
    have hp : p.Prime := Nat.minFac_prime hd1
    let k := d.val.factorization p
    have hk_pos : 0 < k := hp.factorization_pos_of_dvd d.val_ne_zero (Nat.minFac_dvd d.val)
    let a := p ^ k
    let b := d.val / a
    have ha_dvd : a ∣ d.val := Nat.ordProj_dvd d.val p
    have hb_dvd : b ∣ d.val := Nat.div_dvd_of_dvd ha_dvd
    have hab_mul : a * b = d.val := Nat.mul_div_cancel' ha_dvd
    have hnot_dvd : ¬ p ∣ b := by
      intro hpb
      have hpow_dvd : p ^ (k + 1) ∣ d.val := by
        obtain ⟨m, hm⟩ := hpb
        refine ⟨m, ?_⟩
        rw [← hab_mul, hm, pow_succ]
        ring
      have hle : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization d.val_ne_zero).mp hpow_dvd
      omega
    have hcop : a.Coprime b := (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left k
    have hlcm : Nat.lcm a b = d.val := by rw [hcop.lcm_eq_mul, hab_mul]
    let da : DivisorLattice n := DivisorLattice.mkOfDvd d.ambient_ne_zero (ha_dvd.trans d.dvd)
    let db : DivisorLattice n := DivisorLattice.mkOfDvd d.ambient_ne_zero (hb_dvd.trans d.dvd)
    have hsup : da ⊔ db = d := DivisorLattice.ext hlcm
    rcases hd.2 hsup with hda | hdb
    · have ha_eq : a = d.val := congrArg DivisorLattice.val hda
      exact hnot (ha_eq ▸ hp.isPrimePow.pow hk_pos.ne')
    · have hb_val : b = d.val := congrArg DivisorLattice.val hdb
      have ha1 : a = 1 := by
        have hmul : a * d.val = 1 * d.val := calc
          a * d.val = a * b := by rw [hb_val]
          _ = d.val := hab_mul
          _ = 1 * d.val := (one_mul d.val).symm
        exact mul_right_cancel₀ d.val_ne_zero hmul
      have ha_ge : 1 < a := one_lt_pow₀ hp.one_lt hk_pos.ne'
      omega
  · obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff _).mp hd
    refine ⟨fun hmin ↦ ?_, fun a b hab ↦ ?_⟩
    · let d1 : DivisorLattice n := DivisorLattice.mkOfDvd d.ambient_ne_zero (one_dvd n)
      have hle : d ≤ d1 := hmin ((DivisorLattice.le_iff d1 d).mpr (one_dvd d.val))
      rw [DivisorLattice.le_iff, ← hpk, DivisorLattice.val_mkOfDvd, Nat.dvd_one] at hle
      have hgt : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk.ne'
      omega
    · have ha_dvd : a.val ∣ p ^ k := by
        rw [hpk, ← hab, DivisorLattice.val_sup]
        exact Nat.dvd_lcm_left a.val b.val
      have hb_dvd : b.val ∣ p ^ k := by
        rw [hpk, ← hab, DivisorLattice.val_sup]
        exact Nat.dvd_lcm_right a.val b.val
      obtain ⟨i, _, hai⟩ := (Nat.dvd_prime_pow hp).mp ha_dvd
      obtain ⟨j, _, hbj⟩ := (Nat.dvd_prime_pow hp).mp hb_dvd
      rcases le_total i j with hij | hji
      · right
        apply DivisorLattice.ext
        have hlcm : Nat.lcm (p ^ i) (p ^ j) = p ^ j :=
          Nat.lcm_eq_right (Nat.pow_dvd_pow p hij)
        have hv := congrArg DivisorLattice.val hab
        rw [DivisorLattice.val_sup, hai, hbj, hlcm] at hv
        rw [hbj, hv]
      · left
        apply DivisorLattice.ext
        have hlcm : Nat.lcm (p ^ i) (p ^ j) = p ^ i :=
          Nat.lcm_eq_left (Nat.pow_dvd_pow p hji)
        have hv := congrArg DivisorLattice.val hab
        rw [DivisorLattice.val_sup, hai, hbj, hlcm] at hv
        rw [hai, hv]

/-- Number of join-irreducible elements `≤ d` in `DivisorLattice n` equals `Ω d.val`
(`paper.tex:152`). -/
theorem card_joinIrredsBelow_divisorLattice (n : ℕ) (d : DivisorLattice n) :
    #(joinIrredsBelow (DivisorLattice n) d) = Ω d.val := by
  classical
  have hmaps : ∀ j ∈ joinIrredsBelow (DivisorLattice n) d, j.val.minFac ∈ d.val.primeFactors := by
    intro j hj
    obtain ⟨hj_irr, hj_le⟩ := mem_joinIrredsBelow.mp hj
    have hpp : IsPrimePow j.val := (supIrred_divisorLattice_iff j).mp hj_irr
    obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff _).mp hpp
    have hmin : j.val.minFac = p := by rw [← hpk]; exact hp.pow_minFac hk.ne'
    rw [hmin, Nat.mem_primeFactors]
    refine ⟨hp, dvd_trans ?_ ((DivisorLattice.le_iff j d).mp hj_le), d.val_ne_zero⟩
    rw [← hpk]
    exact dvd_pow_self p hk.ne'
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ p ∈ d.val.primeFactors,
      #{j ∈ joinIrredsBelow (DivisorLattice n) d | j.val.minFac = p} = d.val.factorization p := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    symm
    have hIcc_card : #(Finset.Icc 1 (d.val.factorization p)) = d.val.factorization p := by simp
    rw [← hIcc_card]
    refine Finset.card_bij
      (fun k hk ↦ DivisorLattice.mkOfDvd d.ambient_ne_zero
        (dvd_trans ((hp.pow_dvd_iff_le_factorization d.val_ne_zero).mpr
          (Finset.mem_Icc.mp hk).2) d.dvd)) ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk1, hkle⟩ := Finset.mem_Icc.mp hk
      have hk_pos : 0 < k := hk1
      simp only [Finset.mem_filter, mem_joinIrredsBelow, supIrred_divisorLattice_iff,
        DivisorLattice.le_iff, DivisorLattice.val_mkOfDvd]
      refine ⟨⟨hp.isPrimePow.pow hk_pos.ne',
        (hp.pow_dvd_iff_le_factorization d.val_ne_zero).mpr hkle⟩, hp.pow_minFac hk_pos.ne'⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have hv := congrArg DivisorLattice.val heq
      simp only [DivisorLattice.val_mkOfDvd] at hv
      exact Nat.pow_right_injective hp.one_lt hv
    · intro j hj
      simp only [Finset.mem_filter, mem_joinIrredsBelow, supIrred_divisorLattice_iff] at hj
      obtain ⟨⟨hj_pp, hj_le⟩, hj_min⟩ := hj
      have hj_dvd : j.val ∣ d.val := (DivisorLattice.le_iff j d).mp hj_le
      refine ⟨j.val.factorization p, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · have hpj : p ∣ j.val := by rw [← hj_min]; exact Nat.minFac_dvd j.val
        exact hp.factorization_pos_of_dvd j.val_ne_zero hpj
      · exact (Nat.factorization_le_iff_dvd j.val_ne_zero d.val_ne_zero).mpr hj_dvd p
      · ext
        simp only [DivisorLattice.val_mkOfDvd]
        rw [← hj_min]
        exact hj_pp.minFac_pow_factorization_eq
  rw [Finset.sum_congr rfl hfib, ArithmeticFunction.cardFactors_eq_sum_factorization]
  rfl

/-- Total number of join-irreducible elements in `DivisorLattice n` equals `Ω n`
(`paper.tex:152`). -/
theorem card_joinIrreds_divisorLattice (n : ℕ) :
    #(joinIrreds (DivisorLattice n)) = Ω n := by
  by_cases hn : n = 0
  · subst hn
    have hemp : joinIrreds (DivisorLattice 0) = ∅ := by
      ext d
      exact (d.ambient_ne_zero rfl).elim
    rw [hemp, Finset.card_empty, ArithmeticFunction.cardFactors_zero]
  · let _ : NeZero n := ⟨hn⟩
    rw [← joinIrredsBelow_top (DivisorLattice n), card_joinIrredsBelow_divisorLattice,
      DivisorLattice.val_top]

/-- Ratio `[J : J_d] = Ω n / Ω d.val` in `DivisorLattice n`. -/
theorem indexJoinIrreds_divisorLattice {n : ℕ} (d : DivisorLattice n) :
    indexJoinIrreds (DivisorLattice n) d = (Ω n : ℚ) / (Ω d.val : ℚ) := by
  rw [indexJoinIrreds_def, card_joinIrreds_divisorLattice, card_joinIrredsBelow_divisorLattice]

end DivisorJoinIrreds

/-! ### 3. Möbius Numbers of `DivisorLattice n` -/

section DivisorMoebius

/-- Order isomorphism between `DivisorLattice n` (`[NeZero n]`) and the lower ray
`Set.Iic n.factorization` in `ℕ →₀ ℕ`. -/
def divisorLatticeOrderIsoIicFactorization (n : ℕ) [NeZero n] :
    DivisorLattice n ≃o Set.Iic n.factorization where
  toFun d := ⟨d.val.factorization,
    (Nat.factorization_le_iff_dvd d.val_ne_zero (NeZero.ne n)).2 d.dvd⟩
  invFun f := DivisorLattice.mkOfDvd (NeZero.ne n) (Nat.prod_pow_dvd_of_le_factorization f.2)
  left_inv d := by
    ext
    exact Nat.prod_factorization_pow_eq_self d.val_ne_zero
  right_inv f := by
    ext p
    exact DFunLike.congr_fun (Nat.factorization_prod_pow_eq_self_of_le_factorization f.2) p
  map_rel_iff' := by
    intro a b
    exact Nat.factorization_le_iff_dvd a.val_ne_zero b.val_ne_zero

@[simp]
theorem divisorLatticeOrderIsoIicFactorization_apply (n : ℕ) [NeZero n]
    (d : DivisorLattice n) :
    (divisorLatticeOrderIsoIicFactorization n d).1 = d.val.factorization := by
  rfl

@[simp]
theorem divisorLatticeOrderIsoIicFactorization_symm_apply (n : ℕ) [NeZero n]
    (f : Set.Iic n.factorization) :
    ((divisorLatticeOrderIsoIicFactorization n).symm f).val = f.1.prod (· ^ ·) := by
  rfl

/-- General interval Möbius value in `DivisorLattice n`: `μ(a, b) = μ_arith(b / a)` when
`a ≤ b` and `0` otherwise. -/
theorem mu_divisorLattice {n : ℕ} (a b : DivisorLattice n) :
    IncidenceAlgebra.mu ℤ a b =
      if a ≤ b then ArithmeticFunction.moebius (b.val / a.val) else 0 := by
  classical
  let _ : NeZero n := ⟨a.ambient_ne_zero⟩
  let e := divisorLatticeOrderIsoIicFactorization n
  have hm := OrderIso.mu_map (𝕜 := ℤ) e a b
  rw [← hm, IncidenceAlgebra.mu_subtype_Iic]
  simpa [e, DivisorLattice.le_iff] using
    IncidenceAlgebra.mu_factorization_eq_moebius a.val_ne_zero b.val_ne_zero

/-- Proposition (`paper.tex:154–156`): in `DivisorLattice n`, `μ(d, ⊤) = μ_arith(n / d)`. -/
theorem mu_divisorLattice_top {n : ℕ} [NeZero n] (d : DivisorLattice n) :
    IncidenceAlgebra.mu ℤ d (⊤ : DivisorLattice n) = ArithmeticFunction.moebius (n / d.val) := by
  rw [mu_divisorLattice, ite_eq_left le_top, DivisorLattice.val_top]

/-- Remark (`paper.tex:158`): `μ(d, ⊤) ≠ 0` in `DivisorLattice n` iff `n / d` is squarefree. -/
theorem mu_divisorLattice_top_ne_zero_iff {n : ℕ} [NeZero n] (d : DivisorLattice n) :
    IncidenceAlgebra.mu ℤ d (⊤ : DivisorLattice n) ≠ 0 ↔ Squarefree (n / d.val) := by
  rw [mu_divisorLattice_top, ArithmeticFunction.moebius_ne_zero_iff_squarefree]

private lemma cardFactors_eq_add_div {n : ℕ} (d : DivisorLattice n) :
    Ω n = Ω (n / d.val) + Ω d.val := by
  have hq0 : n / d.val ≠ 0 := (Nat.div_pos d.val_le d.val_pos).ne'
  conv_lhs => rw [← Nat.div_mul_cancel d.dvd]
  exact ArithmeticFunction.cardFactors_mul hq0 d.val_ne_zero

/-- Remark (`paper.tex:158`): when `n / d` is squarefree, `μ(d, ⊤) = (-1)^(Ω n - Ω d)`. -/
theorem mu_divisorLattice_top_of_squarefree {n : ℕ} [NeZero n] {d : DivisorLattice n}
    (hsq : Squarefree (n / d.val)) :
    IncidenceAlgebra.mu ℤ d (⊤ : DivisorLattice n) = (-1 : ℤ) ^ (Ω n - Ω d.val) := by
  rw [mu_divisorLattice_top, ArithmeticFunction.moebius_apply_of_squarefree hsq]
  have homega := cardFactors_eq_add_div d
  rw [show Ω (n / d.val) = Ω n - Ω d.val by omega]

/-- Remark (`paper.tex:158`): if `n / d` is squarefree, then `Ω n - ω n ≤ Ω d`. -/
theorem cardFactors_ge_sub_cardDistinctFactors_of_squarefree_div {n : ℕ} [NeZero n]
    {d : DivisorLattice n} (hsq : Squarefree (n / d.val)) :
    Ω n - ω n ≤ Ω d.val := by
  have hq0 : n / d.val ≠ 0 := (Nat.div_pos d.val_le d.val_pos).ne'
  have homega := cardFactors_eq_add_div d
  have hsq_eq : ω (n / d.val) = Ω (n / d.val) :=
    (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hq0).mpr hsq
  have hsub : (n / d.val).primeFactors ⊆ n.primeFactors :=
    Nat.primeFactors_mono (Nat.div_dvd_of_dvd d.dvd) (NeZero.ne n)
  have hle_omega : ω (n / d.val) ≤ ω n := by
    simp only [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
    exact Finset.card_le_card hsub
  omega

end DivisorMoebius

/-! ### 4. Closed Formulas for `P(𝒪_n, s)` and `P(ℬ_r, s)` (Eqs. (6) and (7)) -/

section DivisorProbZeta

private lemma cardFactors_prod_of_prime {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Ω (∏ p ∈ S, p) = #S := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert p S hp ih =>
    have hpp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hprod_ne : ∏ q ∈ S, q ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hS' q hq).ne_zero
    rw [Finset.prod_insert hp, ArithmeticFunction.cardFactors_mul hpp.ne_zero hprod_ne,
      ArithmeticFunction.cardFactors_apply_prime hpp, ih hS', Finset.card_insert_of_notMem hp]
    omega

/-- Combinatorial fiber count (`paper.tex:161`): for `k ≤ Ω n`, there are precisely
`(ω n).choose (Ω n - k)` divisors `d` of `n` such that `n / d` is squarefree and `Ω d = k`
(both sides vanish when `k < Ω n - ω n`). -/
theorem card_filter_squarefree_div_and_cardFactors_eq {n : ℕ} [NeZero n] {k : ℕ}
    (hk_hi : k ≤ Ω n) :
    #((Finset.univ : Finset (DivisorLattice n)).filter
        fun d ↦ Squarefree (n / d.val) ∧ Ω d.val = k) =
      (ω n).choose (Ω n - k) := by
  classical
  let T : Finset (Finset ℕ) := n.primeFactors.powersetCard (Ω n - k)
  let j : Finset ℕ → DivisorLattice n := fun S ↦
    if h : S ⊆ n.primeFactors then
      DivisorLattice.mkOfDvd (NeZero.ne n)
        (Nat.div_dvd_of_dvd
          ((Finset.prod_dvd_prod_of_subset S n.primeFactors (fun x ↦ x) h).trans
            (Nat.prod_primeFactors_dvd n)))
    else ⊤
  have hT_card : #T = (ω n).choose (Ω n - k) := by
    simp [T, Finset.card_powersetCard, ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  rw [← hT_card]
  refine Finset.card_nbij' (fun d ↦ (n / d.val).primeFactors) j ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨_, hsq, hΩd⟩ := Finset.mem_filter.mp hd
    have hq0 : n / d.val ≠ 0 := (Nat.div_pos d.val_le d.val_pos).ne'
    have hsub : (n / d.val).primeFactors ⊆ n.primeFactors :=
      Nat.primeFactors_mono (Nat.div_dvd_of_dvd d.dvd) (NeZero.ne n)
    have hcard : #(n / d.val).primeFactors = Ω n - k := by
      have homega := cardFactors_eq_add_div d
      rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
        (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hq0).mpr hsq]
      omega
    exact Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩
  · intro S hS
    obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp hS
    have hj_eq : (j S).val = n / ∏ p ∈ S, p := by
      simp only [j, dite_eq_left hS_sub, DivisorLattice.val_mkOfDvd]
    have hq_dvd : ∏ p ∈ S, p ∣ n :=
      (Finset.prod_dvd_prod_of_subset S n.primeFactors (fun x ↦ x) hS_sub).trans
        (Nat.prod_primeFactors_dvd n)
    have hdiv_eq : n / (j S).val = ∏ p ∈ S, p := by
      rw [hj_eq, Nat.div_div_self hq_dvd (NeZero.ne n)]
    have hsq_q : Squarefree (n / (j S).val) := by
      rw [hdiv_eq]
      exact (Nat.squarefree_prod_primeFactors n).squarefree_of_dvd
        (Finset.prod_dvd_prod_of_subset S n.primeFactors (fun x ↦ x) hS_sub)
    have hΩ_q : Ω (∏ p ∈ S, p) = #S :=
      cardFactors_prod_of_prime fun p hp ↦ Nat.prime_of_mem_primeFactors (hS_sub hp)
    have homega := cardFactors_eq_add_div (j S)
    have hΩ_j : Ω (j S).val = k := by
      rw [hdiv_eq, hΩ_q, hS_card] at homega
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq_q, hΩ_j⟩
  · intro d hd
    obtain ⟨_, hsq, _⟩ := Finset.mem_filter.mp hd
    have hsub : (n / d.val).primeFactors ⊆ n.primeFactors :=
      Nat.primeFactors_mono (Nat.div_dvd_of_dvd d.dvd) (NeZero.ne n)
    ext
    change (j ((n / d.val).primeFactors)).val = d.val
    simp only [j, dite_eq_left hsub, DivisorLattice.val_mkOfDvd]
    rw [Nat.prod_primeFactors_of_squarefree hsq, Nat.div_div_self d.dvd (NeZero.ne n)]
  · intro S hS
    obtain ⟨hS_sub, _⟩ := Finset.mem_powersetCard.mp hS
    have hj_eq : (j S).val = n / ∏ p ∈ S, p := by
      simp only [j, dite_eq_left hS_sub, DivisorLattice.val_mkOfDvd]
    have hq_dvd : ∏ p ∈ S, p ∣ n :=
      (Finset.prod_dvd_prod_of_subset S n.primeFactors (fun x ↦ x) hS_sub).trans
        (Nat.prod_primeFactors_dvd n)
    change (n / (j S).val).primeFactors = S
    rw [hj_eq, Nat.div_div_self hq_dvd (NeZero.ne n)]
    exact primeFactors_prod_of_prime fun p hp ↦ Nat.prime_of_mem_primeFactors (hS_sub hp)

private lemma neg_one_pow_sub_eq {a b : ℕ} (hba : b ≤ a) :
    (-1 : ℂ) ^ (a - b) = (-1 : ℂ) ^ a * (-1 : ℂ) ^ b := by
  have h1 : (-1 : ℂ) ^ a = (-1 : ℂ) ^ (a - b) * (-1 : ℂ) ^ b := by
    rw [← pow_add, Nat.sub_add_cancel hba]
  calc
    (-1 : ℂ) ^ (a - b) = (-1 : ℂ) ^ (a - b) * ((-1 : ℂ) ^ b * (-1 : ℂ) ^ b) := by
      rw [← mul_pow]; norm_num
    _ = ((-1 : ℂ) ^ (a - b) * (-1 : ℂ) ^ b) * (-1 : ℂ) ^ b := by ring
    _ = (-1 : ℂ) ^ a * (-1 : ℂ) ^ b := by rw [h1]

private lemma index_nat_div_cpow_neg (a b : ℕ) (s : ℂ) :
    (((a : ℚ) / (b : ℚ) : ℚ) : ℂ) ^ (-s) = (b : ℂ) ^ s / (a : ℂ) ^ s := by
  have hcast : (((a : ℚ) / (b : ℚ) : ℚ) : ℂ) = ((a : ℝ) : ℂ) / ((b : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.cpow_neg, Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg a)
    (Nat.cast_nonneg b) s, inv_div]
  simp only [Complex.ofReal_natCast]

/-- Eq. (6) (`paper.tex:160–161`): closed formula for `probZeta (DivisorLattice n) s` valid
unconditionally for all `[NeZero n]` and `s : ℂ`. -/
theorem probZeta_divisorLattice {n : ℕ} [NeZero n] (s : ℂ) :
    probZeta (DivisorLattice n) s =
      ((-1 : ℂ) ^ Ω n / (Ω n : ℂ) ^ s) *
        ∑ k ∈ Finset.Icc (max 1 (Ω n - ω n)) (Ω n),
          (-1 : ℂ) ^ k * ((ω n).choose (Ω n - k) : ℂ) * (k : ℂ) ^ s := by
  have hsum_filter :
      probZeta (DivisorLattice n) s =
        ∑ d ∈ (Finset.univ : Finset (DivisorLattice n)).filter
            (fun d ↦ Squarefree (n / d.val) ∧ 1 ≤ Ω d.val),
          (-1 : ℂ) ^ (Ω n - Ω d.val) * ((Ω d.val : ℂ) ^ s / (Ω n : ℂ) ^ s) := by
    rw [probZeta_def]
    have hsum_ite :
        ∑ d ∈ Finset.univ.erase (⊥ : DivisorLattice n),
            (IncidenceAlgebra.mu ℤ d ⊤ : ℂ) *
              (indexJoinIrreds (DivisorLattice n) d : ℂ) ^ (-s) =
          ∑ d ∈ Finset.univ.erase (⊥ : DivisorLattice n),
            if Squarefree (n / d.val) then
              (-1 : ℂ) ^ (Ω n - Ω d.val) * ((Ω d.val : ℂ) ^ s / (Ω n : ℂ) ^ s)
            else 0 := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hsq : Squarefree (n / d.val)
      · simp only [hsq, ↓reduceIte]
        rw [mu_divisorLattice_top_of_squarefree hsq, indexJoinIrreds_divisorLattice,
          index_nat_div_cpow_neg]
        norm_cast
      · have h0 : IncidenceAlgebra.mu ℤ d (⊤ : DivisorLattice n) = 0 :=
          not_ne_iff.mp ((mu_divisorLattice_top_ne_zero_iff d).not.mpr hsq)
        simp [hsq, h0]
    have heq_set : (Finset.univ.erase (⊥ : DivisorLattice n)).filter
          (fun d ↦ Squarefree (n / d.val)) =
        (Finset.univ : Finset (DivisorLattice n)).filter
          (fun d ↦ Squarefree (n / d.val) ∧ 1 ≤ Ω d.val) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, true_and,
        DivisorLattice.ext_iff, DivisorLattice.val_bot]
      have hd1 : ¬ d.val = 1 ↔ 1 < d.val := by
        have hp := d.val_pos
        omega
      rw [hd1, ← ArithmeticFunction.cardFactors_pos_iff_one_lt, Nat.pos_iff_ne_zero]
      exact ⟨fun ⟨hne, hsq⟩ ↦ ⟨hsq, by omega⟩, fun ⟨hsq, hge⟩ ↦ ⟨by omega, hsq⟩⟩
    rw [hsum_ite, ← Finset.sum_filter, heq_set]
  rw [hsum_filter]
  let S_good : Finset (DivisorLattice n) :=
    Finset.univ.filter fun d ↦ Squarefree (n / d.val) ∧ 1 ≤ Ω d.val
  have hmaps : ∀ d ∈ S_good, Ω d.val ∈ Finset.Icc (max 1 (Ω n - ω n)) (Ω n) := by
    intro d hd
    obtain ⟨_, hsq, h1⟩ := Finset.mem_filter.mp hd
    have hlo := cardFactors_ge_sub_cardDistinctFactors_of_squarefree_div hsq
    have hhi : Ω d.val ≤ Ω n := by
      have homega := cardFactors_eq_add_div d
      omega
    exact Finset.mem_Icc.mpr ⟨max_le h1 hlo, hhi⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ k ∈ Finset.Icc (max 1 (Ω n - ω n)) (Ω n),
      (∑ d ∈ S_good with Ω d.val = k,
          (-1 : ℂ) ^ (Ω n - Ω d.val) * ((Ω d.val : ℂ) ^ s / (Ω n : ℂ) ^ s)) =
        ((-1 : ℂ) ^ Ω n / (Ω n : ℂ) ^ s) *
          ((-1 : ℂ) ^ k * ((ω n).choose (Ω n - k) : ℂ) * (k : ℂ) ^ s) := by
    intro k hk
    obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Icc.mp hk
    have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk_lo
    have hconst : ∑ d ∈ S_good with Ω d.val = k,
          (-1 : ℂ) ^ (Ω n - Ω d.val) * ((Ω d.val : ℂ) ^ s / (Ω n : ℂ) ^ s) =
        ∑ _ ∈ S_good.filter (fun d ↦ Ω d.val = k),
          (-1 : ℂ) ^ (Ω n - k) * ((k : ℂ) ^ s / (Ω n : ℂ) ^ s) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdk := (Finset.mem_filter.mp hd).2
      rw [hdk]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    have hset : S_good.filter (fun d ↦ Ω d.val = k) =
        Finset.univ.filter (fun d : DivisorLattice n ↦ Squarefree (n / d.val) ∧ Ω d.val = k) := by
      ext d
      simp only [S_good, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨hsq, _⟩, hdk⟩ ↦ ⟨hsq, hdk⟩, fun ⟨hsq, hdk⟩ ↦ ⟨⟨hsq, hdk ▸ hk1⟩, hdk⟩⟩
    rw [hset, card_filter_squarefree_div_and_cardFactors_eq hk_hi, neg_one_pow_sub_eq hk_hi]
    ring
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]

/-- Eq. (6) with lower index `Ω n - ω n` for all `s ≠ 0` (`paper.tex:160–161`). -/
theorem probZeta_divisorLattice_of_ne_zero {n : ℕ} [NeZero n] {s : ℂ} (hs : s ≠ 0) :
    probZeta (DivisorLattice n) s =
      ((-1 : ℂ) ^ Ω n / (Ω n : ℂ) ^ s) *
        ∑ k ∈ Finset.Icc (Ω n - ω n) (Ω n),
          (-1 : ℂ) ^ k * ((ω n).choose (Ω n - k) : ℂ) * (k : ℂ) ^ s := by
  rw [probZeta_divisorLattice s]
  congr 1
  by_cases h0 : Ω n - ω n = 0
  · have hmax : max 1 (Ω n - ω n) = 1 := by omega
    have hIcc : Finset.Icc (Ω n - ω n) (Ω n) =
        insert 0 (Finset.Icc (max 1 (Ω n - ω n)) (Ω n)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp [hmax])]
    simp [Complex.zero_cpow hs]
  · have hmax : max 1 (Ω n - ω n) = Ω n - ω n := by omega
    rw [hmax]

/-- Eq. (6) with lower index `Ω n - ω n` unconditionally in `s` when `n` is not squarefree
(`paper.tex:160–161`). -/
theorem probZeta_divisorLattice_of_not_squarefree {n : ℕ} [NeZero n] (hnsq : ¬ Squarefree n)
    (s : ℂ) :
    probZeta (DivisorLattice n) s =
      ((-1 : ℂ) ^ Ω n / (Ω n : ℂ) ^ s) *
        ∑ k ∈ Finset.Icc (Ω n - ω n) (Ω n),
          (-1 : ℂ) ^ k * ((ω n).choose (Ω n - k) : ℂ) * (k : ℂ) ^ s := by
  have hne : ω n ≠ Ω n :=
    (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree
      (NeZero.ne n)).not.mpr hnsq
  have hle : ω n ≤ Ω n := by
    rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
      ArithmeticFunction.cardFactors_eq_sum_factorization, Finset.card_eq_sum_ones]
    change ∑ _ ∈ n.primeFactors, 1 ≤ ∑ p ∈ n.primeFactors, n.factorization p
    refine Finset.sum_le_sum fun p hp ↦ ?_
    exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd (NeZero.ne n)
      (Nat.dvd_of_mem_primeFactors hp)
  have hmax : max 1 (Ω n - ω n) = Ω n - ω n := by omega
  rw [probZeta_divisorLattice s, hmax]

private lemma supIrred_finset_iff {α : Type*} [DecidableEq α] {A : Finset α} :
    SupIrred A ↔ ∃ a : α, A = {a} := by
  refine ⟨fun hA ↦ ?_, ?_⟩
  · have hAne : A.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hA.ne_bot hemp
    by_cases hcard : A.card ≤ 1
    · have h1 : A.card = 1 := le_antisymm hcard hAne.card_pos
      exact Finset.card_eq_one.mp h1
    · exfalso
      obtain ⟨a, ha⟩ := hAne
      have hsup : ({a} : Finset α) ⊔ A.erase a = A := by
        change insert a (A.erase a) = A
        exact Finset.insert_erase ha
      rcases hA.2 hsup with hsing | her
      · have : ({a} : Finset α).card = A.card := congrArg Finset.card hsing
        rw [Finset.card_singleton] at this
        omega
      · have ha_mem : a ∈ A.erase a := her.symm ▸ ha
        exact Finset.notMem_erase a A ha_mem
  · rintro ⟨a, rfl⟩
    exact (Finset.isAtom_singleton a).supIrred

/-- Number of join-irreducible elements `≤ A` in `Finset (Fin r)` equals `#A`. -/
theorem card_joinIrredsBelow_finset (r : ℕ) (A : Finset (Fin r)) :
    #(joinIrredsBelow (Finset (Fin r)) A) = #A := by
  symm
  refine Finset.card_bij (fun a _ ↦ ({a} : Finset (Fin r))) ?_ ?_ ?_
  · intro a ha
    exact mem_joinIrredsBelow.mpr ⟨(Finset.isAtom_singleton a).supIrred,
      Finset.singleton_subset_iff.mpr ha⟩
  · intro a₁ _ a₂ _ h
    exact Finset.singleton_injective h
  · intro B hB
    obtain ⟨hB_irr, hB_le⟩ := mem_joinIrredsBelow.mp hB
    obtain ⟨a, rfl⟩ := supIrred_finset_iff.mp hB_irr
    exact ⟨a, Finset.singleton_subset_iff.mp hB_le, rfl⟩

/-- Total number of join-irreducible elements in `Finset (Fin r)` equals `r`. -/
theorem card_joinIrreds_finset (r : ℕ) : #(joinIrreds (Finset (Fin r))) = r := by
  rw [← joinIrredsBelow_top (Finset (Fin r)), card_joinIrredsBelow_finset]
  simp

/-- Ratio `[J : J_A] = r / #A` in `Finset (Fin r)`. -/
theorem indexJoinIrreds_finset (r : ℕ) (A : Finset (Fin r)) :
    indexJoinIrreds (Finset (Fin r)) A = (r : ℚ) / (#A : ℚ) := by
  rw [indexJoinIrreds_def, card_joinIrreds_finset, card_joinIrredsBelow_finset]

private lemma mu_finset_top (r : ℕ) (A : Finset (Fin r)) :
    IncidenceAlgebra.mu ℤ A (⊤ : Finset (Fin r)) = (-1 : ℤ) ^ (r - #A) := by
  apply Int.cast_injective (α := ℚ)
  rw [IncidenceAlgebra.intCast_mu, ← IncidenceAlgebra.eval_neg_one_zetaPowerPoly,
    Finset.top_eq_univ, IncidenceAlgebra.zetaPowerPoly_finset_of_subset (Finset.subset_univ A)]
  have hcard : #(Finset.univ \ A) = r - #A := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
  simp [hcard]

/-- Eq. (7) (`paper.tex:163`): closed formula for the probabilistic zeta function of the Boolean
lattice `Finset (Fin r)` (for all `r : ℕ` and `s : ℂ`). -/
theorem probZeta_finset {r : ℕ} (s : ℂ) :
    probZeta (Finset (Fin r)) s =
      ((-1 : ℂ) ^ r / (r : ℂ) ^ s) *
        ∑ k ∈ Finset.Icc 1 r, (-1 : ℂ) ^ k * (r.choose k : ℂ) * (k : ℂ) ^ s := by
  rw [probZeta_def]
  have hmaps : ∀ A ∈ Finset.univ.erase (∅ : Finset (Fin r)), #A ∈ Finset.Icc 1 r := by
    intro A hA
    have hne : A ≠ ∅ := (Finset.mem_erase.mp hA).1
    have hpos : 0 < #A := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    exact Finset.mem_Icc.mpr ⟨hpos, (Finset.card_le_univ A).trans_eq (Fintype.card_fin r)⟩
  change ∑ A ∈ Finset.univ.erase (∅ : Finset (Fin r)),
      (IncidenceAlgebra.mu ℤ A ⊤ : ℂ) * (indexJoinIrreds (Finset (Fin r)) A : ℂ) ^ (-s) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ k ∈ Finset.Icc 1 r,
      (∑ A ∈ (Finset.univ.erase (∅ : Finset (Fin r))).filter (fun A ↦ #A = k),
          (IncidenceAlgebra.mu ℤ A ⊤ : ℂ) * (indexJoinIrreds (Finset (Fin r)) A : ℂ) ^ (-s)) =
        ((-1 : ℂ) ^ r / (r : ℂ) ^ s) * ((-1 : ℂ) ^ k * (r.choose k : ℂ) * (k : ℂ) ^ s) := by
    intro k hk
    obtain ⟨hk1, hkr⟩ := Finset.mem_Icc.mp hk
    have hconst : ∑ A ∈ (Finset.univ.erase (∅ : Finset (Fin r))).filter (fun A ↦ #A = k),
          (IncidenceAlgebra.mu ℤ A ⊤ : ℂ) * (indexJoinIrreds (Finset (Fin r)) A : ℂ) ^ (-s) =
        ∑ _ ∈ (Finset.univ.erase (∅ : Finset (Fin r))).filter (fun A ↦ #A = k),
          (-1 : ℂ) ^ (r - k) * ((k : ℂ) ^ s / (r : ℂ) ^ s) := by
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hAk : #A = k := (Finset.mem_filter.mp hA).2
      rw [mu_finset_top, indexJoinIrreds_finset, hAk, index_nat_div_cpow_neg]
      norm_cast
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    have hset : (Finset.univ.erase (∅ : Finset (Fin r))).filter (fun A ↦ #A = k) =
        (Finset.univ : Finset (Fin r)).powersetCard k := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨And.right, fun hAk ↦ ⟨fun hemp ↦ ?_, hAk⟩⟩
      subst hemp
      simp only [Finset.card_empty] at hAk
      omega
    rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      neg_one_pow_sub_eq hkr]
    ring
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]

/-- Eq. (7) (`paper.tex:163`): when `n` is squarefree (`[NeZero n]`),
`probZeta (DivisorLattice n) s` agrees with `probZeta (Finset (Fin (ω n))) s`. -/
theorem probZeta_divisorLattice_of_squarefree {n : ℕ} [NeZero n] (hsq : Squarefree n)
    (s : ℂ) :
    probZeta (DivisorLattice n) s = probZeta (Finset (Fin (ω n))) s :=
  OrderIso.probZeta_eq (divisorLatticeOrderIsoFinsetFin hsq (NeZero.ne n)) s

/-- Explicit alternating sum form of Eq. (7) (`paper.tex:163`) for squarefree `[NeZero n]`. -/
theorem probZeta_divisorLattice_of_squarefree_eq {n : ℕ} [NeZero n] (hsq : Squarefree n)
    (s : ℂ) :
    probZeta (DivisorLattice n) s =
      ((-1 : ℂ) ^ ω n / (ω n : ℂ) ^ s) *
        ∑ k ∈ Finset.Icc 1 (ω n), (-1 : ℂ) ^ k * ((ω n).choose k : ℂ) * (k : ℂ) ^ s := by
  rw [probZeta_divisorLattice_of_squarefree hsq s, probZeta_finset s]

end DivisorProbZeta

/-! ### 5. Stirling Numbers of the Second Kind and Generalized Stirling Counts -/

section StirlingInterpretation

private lemma genUpToCount_eq_filter (L : Type*) [Lattice L] [OrderBot L] [Fintype L]
    [DecidableEq L] (x : L) (s : ℕ) :
    genUpToCount L x s =
      #((Fintype.piFinset fun _ : Fin s ↦ joinIrredsBelow L x).filter fun f ↦
        Finset.univ.sup f = x) := by
  rw [genUpToCount_def, Finset.filter_congr_decidable]

/-- Combinatorial characterization (`paper.tex:165`): `genUpToCount (Finset (Fin r)) ⊤ s` equals
the number of surjective functions `Fin s → Fin r`. -/
theorem genUpToCount_finset_top_eq_card_surjective (r s : ℕ) :
    genUpToCount (Finset (Fin r)) ⊤ s = #{f : Fin s → Fin r | Function.Surjective f} := by
  rw [genUpToCount_eq_filter]
  symm
  refine Finset.card_bij (fun (g : Fin s → Fin r) _ i ↦ ({g i} : Finset (Fin r))) ?_ ?_ ?_
  · intro g hg
    have hsurj : Function.Surjective g := (Finset.mem_filter.mp hg).2
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩
    · rw [joinIrredsBelow_top]
      exact mem_joinIrreds.mpr (Finset.isAtom_singleton (g i)).supIrred
    · ext x
      simp only [Finset.mem_sup, Finset.mem_univ, Finset.mem_singleton, true_and,
        Finset.top_eq_univ, iff_true]
      obtain ⟨i, rfl⟩ := hsurj x
      exact ⟨i, rfl⟩
  · intro g₁ _ g₂ _ h
    funext i
    exact Finset.singleton_injective (congrFun h i)
  · intro f hf
    obtain ⟨hf_pi, hf_sup⟩ := Finset.mem_filter.mp hf
    have hf_mem : ∀ i : Fin s, ∃ a : Fin r, f i = {a} := by
      intro i
      have hi := Fintype.mem_piFinset.mp hf_pi i
      rw [joinIrredsBelow_top, mem_joinIrreds] at hi
      exact supIrred_finset_iff.mp hi
    choose g hg using hf_mem
    refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, fun x ↦ ?_⟩, funext fun i ↦ (hg i).symm⟩
    have hx : x ∈ (Finset.univ.sup f : Finset (Fin r)) := by
      rw [hf_sup]
      exact Finset.mem_univ x
    obtain ⟨i, _, hxi⟩ := Finset.mem_sup.mp hx
    rw [hg i, Finset.mem_singleton] at hxi
    exact ⟨i, hxi.symm⟩

/-- Combinatorial Stirling count (`paper.tex:165`):
`genUpToCount (Finset (Fin r)) ⊤ s = r! * S(s, r)`. -/
theorem genUpToCount_finset_top_eq_stirling (r s : ℕ) :
    genUpToCount (Finset (Fin r)) ⊤ s = r.factorial * Nat.stirlingSecond s r := by
  rw [genUpToCount_finset_top_eq_card_surjective, Finset.card_filter_surjective,
    Fintype.card_fin, Fintype.card_fin]

/-- Corollary (`paper.tex:167–169`): for `1 ≤ r` and `1 ≤ s`,
`P(ℬ_r, ⊤, s) = (r! / r^s) * S(s, r)`. -/
theorem probGenUpTo_finset_eq_stirling {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    probGenUpTo (Finset (Fin r)) ⊤ s =
      ((r.factorial * Nat.stirlingSecond s r : ℕ) : ℚ) / (r : ℚ) ^ s := by
  let _ : Nontrivial (Finset (Fin r)) :=
    ⟨⟨⊥, ⊤, fun h ↦ by
      have hm : (⟨0, hr⟩ : Fin r) ∈ (⊥ : Finset (Fin r)) :=
        h ▸ (Finset.mem_univ _ : (⟨0, hr⟩ : Fin r) ∈ (⊤ : Finset (Fin r)))
      exact Finset.notMem_empty _ hm⟩⟩
  apply Rat.cast_injective (α := ℂ)
  rw [probGenUpTo_top_eq_probZeta (Finset (Fin r)) hs, probZeta_finset (s : ℂ)]
  have hst := congrArg (Int.cast (R := ℂ)) (Nat.factorial_mul_stirlingSecond_eq_alternating_sum s r)
  have hIcc : Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert (by simp)] at hst
  have h0 : (-1 : ℤ) ^ (r - 0) * (r.choose 0 : ℤ) * ((0 : ℕ) : ℤ) ^ s = 0 := by
    simp [zero_pow (by omega : s ≠ 0)]
  rw [h0, zero_add] at hst
  push_cast at hst ⊢
  rw [Complex.cpow_natCast, Finset.mul_sum]
  calc
    ∑ k ∈ Finset.Icc 1 r, ((-1 : ℂ) ^ r / (r : ℂ) ^ s) *
        ((-1 : ℂ) ^ k * (r.choose k : ℂ) * (k : ℂ) ^ (s : ℂ))
        = (∑ k ∈ Finset.Icc 1 r,
            (-1 : ℂ) ^ (r - k) * (r.choose k : ℂ) * (k : ℂ) ^ s) / (r : ℂ) ^ s := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k ≤ r := (Finset.mem_Icc.mp hk).2
      rw [Complex.cpow_natCast, neg_one_pow_sub_eq hkr]
      ring
    _ = ((r.factorial : ℂ) * (Nat.stirlingSecond s r : ℂ)) / (r : ℂ) ^ s := by
      rw [← hst]

/-- The `ω n`-element subset of maximal prime powers `p ^ (n.factorization p)`
(`p ∈ n.primeFactors`) in `joinIrreds (DivisorLattice n)`. -/
noncomputable def maximalPrimePowers (n : ℕ) : Finset (DivisorLattice n) :=
  (joinIrreds (DivisorLattice n)).filter fun j ↦
    ∃ p ∈ n.primeFactors, j.val = p ^ n.factorization p

/-- Definitional unfolding of `maximalPrimePowers`. -/
theorem maximalPrimePowers_def (n : ℕ) :
    maximalPrimePowers n =
      (joinIrreds (DivisorLattice n)).filter fun j ↦
        ∃ p ∈ n.primeFactors, j.val = p ^ n.factorization p := by
  rfl

/-- Membership characterization for `maximalPrimePowers n`. -/
@[simp]
theorem mem_maximalPrimePowers {n : ℕ} [NeZero n] {j : DivisorLattice n} :
    j ∈ maximalPrimePowers n ↔ ∃ p ∈ n.primeFactors, j.val = p ^ n.factorization p := by
  simp only [maximalPrimePowers_def, Finset.mem_filter, mem_joinIrreds, supIrred_divisorLattice_iff,
    and_iff_right_iff_imp]
  rintro ⟨p, hp, hval⟩
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpos : 0 < n.factorization p :=
    hpp.factorization_pos_of_dvd (NeZero.ne n) (Nat.dvd_of_mem_primeFactors hp)
  exact hval ▸ hpp.isPrimePow.pow hpos.ne'

/-- `maximalPrimePowers n` is a subset of `joinIrreds (DivisorLattice n)`. -/
theorem maximalPrimePowers_subset_joinIrreds (n : ℕ) :
    maximalPrimePowers n ⊆ joinIrreds (DivisorLattice n) :=
  Finset.filter_subset _ _

/-- Cardinality of `maximalPrimePowers n` equals `ω n`. -/
theorem card_maximalPrimePowers (n : ℕ) [NeZero n] :
    #(maximalPrimePowers n) = ω n := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  symm
  refine Finset.card_bij
    (fun p hp ↦ DivisorLattice.mkOfDvd (NeZero.ne n) (Nat.ordProj_dvd n p)) ?_ ?_ ?_
  · intro p hp
    exact mem_maximalPrimePowers.mpr ⟨p, hp, rfl⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hv := congrArg DivisorLattice.val heq
    simp only [DivisorLattice.val_mkOfDvd] at hv
    have h1 : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁
    have h2 : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂
    have hpos : 0 < n.factorization p₁ :=
      h1.factorization_pos_of_dvd (NeZero.ne n) (Nat.dvd_of_mem_primeFactors hp₁)
    have hp12 : p₁ ∣ p₂ ^ n.factorization p₂ := hv ▸ dvd_pow_self p₁ hpos.ne'
    exact (Nat.prime_dvd_prime_iff_eq h1 h2).mp (h1.dvd_of_dvd_pow hp12)
  · intro j hj
    obtain ⟨p, hp, hval⟩ := mem_maximalPrimePowers.mp hj
    exact ⟨p, hp, DivisorLattice.ext hval.symm⟩

/-- Generalized Stirling tuple characterization (`paper.tex:171`):
`genUpToCount (DivisorLattice n) ⊤ s` equals the number of `s`-tuples in
`(joinIrreds (DivisorLattice n))^s` containing every maximal prime power
`p ^ (n.factorization p)`. -/
theorem genUpToCount_divisorLattice_top_eq_card_filter (n : ℕ) [NeZero n] (s : ℕ) :
    genUpToCount (DivisorLattice n) ⊤ s =
      #{f : Fin s → joinIrreds (DivisorLattice n) |
        ∀ p ∈ n.primeFactors, ∃ i, (f i).1.val = p ^ n.factorization p} := by
  rw [genUpToCount_eq_filter]
  symm
  refine Finset.card_bij
    (fun (f : Fin s → joinIrreds (DivisorLattice n)) _ i ↦ (f i).1) ?_ ?_ ?_
  · intro f hf
    have hcov := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩
    · rw [joinIrredsBelow_top]
      exact (f i).2
    · refine le_antisymm (Finset.sup_le fun i _ ↦ le_top) ?_
      rw [DivisorLattice.le_iff, DivisorLattice.val_top]
      have hne_sup : (Finset.univ.sup fun i ↦ (f i).1).val ≠ 0 :=
        (Finset.univ.sup fun i ↦ (f i).1).val_ne_zero
      rw [← Nat.factorization_prime_le_iff_dvd (NeZero.ne n) hne_sup]
      intro p hp
      by_cases hpd : p ∣ n
      · have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, NeZero.ne n⟩
        obtain ⟨i, hi⟩ := hcov p hmem
        have hle : (f i).1 ≤ Finset.univ.sup fun k ↦ (f k).1 :=
          Finset.le_sup (f := fun k ↦ (f k).1) (Finset.mem_univ i)
        rw [DivisorLattice.le_iff, hi] at hle
        exact (hp.pow_dvd_iff_le_factorization hne_sup).mp hle
      · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
        exact Nat.zero_le _
  · intro f₁ _ f₂ _ heq
    funext i
    exact Subtype.ext (congrFun heq i)
  · intro g hg
    obtain ⟨hg_pi, hg_sup⟩ := Finset.mem_filter.mp hg
    have hg_mem : ∀ i : Fin s, g i ∈ joinIrreds (DivisorLattice n) := by
      intro i
      simpa [joinIrredsBelow_top] using Fintype.mem_piFinset.mp hg_pi i
    refine ⟨fun i ↦ ⟨g i, hg_mem i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp ↦ ?_⟩,
      rfl⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpos : 0 < n.factorization p :=
      hpp.factorization_pos_of_dvd (NeZero.ne n) (Nat.dvd_of_mem_primeFactors hp)
    have hlcm : Finset.univ.lcm (fun i ↦ (g i).val) = n := by
      rw [← DivisorLattice.val_finset_sup Finset.univ g, hg_sup, DivisorLattice.val_top]
    have hfac_sup : n.factorization p = Finset.univ.sup (fun i ↦ (g i).val.factorization p) := by
      conv_lhs => rw [← hlcm]
      rw [Finset.factorization_lcm (fun i _ ↦ (g i).val_ne_zero)]
    have hs_ne : (Finset.univ : Finset (Fin s)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sup_empty] at hfac_sup
      change n.factorization p = 0 at hfac_sup
      omega
    obtain ⟨i, _, hi_eq⟩ :=
      Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin s)) hs_ne
        (fun i ↦ (g i).val.factorization p)
    have hgi_pp : IsPrimePow (g i).val :=
      (supIrred_divisorLattice_iff (g i)).mp (mem_joinIrreds.mp (hg_mem i))
    obtain ⟨q, k, hq, hk, hqk⟩ := (isPrimePow_nat_iff _).mp hgi_pp
    have hp_dvd : p ∣ q ^ k := by
      rw [hqk]
      exact Nat.dvd_of_factorization_pos (by rw [← hi_eq, ← hfac_sup]; exact hpos.ne')
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hpp hq).mp (hpp.dvd_of_dvd_pow hp_dvd)
    have hk_eq : k = n.factorization p := by
      rw [hfac_sup, hi_eq, ← hqk, ← hpq, Nat.factorization_pow_self hpp]
    exact ⟨i, by rw [← hqk, ← hpq, hk_eq]⟩

/-- Subset-containment form of the generalized Stirling tuple characterization (`paper.tex:171`):
`genUpToCount (DivisorLattice n) ⊤ s` counts `s`-tuples in `joinIrreds (DivisorLattice n)`
containing all `ω n` elements of `maximalPrimePowers n`. -/
theorem genUpToCount_divisorLattice_top_eq_card_contains_maximal (n : ℕ) [NeZero n] (s : ℕ) :
    genUpToCount (DivisorLattice n) ⊤ s =
      #{f : Fin s → joinIrreds (DivisorLattice n) |
        ∀ m ∈ maximalPrimePowers n, ∃ i, (f i).1 = m} := by
  classical
  rw [genUpToCount_divisorLattice_top_eq_card_filter]
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h m hm ↦ ?_, fun h p hp ↦ ?_⟩
  · obtain ⟨p, hp, hval⟩ := mem_maximalPrimePowers.mp hm
    obtain ⟨i, hi⟩ := h p hp
    exact ⟨i, DivisorLattice.ext (hi.trans hval.symm)⟩
  · obtain ⟨i, hi⟩ := h (DivisorLattice.mkOfDvd (NeZero.ne n) (Nat.ordProj_dvd n p))
      (mem_maximalPrimePowers.mpr ⟨p, hp, rfl⟩)
    exact ⟨i, congrArg DivisorLattice.val hi⟩

/-- Generalized Stirling polynomial identity (`paper.tex:171`): for `1 < n` and `1 ≤ s`,
`Ω_n^s * P(𝒪_n, s) = genUpToCount (DivisorLattice n) ⊤ s`. -/
theorem cardFactors_pow_mul_probZeta_divisorLattice {n : ℕ} [NeZero n] (hn : 1 < n)
    {s : ℕ} (hs : 1 ≤ s) :
    ((Ω n : ℂ) ^ s) * probZeta (DivisorLattice n) (s : ℂ) =
      (genUpToCount (DivisorLattice n) ⊤ s : ℂ) := by
  let _ : Nontrivial (DivisorLattice n) := nontrivial_divisorLattice hn
  rw [← probGenUpTo_top_eq_probZeta (DivisorLattice n) hs, probGenUpTo_def, joinIrredsBelow_top,
    card_joinIrreds_divisorLattice]
  have hΩ_ne : (Ω n : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hn).ne'
  push_cast
  exact mul_div_cancel₀ _ (pow_ne_zero s hΩ_ne)

/-- Concrete non-squarefree non-vacuity witness on `DivisorLattice 12` (`Ω 12 = 3`, `ω 12 = 2`):
`P(𝒪_12, 1) = 0` and `3^2 * P(𝒪_12, 2) = 2 = genUpToCount (DivisorLattice 12) ⊤ 2`. -/
theorem divisorLattice_twelve_witness :
    Nontrivial (DivisorLattice 12) ∧ ¬ Squarefree 12 ∧
      #(joinIrreds (DivisorLattice 12)) = 3 ∧
      probZeta (DivisorLattice 12) 1 = 0 ∧
      ((3 : ℂ) ^ 2) * probZeta (DivisorLattice 12) 2 = 2 ∧
      genUpToCount (DivisorLattice 12) ⊤ 2 = 2 := by
  have hnt : Nontrivial (DivisorLattice 12) := nontrivial_divisorLattice (by decide)
  have hnsq : ¬ Squarefree 12 := by
    rw [Nat.squarefree_iff_prime_squarefree]; push Not
    exact ⟨2, Nat.prime_two, by decide⟩
  have hΩ12 : Ω 12 = 3 := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
      ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num),
      ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two,
      ArithmeticFunction.cardFactors_apply_prime Nat.prime_three]
  have hω12 : ω 12 = 2 := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
      ArithmeticFunction.cardDistinctFactors_mul (by decide),
      ArithmeticFunction.cardDistinctFactors_apply_prime_pow Nat.prime_two (by norm_num),
      ArithmeticFunction.cardDistinctFactors_apply_prime Nat.prime_three]
  have hJ : #(joinIrreds (DivisorLattice 12)) = 3 := by
    rw [card_joinIrreds_divisorLattice, hΩ12]
  have hp1 : probZeta (DivisorLattice 12) 1 = 0 := by
    rw [probZeta_divisorLattice (n := 12) 1, hΩ12, hω12]
    norm_num [Finset.sum_Icc_succ_top]
  have hp2 : ((3 : ℂ) ^ 2) * probZeta (DivisorLattice 12) 2 = 2 := by
    have hz : probZeta (DivisorLattice 12) 2 = 2 / 9 := by
      rw [probZeta_divisorLattice (n := 12) 2, hΩ12, hω12]
      norm_num [Finset.sum_Icc_succ_top]
    rw [hz]
    norm_num
  have hgen : genUpToCount (DivisorLattice 12) ⊤ 2 = 2 := by
    have hmul := cardFactors_pow_mul_probZeta_divisorLattice (n := 12) (by decide) (s := 2)
      (by decide)
    rw [hΩ12] at hmul
    norm_num at hp2 hmul
    rw [hp2] at hmul
    exact_mod_cast hmul.symm
  exact ⟨hnt, hnsq, hΩ12 ▸ hJ, hp1, hp2, hgen⟩

end StirlingInterpretation

end

end Papers.arxiv_2112_13766
