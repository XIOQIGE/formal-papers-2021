module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emerson León, Julián Pulido, "Combinatorial
   Relationship Between Finite Fields and Fixed Points of Functions Going Up and Down",
   arXiv:2111.13745, https://arxiv.org/abs/2111.13745. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2111_13745.FixedPoints

import PaperLib.GroupTheory.Perm.CycleCount.FixedPoint
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Combinatorial Enumeration of Periodic Points and Finite-Field Roots

This module formalizes the enumerative relationship between periodic points of the sawtooth maps
$g_p, g_{p,I} : [0, 1] \to [0, 1]$ and roots of monic irreducible polynomials over $\mathbb{F}_p$
from `arXiv:2111.13745v3` (`ff2023.tex`, §1, §2, and §6), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2111.13745».periodicOfOrder`: the set of points in $\mathrm{FP}(f^m)$ of minimal
  period $m$, characterized by `mem_periodicOfOrder_iff_forall_lt` and partitioning
  $\mathrm{FP}(f^n)$ across $d \mid n$ (`biUnion_divisors_periodicOfOrder`,
  `sum_divisors_ncard_periodicOfOrder_sawtooth`,
  `sum_divisors_ncard_periodicOfOrder_sawtoothGen`).
* `Papers.«arxiv-2111.13745».ncard_periodicOfOrder_sawtooth_eq_moebius_sum`,
  `Papers.«arxiv-2111.13745».ncard_periodicOfOrder_sawtoothGen_eq_moebius_sum`: Möbius inversion
  formula $J_p(m) = \sum_{d \mid m} \mu(m / d) p^d$ for all $p \ge 2$ and $m \ge 1$.
* `Papers.«arxiv-2111.13745».monicIrreducibleRoots`: roots in an algebra $L$ over $K$ of monic
  irreducible polynomials in $K[X]$ of degree $m$.
* `Papers.«arxiv-2111.13745».ncard_periodicOfOrder_sawtooth_eq_mul_monicIrreducibleCount`,
  `ncard_periodicOfOrder_sawtooth_eq_ncard_monicIrreducibleRoots_algClosure`,
  `ncard_periodicOfOrder_sawtooth_eq_ncard_monicIrreducibleRoots_galoisField`:
  equality between $J_p(m)$, $m I_p(m)$, and the number of roots of degree-$m$ monic irreducible
  polynomials over $\mathbb{F}_p$ (together with `sawtoothGen` generalizations).
* `Papers.«arxiv-2111.13745».exists_equiv_fixedPoints_sawtooth_frobenius`,
  `Papers.«arxiv-2111.13745».exists_equiv_fixedPoints_sawtooth_galoisField`: existence of a
  bijection $B : \mathrm{FP}(g_p^n) \simeq \mathbb{F}_{p^n}$ satisfying $B(x)^p = B(g_p(x))$
  (together with `sawtoothGen` generalizations).

## Source correspondence

* `ff2023.tex`, §1: `periodicOfOrder`, `mem_periodicOfOrder_iff_forall_lt`,
  `minimalPeriod_dvd_of_mem_fixedPoints_iterate`, `mem_periodicOfOrder_minimalPeriod`,
  `exists_mem_divisors_mem_periodicOfOrder`, `biUnion_divisors_periodicOfOrder`.
* `ff2023.tex`, §1–2, Theorem 1.2:
  `sum_divisors_ncard_periodicOfOrder_sawtooth`, `ncard_periodicOfOrder_sawtooth_eq_moebius_sum`,
  `ncard_periodicOfOrder_sawtooth_eq_mul_monicIrreducibleCount`,
  `ncard_periodicOfOrder_sawtooth_eq_ncard_monicIrreducibleRoots_algClosure`,
  `ncard_periodicOfOrder_sawtooth_eq_ncard_monicIrreducibleRoots_galoisField`.
* `ff2023.tex`, §1, Corollary 1.3: `exists_equiv_fixedPoints_sawtooth_frobenius`,
  `exists_equiv_fixedPoints_sawtooth_galoisField`.
* `ff2023.tex`, §6: `sawtoothGen` analogues of all results above.
-/

public section

namespace Papers.arxiv_2111_13745

open scoped Polynomial

/-! ### 1. Points Periodic of Order $m$ and Divisor Partition -/

/-- The set of points in `Function.fixedPoints f^[m]` whose minimal period under `f` is `m`. -/
def periodicOfOrder {α : Type*} (f : α → α) (m : ℕ) : Set α :=
  {x ∈ Function.fixedPoints f^[m] | Function.minimalPeriod f x = m}

/-- Definitional expansion of `periodicOfOrder`. -/
theorem periodicOfOrder_def {α : Type*} (f : α → α) (m : ℕ) :
    periodicOfOrder f m = {x ∈ Function.fixedPoints f^[m] | Function.minimalPeriod f x = m} := by
  rfl

/-- Membership characterization for `periodicOfOrder`. -/
@[simp, grind =]
theorem mem_periodicOfOrder {α : Type*} {f : α → α} {m : ℕ} {x : α} :
    x ∈ periodicOfOrder f m ↔
      x ∈ Function.fixedPoints f^[m] ∧ Function.minimalPeriod f x = m := by
  rfl

/-- Membership in `periodicOfOrder f m` is equivalent to `minimalPeriod f x = m`. -/
theorem mem_periodicOfOrder_iff_minimalPeriod_eq {α : Type*} {f : α → α} {m : ℕ} {x : α} :
    x ∈ periodicOfOrder f m ↔ Function.minimalPeriod f x = m := by
  rw [mem_periodicOfOrder]
  refine ⟨And.right, fun hmin ↦ ⟨?_, hmin⟩⟩
  change Function.IsPeriodicPt f m x
  rw [← hmin]
  exact Function.isPeriodicPt_minimalPeriod f x

/-- A point `x` is periodic of positive order `m` under `f` if and only if `f^[m] x = x` and
`f^[i] x ≠ x` for all `1 ≤ i < m`. -/
theorem mem_periodicOfOrder_iff_forall_lt {α : Type*} {f : α → α} {m : ℕ} (hm : 1 ≤ m) {x : α} :
    x ∈ periodicOfOrder f m ↔ f^[m] x = x ∧ ∀ i, 1 ≤ i → i < m → f^[i] x ≠ x := by
  rw [mem_periodicOfOrder]
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, fun i hi_pos hi_lt hi_eq ↦ ?_⟩
    have hle : Function.minimalPeriod f x ≤ i :=
      Function.IsPeriodicPt.minimalPeriod_le hi_pos hi_eq
    omega
  · rintro ⟨hx, hlt⟩
    have hx_per : Function.IsPeriodicPt f m x := hx
    have hpos : 0 < Function.minimalPeriod f x := hx_per.minimalPeriod_pos hm
    have hle : Function.minimalPeriod f x ≤ m := hx_per.minimalPeriod_le hm
    refine ⟨hx, ?_⟩
    by_contra hne
    have hlt_min : Function.minimalPeriod f x < m := lt_of_le_of_ne hle hne
    exact hlt (Function.minimalPeriod f x) hpos hlt_min (Function.isPeriodicPt_minimalPeriod f x)

/-- Every fixed point of `f^[n]` has minimal period dividing `n`. -/
theorem minimalPeriod_dvd_of_mem_fixedPoints_iterate {α : Type*} {f : α → α} {n : ℕ} {x : α}
    (hx : x ∈ Function.fixedPoints f^[n]) :
    Function.minimalPeriod f x ∣ n :=
  Function.IsPeriodicPt.minimalPeriod_dvd hx

/-- Every point `x` belongs to `periodicOfOrder f (Function.minimalPeriod f x)`. -/
theorem mem_periodicOfOrder_minimalPeriod {α : Type*} (f : α → α) (x : α) :
    x ∈ periodicOfOrder f (Function.minimalPeriod f x) :=
  ⟨Function.isPeriodicPt_minimalPeriod f x, rfl⟩

/-- For `1 ≤ n`, every fixed point `x` of `f^[n]` is periodic of order `d` for some divisor
`d ∈ n.divisors`. -/
theorem exists_mem_divisors_mem_periodicOfOrder {α : Type*} {f : α → α} {n : ℕ} (hn : 1 ≤ n)
    {x : α} (hx : x ∈ Function.fixedPoints f^[n]) :
    ∃ d ∈ n.divisors, x ∈ periodicOfOrder f d :=
  ⟨Function.minimalPeriod f x,
    Nat.mem_divisors.mpr ⟨Function.IsPeriodicPt.minimalPeriod_dvd hx, by omega⟩,
    mem_periodicOfOrder_minimalPeriod f x⟩

/-- The sets `periodicOfOrder f d` are pairwise disjoint across distinct orders `d`. -/
theorem pairwiseDisjoint_periodicOfOrder {α : Type*} (f : α → α) (s : Set ℕ) :
    s.PairwiseDisjoint (periodicOfOrder f) := by
  intro d₁ _ d₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne (hx₁.2.symm.trans hx₂.2)

/-- For `1 ≤ n`, `Function.fixedPoints f^[n]` is the disjoint union of `periodicOfOrder f d`
over all divisors `d ∈ n.divisors`. -/
theorem biUnion_divisors_periodicOfOrder {α : Type*} (f : α → α) {n : ℕ} (hn : 1 ≤ n) :
    (⋃ d ∈ n.divisors, periodicOfOrder f d) = Function.fixedPoints f^[n] := by
  ext x
  simp only [Set.mem_iUnion, mem_periodicOfOrder]
  constructor
  · rintro ⟨d, hd, hxd, _⟩
    exact Function.IsPeriodicPt.trans_dvd hxd (Nat.dvd_of_mem_divisors hd)
  · intro hx
    refine ⟨Function.minimalPeriod f x, ?_, Function.isPeriodicPt_minimalPeriod f x, rfl⟩
    exact Nat.mem_divisors.mpr ⟨Function.IsPeriodicPt.minimalPeriod_dvd hx, by omega⟩

/-- If `Function.fixedPoints f^[n]` is finite and `d ∣ n`, then `periodicOfOrder f d` is
finite. -/
theorem finite_periodicOfOrder_of_dvd {α : Type*} {f : α → α} {d n : ℕ} (hdvd : d ∣ n)
    (hfin : (Function.fixedPoints f^[n]).Finite) :
    (periodicOfOrder f d).Finite :=
  hfin.subset fun _ hx ↦ Function.IsPeriodicPt.trans_dvd hx.1 hdvd

/-- Divisor-sum decomposition of `(Function.fixedPoints f^[n]).ncard` into points periodic of
order `d` for `d ∣ n`. -/
theorem sum_divisors_ncard_periodicOfOrder {α : Type*} (f : α → α) {n : ℕ} (hn : 1 ≤ n)
    (hfin : (Function.fixedPoints f^[n]).Finite) :
    ∑ d ∈ n.divisors, (periodicOfOrder f d).ncard = (Function.fixedPoints f^[n]).ncard := by
  rw [← biUnion_divisors_periodicOfOrder f hn]
  have hdisj : (n.divisors : Set ℕ).PairwiseDisjoint (periodicOfOrder f) :=
    pairwiseDisjoint_periodicOfOrder f _
  have hfin_d : ∀ d ∈ (n.divisors : Set ℕ), (periodicOfOrder f d).Finite := fun d hd ↦
    finite_periodicOfOrder_of_dvd (Nat.dvd_of_mem_divisors hd) hfin
  rw [show (⋃ d ∈ n.divisors, periodicOfOrder f d) =
      ⋃ d ∈ (n.divisors : Set ℕ), periodicOfOrder f d from rfl,
    n.divisors.finite_toSet.ncard_biUnion hfin_d hdisj,
    show (∑ᶠ d ∈ (n.divisors : Set ℕ), (periodicOfOrder f d).ncard) =
      ∑ᶠ d ∈ n.divisors, (periodicOfOrder f d).ncard from rfl,
    finsum_mem_finset_eq_sum]

/-- Finiteness of `periodicOfOrder (sawtoothGen p I) m` for `2 ≤ p` and `1 ≤ m`. -/
theorem finite_periodicOfOrder_sawtoothGen {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    (periodicOfOrder (sawtoothGen p I) m).Finite :=
  finite_periodicOfOrder_of_dvd dvd_rfl (finite_fixedPoints_sawtoothGen_iterate hp I hm)

/-- Finiteness of `periodicOfOrder (sawtooth p) m` for `2 ≤ p` and `1 ≤ m`. -/
theorem finite_periodicOfOrder_sawtooth {p : ℕ} (hp : 2 ≤ p) {m : ℕ} (hm : 1 ≤ m) :
    (periodicOfOrder (sawtooth p) m).Finite :=
  finite_periodicOfOrder_of_dvd dvd_rfl (finite_fixedPoints_sawtooth_iterate hp hm)

/-- Divisor-sum identity $\sum_{d \mid n} J_{p,I}(d) = p^n$ for `sawtoothGen p I`. -/
theorem sum_divisors_ncard_periodicOfOrder_sawtoothGen {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (periodicOfOrder (sawtoothGen p I) d).ncard = p ^ n := by
  rw [sum_divisors_ncard_periodicOfOrder (sawtoothGen p I) hn
    (finite_fixedPoints_sawtoothGen_iterate hp I hn),
    ncard_fixedPoints_sawtoothGen_iterate hp I hn]

/-- Divisor-sum identity $\sum_{d \mid n} J_p(d) = p^n$ for `sawtooth p`. -/
theorem sum_divisors_ncard_periodicOfOrder_sawtooth {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (periodicOfOrder (sawtooth p) d).ncard = p ^ n := by
  have hfn : sawtooth p = sawtoothGen p (evenRange p) := funext (sawtooth_def p)
  rw [hfn]
  exact sum_divisors_ncard_periodicOfOrder_sawtoothGen hp (evenRange p) hn

/-! ### 2. Möbius Inversion Formula -/

/-- Möbius inversion formula for the number of points of `sawtoothGen p I` periodic of order
`m`. -/
theorem ncard_periodicOfOrder_sawtoothGen_eq_moebius_sum {p : ℕ} (hp : 2 ≤ p) (I : Finset ℕ)
    {m : ℕ} (hm : 1 ≤ m) :
    ((periodicOfOrder (sawtoothGen p I) m).ncard : ℤ) =
      ∑ d ∈ m.divisors, ArithmeticFunction.moebius (m / d) * (p : ℤ) ^ d := by
  have hinv := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (R := ℤ) (f := fun d ↦ ((periodicOfOrder (sawtoothGen p I) d).ncard : ℤ))
    (g := fun n ↦ (p : ℤ) ^ n)
  have hanti : ((periodicOfOrder (sawtoothGen p I) m).ncard : ℤ) =
      ∑ x ∈ m.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * (p : ℤ) ^ x.2 := by
    refine (hinv.mp (fun n hn ↦ ?_) m hm).symm
    exact_mod_cast sum_divisors_ncard_periodicOfOrder_sawtoothGen hp I hn
  rw [hanti, Nat.sum_divisorsAntidiagonal'
    (f := fun a b ↦ ArithmeticFunction.moebius a * (p : ℤ) ^ b)]

/-- Möbius inversion formula for the number of points of `sawtooth p` periodic of order `m`. -/
theorem ncard_periodicOfOrder_sawtooth_eq_moebius_sum {p : ℕ} (hp : 2 ≤ p) {m : ℕ} (hm : 1 ≤ m) :
    ((periodicOfOrder (sawtooth p) m).ncard : ℤ) =
      ∑ d ∈ m.divisors, ArithmeticFunction.moebius (m / d) * (p : ℤ) ^ d := by
  have hfn : sawtooth p = sawtoothGen p (evenRange p) := funext (sawtooth_def p)
  rw [hfn]
  exact ncard_periodicOfOrder_sawtoothGen_eq_moebius_sum hp (evenRange p) hm

/-! ### 3. Roots of Monic Irreducible Polynomials and Enumeration Identity -/

/-- The set of elements in `L` that are roots of some monic irreducible polynomial in `K[X]` of
degree `m`. -/
def monicIrreducibleRoots (K L : Type*) [CommRing K] [CommRing L] [Algebra K L] (m : ℕ) :
    Set L :=
  {α : L | ∃ f : K[X], f.Monic ∧ Irreducible f ∧ f.natDegree = m ∧ Polynomial.aeval α f = 0}

/-- Definitional expansion of `monicIrreducibleRoots`. -/
theorem monicIrreducibleRoots_def (K L : Type*) [CommRing K] [CommRing L] [Algebra K L] (m : ℕ) :
    monicIrreducibleRoots K L m =
      {α : L | ∃ f : K[X],
        f.Monic ∧ Irreducible f ∧ f.natDegree = m ∧ Polynomial.aeval α f = 0} := by
  rfl

/-- Membership characterization for `monicIrreducibleRoots`. -/
@[simp, grind =]
theorem mem_monicIrreducibleRoots {K L : Type*} [CommRing K] [CommRing L] [Algebra K L] {m : ℕ}
    {α : L} :
    α ∈ monicIrreducibleRoots K L m ↔
      ∃ f : K[X], f.Monic ∧ Irreducible f ∧ f.natDegree = m ∧ Polynomial.aeval α f = 0 := by
  rfl

private theorem monicIrreducibleRoots_eq_biUnion (K L : Type*) [Field K] [Finite K] [Field L]
    [Algebra K L] (m : ℕ) :
    monicIrreducibleRoots K L m =
      ⋃ f ∈ Polynomial.monicIrreduciblesFinset K m, f.rootSet L := by
  ext α
  simp only [mem_monicIrreducibleRoots, Set.mem_iUnion, Polynomial.mem_monicIrreduciblesFinset]
  constructor
  · rintro ⟨f, hmon, hirr, hdeg, haeval⟩
    exact ⟨f, ⟨hmon, hirr, hdeg⟩, (Polynomial.mem_rootSet_of_ne hirr.ne_zero).mpr haeval⟩
  · rintro ⟨f, ⟨hmon, hirr, hdeg⟩, hroot⟩
    exact ⟨f, hmon, hirr, hdeg, (Polynomial.mem_rootSet_of_ne hirr.ne_zero).mp hroot⟩

/-- Over a finite field `K` and any extension field `L`, `monicIrreducibleRoots K L m` is
finite. -/
theorem finite_monicIrreducibleRoots (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]
    (m : ℕ) :
    (monicIrreducibleRoots K L m).Finite := by
  rw [monicIrreducibleRoots_eq_biUnion]
  exact (Set.toFinite (Polynomial.monicIrreduciblesFinset K m : Set K[X])).biUnion fun f _ ↦
    f.rootSet_finite L

/-- In any extension field `L` over a finite field `K` in which `X ^ (Nat.card K ^ m) - X` splits,
the number of roots in `L` of monic irreducible polynomials of degree `m` over `K` equals
`m * Polynomial.monicIrreducibleCount K m`. -/
theorem ncard_monicIrreducibleRoots_of_splits (K L : Type*) [Field K] [Finite K] [Field L]
    [Algebra K L] {m : ℕ} (hm : 1 ≤ m)
    (hsplits : ((Polynomial.X ^ Nat.card K ^ m - Polynomial.X : K[X]).map
      (algebraMap K L)).Splits) :
    (monicIrreducibleRoots K L m).ncard = m * Polynomial.monicIrreducibleCount K m := by
  rw [monicIrreducibleRoots_eq_biUnion]
  set S := Polynomial.monicIrreduciblesFinset K m
  have hfin : ∀ f ∈ (S : Set K[X]), (f.rootSet L).Finite := fun f _ ↦ f.rootSet_finite L
  have hdisj : (S : Set K[X]).PairwiseDisjoint fun f ↦ f.rootSet L := by
    intro f hf g hg hfg
    obtain ⟨hf_mon, hf_irr, _⟩ := Polynomial.mem_monicIrreduciblesFinset.mp hf
    obtain ⟨hg_mon, hg_irr, _⟩ := Polynomial.mem_monicIrreduciblesFinset.mp hg
    rw [Function.onFun, Set.disjoint_left]
    intro α hαf hαg
    have haeval_f : Polynomial.aeval α f = 0 :=
      (Polynomial.mem_rootSet_of_ne hf_irr.ne_zero).mp hαf
    have haeval_g : Polynomial.aeval α g = 0 :=
      (Polynomial.mem_rootSet_of_ne hg_irr.ne_zero).mp hαg
    have hmin_f : minpoly K α = f :=
      (minpoly.eq_of_irreducible_of_monic hf_irr haeval_f hf_mon).symm
    have hmin_g : minpoly K α = g :=
      (minpoly.eq_of_irreducible_of_monic hg_irr haeval_g hg_mon).symm
    exact hfg (hmin_f.symm.trans hmin_g)
  rw [show (⋃ f ∈ S, f.rootSet L) = ⋃ f ∈ (S : Set K[X]), f.rootSet L from rfl,
    S.finite_toSet.ncard_biUnion hfin hdisj,
    show (∑ᶠ f ∈ (S : Set K[X]), (f.rootSet L).ncard) =
      ∑ᶠ f ∈ S, (f.rootSet L).ncard from rfl,
    finsum_mem_finset_eq_sum]
  have hm_ne : m ≠ 0 := by omega
  have hne_big : ((Polynomial.X ^ Nat.card K ^ m - Polynomial.X : K[X]).map
      (algebraMap K L)) ≠ 0 :=
    Polynomial.map_ne_zero
      (Polynomial.X_pow_sub_X_ne_zero (Nat.one_lt_pow hm_ne Finite.one_lt_card))
  have hcard_each : ∀ f ∈ S, (f.rootSet L).ncard = m := by
    intro f hf
    obtain ⟨_, hirr, hdeg⟩ := Polynomial.mem_monicIrreduciblesFinset.mp hf
    have hdvd : f ∣ Polynomial.X ^ Nat.card K ^ m - Polynomial.X :=
      hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (hdeg ▸ dvd_rfl)
    have hsplits_f : (f.map (algebraMap K L)).Splits :=
      hsplits.of_dvd hne_big (Polynomial.map_dvd _ hdvd)
    have hsep_f : f.Separable :=
      (Polynomial.separable_X_pow_natCard_pow_sub_X K hm).of_dvd hdvd
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Polynomial.card_rootSet_eq_natDegree hsep_f hsplits_f, hdeg]
  rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul, mul_comm,
    Polynomial.card_monicIrreduciblesFinset]

/-- Over any finite field `K` and `1 ≤ m`, the number of roots in `AlgebraicClosure K` of monic
irreducible polynomials of degree `m` over `K` equals
`m * Polynomial.monicIrreducibleCount K m`. -/
theorem ncard_monicIrreducibleRoots_algClosure (K : Type*) [Field K] [Finite K] {m : ℕ}
    (hm : 1 ≤ m) :
    (monicIrreducibleRoots K (AlgebraicClosure K) m).ncard =
      m * Polynomial.monicIrreducibleCount K m :=
  ncard_monicIrreducibleRoots_of_splits K (AlgebraicClosure K) hm (IsAlgClosed.splits _)

/-- Over `ZMod p` for prime `p` and `1 ≤ m`, the number of roots in `AlgebraicClosure (ZMod p)` of
monic irreducible polynomials of degree `m` equals
`m * Polynomial.monicIrreducibleCount (ZMod p) m`. -/
theorem ncard_monicIrreducibleRoots_zmod_algClosure {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) :
    (monicIrreducibleRoots (ZMod p) (AlgebraicClosure (ZMod p)) m).ncard =
      m * Polynomial.monicIrreducibleCount (ZMod p) m :=
  ncard_monicIrreducibleRoots_algClosure (ZMod p) hm

/-- Over `ZMod p` for prime `p` and `1 ≤ m`, the number of roots in `GaloisField p m` of monic
irreducible polynomials of degree `m` equals `m * Polynomial.monicIrreducibleCount (ZMod p) m`. -/
theorem ncard_monicIrreducibleRoots_galoisField {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) :
    (monicIrreducibleRoots (ZMod p) (GaloisField p m) m).ncard =
      m * Polynomial.monicIrreducibleCount (ZMod p) m := by
  refine ncard_monicIrreducibleRoots_of_splits (ZMod p) (GaloisField p m) hm ?_
  have hm_ne : m ≠ 0 := by omega
  rw [Nat.card_eq_fintype_card, ZMod.card p, ← GaloisField.card p m hm_ne]
  exact FiniteField.splits_X_pow_nat_card_sub_X p

/-- For prime `p` and `1 ≤ m`, the number of points of `sawtoothGen p I` periodic of order `m`
equals `m * Polynomial.monicIrreducibleCount (ZMod p) m`. -/
theorem ncard_periodicOfOrder_sawtoothGen_eq_mul_monicIrreducibleCount {p : ℕ} (hp : p.Prime)
    (I : Finset ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (periodicOfOrder (sawtoothGen p I) m).ncard =
      m * Polynomial.monicIrreducibleCount (ZMod p) m := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply Nat.cast_injective (R := ℤ)
  rw [ncard_periodicOfOrder_sawtoothGen_eq_moebius_sum hp.two_le I hm, Nat.cast_mul,
    Polynomial.mul_monicIrreducibleCount_eq_sum_moebius_divisors (ZMod p) hm,
    Nat.card_eq_fintype_card, ZMod.card p]

/-- For prime `p` and `1 ≤ m`, the number of points of `sawtooth p` periodic of order `m` equals
`m * Polynomial.monicIrreducibleCount (ZMod p) m`. -/
theorem ncard_periodicOfOrder_sawtooth_eq_mul_monicIrreducibleCount {p : ℕ} (hp : p.Prime)
    {m : ℕ} (hm : 1 ≤ m) :
    (periodicOfOrder (sawtooth p) m).ncard =
      m * Polynomial.monicIrreducibleCount (ZMod p) m := by
  have hfn : sawtooth p = sawtoothGen p (evenRange p) := funext (sawtooth_def p)
  rw [hfn]
  exact ncard_periodicOfOrder_sawtoothGen_eq_mul_monicIrreducibleCount hp (evenRange p) hm

/-- For prime `p` and `1 ≤ m`, the number of points in
`Function.fixedPoints (sawtoothGen p I)^[m]` periodic of order `m` equals the number of roots in
`AlgebraicClosure (ZMod p)` of monic irreducible polynomials of degree `m` over `ZMod p`. -/
theorem ncard_periodicOfOrder_sawtoothGen_eq_ncard_monicIrreducibleRoots_algClosure {p : ℕ}
    [Fact p.Prime] (I : Finset ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (periodicOfOrder (sawtoothGen p I) m).ncard =
      (monicIrreducibleRoots (ZMod p) (AlgebraicClosure (ZMod p)) m).ncard := by
  rw [ncard_periodicOfOrder_sawtoothGen_eq_mul_monicIrreducibleCount Fact.out I hm,
    ncard_monicIrreducibleRoots_zmod_algClosure hm]

/-- For prime `p` and `1 ≤ m`, the number of points in `Function.fixedPoints (sawtooth p)^[m]`
periodic of order `m` equals the number of roots in `AlgebraicClosure (ZMod p)` of monic
irreducible polynomials of degree `m` over `ZMod p`. -/
theorem ncard_periodicOfOrder_sawtooth_eq_ncard_monicIrreducibleRoots_algClosure {p : ℕ}
    [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) :
    (periodicOfOrder (sawtooth p) m).ncard =
      (monicIrreducibleRoots (ZMod p) (AlgebraicClosure (ZMod p)) m).ncard := by
  rw [ncard_periodicOfOrder_sawtooth_eq_mul_monicIrreducibleCount Fact.out hm,
    ncard_monicIrreducibleRoots_zmod_algClosure hm]

/-- For prime `p` and `1 ≤ m`, the number of points in
`Function.fixedPoints (sawtoothGen p I)^[m]` periodic of order `m` equals the number of roots in
`GaloisField p m` of monic irreducible polynomials of degree `m` over `ZMod p`. -/
theorem ncard_periodicOfOrder_sawtoothGen_eq_ncard_monicIrreducibleRoots_galoisField {p : ℕ}
    [Fact p.Prime] (I : Finset ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (periodicOfOrder (sawtoothGen p I) m).ncard =
      (monicIrreducibleRoots (ZMod p) (GaloisField p m) m).ncard := by
  rw [ncard_periodicOfOrder_sawtoothGen_eq_mul_monicIrreducibleCount Fact.out I hm,
    ncard_monicIrreducibleRoots_galoisField hm]

/-- For prime `p` and `1 ≤ m`, the number of points in `Function.fixedPoints (sawtooth p)^[m]`
periodic of order `m` equals the number of roots in `GaloisField p m` of monic irreducible
polynomials of degree `m` over `ZMod p`. -/
theorem ncard_periodicOfOrder_sawtooth_eq_ncard_monicIrreducibleRoots_galoisField {p : ℕ}
    [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) :
    (periodicOfOrder (sawtooth p) m).ncard =
      (monicIrreducibleRoots (ZMod p) (GaloisField p m) m).ncard := by
  rw [ncard_periodicOfOrder_sawtooth_eq_mul_monicIrreducibleCount Fact.out hm,
    ncard_monicIrreducibleRoots_galoisField hm]

/-! ### 4. Existence of Frobenius-Semiconjugating Bijection -/

private def restrictFixedPointsIterate {α : Type*} (f : α → α) (n : ℕ)
    (x : Function.fixedPoints f^[n]) : Function.fixedPoints f^[n] :=
  ⟨f x.1, mapsTo_fixedPoints_iterate f n x.2⟩

private lemma coe_iterate_restrictFixedPointsIterate {α : Type*} (f : α → α) (n k : ℕ)
    (x : Function.fixedPoints f^[n]) :
    ((restrictFixedPointsIterate f n)^[k] x : α) = f^[k] x.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg f ih

private def fixedPointsIteratePerm {α : Type*} (f : α → α) {n : ℕ} (hn : 1 ≤ n) :
    Equiv.Perm (Function.fixedPoints f^[n]) where
  toFun := restrictFixedPointsIterate f n
  invFun := (restrictFixedPointsIterate f n)^[n - 1]
  left_inv x := by
    apply Subtype.ext
    rw [← Function.iterate_succ_apply, show (n - 1).succ = n by omega,
      coe_iterate_restrictFixedPointsIterate]
    exact x.2
  right_inv x := by
    apply Subtype.ext
    rw [← Function.iterate_succ_apply' (restrictFixedPointsIterate f n) (n - 1),
      show (n - 1).succ = n by omega, coe_iterate_restrictFixedPointsIterate]
    exact x.2

private lemma minimalPeriod_fixedPointsIteratePerm {α : Type*} (f : α → α) {n : ℕ} (hn : 1 ≤ n)
    (x : Function.fixedPoints f^[n]) :
    Function.minimalPeriod (fixedPointsIteratePerm f hn) x = Function.minimalPeriod f x.1 := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro k
  change (restrictFixedPointsIterate f n)^[k] x = x ↔ f^[k] x.1 = x.1
  rw [Subtype.ext_iff, coe_iterate_restrictFixedPointsIterate]

private lemma fixedPointsIteratePerm_pow_self {α : Type*} (f : α → α) {n : ℕ} (hn : 1 ≤ n) :
    (fixedPointsIteratePerm f hn) ^ n = 1 := by
  ext x
  rw [Equiv.Perm.coe_pow]
  change ((restrictFixedPointsIterate f n)^[n] x : α) = x.1
  rw [coe_iterate_restrictFixedPointsIterate]
  exact x.2

private lemma ncard_minimalPeriodEqSet_fixedPointsIteratePerm {α : Type*} (f : α → α) {n : ℕ}
    (hn : 1 ≤ n) (ℓ : ℕ+) :
    ((fixedPointsIteratePerm f hn).minimalPeriodEqSet ℓ).ncard =
      if (ℓ : ℕ) ∣ n then (periodicOfOrder f ℓ).ncard else 0 := by
  set σ := fixedPointsIteratePerm f hn
  split_ifs with hdvd
  · have himg : Subtype.val '' σ.minimalPeriodEqSet ℓ = periodicOfOrder f ℓ := by
      ext y
      simp only [σ, Set.mem_image, Equiv.Perm.mem_minimalPeriodEqSet_iff,
        minimalPeriod_fixedPointsIteratePerm, mem_periodicOfOrder_iff_minimalPeriod_eq]
      constructor
      · rintro ⟨⟨x, _⟩, hx_min, rfl⟩
        exact hx_min
      · intro hy_min
        have hy_fp : y ∈ Function.fixedPoints f^[n] := by
          have hy_per : Function.IsPeriodicPt f ℓ y :=
            hy_min ▸ Function.isPeriodicPt_minimalPeriod f y
          exact hy_per.trans_dvd hdvd
        exact ⟨⟨y, hy_fp⟩, hy_min, rfl⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  · have hempty : σ.minimalPeriodEqSet ℓ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Equiv.Perm.mem_minimalPeriodEqSet_iff] at hx
      have hx_per : Function.IsPeriodicPt σ n x := by
        change σ^[n] x = x
        rw [← Equiv.Perm.coe_pow, fixedPointsIteratePerm_pow_self]
        rfl
      exact hdvd (hx ▸ hx_per.minimalPeriod_dvd)
    rw [hempty, Set.ncard_empty]

private lemma iterate_pow_apply {R : Type*} [Monoid R] (p k : ℕ) (z : R) :
    (fun w : R ↦ w ^ p)^[k] z = z ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← pow_mul, ← pow_succ]

private noncomputable def galoisFieldFrobeniusPerm {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    Equiv.Perm (GaloisField p n) where
  toFun z := z ^ p
  invFun := (fun z : GaloisField p n ↦ z ^ p)^[n - 1]
  left_inv z := by
    let _ : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
    have hn_ne : n ≠ 0 := by omega
    have hcard : Fintype.card (GaloisField p n) = p ^ n := by
      rw [Fintype.card_eq_nat_card, GaloisField.card p n hn_ne]
    rw [← Function.iterate_succ_apply, show (n - 1).succ = n by omega, iterate_pow_apply, ← hcard]
    exact FiniteField.pow_card z
  right_inv z := by
    let _ : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
    have hn_ne : n ≠ 0 := by omega
    have hcard : Fintype.card (GaloisField p n) = p ^ n := by
      rw [Fintype.card_eq_nat_card, GaloisField.card p n hn_ne]
    dsimp only
    rw [iterate_pow_apply, ← pow_mul, ← pow_succ, show (n - 1) + 1 = n by omega, ← hcard]
    exact FiniteField.pow_card z

private lemma ncard_fixedPoints_galoisField_frobenius_of_dvd {p : ℕ} [Fact p.Prime] {n d : ℕ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hdvd : d ∣ n) :
    (Function.fixedPoints (fun z : GaloisField p n ↦ z ^ p)^[d]).ncard = p ^ d := by
  set K := GaloisField p n
  set Pd : (ZMod p)[X] := Polynomial.X ^ p ^ d - Polynomial.X
  set Pn : (ZMod p)[X] := Polynomial.X ^ p ^ n - Polynomial.X
  have hp : p.Prime := Fact.out
  have hn_ne : n ≠ 0 := by omega
  have hd_ne : d ≠ 0 := by omega
  have hPd_ne : Pd ≠ 0 := Polynomial.X_pow_sub_X_ne_zero (Nat.one_lt_pow hd_ne hp.one_lt)
  have hPn_ne : (Pn.map (algebraMap (ZMod p) K)) ≠ 0 :=
    Polynomial.map_ne_zero (Polynomial.X_pow_sub_X_ne_zero (Nat.one_lt_pow hn_ne hp.one_lt))
  have hcard_fp : Nat.card (ZMod p) = p := by
    rw [Nat.card_eq_fintype_card, ZMod.card p]
  have hset : Function.fixedPoints (fun z : K ↦ z ^ p)^[d] = Pd.rootSet K := by
    ext z
    rw [Polynomial.mem_rootSet_of_ne hPd_ne]
    change (fun w : K ↦ w ^ p)^[d] z = z ↔ Polynomial.aeval z Pd = 0
    rw [iterate_pow_apply, map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]
  have hdvd_poly : Pd ∣ Pn := by
    have hPd_prod :
        Pd = ∏ c ∈ d.divisors, ∏ f ∈ Polynomial.monicIrreduciblesFinset (ZMod p) c, f := by
      simpa [Pd, hcard_fp] using Polynomial.X_pow_natCard_pow_sub_X_eq_prod (ZMod p) hd
    have hPn_prod :
        Pn = ∏ c ∈ n.divisors, ∏ f ∈ Polynomial.monicIrreduciblesFinset (ZMod p) c, f := by
      simpa [Pn, hcard_fp] using Polynomial.X_pow_natCard_pow_sub_X_eq_prod (ZMod p) hn
    rw [hPd_prod, hPn_prod]
    exact Finset.prod_dvd_prod_of_subset d.divisors n.divisors _
      (Nat.divisors_subset_of_dvd hn_ne hdvd)
  have hsplits_Pn : (Pn.map (algebraMap (ZMod p) K)).Splits := by
    have hcardK : Nat.card K = p ^ n := GaloisField.card p n hn_ne
    simpa [Pn, hcardK] using (FiniteField.splits_X_pow_nat_card_sub_X p (K := K))
  have hsplits_Pd : (Pd.map (algebraMap (ZMod p) K)).Splits :=
    hsplits_Pn.of_dvd hPn_ne (Polynomial.map_dvd _ hdvd_poly)
  have hsep_Pd : Pd.Separable := by
    simpa [Pd, hcard_fp] using Polynomial.separable_X_pow_natCard_pow_sub_X (ZMod p) hd
  rw [hset, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    Polynomial.card_rootSet_eq_natDegree hsep_Pd hsplits_Pd]
  exact Polynomial.natDegree_X_pow_sub_X (Nat.one_lt_pow hd_ne hp.one_lt)

private lemma eq_of_sum_divisors_eq_on_dvd {A B : ℕ → ℕ} {n : ℕ}
    (hsum : ∀ d, 1 ≤ d → d ∣ n → ∑ c ∈ d.divisors, A c = ∑ c ∈ d.divisors, B c) :
    ∀ d, 1 ≤ d → d ∣ n → A d = B d := by
  intro d hd hdvd
  induction d using Nat.strongRecOn with
  | ind d ih =>
    have hd_ne : d ≠ 0 := by omega
    have h := hsum d hd hdvd
    rw [← Nat.cons_self_properDivisors hd_ne, Finset.sum_cons, Finset.sum_cons] at h
    have hprop : ∑ c ∈ d.properDivisors, A c = ∑ c ∈ d.properDivisors, B c := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [Nat.mem_properDivisors] at hc
      exact ih c hc.2 (Nat.pos_of_dvd_of_pos hc.1 hd) (hc.1.trans hdvd)
    omega

private lemma exists_equiv_permCongr_of_finite_of_ncard_minimalPeriodEqSet_eq
    {α β : Type} [Finite α] [Finite β] (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (hcard : ∀ ℓ : ℕ+, (σ.minimalPeriodEqSet ℓ).ncard = (τ.minimalPeriodEqSet ℓ).ncard) :
    ∃ e : α ≃ β, ∀ x : α, τ (e x) = e (σ x) := by
  have hcyc : ∀ L : Option ℕ+, σ.cardinalCycleCount L = τ.cardinalCycleCount L := by
    intro L
    rw [Equiv.Perm.cardinalCycleCount_eq_ofENat, Equiv.Perm.cardinalCycleCount_eq_ofENat]
    congr 1
    cases L with
    | none =>
      have h1 : σ.IsFiniteType :=
        (Equiv.Perm.isFiniteType_iff_forall_minimalPeriod_pos σ).mpr fun x ↦ by
          obtain ⟨m, hm_pos, hm_eq⟩ := σ.exists_pos_nat_pow_eq_self_of_finite x
          have hper : Function.IsPeriodicPt σ m x := by
            change (σ : α → α)^[m] x = x
            rwa [← Equiv.Perm.coe_pow]
          exact hper.minimalPeriod_pos hm_pos
      have h2 : τ.IsFiniteType :=
        (Equiv.Perm.isFiniteType_iff_forall_minimalPeriod_pos τ).mpr fun y ↦ by
          obtain ⟨m, hm_pos, hm_eq⟩ := τ.exists_pos_nat_pow_eq_self_of_finite y
          have hper : Function.IsPeriodicPt τ m y := by
            change (τ : β → β)^[m] y = y
            rwa [← Equiv.Perm.coe_pow]
          exact hper.minimalPeriod_pos hm_pos
      exact h1.trans h2.symm
    | some ℓ =>
      have hfin1 : σ.cycleEncard (some ℓ) < ⊤ :=
        (Set.toFinite (σ.orbitClassSet (some ℓ))).encard_lt_top
      have hfin2 : τ.cycleEncard (some ℓ) < ⊤ :=
        (Set.toFinite (τ.orbitClassSet (some ℓ))).encard_lt_top
      have henc : (σ.minimalPeriodEqSet ℓ).encard = (τ.minimalPeriodEqSet ℓ).encard := by
        rw [← (Set.toFinite (σ.minimalPeriodEqSet ℓ)).cast_ncard_eq,
          ← (Set.toFinite (τ.minimalPeriodEqSet ℓ)).cast_ncard_eq, hcard ℓ]
      rw [Equiv.Perm.encard_minimalPeriodEqSet, Equiv.Perm.encard_minimalPeriodEqSet] at henc
      set c₁ := (σ.cycleEncard (some ℓ)).toNat
      set c₂ := (τ.cycleEncard (some ℓ)).toNat
      have hc₁ : (c₁ : ℕ∞) = σ.cycleEncard (some ℓ) := ENat.natCast_toNat hfin1.ne
      have hc₂ : (c₂ : ℕ∞) = τ.cycleEncard (some ℓ) := ENat.natCast_toNat hfin2.ne
      rw [← hc₁, ← hc₂] at henc ⊢
      norm_cast at henc ⊢
      exact Nat.eq_of_mul_eq_mul_left ℓ.pos henc
  obtain ⟨e, he⟩ := Equiv.Perm.exists_equiv_permCongr_eq_of_cardinalCycleCount_eq σ τ hcyc
  refine ⟨e, fun x ↦ ?_⟩
  have hx := Equiv.Perm.ext_iff.mp he (e x)
  simpa [Equiv.permCongr_apply] using hx.symm

/-- For prime `p` and `1 ≤ n`, there exists a bijection from
`Function.fixedPoints (sawtoothGen p I)^[n]` to `GaloisField p n` intertwining `sawtoothGen p I`
with the $p$-th power Frobenius map. -/
theorem exists_equiv_fixedPoints_sawtoothGen_galoisField {p : ℕ} [Fact p.Prime] (I : Finset ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ B : Function.fixedPoints (sawtoothGen p I)^[n] ≃ GaloisField p n,
      ∀ x : Function.fixedPoints (sawtoothGen p I)^[n],
        (B x) ^ p =
          B ⟨sawtoothGen p I x.1, mapsTo_fixedPoints_iterate (sawtoothGen p I) n x.2⟩ := by
  have hp : p.Prime := Fact.out
  have hn_ne : n ≠ 0 := by omega
  have : Finite (Function.fixedPoints (sawtoothGen p I)^[n]) :=
    finite_fixedPoints_sawtoothGen_iterate hp.two_le I hn
  set σ := fixedPointsIteratePerm (sawtoothGen p I) hn
  set τ := galoisFieldFrobeniusPerm (p := p) hn
  set φ : GaloisField p n → GaloisField p n := fun z ↦ z ^ p
  have hper_eq : ∀ d, 1 ≤ d → d ∣ n →
      (periodicOfOrder (sawtoothGen p I) d).ncard = (periodicOfOrder φ d).ncard := by
    refine eq_of_sum_divisors_eq_on_dvd fun d hd hdvd ↦ ?_
    rw [sum_divisors_ncard_periodicOfOrder_sawtoothGen hp.two_le I hd,
      sum_divisors_ncard_periodicOfOrder φ hd (Set.toFinite _),
      ncard_fixedPoints_galoisField_frobenius_of_dvd hn hd hdvd]
  have hcard : ∀ ℓ : ℕ+, (σ.minimalPeriodEqSet ℓ).ncard = (τ.minimalPeriodEqSet ℓ).ncard := by
    intro ℓ
    rw [ncard_minimalPeriodEqSet_fixedPointsIteratePerm (sawtoothGen p I) hn ℓ]
    have hτ_eq : (τ.minimalPeriodEqSet ℓ).ncard =
        if (ℓ : ℕ) ∣ n then (periodicOfOrder φ ℓ).ncard else 0 := by
      split_ifs with hdvd
      · have hset : τ.minimalPeriodEqSet ℓ = periodicOfOrder φ ℓ := by
          ext z
          rw [Equiv.Perm.mem_minimalPeriodEqSet_iff, mem_periodicOfOrder_iff_minimalPeriod_eq]
          rfl
        rw [hset]
      · have hempty : τ.minimalPeriodEqSet ℓ = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro z hz
          rw [Equiv.Perm.mem_minimalPeriodEqSet_iff] at hz
          let _ : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
          have hcardK : Fintype.card (GaloisField p n) = p ^ n := by
            rw [Fintype.card_eq_nat_card, GaloisField.card p n hn_ne]
          have hz_per : Function.IsPeriodicPt τ n z := by
            change φ^[n] z = z
            rw [iterate_pow_apply, ← hcardK]
            exact FiniteField.pow_card z
          exact hdvd (hz ▸ hz_per.minimalPeriod_dvd)
        rw [hempty, Set.ncard_empty]
    rw [hτ_eq]
    split_ifs with hdvd
    · exact hper_eq ℓ ℓ.pos hdvd
    · rfl
  exact exists_equiv_permCongr_of_finite_of_ncard_minimalPeriodEqSet_eq σ τ hcard

/-- For prime `p` and `1 ≤ n`, there exists a bijection from
`Function.fixedPoints (sawtooth p)^[n]` to `GaloisField p n` intertwining `sawtooth p` with the
$p$-th power Frobenius map. -/
theorem exists_equiv_fixedPoints_sawtooth_galoisField {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) :
    ∃ B : Function.fixedPoints (sawtooth p)^[n] ≃ GaloisField p n,
      ∀ x : Function.fixedPoints (sawtooth p)^[n],
        (B x) ^ p = B ⟨sawtooth p x.1, mapsTo_fixedPoints_iterate (sawtooth p) n x.2⟩ := by
  have hfn : sawtooth p = sawtoothGen p (evenRange p) := funext (sawtooth_def p)
  rw [hfn]
  exact exists_equiv_fixedPoints_sawtoothGen_galoisField (p := p) (evenRange p) hn

/-- For prime `p`, `1 ≤ n`, and any finite field `F` of cardinality `p ^ n`, there exists a
bijection from `Function.fixedPoints (sawtoothGen p I)^[n]` to `F` intertwining `sawtoothGen p I`
with the $p$-th power Frobenius map. -/
theorem exists_equiv_fixedPoints_sawtoothGen_frobenius {p : ℕ} (hp : p.Prime) (I : Finset ℕ)
    {n : ℕ} (hn : 1 ≤ n) (F : Type*) [Field F] [Fintype F] (hcard : Fintype.card F = p ^ n) :
    ∃ B : Function.fixedPoints (sawtoothGen p I)^[n] ≃ F,
      ∀ x : Function.fixedPoints (sawtoothGen p I)^[n],
        (B x) ^ p =
          B ⟨sawtoothGen p I x.1, mapsTo_fixedPoints_iterate (sawtoothGen p I) n x.2⟩ := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
  have hn_ne : n ≠ 0 := by omega
  have hGF : Fintype.card (GaloisField p n) = Fintype.card F := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p n hn_ne, hcard]
  let e : GaloisField p n ≃+* F := FiniteField.ringEquivOfCardEq hGF
  obtain ⟨B₀, hB₀⟩ := exists_equiv_fixedPoints_sawtoothGen_galoisField (p := p) I hn
  refine ⟨B₀.trans e.toEquiv, fun x ↦ ?_⟩
  simp [← map_pow, hB₀ x]

/-- For prime `p`, `1 ≤ n`, and any finite field `F` of cardinality `p ^ n`, there exists a
bijection from `Function.fixedPoints (sawtooth p)^[n]` to `F` intertwining `sawtooth p` with the
$p$-th power Frobenius map. -/
theorem exists_equiv_fixedPoints_sawtooth_frobenius {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n)
    (F : Type*) [Field F] [Fintype F] (hcard : Fintype.card F = p ^ n) :
    ∃ B : Function.fixedPoints (sawtooth p)^[n] ≃ F,
      ∀ x : Function.fixedPoints (sawtooth p)^[n],
        (B x) ^ p = B ⟨sawtooth p x.1, mapsTo_fixedPoints_iterate (sawtooth p) n x.2⟩ := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
  have hn_ne : n ≠ 0 := by omega
  have hGF : Fintype.card (GaloisField p n) = Fintype.card F := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p n hn_ne, hcard]
  let e : GaloisField p n ≃+* F := FiniteField.ringEquivOfCardEq hGF
  obtain ⟨B₀, hB₀⟩ := exists_equiv_fixedPoints_sawtooth_galoisField (p := p) hn
  refine ⟨B₀.trans e.toEquiv, fun x ↦ ?_⟩
  simp [← map_pow, hB₀ x]

end Papers.arxiv_2111_13745
