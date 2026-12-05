module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson,
   "The Bose-Chowla argument for Sidon sets", arXiv:2104.12711,
   https://arxiv.org/abs/2104.12711 (DOI: https://doi.org/10.1016/j.jnt.2021.08.005).
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0);
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2104_12711.ClassicalSidon

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HeathBrownPrimes
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# The Bose–Chowla Theorem and Asymptotic Lower Bound for Classical Sidon Sets

This module formalizes Section 2 of Melvyn B. Nathanson,
*The Bose-Chowla argument for Sidon sets* (`arXiv:2104.12711`):
* **Theorem 1 (`BC-Sidon:theorem:BC-1`, Bose–Chowla)**: given a finite field $K = \mathbb{F}_q$,
  a degree-$h$ extension $L / K$ with $h \ge 2$, and a generator $\theta$ of $L^\times$, every
  $\lambda \in K$ determines a unique integer $a(\lambda) \in \{1, 2, \dots, q^h - 2\}$ with
  $\theta^{a(\lambda)} = \theta - \lambda$, and the resulting set
  $A = \{a(\lambda) : \lambda \in K\} \subseteq \{1, \dots, q^h - 2\}$ has cardinality $q$ and is
  a classical Sidon set of order $h$ modulo $q^h - 1$.
* **Corollary 1 (`BC-Sidon:corollary:BC-1`)**: for every prime power $q$ and integer $h \ge 2$,
  $F_h(q^h - 2) \ge q$.
* **Theorem 2 (`BC-Sidon:theorem:BC-2`, Bose–Chowla)**: for every integer $h \ge 2$,
  $\liminf_{n \to \infty} \frac{F_h(n)}{n^{1/h}} \ge 1$ (hence $> 0$), proved unconditionally in
  Lean with standard Lean axioms using the proved short-interval prime theorem in
  `PaperLib.NumberTheory.ExplicitPrimeAbundancy.HeathBrownPrimes`.

All declarations live in `namespace Papers.arxiv_2104_12711`.

## Main declarations

* `existsUnique_boseChowla_exp_of_gen`: uniqueness of $a \in \{1, \dots, q^h - 2\}$ with
  $u^a = \theta - \lambda$ for each $\lambda \in K$ and generator $u$ of $L^\times$.
* `boseChowlaExp`, `boseChowlaSet`: the discrete-logarithm exponent $a(\lambda) \in \mathbb{Z}$
  and Bose–Chowla Sidon set $A \subseteq \{1, \dots, q^h - 2\}$.
* `boseChowla_theorem`, `boseChowla_theorem_witness_three_two`: Theorem 1
  (`BC-Sidon:theorem:BC-1`), showing $A \subseteq \{1, \dots, q^h - 2\}$, $|A| = q$, and
  `IsModAddSidonOfOrder (q ^ h - 1) A h`, together with a concrete witness for
  `ZMod 3` / `GaloisField 3 2`.
* `le_maxSidonCard_primePow_sub_two`: Corollary 1 (`BC-Sidon:corollary:BC-1`),
  $q \le F_h(q^h - 2)$ for every prime power $q$ and $h \ge 2$.
* `one_le_liminf_maxSidonCard_div_rpow`, `zero_lt_liminf_maxSidonCard_div_rpow`: Theorem 2
  (`BC-Sidon:theorem:BC-2`), $1 \le \liminf_{n \to \infty} \frac{F_h(n)}{n^{1/h}}$ and
  $0 < \liminf_{n \to \infty} \frac{F_h(n)}{n^{1/h}}$ in `EReal` for every $h \ge 2$.

## Source correspondence

Corresponds to Section 2 of `main.tex` inside
`Papers.arxiv_2104_12711`:
* ``: `existsUnique_boseChowla_exp_of_gen`, `boseChowlaExp`,
  `boseChowlaSet`, `boseChowla_theorem`, `boseChowla_theorem_witness_three_two`.
* ``: `le_maxSidonCard_primePow_sub_two`.
* ``: `one_le_liminf_maxSidonCard_div_rpow`,
  `zero_lt_liminf_maxSidonCard_div_rpow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_12711

open Finset Filter Polynomial
open scoped Topology

/-! ### Auxiliary Finite-Field Generator and Polynomial Lemmas -/

section FieldSetup

/-- A generator `θ : Lˣ` of the multiplicative group `Lˣ` has order `Nat.card L - 1`. -/
theorem orderOf_eq_natCard_sub_one_of_zpowers_eq_top {L : Type*} [Field L] [Finite L] {θ : Lˣ}
    (hθ : Subgroup.zpowers θ = ⊤) : orderOf θ = Nat.card L - 1 := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have h1 : orderOf θ = Nat.card (Subgroup.zpowers θ) := (Nat.card_zpowers θ).symm
  rw [h1, hθ]
  calc
    Nat.card (⊤ : Subgroup Lˣ) = Nat.card Lˣ := Nat.card_congr Subgroup.topEquiv.toEquiv
    _ = Fintype.card Lˣ := Nat.card_eq_fintype_card
    _ = Fintype.card L - 1 := Fintype.card_units L
    _ = Nat.card L - 1 := by rw [Nat.card_eq_fintype_card]

/-- A generator `θ : Lˣ` of `Lˣ` generates the field extension `L / K` as an intermediate field,
so `minpoly K (θ : L)` has degree `Module.finrank K L`. -/
theorem natDegree_minpoly_eq_finrank_of_zpowers_eq_top {K L : Type*} [Field K] [Field L]
    [Finite L] [Algebra K L] {θ : Lˣ} (hθ : Subgroup.zpowers θ = ⊤) :
    (minpoly K (θ : L)).natDegree = Module.finrank K L := by
  have htop : IntermediateField.adjoin K ({(θ : L)} : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · subst hx; exact zero_mem _
    · let u : Lˣ := Units.mk0 x hx
      have hu : u ∈ Subgroup.zpowers θ := hθ.symm ▸ Subgroup.mem_top u
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hu
      have hxk : (θ : L) ^ k = x := by
        have := congrArg Units.val hk
        simpa [u] using this
      rw [← hxk]
      exact zpow_mem (IntermediateField.subset_adjoin K _ (Set.mem_singleton _)) k
  have halg : IsIntegral K (θ : L) := Algebra.IsIntegral.isIntegral (θ : L)
  have hdim := IntermediateField.adjoin.finrank halg
  have htop_dim : Module.finrank K (IntermediateField.adjoin K ({(θ : L)} : Set L)) =
      Module.finrank K L := by
    rw [htop]
    exact LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
  omega

/-- If `Module.finrank K L ≥ 2` and `θ : Lˣ` generates `Lˣ`, then `(θ : L)` is not in the image of
`algebraMap K L`. -/
theorem coe_notMem_range_algebraMap_of_zpowers_eq_top {K L : Type*} [Field K] [Field L]
    [Finite L] [Algebra K L] {θ : Lˣ}
    (hh : 2 ≤ Module.finrank K L) (hθ : Subgroup.zpowers θ = ⊤) :
    ∀ lam : K, (θ : L) ≠ algebraMap K L lam := by
  intro lam hlam
  have hdeg := natDegree_minpoly_eq_finrank_of_zpowers_eq_top (K := K) hθ
  have hroot : Polynomial.aeval (θ : L) (Polynomial.X - Polynomial.C lam) = 0 := by
    simp [hlam]
  have hdvd : minpoly K (θ : L) ∣ Polynomial.X - Polynomial.C lam :=
    minpoly.dvd K (θ : L) hroot
  have hne : (Polynomial.X - Polynomial.C lam : K[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero lam
  have hle : (minpoly K (θ : L)).natDegree ≤ (Polynomial.X - Polynomial.C lam : K[X]).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hne
  rw [Polynomial.natDegree_X_sub_C] at hle
  omega

/-- For any generator `θ : Lˣ` of `Lˣ` and `h = Module.finrank K L ≥ 2`, every `lam : K` satisfies
`(θ : L) - algebraMap K L lam ≠ 0`. -/
theorem sub_algebraMap_ne_zero_of_zpowers_eq_top {K L : Type*} [Field K] [Field L]
    [Finite L] [Algebra K L] {θ : Lˣ}
    (hh : 2 ≤ Module.finrank K L) (hθ : Subgroup.zpowers θ = ⊤) (lam : K) :
    (θ : L) - algebraMap K L lam ≠ 0 :=
  sub_ne_zero.mpr (coe_notMem_range_algebraMap_of_zpowers_eq_top hh hθ lam)

/-- **Unique discrete-logarithm exponent** in the Bose–Chowla construction (and generalized to
any unit power `θ ^ c` generating `Lˣ`): if `u : Lˣ` generates `Lˣ` and `Module.finrank K L ≥ 2`,
then for every `lam : K` there is a unique natural number `a ∈ {1, ..., |L| - 2}` such that
`(u : L) ^ a = (θ : L) - algebraMap K L lam`. -/
theorem existsUnique_boseChowla_exp_of_gen {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] {θ u : Lˣ}
    (hh : 2 ≤ Module.finrank K L) (hθ : Subgroup.zpowers θ = ⊤)
    (hu : Subgroup.zpowers u = ⊤) (lam : K) :
    ∃! a : ℕ, 1 ≤ a ∧ a ≤ Nat.card L - 2 ∧
      (u : L) ^ a = (θ : L) - algebraMap K L lam := by
  have : Fintype K := Fintype.ofFinite K
  have : Fintype L := Fintype.ofFinite L
  have hord : orderOf u = Nat.card L - 1 := orderOf_eq_natCard_sub_one_of_zpowers_eq_top hu
  have hcardK : 2 ≤ Nat.card K := Finite.one_lt_card
  have hcardL : 4 ≤ Nat.card L := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := L)]
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ Nat.card K ^ 2 := Nat.pow_le_pow_left hcardK 2
      _ ≤ Nat.card K ^ Module.finrank K L := Nat.pow_le_pow_right (by omega) hh
  have hne : (θ : L) - algebraMap K L lam ≠ 0 :=
    sub_algebraMap_ne_zero_of_zpowers_eq_top hh hθ lam
  let w : Lˣ := Units.mk0 ((θ : L) - algebraMap K L lam) hne
  have hw_mem : w ∈ Subgroup.zpowers u := hu.symm ▸ Subgroup.mem_top w
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hw_mem
  have hord_pos : 0 < orderOf u := by omega
  let r : ℕ := (k % (orderOf u : ℤ)).toNat
  have hr_nonneg : 0 ≤ k % (orderOf u : ℤ) := Int.emod_nonneg k (by omega)
  have hr_lt : r < orderOf u := by
    have hlt : k % (orderOf u : ℤ) < (orderOf u : ℤ) := Int.emod_lt_of_pos k (by omega)
    omega
  have hr_cast : (r : ℤ) = k % (orderOf u : ℤ) := Int.toNat_of_nonneg hr_nonneg
  have hpow_u : u ^ r = w := by
    rw [← zpow_natCast u r, hr_cast]
    have hdiv : u ^ k = u ^ (k % (orderOf u : ℤ)) := by
      have hdecomp : k = (orderOf u : ℤ) * (k / (orderOf u : ℤ)) + k % (orderOf u : ℤ) :=
        (Int.mul_ediv_add_emod k (orderOf u : ℤ)).symm
      conv_lhs => rw [hdecomp, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow,
        one_mul]
    rw [← hdiv, hk]
  have hpow_coe : (u : L) ^ r = (θ : L) - algebraMap K L lam := by
    have := congrArg Units.val hpow_u
    simpa [w] using this
  have hr_ne_zero : r ≠ 0 := by
    intro hr0
    rw [hr0, pow_zero] at hpow_coe
    have h1 : (θ : L) = algebraMap K L (lam + 1) := by
      rw [map_add, map_one]
      have : (1 : L) = (θ : L) - algebraMap K L lam := hpow_coe
      exact eq_add_of_sub_eq' this.symm
    exact coe_notMem_range_algebraMap_of_zpowers_eq_top hh hθ (lam + 1) h1
  refine ⟨r, ⟨by omega, by omega, hpow_coe⟩, ?_⟩
  rintro a ⟨ha1, ha2, hapow⟩
  have hua : u ^ a = u ^ r := by
    apply Units.ext
    simpa using hapow.trans hpow_coe.symm
  have hmod : a ≡ r [MOD orderOf u] := (pow_eq_pow_iff_modEq).mp hua
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : a < orderOf u), Nat.mod_eq_of_lt hr_lt] at hmod
  exact hmod

/-- **Polynomial root-multiset equality lemma**: if `f, g : K[X]` are monic polynomials of degree
`h = Module.finrank K L` with `aeval θ f = aeval θ g` where `θ : Lˣ` generates `Lˣ`, then
`f = g`. -/
theorem eq_of_monic_of_natDegree_eq_finrank_of_aeval_eq {K L : Type*} [Field K] [Field L]
    [Finite L] [Algebra K L] {θ : Lˣ}
    (hθ : Subgroup.zpowers θ = ⊤) {f g : K[X]}
    (hf_mon : f.Monic) (hg_mon : g.Monic)
    (hf_deg : f.natDegree = Module.finrank K L) (hg_deg : g.natDegree = Module.finrank K L)
    (heval : Polynomial.aeval (θ : L) f = Polynomial.aeval (θ : L) g) :
    f = g := by
  by_contra hne
  have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hroot : Polynomial.aeval (θ : L) (f - g) = 0 := by
    rw [map_sub, heval, sub_self]
  have hdvd : minpoly K (θ : L) ∣ f - g := minpoly.dvd K (θ : L) hroot
  have hmin_le : (minpoly K (θ : L)).natDegree ≤ (f - g).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hsub_ne
  have hmin_eq : (minpoly K (θ : L)).natDegree = Module.finrank K L :=
    natDegree_minpoly_eq_finrank_of_zpowers_eq_top hθ
  have hsub_lt : (f - g).natDegree < Module.finrank K L := by
    refine Polynomial.natDegree_lt_iff_degree_lt hsub_ne |>.mpr ?_
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.coeff_sub]
    rcases eq_or_lt_of_le hm with rfl | hgt
    · rw [← hf_deg, hf_mon.coeff_natDegree, hf_deg, ← hg_deg, hg_mon.coeff_natDegree, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hf_deg.symm ▸ hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hg_deg.symm ▸ hgt), sub_self]
  omega

/-- If two products `∏ i : Fin h, (X - C (lam₁ i))` and `∏ i : Fin h, (X - C (lam₂ i))` over a
field `K` are equal, then the multisets `lam₁` and `lam₂` are equal (i.e. `lam₁` and `lam₂` are
coordinate permutations of each other). -/
theorem tupleToSym_eq_of_prod_X_sub_C_eq {K : Type*} [Field K] {h : ℕ} {lam₁ lam₂ : Fin h → K}
    (heq : (∏ i : Fin h, (Polynomial.X - Polynomial.C (lam₁ i))) =
      ∏ i : Fin h, (Polynomial.X - Polynomial.C (lam₂ i))) :
    tupleToSym lam₁ = tupleToSym lam₂ := by
  have hroots : (∏ i : Fin h, (Polynomial.X - Polynomial.C (lam₁ i))).roots =
      (∏ i : Fin h, (Polynomial.X - Polynomial.C (lam₂ i))).roots := congrArg Polynomial.roots heq
  have hroots_eq : ∀ lam : Fin h → K,
      (∏ i : Fin h, (Polynomial.X - Polynomial.C (lam i))).roots =
        (List.ofFn lam : Multiset K) := by
    intro lam
    have hprod_ne : ∀ s : Finset (Fin h),
        (∏ i ∈ s, (Polynomial.X - Polynomial.C (lam i))) ≠ 0 := fun s ↦
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (lam i)
    have hroots_prod :
        (∏ i : Fin h, (Polynomial.X - Polynomial.C (lam i))).roots =
          (Finset.univ : Finset (Fin h)).val.map lam := by
      have h1 := Polynomial.roots_prod (f := fun i : Fin h ↦ Polynomial.X - Polynomial.C (lam i))
        Finset.univ (hprod_ne Finset.univ)
      rw [h1]
      simp [Polynomial.roots_X_sub_C]
    rw [hroots_prod]
    have hval : ((Finset.univ : Finset (Fin h)).val : Multiset (Fin h)) =
        (List.finRange h : Multiset (Fin h)) := rfl
    rw [hval, Multiset.map_coe, ← List.ofFn_eq_map]
  rw [hroots_eq lam₁, hroots_eq lam₂] at hroots
  rw [tupleToSym_def, tupleToSym_def]
  exact Subtype.ext hroots

/-! ### The Bose–Chowla Construction -/

section BoseChowlaSet

variable {K L : Type*} [Field K] [Finite K] [Field L] [Finite L] [Algebra K L]

/-- For a generator `θ : Lˣ` of `Lˣ` over `K` with `h = Module.finrank K L ≥ 2`, the unique
integer exponent `a(λ) ∈ {1, ..., |L| - 2}` such that `θ ^ a(λ) = θ - λ`. -/
noncomputable def boseChowlaExp {θ : Lˣ} (hh : 2 ≤ Module.finrank K L)
    (hθ : Subgroup.zpowers θ = ⊤) (lam : K) : ℤ :=
  ((existsUnique_boseChowla_exp_of_gen hh hθ hθ lam).choose : ℤ)

/-- Definitional unfolding of `boseChowlaExp`. -/
theorem boseChowlaExp_def {θ : Lˣ} (hh : 2 ≤ Module.finrank K L)
    (hθ : Subgroup.zpowers θ = ⊤) (lam : K) :
    boseChowlaExp hh hθ lam = ((existsUnique_boseChowla_exp_of_gen hh hθ hθ lam).choose : ℤ) := by
  rw [boseChowlaExp]

/-- Specification of `boseChowlaExp`: bounds `1 ≤ a(λ) ≤ |L| - 2` and `θ ^ a(λ) = θ - λ`. -/
theorem boseChowlaExp_spec {θ : Lˣ} (hh : 2 ≤ Module.finrank K L)
    (hθ : Subgroup.zpowers θ = ⊤) (lam : K) :
    (1 : ℤ) ≤ boseChowlaExp hh hθ lam ∧
      boseChowlaExp hh hθ lam ≤ (Nat.card L - 2 : ℕ) ∧
      (θ : L) ^ (boseChowlaExp hh hθ lam).toNat = (θ : L) - algebraMap K L lam := by
  have hspec := (existsUnique_boseChowla_exp_of_gen hh hθ hθ lam).choose_spec.1
  refine ⟨?_, ?_, ?_⟩
  · rw [boseChowlaExp_def]; exact_mod_cast hspec.1
  · rw [boseChowlaExp_def]; exact_mod_cast hspec.2.1
  · rw [boseChowlaExp_def, Int.toNat_natCast]; exact hspec.2.2

/-- Injectivity of `boseChowlaExp`: distinct elements of `K` yield distinct exponents. -/
theorem boseChowlaExp_injective {θ : Lˣ} (hh : 2 ≤ Module.finrank K L)
    (hθ : Subgroup.zpowers θ = ⊤) : Function.Injective (boseChowlaExp hh hθ) := by
  intro lam₁ lam₂ heq
  have h1 := (boseChowlaExp_spec hh hθ lam₁).2.2
  have h2 := (boseChowlaExp_spec hh hθ lam₂).2.2
  rw [heq] at h1
  have hsub : (θ : L) - algebraMap K L lam₁ = (θ : L) - algebraMap K L lam₂ := h1.symm.trans h2
  exact (algebraMap K L).injective (sub_right_inj.mp hsub)

/-- The Bose–Chowla subset $A = \{a(\lambda) : \lambda \in K\} \subseteq \{1, \dots, q^h - 2\}$. -/
noncomputable def boseChowlaSet {θ : Lˣ} (hh : 2 ≤ Module.finrank K L)
    (hθ : Subgroup.zpowers θ = ⊤) : Finset ℤ :=
  (Set.finite_univ (α := K)).toFinset.image (boseChowlaExp hh hθ)

/-- Definitional unfolding of `boseChowlaSet`. -/
theorem boseChowlaSet_def {θ : Lˣ} (hh : 2 ≤ Module.finrank K L)
    (hθ : Subgroup.zpowers θ = ⊤) :
    boseChowlaSet hh hθ = (Set.finite_univ (α := K)).toFinset.image (boseChowlaExp hh hθ) := by
  rw [boseChowlaSet]

/-- Membership characterization for `boseChowlaSet`. -/
@[simp, grind =]
theorem mem_boseChowlaSet_iff {θ : Lˣ} (hh : 2 ≤ Module.finrank K L)
    (hθ : Subgroup.zpowers θ = ⊤) {a : ℤ} :
    a ∈ boseChowlaSet hh hθ ↔ ∃ lam : K, boseChowlaExp hh hθ lam = a := by
  rw [boseChowlaSet_def, Finset.mem_image]
  simp

/-- **Bose–Chowla modular Sidon theorem**:
for a finite field `K` of cardinality `q = Nat.card K`, a degree-`h` extension `L / K` (`h ≥ 2`),
and a generator `θ` of `Lˣ`:
1. `A = {a(λ) : λ ∈ K}` satisfies `A ⊆ {1, ..., q^h - 2}`;
2. `A.card = q`;
3. `A` is a classical Sidon set of order `h` modulo `q^h - 1`. -/
theorem boseChowla_theorem {θ : Lˣ} (hh : 2 ≤ Module.finrank K L)
    (hθ : Subgroup.zpowers θ = ⊤) :
    (∀ a ∈ boseChowlaSet hh hθ,
      (1 : ℤ) ≤ a ∧ a ≤ (Nat.card K ^ Module.finrank K L - 2 : ℕ)) ∧
    (boseChowlaSet hh hθ).card = Nat.card K ∧
    IsModAddSidonOfOrder (Nat.card K ^ Module.finrank K L - 1)
      (boseChowlaSet hh hθ : Set ℤ) (Module.finrank K L) := by
  have : Fintype K := Fintype.ofFinite K
  have : Fintype L := Fintype.ofFinite L
  have hcardL : Nat.card L = Nat.card K ^ Module.finrank K L :=
    Module.natCard_eq_pow_finrank (K := K) (V := L)
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨lam, rfl⟩ := (mem_boseChowlaSet_iff hh hθ).mp ha
    have hspec := boseChowlaExp_spec hh hθ lam
    rw [← hcardL]
    exact ⟨hspec.1, hspec.2.1⟩
  · rw [boseChowlaSet_def, Finset.card_image_of_injective _ (boseChowlaExp_injective hh hθ)]
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, Set.ncard_univ]
  · rw [isModAddSidonOfOrder_iff]
    intro s₁ s₂ hs₁ hs₂ hmod
    let h := Module.finrank K L
    obtain ⟨q₁, hq₁⟩ := (tuplePermQuotientEquivSym ℤ h).surjective s₁
    obtain ⟨q₂, hq₂⟩ := (tuplePermQuotientEquivSym ℤ h).surjective s₂
    obtain ⟨a₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨a₂, rfl⟩ := Quotient.exists_rep q₂
    rw [tuplePermQuotientEquivSym_mk] at hq₁ hq₂
    have ha₁_mem : ∀ i : Fin h, a₁ i ∈ boseChowlaSet hh hθ := fun i ↦ by
      have hm : a₁ i ∈ tupleToSym a₁ := by
        rw [tupleToSym_def]
        change a₁ i ∈ (List.ofFn a₁ : Multiset ℤ)
        exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
      rw [hq₁] at hm
      exact Finset.mem_coe.mp (hs₁ (a₁ i) hm)
    have ha₂_mem : ∀ i : Fin h, a₂ i ∈ boseChowlaSet hh hθ := fun i ↦ by
      have hm : a₂ i ∈ tupleToSym a₂ := by
        rw [tupleToSym_def]
        change a₂ i ∈ (List.ofFn a₂ : Multiset ℤ)
        exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
      rw [hq₂] at hm
      exact Finset.mem_coe.mp (hs₂ (a₂ i) hm)
    choose lam₁ hlam₁ using fun i ↦ (mem_boseChowlaSet_iff hh hθ).mp (ha₁_mem i)
    choose lam₂ hlam₂ using fun i ↦ (mem_boseChowlaSet_iff hh hθ).mp (ha₂_mem i)
    have hsum_mod :
        (∑ i : Fin h, a₁ i) ≡ (∑ i : Fin h, a₂ i) [ZMOD (Nat.card L - 1 : ℕ)] := by
      rw [← hq₁, ← hq₂, tupleToSym_coe_sum, tupleToSym_coe_sum, ← hcardL] at hmod
      exact hmod
    have hord : orderOf θ = Nat.card L - 1 := orderOf_eq_natCard_sub_one_of_zpowers_eq_top hθ
    have hzpow_eq : θ ^ (∑ i : Fin h, a₁ i) = θ ^ (∑ i : Fin h, a₂ i) := by
      have hdvd : ((orderOf θ : ℕ) : ℤ) ∣ (∑ i : Fin h, a₁ i) - (∑ i : Fin h, a₂ i) := by
        rw [hord]
        exact hsum_mod.symm.dvd
      obtain ⟨t, ht⟩ := hdvd
      have hadd : (∑ i : Fin h, a₁ i) = (∑ i : Fin h, a₂ i) + (orderOf θ : ℤ) * t := by
        linarith
      rw [hadd, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
    have hprod_zpow : ∀ (f : Fin h → ℤ), ∏ i : Fin h, θ ^ (f i) = θ ^ (∑ i : Fin h, f i) := by
      intro f
      induction (Finset.univ : Finset (Fin h)) using Finset.cons_induction with
      | empty => simp
      | cons i s hi ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add, ih]
    have hprod_eval : ∀ (a : Fin h → ℤ) (lam : Fin h → K),
        (∀ i, boseChowlaExp hh hθ (lam i) = a i) →
        Polynomial.aeval (θ : L) (∏ i : Fin h, (Polynomial.X - Polynomial.C (lam i))) =
          ((θ ^ (∑ i : Fin h, a i) : Lˣ) : L) := by
      intro a lam hlam
      rw [map_prod]
      have hfac : ∀ i : Fin h,
          Polynomial.aeval (θ : L) (Polynomial.X - Polynomial.C (lam i)) =
            ((θ ^ (a i) : Lˣ) : L) := by
        intro i
        simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
        have hsp := (boseChowlaExp_spec hh hθ (lam i))
        have hnn : 0 ≤ a i := by linarith [hsp.1, hlam i]
        rw [← hsp.2.2, hlam i]
        have hcast : ((a i).toNat : ℤ) = a i := Int.toNat_of_nonneg hnn
        conv_rhs => rw [← hcast, zpow_natCast, Units.val_pow_eq_pow_val]
      simp_rw [hfac]
      have hprod_coe : (∏ i : Fin h, ((θ ^ (a i) : Lˣ) : L)) =
          (((∏ i : Fin h, θ ^ (a i) : Lˣ) : L)) :=
        (map_prod (Units.coeHom L) (fun i : Fin h ↦ θ ^ (a i)) Finset.univ).symm
      rw [hprod_coe, hprod_zpow]
    have heval :
        Polynomial.aeval (θ : L) (∏ i : Fin h, (Polynomial.X - Polynomial.C (lam₁ i))) =
          Polynomial.aeval (θ : L) (∏ i : Fin h, (Polynomial.X - Polynomial.C (lam₂ i))) := by
      rw [hprod_eval a₁ lam₁ hlam₁, hprod_eval a₂ lam₂ hlam₂, hzpow_eq]
    have hmon : ∀ lam : Fin h → K,
        (∏ i : Fin h, (Polynomial.X - Polynomial.C (lam i))).Monic := fun lam ↦
      Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (lam i)
    have hdeg : ∀ lam : Fin h → K,
        (∏ i : Fin h, (Polynomial.X - Polynomial.C (lam i))).natDegree = h := fun lam ↦ by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (lam i)]
      simp
    have hpoly_eq :
        (∏ i : Fin h, (Polynomial.X - Polynomial.C (lam₁ i))) =
          ∏ i : Fin h, (Polynomial.X - Polynomial.C (lam₂ i)) :=
      eq_of_monic_of_natDegree_eq_finrank_of_aeval_eq hθ (hmon lam₁) (hmon lam₂)
        (hdeg lam₁) (hdeg lam₂) heval
    have hsym_lam : tupleToSym lam₁ = tupleToSym lam₂ :=
      tupleToSym_eq_of_prod_X_sub_C_eq hpoly_eq
    obtain ⟨σ, hσ⟩ := tuplePermEquiv_iff.mp (tuplePermEquiv_iff_tupleToSym_eq.mpr hsym_lam)
    rw [← hq₁, ← hq₂]
    refine tuplePermEquiv_iff_tupleToSym_eq.mp (tuplePermEquiv_iff.mpr ⟨σ, funext fun i ↦ ?_⟩)
    have hσi : lam₂ i = lam₁ (σ i) := by simpa [tuplePermAction_apply] using congrFun hσ i
    rw [tuplePermAction_apply, ← hlam₂ i, hσi, hlam₁ (σ i)]

end BoseChowlaSet

end FieldSetup

/-- Concrete non-degenerate witness for `boseChowla_theorem` with `K = ZMod 3` and
`L = GaloisField 3 2` (`q = 3`, `h = 2`): `Module.finrank (ZMod 3) (GaloisField 3 2) ≥ 2`,
`(GaloisField 3 2)ˣ` is cyclic, and `boseChowla_theorem` yields a `3`-element modular Sidon set
of order `2` modulo `8` contained in `{1, ..., 7}`. -/
theorem boseChowla_theorem_witness_three_two :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    2 ≤ Module.finrank (ZMod 3) (GaloisField 3 2) ∧
    (∃ θ : (GaloisField 3 2)ˣ, Subgroup.zpowers θ = ⊤) ∧
    ∃ A : Finset ℤ, (∀ a ∈ A, (1 : ℤ) ≤ a ∧ a ≤ 7) ∧ A.card = 3 ∧
      IsModAddSidonOfOrder 8 (A : Set ℤ) 2 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hfinrank : Module.finrank (ZMod 3) (GaloisField 3 2) = 2 :=
    GaloisField.finrank (p := 3) (n := 2) (by decide)
  have hh : 2 ≤ Module.finrank (ZMod 3) (GaloisField 3 2) := by omega
  obtain ⟨θ, hθ_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 3 2)ˣ)
  have hθ : Subgroup.zpowers θ = ⊤ := eq_top_iff.mpr fun x _ ↦ hθ_gen x
  have hbc := boseChowla_theorem (K := ZMod 3) (L := GaloisField 3 2) (θ := θ) hh hθ
  have hcardK : Nat.card (ZMod 3) = 3 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  refine ⟨hh, ⟨θ, hθ⟩, boseChowlaSet (K := ZMod 3) (L := GaloisField 3 2) hh hθ, ?_, ?_, ?_⟩
  · intro a ha
    have h1 := hbc.1 a ha
    rw [hcardK, hfinrank] at h1
    simpa using h1
  · rw [hbc.2.1, hcardK]
  · have hmod := hbc.2.2
    rw [hcardK, hfinrank] at hmod
    simpa using hmod

/-! ### Prime-Power Lower Bound and Asymptotic Lower Bound for $F_h(n)$ -/

/-- **Bose–Chowla prime-power lower bound**: for every prime power `q` and integer `h ≥ 2`,
$F_h(q^h - 2) \ge q$. -/
theorem le_maxSidonCard_primePow_sub_two {q h : ℕ} (hq : IsPrimePow q) (hh : 2 ≤ h) :
    q ≤ maxSidonCard h (q ^ h - 2) := by
  classical
  rw [isPrimePow_nat_iff] at hq
  obtain ⟨p, m, hp, hm, rfl⟩ := hq
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero h := ⟨by omega⟩
  let K := GaloisField p m
  let L := FiniteField.Extension K p h
  have hcardK : Nat.card K = p ^ m := GaloisField.card p m (by omega)
  have hfinrank : Module.finrank K L = h := FiniteField.finrank_extension K p h
  have hhL : 2 ≤ Module.finrank K L := hfinrank.symm ▸ hh
  obtain ⟨θ, hθ_gen⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hθ : Subgroup.zpowers θ = ⊤ := eq_top_iff.mpr fun x _ ↦ hθ_gen x
  have hbc := boseChowla_theorem (K := K) (L := L) (θ := θ) hhL hθ
  have hsub : ∀ a ∈ boseChowlaSet (K := K) (L := L) hhL hθ,
      (1 : ℤ) ≤ a ∧ a ≤ ((p ^ m) ^ h - 2 : ℕ) := by
    intro a ha
    have h1 := hbc.1 a ha
    rwa [hcardK, hfinrank] at h1
  have hcard : (boseChowlaSet (K := K) (L := L) hhL hθ).card = p ^ m := by
    rw [hbc.2.1, hcardK]
  have hsid : Set.IsAddSidonOfOrder
      ((boseChowlaSet (K := K) (L := L) hhL hθ : Finset ℤ) : Set ℤ) h 1 := by
    have hmod := hbc.2.2
    rw [hfinrank] at hmod
    exact hmod.isAddSidonOfOrder
  calc
    p ^ m = (boseChowlaSet (K := K) (L := L) hhL hθ).card := hcard.symm
    _ ≤ maxSidonCard h ((p ^ m) ^ h - 2) := le_maxSidonCard_of_isAddSidonOfOrder hsub hsid

/-- **Bose–Chowla asymptotic lower bound**: for every integer `h ≥ 2`,
$\liminf_{n \to \infty} \frac{F_h(n)}{n^{1/h}} \ge 1$ in `EReal`. -/
theorem one_le_liminf_maxSidonCard_div_rpow {h : ℕ} (hh : 2 ≤ h) :
    (1 : EReal) ≤
      Filter.liminf
        (fun n : ℕ ↦ (((maxSidonCard h n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) : ℝ) : EReal))
        atTop := by
  have hh1 : 1 ≤ h := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨X₀, hX₀, hprime_gap⟩ :=
    Nat.exists_prime_gt_and_le_add_rpow (θ := (2 : ℝ) / 3) (by norm_num) (by norm_num)
  suffices hlim : ∀ ε : ℝ, 0 < ε →
      ((1 - ε : ℝ) : EReal) ≤
        Filter.liminf
          (fun n : ℕ ↦ (((maxSidonCard h n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) : ℝ) : EReal))
          atTop by
    by_contra hlt
    push Not at hlt
    set L := Filter.liminf
      (fun n : ℕ ↦ (((maxSidonCard h n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) : ℝ) : EReal)) atTop
    cases hL : L using EReal.rec with
    | bot =>
      have h1 := hlim 1 zero_lt_one
      rw [hL] at h1
      exact absurd h1 (by simp)
    | top =>
      rw [hL] at hlt
      exact absurd hlt (by simp)
    | coe r =>
      rw [hL] at hlt
      have hr : r < 1 := EReal.coe_lt_coe_iff.mp hlt
      have h1 := hlim ((1 - r) / 2) (by linarith)
      rw [hL, EReal.coe_le_coe_iff] at h1
      linarith
  intro ε hε
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have hrpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / h)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < (1 : ℝ) / h)).comp tendsto_natCast_atTop_atTop
  have hneg_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / (3 * (h : ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(1 : ℝ) / (3 * (h : ℝ)))) atTop (𝓝 0) := by
      simpa [neg_div] using
        tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < (1 : ℝ) / (3 * (h : ℝ)))
    exact h1.comp tendsto_natCast_atTop_atTop
  have hev₁ : ∀ᶠ n : ℕ in atTop, X₀ ≤ (1 - δ) * (n : ℝ) ^ ((1 : ℝ) / h) := by
    have hmul : Tendsto (fun n : ℕ ↦ (1 - δ) * (n : ℝ) ^ ((1 : ℝ) / h)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop h1mδ_pos hrpow_top
    exact hmul.eventually_ge_atTop X₀
  have hev₂ : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 : ℝ) / (3 * (h : ℝ))) ≤ δ :=
    hneg_zero.eventually (Iic_mem_nhds hδ_pos)
  have hev : ∀ᶠ n : ℕ in atTop,
      ((1 - ε : ℝ) : EReal) ≤
        (((maxSidonCard h n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 1, hev₁, hev₂] with n hn hx_ge hsmall
    rw [EReal.coe_le_coe_iff]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    set y : ℝ := (n : ℝ) ^ ((1 : ℝ) / h)
    have hy_pos : 0 < y := Real.rpow_pos_of_pos hn_pos _
    set x : ℝ := (1 - δ) * y
    have hx_pos : 0 < x := mul_pos h1mδ_pos hy_pos
    obtain ⟨p, hp_prime, hxp, hpx⟩ := hprime_gap x hx_ge
    have hx_le_y : x ≤ y := mul_le_of_le_one_left hy_pos.le (by linarith)
    have hx_rpow_le : x ^ ((2 : ℝ) / 3) ≤ y ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow hx_pos.le hx_le_y (by norm_num)
    have hy_rpow_eq : y ^ ((2 : ℝ) / 3) = y * (n : ℝ) ^ (-(1 : ℝ) / (3 * (h : ℝ))) := by
      dsimp only [y]
      rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
      congr 1
      field_simp [hh_pos.ne']
      ring
    have hp_le_y : (p : ℝ) ≤ y := by
      calc
        (p : ℝ) ≤ x + x ^ ((2 : ℝ) / 3) := hpx
        _ ≤ (1 - δ) * y + y ^ ((2 : ℝ) / 3) := by linarith
        _ = (1 - δ) * y + y * (n : ℝ) ^ (-(1 : ℝ) / (3 * (h : ℝ))) := by rw [hy_rpow_eq]
        _ ≤ (1 - δ) * y + y * δ := by nlinarith
        _ = y := by ring
    have hp_pow_le_n : p ^ h ≤ n := by
      have h1 : ((p : ℝ)) ^ h ≤ y ^ h := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le_y h
      have hyh : y ^ h = (n : ℝ) := by
        dsimp only [y]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hh_pos.ne',
          Real.rpow_one]
      rw [hyh] at h1
      exact_mod_cast h1
    have hp_le_F : p ≤ maxSidonCard h n := by
      calc
        p ≤ maxSidonCard h (p ^ h - 2) :=
          le_maxSidonCard_primePow_sub_two hp_prime.isPrimePow hh
        _ ≤ maxSidonCard h (p ^ h) := maxSidonCard_mono hh1 (Nat.sub_le _ _)
        _ ≤ maxSidonCard h n := maxSidonCard_mono hh1 hp_pow_le_n
    have hp_cast_le : (p : ℝ) ≤ (maxSidonCard h n : ℝ) := Nat.cast_le.mpr hp_le_F
    rw [le_div_iff₀ hy_pos]
    calc
      (1 - ε) * y ≤ (1 - δ) * y := by nlinarith
      _ = x := rfl
      _ ≤ (p : ℝ) := hxp.le
      _ ≤ (maxSidonCard h n : ℝ) := hp_cast_le
  exact Filter.le_liminf_of_le (by isBoundedDefault) hev

/-- Strict positivity of the lower density: for every integer `h ≥ 2`,
$\liminf_{n \to \infty} \frac{F_h(n)}{n^{1/h}} > 0$ in `EReal`. -/
theorem zero_lt_liminf_maxSidonCard_div_rpow {h : ℕ} (hh : 2 ≤ h) :
    (0 : EReal) <
      Filter.liminf
        (fun n : ℕ ↦ (((maxSidonCard h n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / h) : ℝ) : EReal))
        atTop :=
  lt_of_lt_of_le (by norm_num) (one_le_liminf_maxSidonCard_div_rpow hh)

end Papers.arxiv_2104_12711
