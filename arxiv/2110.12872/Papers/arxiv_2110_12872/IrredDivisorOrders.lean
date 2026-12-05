module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Béchir Amri (Bechir Amri), "On the structure of the ring of integer-valued entire functions",
arXiv:2110.12872 (https://arxiv.org/abs/2110.12872). Original paper copyright (c) 2021
Béchir Amri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2110_12872.Irreducibles
public import Papers.arxiv_2110_12872.PrincipalIdeals

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Int

/-!
# Irreducible Divisors and Multiplicity Orders in $\mathfrak{A}$

This module formalizes the irreducible-divisor set $\Pi(f)$, divisor multiplicity
$o(\delta, f)$, and supremum multiplicity $m(f)$ in $\mathfrak{A}$
(`Papers.arxiv_2110_12872.IntValuedEntire`), together with their arithmetic properties, the
unit-supremum characterization $m(f) = 1$, coprimality via disjoint irreducible-divisor sets,
and divisor splitting along associate-invariant predicates, corresponding to Definition 3.1 and
its accompanying remarks (`main.tex:154-160`) of Béchir Amri, *On the structure of the ring of
integer-valued entire functions* (`arXiv:2110.12872`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2110_12872`:

* `IntValuedEntire.irredDivisors`, `IntValuedEntire.orderIrred`,
  `IntValuedEntire.supOrderIrred`
* `IntValuedEntire.not_isUnit_of_mem_proper`, `IntValuedEntire.dvd_pow_of_irred_intPrime`,
  `IntValuedEntire.dvd_pow_of_irred_zero`
* `IntValuedEntire.le_orderIrred_iff_pow_dvd`, `IntValuedEntire.one_le_orderIrred_iff`,
  `IntValuedEntire.orderIrred_eq_zero_iff`, `IntValuedEntire.orderIrred_zero`,
  `IntValuedEntire.orderIrred_eq_of_associated`, `IntValuedEntire.orderIrred_mul`,
  `IntValuedEntire.orderIrred_pow`, `IntValuedEntire.min_le_orderIrred_add`,
  `IntValuedEntire.exists_irred_dvd_of_not_isUnit`
* `IntValuedEntire.supOrderIrred_eq_one_iff`,
  `IntValuedEntire.supOrderIrred_eq_one_of_dvd_of_not_isUnit`,
  `IntValuedEntire.disjoint_irredDivisors_iff`,
  `IntValuedEntire.exists_split_irredDivisors_of_supOrderIrred_eq_one`

## Source correspondence

Corresponds to Section 3 (`main.tex:154-160`) of `arXiv:2110.12872`:
* Definition 3.1 (`main.tex:154-160`): `IntValuedEntire.irredDivisors`,
  `IntValuedEntire.orderIrred`, `IntValuedEntire.supOrderIrred`,
  `IntValuedEntire.supOrderIrred_eq_one_iff`, `IntValuedEntire.disjoint_irredDivisors_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_12872

open Complex Filter Function Set Topology

namespace IntValuedEntire

section IrredDivisorsAndOrders

/-- The set $\Pi(f)$ of irreducible divisors of $f \in \mathfrak{A}$ (Definition 3.1 of
`arXiv:2110.12872`). -/
def irredDivisors (f : IntValuedEntire) : Set IntValuedEntire :=
  {δ : IntValuedEntire | Irreducible δ ∧ δ ∣ f}

/-- Definitional unfolding of `IntValuedEntire.irredDivisors`. -/
theorem irredDivisors_def (f : IntValuedEntire) :
    irredDivisors f = {δ : IntValuedEntire | Irreducible δ ∧ δ ∣ f} := by
  rfl

/-- Membership characterization of `IntValuedEntire.irredDivisors`. -/
@[simp, grind =]
theorem mem_irredDivisors_iff {δ f : IntValuedEntire} :
    δ ∈ irredDivisors f ↔ Irreducible δ ∧ δ ∣ f := by
  rfl

/-- Multiplicity $o(\delta, f) \in \mathbb{N}_\infty$ of $\delta$ dividing $f$ in $\mathfrak{A}$
(Definition 3.1 of `arXiv:2110.12872`). -/
noncomputable def orderIrred (δ f : IntValuedEntire) : ℕ∞ :=
  sSup {n : ℕ∞ | ∃ k : ℕ, n = (k : ℕ∞) ∧ δ ^ k ∣ f}

/-- Definitional unfolding of `IntValuedEntire.orderIrred`. -/
theorem orderIrred_def (δ f : IntValuedEntire) :
    orderIrred δ f = sSup {n : ℕ∞ | ∃ k : ℕ, n = (k : ℕ∞) ∧ δ ^ k ∣ f} := by
  rfl

/-- Supremum multiplicity $m(f) = \sup \{o(\delta, f) \mid \delta \in \Pi(f)\} \in
\mathbb{N}_\infty$ (Definition 3.1 of `arXiv:2110.12872`). -/
noncomputable def supOrderIrred (f : IntValuedEntire) : ℕ∞ :=
  sSup ((fun δ ↦ orderIrred δ f) '' irredDivisors f)

/-- Definitional unfolding of `IntValuedEntire.supOrderIrred`. -/
theorem supOrderIrred_def (f : IntValuedEntire) :
    supOrderIrred f = sSup ((fun δ ↦ orderIrred δ f) '' irredDivisors f) := by
  rfl

private lemma enat_eq_top_of_forall_le {a : ℕ∞} (h : ∀ k : ℕ, (k : ℕ∞) ≤ a) : a = ⊤ := by
  by_contra hne
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
  have hlt := h (k + 1)
  rw [← hk] at hlt
  have hlt' : k + 1 ≤ k := by exact_mod_cast hlt
  omega

private lemma nat_prime_natAbs_of_prime {p : ℤ} (hp : Prime p) : Nat.Prime p.natAbs :=
  Nat.prime_iff_prime_int.mpr (Associated.prime (Int.associated_natAbs p) hp)

/-- Helper: an element of a proper ideal is never a unit. -/
theorem not_isUnit_of_mem_proper {I : Ideal IntValuedEntire} (hI : I ≠ ⊤)
    {f : IntValuedEntire} (hf : f ∈ I) : ¬ IsUnit f := fun hu ↦
  hI (Ideal.eq_top_of_isUnit_mem I hf hu)

/-- Helper: integer-prime irreducibles divide $f$ to power $m$ whenever $p^m \mid f(n)$. -/
theorem dvd_pow_of_irred_intPrime {δ f : IntValuedEntire} {n p : ℤ} (hpnz : p ≠ 0)
    (hδ_nz : ∀ z : ℂ, δ z ≠ 0) (hδ_n : δ.intVal n = p)
    (hδ_rest : ∀ k : ℤ, k ≠ n → δ.intVal k = 1 ∨ δ.intVal k = -1)
    {m : ℕ} (hm : p ^ m ∣ f.intVal n) : δ ^ m ∣ f := by
  refine (dvd_iff_of_forall_intVal_ne_zero (fun k ↦ by
    rw [intVal_pow]; apply pow_ne_zero
    by_cases hkn : k = n
    · subst hkn; rwa [hδ_n]
    · rcases hδ_rest k hkn with h | h <;> omega)).mpr ⟨fun z ↦ by
      rw [orderAt_pow, orderAt_eq_zero_iff.mpr (hδ_nz z), mul_zero]; exact bot_le, fun k ↦ by
      rw [intVal_pow]
      by_cases hkn : k = n
      · subst hkn; rwa [hδ_n]
      · rcases hδ_rest k hkn with h | h
        · rw [h, one_pow]; exact one_dvd _
        · rw [h]
          rcases Int.isUnit_iff.mp (IsUnit.pow m (by simp : IsUnit (-1 : ℤ))) with h1 | h1
          · rw [h1]; exact one_dvd _
          · rw [h1]; exact neg_dvd.mpr (one_dvd _)⟩

/-- Helper: simple-zero irreducibles divide $f$ to power $m$ when $m \le o(f, a)$. -/
theorem dvd_pow_of_irred_zero {δ f : IntValuedEntire} {a : ℂ} (hzero : δ.zeroSet = {a})
    (hord : δ.orderAt a = 1) (hint : ∀ k : ℤ, δ.intVal k = 1 ∨ δ.intVal k = -1)
    {m : ℕ} (hm : (m : ℕ∞) ≤ f.orderAt a) : δ ^ m ∣ f := by
  refine (dvd_iff_of_forall_intVal_isUnit (fun k ↦ by
    rw [intVal_pow]
    exact Int.isUnit_iff.mp (IsUnit.pow m (Int.isUnit_iff.mpr (hint k))))).mpr fun z ↦ ?_
  rw [orderAt_pow]
  rcases eq_or_ne z a with rfl | hza
  · rw [hord, mul_one]; exact hm
  · have hdz : δ z ≠ 0 := fun h0 ↦ hza (mem_singleton_iff.mp (hzero ▸ mem_zeroSet_iff.mpr h0))
    rw [orderAt_eq_zero_iff.mpr hdz, mul_zero]; exact bot_le

private lemma exists_irred_intPrime_dvd_of_int {f : IntValuedEntire} {n p : ℤ} (hp : Prime p)
    (hdvd : p ∣ f.intVal n) :
    ∃ δ : IntValuedEntire,
      (∀ z : ℂ, δ z ≠ 0) ∧ δ.intVal n = p ∧ (∀ k : ℤ, k ≠ n → δ.intVal k = 1) ∧
      Irreducible δ ∧ δ ∣ f := by
  obtain ⟨δ, hδ_nz, hδ_n, hδ_rest, hδ_irr⟩ := exists_irred_intPrime n hp
  exact ⟨δ, hδ_nz, hδ_n, hδ_rest, hδ_irr, by
    simpa using dvd_pow_of_irred_intPrime hp.ne_zero hδ_nz hδ_n
      (fun k hk ↦ Or.inl (hδ_rest k hk)) (m := 1) (by simpa)⟩

private lemma exists_irred_zero_dvd_of_zero {f : IntValuedEntire} {a : ℂ}
    (ha : ∀ k : ℤ, a ≠ k) (hfa : f a = 0) :
    ∃ δ : IntValuedEntire,
      δ.zeroSet = {a} ∧ δ.orderAt a = 1 ∧ (∀ k : ℤ, δ.intVal k = 1) ∧
      Irreducible δ ∧ δ ∣ f := by
  obtain ⟨δ, hδ_zero, hδ_ord, hδ_int, hδ_irr⟩ := exists_irred_zero a ha
  exact ⟨δ, hδ_zero, hδ_ord, hδ_int, hδ_irr, by
    simpa using dvd_pow_of_irred_zero hδ_zero hδ_ord (fun k ↦ Or.inl (hδ_int k)) (m := 1)
      (by simpa using Order.one_le_iff_pos.mpr (orderAt_pos_iff.mpr hfa))⟩

/-- For $k \in \mathbb{N}$, $k \le o(\delta, f)$ if and only if $\delta^k \mid f$ in
$\mathfrak{A}$. -/
theorem le_orderIrred_iff_pow_dvd {δ f : IntValuedEntire} {k : ℕ} :
    (k : ℕ∞) ≤ orderIrred δ f ↔ δ ^ k ∣ f := by
  constructor
  · intro hk
    by_contra hndvd
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ hndvd (h0 ▸ (by simp))
    have hbound : orderIrred δ f ≤ ((k - 1 : ℕ) : ℕ∞) := by
      rw [orderIrred_def]
      refine sSup_le ?_
      rintro n ⟨m, rfl, hm⟩
      have hmk : m < k := by
        by_contra hkm
        push Not at hkm
        exact hndvd (dvd_trans (pow_dvd_pow δ hkm) hm)
      exact_mod_cast (Nat.le_sub_one_of_lt hmk)
    have hlt : ((k - 1 : ℕ) : ℕ∞) < (k : ℕ∞) := by
      exact_mod_cast Nat.sub_one_lt_of_lt hk_pos
    exact (hk.trans hbound).not_gt hlt
  · intro hdvd
    rw [orderIrred_def]
    exact le_sSup ⟨k, rfl, hdvd⟩

/-- $1 \le o(\delta, f)$ if and only if $\delta \mid f$ in $\mathfrak{A}$. -/
@[simp]
theorem one_le_orderIrred_iff {δ f : IntValuedEntire} :
    1 ≤ orderIrred δ f ↔ δ ∣ f := by
  simpa using (le_orderIrred_iff_pow_dvd (δ := δ) (f := f) (k := 1))

/-- $o(\delta, f) = 0$ if and only if $\delta$ does not divide $f$ in $\mathfrak{A}$. -/
theorem orderIrred_eq_zero_iff {δ f : IntValuedEntire} :
    orderIrred δ f = 0 ↔ ¬ δ ∣ f := by
  rw [← one_le_orderIrred_iff, Order.one_le_iff_pos, pos_iff_ne_zero, not_not]

/-- Every $\delta \in \mathfrak{A}$ divides $0$ with infinite multiplicity
$o(\delta, 0) = \infty$. -/
@[simp]
theorem orderIrred_zero (δ : IntValuedEntire) : orderIrred δ 0 = ⊤ :=
  enat_eq_top_of_forall_le fun _ ↦ le_orderIrred_iff_pow_dvd.mpr (dvd_zero _)

/-- Associated elements $\delta_1 \sim \delta_2$ have the same multiplicity
$o(\delta_1, f) = o(\delta_2, f)$ for every $f \in \mathfrak{A}$. -/
theorem orderIrred_eq_of_associated {δ₁ δ₂ : IntValuedEntire} (h : Associated δ₁ δ₂)
    (f : IntValuedEntire) : orderIrred δ₁ f = orderIrred δ₂ f := by
  rw [orderIrred_def, orderIrred_def]
  congr 1
  ext n
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  exact (Associated.pow_pow h (n := k)).dvd_iff_dvd_left

private lemma pow_dvd_mul_iff_exists_add {p f g : IntValuedEntire} (hp : Irreducible p) :
    ∀ k : ℕ, p ^ k ∣ f * g ↔ ∃ a b : ℕ, a + b = k ∧ p ^ a ∣ f ∧ p ^ b ∣ g
  | 0 => ⟨fun _ ↦ ⟨0, 0, rfl, by simp, by simp⟩, fun _ ↦ by simp⟩
  | k + 1 => by
    have hp_prime : Prime p := prime_iff_irreducible.mpr hp
    constructor
    · intro h
      have hp_dvd : p ∣ f * g := dvd_trans ⟨p ^ k, by rw [pow_succ']⟩ h
      rcases hp_prime.dvd_or_dvd hp_dvd with ⟨f', rfl⟩ | ⟨g', rfl⟩
      · have hk : p ^ k ∣ f' * g := by
          rw [pow_succ', mul_assoc] at h
          exact (mul_dvd_mul_iff_left hp.ne_zero).mp h
        obtain ⟨a, b, hab, ha, hb⟩ := (pow_dvd_mul_iff_exists_add hp k).mp hk
        exact ⟨a + 1, b, by omega, by rw [pow_succ']; exact mul_dvd_mul_left p ha, hb⟩
      · have hk : p ^ k ∣ f * g' := by
          rw [pow_succ', mul_left_comm] at h
          exact (mul_dvd_mul_iff_left hp.ne_zero).mp h
        obtain ⟨a, b, hab, ha, hb⟩ := (pow_dvd_mul_iff_exists_add hp k).mp hk
        exact ⟨a, b + 1, by omega, ha, by rw [pow_succ']; exact mul_dvd_mul_left p hb⟩
    · rintro ⟨a, b, hab, ha, hb⟩
      rw [← hab, pow_add]
      exact mul_dvd_mul ha hb

/-- For irreducible $\delta \in \mathfrak{A}$, divisor multiplicity is additive on products:
$o(\delta, f g) = o(\delta, f) + o(\delta, g)$. -/
theorem orderIrred_mul {δ : IntValuedEntire} (hδ : Irreducible δ) (f g : IntValuedEntire) :
    orderIrred δ (f * g) = orderIrred δ f + orderIrred δ g := by
  apply le_antisymm
  · rw [orderIrred_def]
    refine sSup_le ?_
    rintro n ⟨k, rfl, hk⟩
    obtain ⟨a, b, hab, ha, hb⟩ := (pow_dvd_mul_iff_exists_add hδ k).mp hk
    calc (k : ℕ∞) = (a : ℕ∞) + (b : ℕ∞) := by rw [← hab, Nat.cast_add]
      _ ≤ orderIrred δ f + orderIrred δ g :=
          add_le_add (le_orderIrred_iff_pow_dvd.mpr ha) (le_orderIrred_iff_pow_dvd.mpr hb)
  · cases hfx : orderIrred δ f with
    | top =>
      rw [top_add, enat_eq_top_of_forall_le fun k ↦ le_orderIrred_iff_pow_dvd.mpr
        (dvd_mul_of_dvd_left (le_orderIrred_iff_pow_dvd.mp (hfx ▸ le_top)) g)]
    | coe a =>
      cases hgx : orderIrred δ g with
      | top =>
        rw [add_top, enat_eq_top_of_forall_le fun k ↦ le_orderIrred_iff_pow_dvd.mpr
          (dvd_mul_of_dvd_right (le_orderIrred_iff_pow_dvd.mp (hgx ▸ le_top)) f)]
      | coe b =>
        rw [← Nat.cast_add, le_orderIrred_iff_pow_dvd, pow_add]
        exact mul_dvd_mul (le_orderIrred_iff_pow_dvd.mp hfx.ge)
          (le_orderIrred_iff_pow_dvd.mp hgx.ge)

/-- For irreducible $\delta \in \mathfrak{A}$ and $k \in \mathbb{N}$,
$o(\delta, f^k) = k \cdot o(\delta, f)$. -/
theorem orderIrred_pow {δ : IntValuedEntire} (hδ : Irreducible δ) (f : IntValuedEntire) :
    ∀ k : ℕ, orderIrred δ (f ^ k) = (k : ℕ∞) * orderIrred δ f
  | 0 => by
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact orderIrred_eq_zero_iff.mpr fun hd ↦ hδ.not_isUnit (isUnit_of_dvd_one hd)
  | k + 1 => by
    rw [pow_succ, orderIrred_mul hδ, orderIrred_pow hδ f k, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]

/-- Ultrametric inequality for divisor multiplicity:
$\min(o(\delta, f), o(\delta, g)) \le o(\delta, f + g)$. -/
theorem min_le_orderIrred_add (δ f g : IntValuedEntire) :
    min (orderIrred δ f) (orderIrred δ g) ≤ orderIrred δ (f + g) := by
  by_cases htop : min (orderIrred δ f) (orderIrred δ g) = ⊤
  · have htop' := htop
    rw [min_eq_top] at htop'
    exact htop.symm ▸ (enat_eq_top_of_forall_le fun k ↦ le_orderIrred_iff_pow_dvd.mpr
      (dvd_add (le_orderIrred_iff_pow_dvd.mp (htop'.1 ▸ le_top))
        (le_orderIrred_iff_pow_dvd.mp (htop'.2 ▸ le_top)))).symm ▸ le_rfl
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hk, le_orderIrred_iff_pow_dvd]
    have hkf : (k : ℕ∞) ≤ orderIrred δ f := hk.symm ▸ min_le_left _ _
    have hkg : (k : ℕ∞) ≤ orderIrred δ g := hk.symm ▸ min_le_right _ _
    exact dvd_add (le_orderIrred_iff_pow_dvd.mp hkf) (le_orderIrred_iff_pow_dvd.mp hkg)

/-- Every nonunit element of $\mathfrak{A}$ has at least one irreducible divisor. -/
theorem exists_irred_dvd_of_not_isUnit {f : IntValuedEntire} (hnu : ¬ IsUnit f) :
    ∃ δ : IntValuedEntire, Irreducible δ ∧ δ ∣ f := by
  by_cases hf0 : f = 0
  · subst hf0
    obtain ⟨δ, _, _, _, hδ_irr⟩ := exists_irred_intPrime 0 Int.prime_two
    exact ⟨δ, hδ_irr, dvd_zero δ⟩
  by_cases hfz : ∀ z : ℂ, f z ≠ 0
  · have hex_n : ∃ n : ℤ, ¬ (f.intVal n = 1 ∨ f.intVal n = -1) := by
      by_contra h1
      push Not at h1
      exact hnu (isUnit_iff.mpr ⟨hfz, h1⟩)
    obtain ⟨n, hn⟩ := hex_n
    have hfn0 : f.intVal n ≠ 0 := fun h0 ↦ hfz (n : ℂ) (intVal_eq_zero_iff.mp h0)
    have hge2 : 2 ≤ (f.intVal n).natAbs := by omega
    let p := (f.intVal n).natAbs.minFac
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Nat.minFac_prime (by omega))
    obtain ⟨δ, _, _, _, hδ_irr, hδ_dvd⟩ :=
      exists_irred_intPrime_dvd_of_int hp_int (Int.natCast_dvd.mpr (Nat.minFac_dvd _))
    exact ⟨δ, hδ_irr, hδ_dvd⟩
  · push Not at hfz
    obtain ⟨a, ha⟩ := hfz
    by_cases ha_int : ∃ k : ℤ, a = k
    · obtain ⟨k, rfl⟩ := ha_int
      obtain ⟨δ, _, _, _, hδ_irr, hδ_dvd⟩ := exists_irred_intPrime_dvd_of_int Int.prime_two
        (by rw [intVal_eq_zero_iff.mpr ha]; exact dvd_zero _)
      exact ⟨δ, hδ_irr, hδ_dvd⟩
    · obtain ⟨δ, _, _, _, hδ_irr, hδ_dvd⟩ :=
        exists_irred_zero_dvd_of_zero (fun k hk ↦ ha_int ⟨k, hk⟩) ha
      exact ⟨δ, hδ_irr, hδ_dvd⟩

/-- Characterization of $m(f) = 1$ (Section 3 of `arXiv:2110.12872`): $m(f) = 1$ if and only if
$f$ is a nonunit, never vanishes on $\mathbb{Z}$, has only simple zeros in $\mathbb{C}$, and
$f(n)$ is squarefree in $\mathbb{Z}$ for all $n \in \mathbb{Z}$. -/
theorem supOrderIrred_eq_one_iff {f : IntValuedEntire} :
    supOrderIrred f = 1 ↔
      ¬ IsUnit f ∧ (∀ n : ℤ, f (n : ℂ) ≠ 0) ∧ (∀ z : ℂ, f.orderAt z ≤ 1) ∧
      ∀ (n p : ℤ), Prime p → ¬ p ^ 2 ∣ f.intVal n := by
  constructor
  · intro hm1
    have hnu : ¬ IsUnit f := by
      intro hu
      have hempty : irredDivisors f = ∅ := by
        ext δ
        simp only [mem_irredDivisors_iff, mem_empty_iff_false, iff_false, not_and]
        exact fun hδ hdvd ↦ hδ.not_isUnit (isUnit_of_dvd_unit hdvd hu)
      have h0 : supOrderIrred f = 0 := by rw [supOrderIrred_def, hempty]; simp
      rw [h0] at hm1
      exact zero_ne_one hm1
    have hnz_int : ∀ n : ℤ, f (n : ℂ) ≠ 0 := by
      intro n hn0
      obtain ⟨δ, hδ_nz, hδ_n, hδ_rest, hδ_irr⟩ := exists_irred_intPrime n Int.prime_two
      have hdvd_k : ∀ k : ℕ, δ ^ k ∣ f := fun k ↦
        dvd_pow_of_irred_intPrime (by norm_num) hδ_nz hδ_n
          (fun m hm ↦ Or.inl (hδ_rest m hm))
          (by rw [intVal_eq_zero_iff.mpr hn0]; exact dvd_zero _)
      have htop : orderIrred δ f = ⊤ := enat_eq_top_of_forall_le fun k ↦
        le_orderIrred_iff_pow_dvd.mpr (hdvd_k k)
      have hdvd1 : δ ∣ f := by simpa using hdvd_k 1
      have hle : (⊤ : ℕ∞) ≤ supOrderIrred f := by
        rw [supOrderIrred_def, ← htop]
        exact le_sSup ⟨δ, ⟨hδ_irr, hdvd1⟩, rfl⟩
      rw [hm1] at hle
      exact (le_top.antisymm hle) |> fun h ↦ by simp at h
    have hord_le : ∀ z : ℂ, f.orderAt z ≤ 1 := by
      intro z
      by_cases hfz : f z = 0
      · have hz_nint : ∀ k : ℤ, z ≠ k := fun k hk ↦ hnz_int k (hk ▸ hfz)
        obtain ⟨δ, hδ_zero, hδ_ord, hδ_int, hδ_irr, hdvd1⟩ :=
          exists_irred_zero_dvd_of_zero hz_nint hfz
        have hle_1 : orderIrred δ f ≤ 1 := by
          rw [← hm1, supOrderIrred_def]
          exact le_sSup ⟨δ, ⟨hδ_irr, hdvd1⟩, rfl⟩
        by_contra hlt
        push Not at hlt
        have h2_ord : (2 : ℕ∞) ≤ f.orderAt z := Order.succ_le_of_lt hlt
        have h2_dvd : δ ^ 2 ∣ f :=
          dvd_pow_of_irred_zero hδ_zero hδ_ord (fun k ↦ Or.inl (hδ_int k)) h2_ord
        have h2_le : (2 : ℕ∞) ≤ orderIrred δ f := le_orderIrred_iff_pow_dvd.mpr h2_dvd
        have h21 : (2 : ℕ∞) ≤ 1 := h2_le.trans hle_1
        norm_num at h21
      · rw [orderAt_eq_zero_iff.mpr hfz]; exact bot_le
    have hsqf : ∀ (n p : ℤ), Prime p → ¬ p ^ 2 ∣ f.intVal n := by
      intro n p hp hp2
      obtain ⟨δ, hδ_nz, hδ_n, hδ_rest, hδ_irr, hdvd1⟩ :=
        exists_irred_intPrime_dvd_of_int hp (dvd_trans (dvd_pow_self p (by norm_num)) hp2)
      have h2_dvd : δ ^ 2 ∣ f := dvd_pow_of_irred_intPrime hp.ne_zero hδ_nz hδ_n
        (fun k hk ↦ Or.inl (hδ_rest k hk)) hp2
      have hle_1 : orderIrred δ f ≤ 1 := by
        rw [← hm1, supOrderIrred_def]
        exact le_sSup ⟨δ, ⟨hδ_irr, hdvd1⟩, rfl⟩
      have h2_le : (2 : ℕ∞) ≤ orderIrred δ f := le_orderIrred_iff_pow_dvd.mpr h2_dvd
      have h21 : (2 : ℕ∞) ≤ 1 := h2_le.trans hle_1
      norm_num at h21
    exact ⟨hnu, hnz_int, hord_le, hsqf⟩
  · rintro ⟨hnu, _, hord_le, hsqf⟩
    obtain ⟨δ₀, hδ₀_irr, hδ₀_dvd⟩ := exists_irred_dvd_of_not_isUnit hnu
    apply le_antisymm
    · rw [supOrderIrred_def]
      refine sSup_le ?_
      rintro n ⟨δ, ⟨hδ_irr, _⟩, rfl⟩
      by_contra hgt
      push Not at hgt
      have h2 : (2 : ℕ∞) ≤ orderIrred δ f := Order.succ_le_of_lt hgt
      have h2_dvd : δ ^ 2 ∣ f := le_orderIrred_iff_pow_dvd.mp h2
      rcases irreducible_iff.mp hδ_irr with
          ⟨_, m, ⟨hpm, _⟩, _⟩ | ⟨⟨a, _, _, hord⟩, _⟩
      · have hp2 : (δ.intVal m) ^ 2 ∣ f.intVal m := by
          obtain ⟨q, hq⟩ := h2_dvd
          exact ⟨q.intVal m, by rw [← intVal_pow, ← intVal_mul, ← hq]⟩
        exact hsqf m (δ.intVal m) hpm hp2
      · have ha2 : (2 : ℕ∞) ≤ f.orderAt a := by
          obtain ⟨q, hq⟩ := h2_dvd
          calc (2 : ℕ∞) = 2 * δ.orderAt a := by rw [hord, mul_one]
            _ = (δ ^ 2).orderAt a := (orderAt_pow δ 2 a).symm
            _ ≤ f.orderAt a := by rw [hq, orderAt_mul]; exact le_self_add
        exact (hord_le a).not_gt (lt_of_lt_of_le (by norm_num) ha2)
    · have h1 : 1 ≤ orderIrred δ₀ f := one_le_orderIrred_iff.mpr hδ₀_dvd
      rw [supOrderIrred_def]
      exact h1.trans (le_sSup ⟨δ₀, ⟨hδ₀_irr, hδ₀_dvd⟩, rfl⟩)

/-- Any nonunit divisor $d \mid h$ of an element $h \in \mathfrak{A}$ with $m(h) = 1$ also
satisfies $m(d) = 1$. -/
theorem supOrderIrred_eq_one_of_dvd_of_not_isUnit {d h : IntValuedEntire} (hdh : d ∣ h)
    (hd_nu : ¬ IsUnit d) (hh : supOrderIrred h = 1) : supOrderIrred d = 1 := by
  obtain ⟨_, hnz, hord, hsqf⟩ := supOrderIrred_eq_one_iff.mp hh
  obtain ⟨q, hq⟩ := hdh
  rw [supOrderIrred_eq_one_iff]
  refine ⟨hd_nu, fun n hn0 ↦ hnz n (by rw [hq, mul_apply, hn0, zero_mul]),
    fun z ↦ ?_, fun n p hp hp2 ↦ hsqf n p hp ?_⟩
  · have : d.orderAt z ≤ h.orderAt z := by rw [hq, orderAt_mul]; exact le_self_add
    exact this.trans (hord z)
  · exact dvd_trans hp2 ⟨q.intVal n, by rw [← intVal_mul, ← hq]⟩

/-- Two elements $f, g \in \mathfrak{A}$ have disjoint irreducible-divisor sets
$\Pi(f) \cap \Pi(g) = \emptyset$ if and only if their zero sets are disjoint and
$\gcd(f(n), g(n)) = 1$ for all $n \in \mathbb{Z}$ (Section 3 of `arXiv:2110.12872`). -/
theorem disjoint_irredDivisors_iff {f g : IntValuedEntire} :
    Disjoint (irredDivisors f) (irredDivisors g) ↔
      Disjoint f.zeroSet g.zeroSet ∧ ∀ n : ℤ, Int.gcd (f.intVal n) (g.intVal n) = 1 := by
  rw [← isCoprime_iff]
  constructor
  · intro hdisj
    by_contra hncop
    rw [isCoprime_iff, not_and] at hncop
    by_cases hzd : Disjoint f.zeroSet g.zeroSet
    · have hgcd := hncop hzd
      push Not at hgcd
      obtain ⟨n, hn⟩ := hgcd
      let gn := Int.gcd (f.intVal n) (g.intVal n)
      by_cases hgn0 : gn = 0
      · have hf0 : f.intVal n = 0 := (Int.gcd_eq_zero_iff.mp hgn0).1
        have hg0 : g.intVal n = 0 := (Int.gcd_eq_zero_iff.mp hgn0).2
        exact Set.disjoint_left.mp hzd (mem_zeroSet_iff.mpr (intVal_eq_zero_iff.mp hf0))
          (mem_zeroSet_iff.mpr (intVal_eq_zero_iff.mp hg0))
      · have hgn2 : 2 ≤ gn := by omega
        let p := gn.minFac
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Nat.minFac_prime (by omega))
        have hp_f : (p : ℤ) ∣ f.intVal n := Int.natCast_dvd.mpr
          (dvd_trans (Nat.minFac_dvd gn) (by
            simpa only [gn, Int.gcd_def] using
              Nat.gcd_dvd_left (f.intVal n).natAbs (g.intVal n).natAbs))
        have hp_g : (p : ℤ) ∣ g.intVal n := Int.natCast_dvd.mpr
          (dvd_trans (Nat.minFac_dvd gn) (by
            simpa only [gn, Int.gcd_def] using
              Nat.gcd_dvd_right (f.intVal n).natAbs (g.intVal n).natAbs))
        obtain ⟨δ, hδ_nz, hδ_n, hδ_rest, hδ_irr, hδ_f⟩ :=
          exists_irred_intPrime_dvd_of_int hp_int hp_f
        have hδ_g : δ ∣ g := by
          simpa using dvd_pow_of_irred_intPrime hp_int.ne_zero hδ_nz hδ_n
            (fun k hk ↦ Or.inl (hδ_rest k hk)) (m := 1) (by simpa)
        exact Set.disjoint_left.mp hdisj ⟨hδ_irr, hδ_f⟩ ⟨hδ_irr, hδ_g⟩
    · rw [Set.not_disjoint_iff] at hzd
      obtain ⟨a, haf, hag⟩ := hzd
      by_cases ha_int : ∃ n : ℤ, a = n
      · obtain ⟨n, rfl⟩ := ha_int
        obtain ⟨δ, hδ_nz, hδ_n, hδ_rest, hδ_irr, hδ_f⟩ :=
          exists_irred_intPrime_dvd_of_int Int.prime_two
            (by rw [intVal_eq_zero_iff.mpr (mem_zeroSet_iff.mp haf)]; exact dvd_zero _)
        have hδ_g : δ ∣ g := by
          simpa using dvd_pow_of_irred_intPrime (by norm_num) hδ_nz hδ_n
            (fun k hk ↦ Or.inl (hδ_rest k hk)) (m := 1)
            (by rw [pow_one, intVal_eq_zero_iff.mpr (mem_zeroSet_iff.mp hag)]; exact dvd_zero _)
        exact Set.disjoint_left.mp hdisj ⟨hδ_irr, hδ_f⟩ ⟨hδ_irr, hδ_g⟩
      · obtain ⟨δ, hδ_zero, hδ_ord, hδ_int, hδ_irr, hδ_f⟩ :=
          exists_irred_zero_dvd_of_zero (fun k hk ↦ ha_int ⟨k, hk⟩) (mem_zeroSet_iff.mp haf)
        have hδ_g : δ ∣ g := by
          simpa using dvd_pow_of_irred_zero hδ_zero hδ_ord (fun k ↦ Or.inl (hδ_int k)) (m := 1)
            (by rw [Nat.cast_one]
                exact Order.one_le_iff_pos.mpr (orderAt_pos_iff.mpr (mem_zeroSet_iff.mp hag)))
        exact Set.disjoint_left.mp hdisj ⟨hδ_irr, hδ_f⟩ ⟨hδ_irr, hδ_g⟩
  · rintro ⟨u, v, huv⟩
    exact Set.disjoint_left.mpr fun δ ⟨hδ_irr, hδf⟩ ⟨_, hδg⟩ ↦
      hδ_irr.not_isUnit (isUnit_of_dvd_one (huv ▸ dvd_add (dvd_mul_of_dvd_right hδf u)
        (dvd_mul_of_dvd_right hδg v)))

private lemma associated_of_irred_intPrime_natAbs_eq {δ₁ δ₂ : IntValuedEntire}
    (h1_nz : ∀ z : ℂ, δ₁ z ≠ 0) (h2_nz : ∀ z : ℂ, δ₂ z ≠ 0) {n : ℤ}
    (h1_rest : ∀ k : ℤ, k ≠ n → δ₁.intVal k = 1 ∨ δ₁.intVal k = -1)
    (h2_rest : ∀ k : ℤ, k ≠ n → δ₂.intVal k = 1 ∨ δ₂.intVal k = -1)
    (h1_ne : δ₁.intVal n ≠ 0) (h2_ne : δ₂.intVal n ≠ 0)
    (hnat : (δ₁.intVal n).natAbs = (δ₂.intVal n).natAbs) : Associated δ₁ δ₂ := by
  have hdvd12 : δ₁ ∣ δ₂ := (dvd_iff_of_forall_intVal_ne_zero (fun k ↦ by
    by_cases hkn : k = n
    · subst hkn; exact h1_ne
    · rcases h1_rest k hkn with h | h <;> omega)).mpr ⟨fun z ↦ by
      rw [orderAt_eq_zero_iff.mpr (h1_nz z)]; exact bot_le, fun k ↦ by
      by_cases hkn : k = n
      · subst hkn; exact Int.natAbs_dvd_natAbs.mp (hnat ▸ dvd_refl _)
      · rcases h1_rest k hkn with h | h
        · rw [h]; exact one_dvd _
        · rw [h]; exact neg_dvd.mpr (one_dvd _)⟩
  have hdvd21 : δ₂ ∣ δ₁ := (dvd_iff_of_forall_intVal_ne_zero (fun k ↦ by
    by_cases hkn : k = n
    · subst hkn; exact h2_ne
    · rcases h2_rest k hkn with h | h <;> omega)).mpr ⟨fun z ↦ by
      rw [orderAt_eq_zero_iff.mpr (h2_nz z)]; exact bot_le, fun k ↦ by
      by_cases hkn : k = n
      · subst hkn; exact Int.natAbs_dvd_natAbs.mp (hnat.symm ▸ dvd_refl _)
      · rcases h2_rest k hkn with h | h
        · rw [h]; exact one_dvd _
        · rw [h]; exact neg_dvd.mpr (one_dvd _)⟩
  exact associated_of_dvd_dvd hdvd12 hdvd21

private lemma associated_of_irred_zero_eq {δ₁ δ₂ : IntValuedEntire} {a : ℂ}
    (h1_zero : δ₁.zeroSet = {a}) (h2_zero : δ₂.zeroSet = {a})
    (h1_ord : δ₁.orderAt a = 1) (h2_ord : δ₂.orderAt a = 1)
    (h1_int : ∀ k : ℤ, δ₁.intVal k = 1 ∨ δ₁.intVal k = -1)
    (h2_int : ∀ k : ℤ, δ₂.intVal k = 1 ∨ δ₂.intVal k = -1) : Associated δ₁ δ₂ := by
  have hdvd12 : δ₁ ∣ δ₂ := (dvd_iff_of_forall_intVal_isUnit h1_int).mpr fun z ↦ by
    rcases eq_or_ne z a with rfl | hza
    · rw [h1_ord, h2_ord]
    · have hz1 : δ₁ z ≠ 0 := fun h0 ↦
        hza (mem_singleton_iff.mp (h1_zero ▸ mem_zeroSet_iff.mpr h0))
      rw [orderAt_eq_zero_iff.mpr hz1]; exact bot_le
  have hdvd21 : δ₂ ∣ δ₁ := (dvd_iff_of_forall_intVal_isUnit h2_int).mpr fun z ↦ by
    rcases eq_or_ne z a with rfl | hza
    · rw [h1_ord, h2_ord]
    · have hz2 : δ₂ z ≠ 0 := fun h0 ↦
        hza (mem_singleton_iff.mp (h2_zero ▸ mem_zeroSet_iff.mpr h0))
      rw [orderAt_eq_zero_iff.mpr hz2]; exact bot_le
  exact associated_of_dvd_dvd hdvd12 hdvd21

/-- Given $e \in \mathfrak{A}$ with $m(e) = 1$ and an associate-invariant predicate $P$, split
$e = v \cdot w$ so that $\Pi(v) = \{\delta \in \Pi(e) \mid P(\delta)\}$ and $\Pi(w) = \{\delta
\in \Pi(e) \mid \neg P(\delta)\}$. -/
theorem exists_split_irredDivisors_of_supOrderIrred_eq_one {e : IntValuedEntire}
    (he : supOrderIrred e = 1) (P : IntValuedEntire → Prop)
    (hP_assoc : ∀ {δ₁ δ₂ : IntValuedEntire}, Associated δ₁ δ₂ → (P δ₁ ↔ P δ₂)) :
    ∃ v w : IntValuedEntire, e = v * w ∧
      irredDivisors v = {δ ∈ irredDivisors e | P δ} ∧
      irredDivisors w = {δ ∈ irredDivisors e | ¬ P δ} := by
  classical
  obtain ⟨_, hnz, _, _⟩ := supOrderIrred_eq_one_iff.mp he
  have he0 : e ≠ 0 := fun h0 ↦ hnz 0 (by simp [h0])
  have he0' : e.toEntire ≠ 0 := fun h0 ↦ he0 (toEntire_injective h0)
  let Zv : Set ℂ := {a ∈ e.zeroSet | ∃ δ ∈ irredDivisors e, δ a = 0 ∧ P δ}
  have hZv_sub : Zv ⊆ e.zeroSet := fun _ ha ↦ ha.1
  obtain ⟨v₀, _, _, hv₀_nz, _, hv₀_zero, _, hv₀_ord, _⟩ :=
    Complex.EntireFunction.exists_split_zeroSet he0' (zeroSet_def e ▸ hZv_sub)
  let v_int : ℤ → ℤ := fun n ↦
    ∏ p ∈ (e.intVal n).natAbs.primeFactors.filter
      (fun p : ℕ ↦ ∃ δ ∈ irredDivisors e, δ.intVal n = (p : ℤ) ∧ P δ), (p : ℤ)
  have hv_int_nz : ∀ n : ℤ, v_int n ≠ 0 := fun n ↦ by
    dsimp only [v_int]
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
  have hv_int_natAbs : ∀ n : ℤ, (v_int n).natAbs =
      ∏ p ∈ (e.intVal n).natAbs.primeFactors.filter
        (fun p : ℕ ↦ ∃ δ ∈ irredDivisors e, δ.intVal n = (p : ℤ) ∧ P δ), p := fun n ↦ by
    have hnat_abs : ((v_int n).natAbs : ℤ) =
        ∏ p ∈ (e.intVal n).natAbs.primeFactors.filter
          (fun p : ℕ ↦ ∃ δ ∈ irredDivisors e, δ.intVal n = (p : ℤ) ∧ P δ), (p : ℤ) := by
      dsimp only [v_int]
      exact Int.natAbs_of_nonneg (Finset.prod_nonneg fun p _ ↦ Int.natCast_nonneg p)
    rw [← Nat.cast_prod] at hnat_abs
    exact Int.ofNat.inj hnat_abs
  have hv_int_dvd : ∀ n : ℤ, v_int n ∣ e.intVal n := fun n ↦ by
    rw [← Int.natAbs_dvd_natAbs, hv_int_natAbs n]
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
      (Nat.prod_primeFactors_dvd _)
  have hv₀_int_nz : ∀ n : ℤ, v₀ (n : ℂ) ≠ 0 := fun n h0 ↦ by
    have hmem : (n : ℂ) ∈ v₀.zeroSet := Complex.EntireFunction.mem_zeroSet_iff.mpr h0
    rw [hv₀_zero] at hmem
    exact hnz n (mem_zeroSet_iff.mp hmem.1)
  obtain ⟨α₀, hα₀_nz, hα₀_eq⟩ := exists_isUnit_entire_apply_int_eq
    (a := fun n ↦ (v₀ (n : ℂ))⁻¹ * (v_int n : ℂ))
    (fun n ↦ mul_ne_zero (inv_ne_zero (hv₀_int_nz n)) (Int.cast_ne_zero.mpr (hv_int_nz n)))
  let v : IntValuedEntire := ⟨α₀ * v₀, fun n ↦ ⟨v_int n, by
    rw [Complex.EntireFunction.mul_apply, hα₀_eq n, mul_assoc, mul_comm _ (v₀ (n : ℂ)),
      ← mul_assoc, inv_mul_cancel₀ (hv₀_int_nz n), one_mul]⟩⟩
  have hv_to : v.toEntire = α₀ * v₀ := rfl
  have hv_int : ∀ n : ℤ, v.intVal n = v_int n := fun n ↦ intVal_eq_iff.mpr (by
    rw [← coe_toEntire, hv_to]
    rw [Complex.EntireFunction.mul_apply, hα₀_eq n, mul_assoc, mul_comm _ (v₀ (n : ℂ)),
      ← mul_assoc, inv_mul_cancel₀ (hv₀_int_nz n), one_mul])
  have hv_ord : ∀ z : ℂ, v.orderAt z ≤ e.orderAt z := fun z ↦ by
    rw [orderAt_def, hv_to, Complex.EntireFunction.orderAt_mul,
      Complex.EntireFunction.orderAt_eq_zero_iff.mpr (hα₀_nz z), zero_add]
    by_cases hz : z ∈ Zv
    · rw [hv₀_ord z hz, orderAt_def]
    · have hz0 : v₀ z ≠ 0 := fun h0 ↦
        hz (hv₀_zero ▸ Complex.EntireFunction.mem_zeroSet_iff.mpr h0)
      rw [Complex.EntireFunction.orderAt_eq_zero_iff.mpr hz0]; exact bot_le
  have hve : v ∣ e := (dvd_iff_of_forall_intVal_ne_zero (fun n ↦ by
    rw [hv_int n]; exact hv_int_nz n)).mpr ⟨hv_ord, fun n ↦ by
      rw [hv_int n]; exact hv_int_dvd n⟩
  obtain ⟨w, hevw⟩ := hve
  have hv_zero : v.zeroSet = Zv := by
    ext z
    rw [mem_zeroSet_iff, ← coe_toEntire, hv_to]
    rw [Complex.EntireFunction.mul_apply, mul_eq_zero, or_iff_right (hα₀_nz z),
      ← Complex.EntireFunction.mem_zeroSet_iff, hv₀_zero]
  have hmem_v : ∀ δ ∈ irredDivisors e, δ ∈ irredDivisors v ↔ P δ := by
    intro δ ⟨hδ_irr, hδe⟩
    rcases irreducible_iff.mp hδ_irr with
        ⟨hδ_nz, n, ⟨hpn, hrest⟩, _⟩ | ⟨⟨a, _, hzero, hδ_ord⟩, hδ_int⟩
    · have hp_nat : Nat.Prime (δ.intVal n).natAbs := nat_prime_natAbs_of_prime hpn
      have hp_mem : (δ.intVal n).natAbs ∈ (e.intVal n).natAbs.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp_nat, Int.natAbs_dvd_natAbs.mpr (by
          obtain ⟨q, hq⟩ := hδe; exact ⟨q.intVal n, by rw [← intVal_mul, ← hq]⟩),
          Int.natAbs_ne_zero.mpr (fun h0 ↦ hnz n (intVal_eq_zero_iff.mp h0))⟩
      constructor
      · intro ⟨_, hδv⟩
        have hpdvd_nat : (δ.intVal n).natAbs ∣
            ∏ q ∈ (e.intVal n).natAbs.primeFactors.filter
              (fun p : ℕ ↦ ∃ δ' ∈ irredDivisors e, δ'.intVal n = (p : ℤ) ∧ P δ'), q := by
          rw [← hv_int_natAbs n, ← hv_int n]
          exact Int.natAbs_dvd_natAbs.mpr (by
            obtain ⟨q, hq⟩ := hδv; exact ⟨q.intVal n, by rw [← intVal_mul, ← hq]⟩)
        obtain ⟨q, hq_mem, hq_dvd⟩ :=
          (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp_nat) _).mp hpdvd_nat
        have hq_prime : Nat.Prime q :=
          Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq_mem).1
        have hq_eq : (δ.intVal n).natAbs = q :=
          (Nat.prime_dvd_prime_iff_eq hp_nat hq_prime).mp hq_dvd
        obtain ⟨δ', hδ'e, hδ'_n, hPδ'⟩ := (Finset.mem_filter.mp hq_mem).2
        rcases irreducible_iff.mp hδ'e.1 with
            ⟨hδ'_nz, m, ⟨_, hrest'⟩, _⟩ | ⟨_, hδ'_int⟩
        · have hmn : m = n := by
            by_contra hmn
            have h1 := hrest' n (Ne.symm hmn)
            rw [hδ'_n] at h1
            have := hq_prime.two_le
            omega
          subst hmn
          have hass : Associated δ' δ := associated_of_irred_intPrime_natAbs_eq hδ'_nz hδ_nz
            hrest' hrest (by rw [hδ'_n]; exact_mod_cast hq_prime.ne_zero) hpn.ne_zero
            (by rw [hδ'_n, Int.natAbs_natCast, hq_eq])
          exact (hP_assoc hass).mp hPδ'
        · exfalso
          have h1 := hδ'_int n
          rw [hδ'_n] at h1
          have := hq_prime.two_le
          omega
      · intro hPδ
        refine ⟨hδ_irr, (dvd_iff_of_forall_intVal_ne_zero (fun k ↦ by
          by_cases hkn : k = n
          · subst hkn; exact hpn.ne_zero
          · rcases hrest k hkn with h | h <;> omega)).mpr ⟨fun z ↦ by
            rw [orderAt_eq_zero_iff.mpr (hδ_nz z)]; exact bot_le, fun k ↦ ?_⟩⟩
        by_cases hkn : k = n
        · subst hkn
          rw [hv_int k, ← Int.natAbs_dvd_natAbs, hv_int_natAbs k]
          have hex : ∃ δ' ∈ irredDivisors e,
              δ'.intVal k = ((δ.intVal k).natAbs : ℤ) ∧ P δ' := by
            obtain ⟨δ', hδ'_nz, hδ'_n, hδ'_rest, hδ'_irr⟩ :=
              exists_irred_intPrime k (Nat.prime_iff_prime_int.mp hp_nat)
            have hass : Associated δ δ' := associated_of_irred_intPrime_natAbs_eq hδ_nz hδ'_nz
              hrest (fun m hm ↦ Or.inl (hδ'_rest m hm)) hpn.ne_zero
              (by rw [hδ'_n]; exact Int.natCast_ne_zero.mpr hp_nat.ne_zero)
              (by rw [hδ'_n, Int.natAbs_natCast])
            exact ⟨δ', ⟨hδ'_irr, hass.dvd_iff_dvd_left.mp hδe⟩, hδ'_n, (hP_assoc hass).mp hPδ⟩
          exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hp_mem, hex⟩)
        · rcases hrest k hkn with h | h
          · rw [h]; exact one_dvd _
          · rw [h]; exact neg_dvd.mpr (one_dvd _)
    · constructor
      · intro ⟨_, hδv⟩
        have hva : v a = 0 := by
          obtain ⟨q, hq⟩ := hδv
          have ha0 : δ a = 0 := mem_zeroSet_iff.mp (hzero ▸ mem_singleton a)
          rw [hq, mul_apply, ha0, zero_mul]
        have haZv : a ∈ Zv := hv_zero ▸ mem_zeroSet_iff.mpr hva
        obtain ⟨δ', hδ'e, hδ'a, hPδ'⟩ := haZv.2
        rcases irreducible_iff.mp hδ'e.1 with
            ⟨hδ'_nz, _, _, _⟩ | ⟨⟨a', _, hzero', hord'⟩, hδ'_int⟩
        · exact False.elim (hδ'_nz a hδ'a)
        · have ha_eq : a = a' := mem_singleton_iff.mp (hzero' ▸ mem_zeroSet_iff.mpr hδ'a)
          subst ha_eq
          have hass : Associated δ' δ :=
            associated_of_irred_zero_eq hzero' hzero hord' hδ_ord hδ'_int hδ_int
          exact (hP_assoc hass).mp hPδ'
      · intro hPδ
        refine ⟨hδ_irr, (dvd_iff_of_forall_intVal_isUnit hδ_int).mpr fun z ↦ ?_⟩
        rcases eq_or_ne z a with rfl | hza
        · rw [hδ_ord]
          have hae : z ∈ e.zeroSet := by
            obtain ⟨q, hq⟩ := hδe
            have ha0 : δ z = 0 := mem_zeroSet_iff.mp (hzero ▸ mem_singleton z)
            rw [mem_zeroSet_iff, hq, mul_apply, ha0, zero_mul]
          have haZv : z ∈ Zv := ⟨hae, δ, ⟨hδ_irr, hδe⟩,
            mem_zeroSet_iff.mp (hzero ▸ mem_singleton z), hPδ⟩
          exact Order.one_le_iff_pos.mpr
            (orderAt_pos_iff.mpr (mem_zeroSet_iff.mp (hv_zero ▸ haZv)))
        · have hdz : δ z ≠ 0 := fun h0 ↦
            hza (mem_singleton_iff.mp (hzero ▸ mem_zeroSet_iff.mpr h0))
          rw [orderAt_eq_zero_iff.mpr hdz]; exact bot_le
  refine ⟨v, w, hevw, ?_, ?_⟩
  · ext δ
    simp only [mem_sep_iff]
    constructor
    · intro hδv
      have hδe : δ ∈ irredDivisors e := ⟨hδv.1, dvd_trans hδv.2 ⟨w, hevw⟩⟩
      exact ⟨hδe, (hmem_v δ hδe).mp hδv⟩
    · rintro ⟨hδe, hPδ⟩
      exact (hmem_v δ hδe).mpr hPδ
  · ext δ
    simp only [mem_sep_iff]
    constructor
    · intro hδw
      have hδe : δ ∈ irredDivisors e := ⟨hδw.1, dvd_trans hδw.2 ⟨v, by rw [hevw, mul_comm]⟩⟩
      refine ⟨hδe, fun hPδ ↦ ?_⟩
      have hδv : δ ∈ irredDivisors v := (hmem_v δ hδe).mpr hPδ
      have h2_dvd : δ ^ 2 ∣ e := by rw [hevw, pow_two]; exact mul_dvd_mul hδv.2 hδw.2
      have h2_le : (2 : ℕ∞) ≤ orderIrred δ e := le_orderIrred_iff_pow_dvd.mpr h2_dvd
      have hle1 : orderIrred δ e ≤ 1 := by
        rw [← he, supOrderIrred_def]
        exact le_sSup ⟨δ, hδe, rfl⟩
      have h21 : (2 : ℕ∞) ≤ 1 := h2_le.trans hle1
      norm_num at h21
    · rintro ⟨hδe, hnotP⟩
      have hnotv : ¬ δ ∣ v := fun hdv ↦ hnotP ((hmem_v δ hδe).mp ⟨hδe.1, hdv⟩)
      have hdvd_vw : δ ∣ v * w := hevw ▸ hδe.2
      have hdvd_w : δ ∣ w :=
        ((prime_iff_irreducible.mpr hδe.1).dvd_or_dvd hdvd_vw).resolve_left hnotv
      exact ⟨hδe.1, hdvd_w⟩

end IrredDivisorsAndOrders

end IntValuedEntire

end Papers.arxiv_2110_12872
