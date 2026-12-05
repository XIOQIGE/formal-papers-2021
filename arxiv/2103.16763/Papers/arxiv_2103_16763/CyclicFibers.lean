module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tori Braun, James Carzon, Jenna Gorham,
   Kelly Jabbusch, "Classifying toric 3-fold codes of dimensions 4 and 5", arXiv:2103.16763,
   https://arxiv.org/abs/2103.16763. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cyclic Unit Group Fiber Counts and Torus Bézout Surjectivity over Finite Fields

This module develops the finite-field multiplicative group arithmetic used across the
minimum-distance and monomial-equivalence proofs in Braun, Carzon, Gorham, and Jabbusch
(*Classifying toric 3-fold codes of dimensions 4 and 5*, `arXiv:2103.16763`):

* Fiber cardinalities and image characterization for the $t$-th power endomorphism $y \mapsto y^t$
  on the cyclic unit group $\mathbb{F}_q^*$ ($t \in \mathbb{Z}$), showing every fiber has size $0$
  or $\gcd(t, q - 1)$ and constructing a fiber-preserving bijection $\phi : \mathbb{F}_q^* \simeq
  \mathbb{F}_q^*$ with $\phi(y)^{t_2} = y^{t_1}$ whenever $\gcd(t_1, q - 1) = \gcd(t_2, q - 1)$.
* Bézout torus surjectivity (`eq:zf1`): when $\gcd(s, t) = 1$, the homomorphism
  $(x, y) \mapsto x^s y^t$ from $(\mathbb{F}_q^*)^2$ to $\mathbb{F}_q^*$ is surjective, so every
  fiber $\{(x, y) \in (\mathbb{F}_q^*)^2 \mid c + d x^s y^t = 0\}$ ($c, d \in \mathbb{F}_q^*$)
  has exact cardinality $q - 1$.
* Modular congruences for $s_1 \equiv \pm s_2^{\pm 1} \pmod l$.

## Main declarations

* `Papers.arxiv_2103_16763.unitsPowHom`, `Papers.arxiv_2103_16763.card_ker_unitsPowHom`,
  `Papers.arxiv_2103_16763.card_fiber_unitsPow`,
  `Papers.arxiv_2103_16763.card_fiber_unitsPow_le_gcd`,
  `Papers.arxiv_2103_16763.card_fiber_unitsPow_one`.
* `Papers.arxiv_2103_16763.range_unitsPow_eq_of_gcd_eq`,
  `Papers.arxiv_2103_16763.exists_equiv_zpow_eq_of_gcd_eq`.
* `Papers.arxiv_2103_16763.card_bezout_torus_zero_set`,
  `Papers.arxiv_2103_16763.sum_fiber_bezout_torus_eq`.
* `Papers.arxiv_2103_16763.ModPMInv`, `Papers.arxiv_2103_16763.modPMInv_def`.

## Source correspondence

* `manuscript.tex`:
  * Section 2.1 (``, lines 302–322): `card_fiber_unitsPow_le_gcd`,
    `card_fiber_unitsPow_one`, `card_bezout_torus_zero_set`, `sum_fiber_bezout_torus_eq`.
  * Section 3 (lines 395–434, `thm:class1`, `thm:class2`): `range_unitsPow_eq_of_gcd_eq`,
    `exists_equiv_zpow_eq_of_gcd_eq`, `ModPMInv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_16763

/-! ### 1. Power endomorphism fibers on $\mathbb{F}_q^*$ -/

section UnitsPowFibers

variable (F : Type*) [Field F] [Fintype F]

/-- The $t$-th power endomorphism $y \mapsto y^t$ of the cyclic unit group $F^*$. -/
def unitsPowHom (t : ℤ) : Fˣ →* Fˣ where
  toFun y := y ^ t
  map_one' := one_zpow t
  map_mul' x y := mul_zpow x y t

omit [Fintype F] in
@[simp]
theorem unitsPowHom_apply (t : ℤ) (y : Fˣ) : unitsPowHom F t y = y ^ t := rfl

private lemma exists_fin_equiv_units :
    ∃ (g : Fˣ) (e : Fin (Fintype.card F - 1) ≃ Fˣ),
      orderOf g = Fintype.card F - 1 ∧ ∀ k : Fin (Fintype.card F - 1), e k = g ^ k.1 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hsurj : Function.Surjective (fun k : Fin (Fintype.card F - 1) ↦ g ^ k.1) := by
    intro y
    obtain ⟨m, rfl⟩ := hg y
    have hpos : 0 < orderOf g := hord ▸ Nat.sub_pos_of_lt Fintype.one_lt_card
    have hmod_lt : (m % (orderOf g : ℤ)).toNat < Fintype.card F - 1 := by
      have h1 : 0 ≤ m % (orderOf g : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hpos.ne')
      have h2 : m % (orderOf g : ℤ) < (orderOf g : ℤ) :=
        Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hpos)
      omega
    refine ⟨⟨(m % (orderOf g : ℤ)).toNat, hmod_lt⟩, ?_⟩
    dsimp only
    have hcast : (((m % (orderOf g : ℤ)).toNat : ℕ) : ℤ) = m % (orderOf g : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hpos.ne'))
    rw [← zpow_natCast, hcast, zpow_mod_orderOf]
  have hinj : Function.Injective (fun k : Fin (Fintype.card F - 1) ↦ g ^ k.1) := by
    intro a b hab
    ext
    dsimp only at hab
    have hmod : a.1 ≡ b.1 [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hab
    have ha : a.1 < orderOf g := by omega
    have hb : b.1 < orderOf g := by omega
    exact hmod.eq_of_lt_of_lt ha hb
  exact ⟨g, Equiv.ofBijective _ ⟨hinj, hsurj⟩, hord, fun _ ↦ rfl⟩

/-- The kernel of $y \mapsto y^t$ on $F^*$ has cardinality $\gcd(|t|, |F| - 1)$. -/
theorem card_ker_unitsPowHom [DecidableEq F] (t : ℤ) :
    Fintype.card (unitsPowHom F t).ker = Nat.gcd t.natAbs (Fintype.card F - 1) := by
  classical
  obtain ⟨g, e, hord, he⟩ := exists_fin_equiv_units F
  set d := Nat.gcd t.natAbs (Fintype.card F - 1)
  have hn_pos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hn_pos
  have hd_dvd_n : d ∣ Fintype.card F - 1 := Nat.gcd_dvd_right _ _
  have hd_dvd_t : d ∣ t.natAbs := Nat.gcd_dvd_left _ _
  have hker_iff : ∀ k : Fin (Fintype.card F - 1),
      e k ∈ (unitsPowHom F t).ker ↔ ((Fintype.card F - 1) / d) ∣ k.1 := fun k ↦ by
    rw [MonoidHom.mem_ker, unitsPowHom_apply]
    change e k ^ t = 1 ↔ ((Fintype.card F - 1) / d) ∣ k.1
    rw [he k, ← zpow_natCast, ← zpow_mul]
    have habs_pow : g ^ ((k.1 : ℤ) * t) = 1 ↔ g ^ ((k.1 : ℤ) * t).natAbs = 1 := by
      rcases Int.natAbs_eq ((k.1 : ℤ) * t) with hpos_eq | hneg_eq
      · conv_lhs => rw [hpos_eq, zpow_natCast]
      · conv_lhs => rw [hneg_eq, zpow_neg, zpow_natCast, inv_eq_one]
    rw [habs_pow, orderOf_dvd_iff_pow_eq_one.symm, hord, Int.natAbs_mul, Int.natAbs_natCast]
    constructor
    · intro hdvd
      have hdvd_div : ((Fintype.card F - 1) / d) ∣ k.1 * (t.natAbs / d) := by
        rw [← Nat.mul_dvd_mul_iff_left hd_pos, Nat.mul_div_cancel' hd_dvd_n,
          mul_left_comm d k.1, Nat.mul_div_cancel' hd_dvd_t]
        exact hdvd
      exact (Nat.coprime_div_gcd_div_gcd hd_pos).symm.dvd_of_dvd_mul_right hdvd_div
    · rintro ⟨q, hq⟩
      obtain ⟨r, hr⟩ := hd_dvd_t
      refine ⟨q * r, ?_⟩
      calc
        k.1 * t.natAbs = (((Fintype.card F - 1) / d) * q) * (d * r) := by rw [hq, hr]
        _ = (((Fintype.card F - 1) / d) * d) * (q * r) := by ring
        _ = (Fintype.card F - 1) * (q * r) := by rw [Nat.div_mul_cancel hd_dvd_n]
  have hcard_ker : Fintype.card (unitsPowHom F t).ker =
      (Finset.univ.filter fun k : Fin (Fintype.card F - 1) ↦
        ((Fintype.card F - 1) / d) ∣ k.1).card := by
    rw [Fintype.card_subtype]
    have hbij : (Finset.univ.filter fun y : Fˣ ↦ y ∈ (unitsPowHom F t).ker) =
        (Finset.univ.filter fun k : Fin (Fintype.card F - 1) ↦
          ((Fintype.card F - 1) / d) ∣ k.1).map e.toEmbedding := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding]
      constructor
      · intro hy
        refine ⟨e.symm y, (hker_iff (e.symm y)).mp ?_, e.apply_symm_apply y⟩
        simpa using hy
      · rintro ⟨k, hk, rfl⟩
        exact (hker_iff k).mpr hk
    rw [hbij, Finset.card_map]
  rw [hcard_ker]
  let φ : Fin d ≃ {k : Fin (Fintype.card F - 1) // ((Fintype.card F - 1) / d) ∣ k.1} :=
    { toFun := fun i ↦ ⟨⟨i.1 * ((Fintype.card F - 1) / d), by
        calc
          i.1 * ((Fintype.card F - 1) / d) < d * ((Fintype.card F - 1) / d) :=
            Nat.mul_lt_mul_of_pos_right i.2 (Nat.div_pos (Nat.le_of_dvd hn_pos hd_dvd_n) hd_pos)
          _ = Fintype.card F - 1 := Nat.mul_div_cancel' hd_dvd_n⟩, dvd_mul_left _ _⟩
      invFun := fun k ↦ ⟨k.1.1 / ((Fintype.card F - 1) / d), by
        have hnd_pos : 0 < (Fintype.card F - 1) / d :=
          Nat.div_pos (Nat.le_of_dvd hn_pos hd_dvd_n) hd_pos
        rw [Nat.div_lt_iff_lt_mul hnd_pos, Nat.mul_div_cancel' hd_dvd_n]
        exact k.1.2⟩
      left_inv := fun i ↦ by
        ext
        have hnd_pos : 0 < (Fintype.card F - 1) / d :=
          Nat.div_pos (Nat.le_of_dvd hn_pos hd_dvd_n) hd_pos
        exact Nat.mul_div_cancel i.1 hnd_pos
      right_inv := fun k ↦ by
        ext
        exact Nat.div_mul_cancel k.2 }
  rw [← Fintype.card_subtype, ← Fintype.card_congr φ, Fintype.card_fin]

/-- Every nonempty fiber of $y \mapsto y^t$ on $F^*$ has cardinality $\gcd(|t|, |F| - 1)$. -/
theorem card_fiber_unitsPow_of_mem_range [DecidableEq F] (t : ℤ) {A : Fˣ}
    (hA : A ∈ Set.range (unitsPowHom F t)) :
    (Finset.univ.filter fun y : Fˣ ↦ y ^ t = A).card =
      Nat.gcd t.natAbs (Fintype.card F - 1) := by
  obtain ⟨y₀, rfl⟩ := hA
  have hbij : (Finset.univ.filter fun y : Fˣ ↦ y ^ t = unitsPowHom F t y₀) =
      (Finset.univ.filter fun k : Fˣ ↦ k ∈ (unitsPowHom F t).ker).map
        (Equiv.mulLeft y₀).toEmbedding := by
    ext y
    rw [Finset.mem_filter, Finset.mem_map]
    simp only [Finset.mem_univ, true_and, Finset.mem_filter, Equiv.coe_toEmbedding,
      Equiv.coe_mulLeft, MonoidHom.mem_ker, unitsPowHom_apply]
    constructor
    · intro hy
      refine ⟨y₀⁻¹ * y, ?_, mul_inv_cancel_left y₀ y⟩
      rw [mul_zpow, inv_zpow, hy, inv_mul_cancel]
    · rintro ⟨k, hk, rfl⟩
      rw [mul_zpow, hk, mul_one]
  rw [hbij, Finset.card_map, ← Fintype.card_subtype, card_ker_unitsPowHom]

/-- Every fiber of $y \mapsto y^t$ on $F^*$ has cardinality either $0$ or $\gcd(|t|, |F| - 1)$. -/
theorem card_fiber_unitsPow [DecidableEq F] (t : ℤ) (A : Fˣ) :
    (Finset.univ.filter fun y : Fˣ ↦ y ^ t = A).card = 0 ∨
      (Finset.univ.filter fun y : Fˣ ↦ y ^ t = A).card =
        Nat.gcd t.natAbs (Fintype.card F - 1) := by
  by_cases hA : A ∈ Set.range (unitsPowHom F t)
  · exact Or.inr (card_fiber_unitsPow_of_mem_range F t hA)
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ hy
    exact hA ⟨y, hy⟩

/-- Every fiber of $y \mapsto y^t$ on $F^*$ has cardinality at most $\gcd(|t|, |F| - 1)$. -/
theorem card_fiber_unitsPow_le_gcd [DecidableEq F] (t : ℤ) (A : Fˣ) :
    (Finset.univ.filter fun y : Fˣ ↦ y ^ t = A).card ≤
      Nat.gcd t.natAbs (Fintype.card F - 1) := by
  rcases card_fiber_unitsPow F t A with h0 | heq
  · omega
  · omega

/-- The $1$-fiber $\{y \in F^* \mid y^t = 1\}$ has cardinality $\gcd(|t|, |F| - 1)$. -/
theorem card_fiber_unitsPow_one [DecidableEq F] (t : ℤ) :
    (Finset.univ.filter fun y : Fˣ ↦ y ^ t = 1).card =
      Nat.gcd t.natAbs (Fintype.card F - 1) :=
  card_fiber_unitsPow_of_mem_range F t ⟨1, one_zpow t⟩

/-- The image of $y \mapsto y^t$ on $F^*$ equals the image of $y \mapsto y^{\gcd(|t|, |F|-1)}$. -/
theorem range_unitsPow_eq_range_gcd (t : ℤ) :
    Set.range (unitsPowHom F t) =
      Set.range (unitsPowHom F (Nat.gcd t.natAbs (Fintype.card F - 1) : ℤ)) := by
  classical
  set n := Fintype.card F - 1
  set d := Nat.gcd t.natAbs n
  have hn_pos : 0 < n := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hn_pos
  have hd_dvd_t : (d : ℤ) ∣ t := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _))
  ext A
  simp only [Set.mem_range, unitsPowHom_apply]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨k, hk⟩ := hd_dvd_t
    refine ⟨y ^ k, ?_⟩
    rw [← zpow_mul, mul_comm, ← hk]
  · rintro ⟨y, rfl⟩
    have hcop_nat : Nat.Coprime (t.natAbs / d) (n / d) := Nat.coprime_div_gcd_div_gcd hd_pos
    have hcop_int : IsCoprime ((t.natAbs / d : ℕ) : ℤ) ((n / d : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr hcop_nat
    obtain ⟨u, v, huv⟩ := hcop_int
    have ht_abs : (t.natAbs : ℤ) = (d : ℤ) * ((t.natAbs / d : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left t.natAbs n)).symm
    have hn_eq : (n : ℤ) = (d : ℤ) * ((n / d : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right t.natAbs n)).symm
    have hbez : (d : ℤ) = u * (t.natAbs : ℤ) + v * (n : ℤ) := by
      calc
        (d : ℤ) = (d : ℤ) * (u * ((t.natAbs / d : ℕ) : ℤ) + v * ((n / d : ℕ) : ℤ)) := by
          rw [huv, mul_one]
        _ = u * ((d : ℤ) * ((t.natAbs / d : ℕ) : ℤ)) +
              v * ((d : ℤ) * ((n / d : ℕ) : ℤ)) := by ring
        _ = u * (t.natAbs : ℤ) + v * (n : ℤ) := by rw [← ht_abs, ← hn_eq]
    let u' : ℤ := if 0 ≤ t then u else -u
    have hbez_t : (d : ℤ) = u' * t + v * (n : ℤ) := by
      by_cases ht0 : 0 ≤ t
      · simp only [u', ht0, ↓reduceIte]
        have habs : (t.natAbs : ℤ) = t := Int.natAbs_of_nonneg ht0
        rwa [habs] at hbez
      · push Not at ht0
        simp only [u', not_le.mpr ht0, ↓reduceIte]
        have habs : (t.natAbs : ℤ) = -t := Int.ofNat_natAbs_of_nonpos ht0.le
        rw [habs] at hbez
        linarith
    refine ⟨y ^ u', ?_⟩
    have hyn : y ^ (n : ℤ) = 1 := by
      rw [zpow_natCast]
      have hcard := pow_card_eq_one (x := y)
      rwa [Fintype.card_units] at hcard
    have hvyn : (y ^ (n : ℤ)) ^ v = 1 := by rw [hyn, one_zpow]
    calc
      (y ^ u') ^ t = y ^ (u' * t) := (zpow_mul y u' t).symm
      _ = y ^ (u' * t) * (y ^ (n : ℤ)) ^ v := by rw [hvyn, mul_one]
      _ = y ^ (u' * t + (n : ℤ) * v) := by rw [← zpow_mul, ← zpow_add]
      _ = y ^ (d : ℤ) := by rw [mul_comm (n : ℤ) v, ← hbez_t]

/-- Whenever $\gcd(|t_1|, |F| - 1) = \gcd(|t_2|, |F| - 1)$, the endomorphisms $y \mapsto y^{t_1}$
and $y \mapsto y^{t_2}$ have identical ranges and equal fiber sizes on $F^*$. -/
theorem range_unitsPow_eq_of_gcd_eq {t₁ t₂ : ℤ}
    (hgcd : Nat.gcd t₁.natAbs (Fintype.card F - 1) = Nat.gcd t₂.natAbs (Fintype.card F - 1)) :
    Set.range (unitsPowHom F t₁) = Set.range (unitsPowHom F t₂) := by
  rw [range_unitsPow_eq_range_gcd F t₁, range_unitsPow_eq_range_gcd F t₂, hgcd]

/-- **Fiber-matching bijection (`thm:class1`, `prop:521`)**: whenever
$\gcd(|t_1|, |F| - 1) = \gcd(|t_2|, |F| - 1)$, there exists a bijection $\phi : F^* \simeq F^*$
such that $\phi(y)^{t_2} = y^{t_1}$ for all $y \in F^*$. -/
theorem exists_equiv_zpow_eq_of_gcd_eq {t₁ t₂ : ℤ}
    (hgcd : Nat.gcd t₁.natAbs (Fintype.card F - 1) = Nat.gcd t₂.natAbs (Fintype.card F - 1)) :
    ∃ φ : Fˣ ≃ Fˣ, ∀ y : Fˣ, (φ y) ^ t₂ = y ^ t₁ := by
  classical
  have hfib : ∀ A : Fˣ,
      (Finset.univ.filter fun y : Fˣ ↦ y ^ t₁ = A).card =
        (Finset.univ.filter fun y : Fˣ ↦ y ^ t₂ = A).card := fun A ↦ by
    by_cases hA : A ∈ Set.range (unitsPowHom F t₁)
    · have hA₂ : A ∈ Set.range (unitsPowHom F t₂) := range_unitsPow_eq_of_gcd_eq F hgcd ▸ hA
      rw [card_fiber_unitsPow_of_mem_range F t₁ hA, card_fiber_unitsPow_of_mem_range F t₂ hA₂, hgcd]
    · have hA₂ : A ∉ Set.range (unitsPowHom F t₂) := fun h ↦
        hA (range_unitsPow_eq_of_gcd_eq F hgcd ▸ h)
      have h0₁ : (Finset.univ.filter fun y : Fˣ ↦ y ^ t₁ = A).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _ hy; exact hA ⟨y, hy⟩
      have h0₂ : (Finset.univ.filter fun y : Fˣ ↦ y ^ t₂ = A).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _ hy; exact hA₂ ⟨y, hy⟩
      rw [h0₁, h0₂]
  let fiberEquiv (A : Fˣ) :
      {y : Fˣ // y ^ t₁ = A} ≃ {y : Fˣ // y ^ t₂ = A} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact hfib A)
  let σ₁ : Fˣ ≃ Σ A : Fˣ, {y : Fˣ // y ^ t₁ = A} :=
    { toFun := fun y ↦ ⟨y ^ t₁, ⟨y, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨A, ⟨y, hy⟩⟩ ↦ by subst hy; rfl }
  let σ₂ : Fˣ ≃ Σ A : Fˣ, {y : Fˣ // y ^ t₂ = A} :=
    { toFun := fun y ↦ ⟨y ^ t₂, ⟨y, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨A, ⟨y, hy⟩⟩ ↦ by subst hy; rfl }
  let φ : Fˣ ≃ Fˣ := (σ₁.trans (Equiv.sigmaCongrRight fiberEquiv)).trans σ₂.symm
  refine ⟨φ, fun y ↦ ?_⟩
  exact (fiberEquiv (y ^ t₁) ⟨y, rfl⟩).2

end UnitsPowFibers

/-! ### 2. Bézout torus surjectivity and fiber count (`eq:zf1`) -/

section BezoutTorus

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

private lemma bezout_torus_left_fst {G : Type*} [CommGroup G] (x y : G)
    {s t u v : ℤ} (huv : u * s + v * t = 1) :
    (x ^ s * y ^ t) ^ u * (x ^ (-v) * y ^ u) ^ (-t) = x := by
  have h1 : s * u + (-v) * (-t) = u * s + v * t := by ring
  have h2 : t * u + u * (-t) = 0 := by ring
  calc
    (x ^ s * y ^ t) ^ u * (x ^ (-v) * y ^ u) ^ (-t)
        = (x ^ (s * u) * x ^ ((-v) * (-t))) * (y ^ (t * u) * y ^ (u * (-t))) := by
          simp only [mul_zpow, ← zpow_mul]
          ac_rfl
    _ = x ^ (s * u + (-v) * (-t)) * y ^ (t * u + u * (-t)) := by
          rw [← zpow_add, ← zpow_add]
    _ = x := by rw [h1, h2, huv, zpow_one, zpow_zero, mul_one]

private lemma bezout_torus_left_snd {G : Type*} [CommGroup G] (x y : G)
    {s t u v : ℤ} (huv : u * s + v * t = 1) :
    (x ^ s * y ^ t) ^ v * (x ^ (-v) * y ^ u) ^ s = y := by
  have h1 : s * v + (-v) * s = 0 := by ring
  have h2 : t * v + u * s = u * s + v * t := by ring
  calc
    (x ^ s * y ^ t) ^ v * (x ^ (-v) * y ^ u) ^ s
        = (x ^ (s * v) * x ^ ((-v) * s)) * (y ^ (t * v) * y ^ (u * s)) := by
          simp only [mul_zpow, ← zpow_mul]
          ac_rfl
    _ = x ^ (s * v + (-v) * s) * y ^ (t * v + u * s) := by
          rw [← zpow_add, ← zpow_add]
    _ = y := by rw [h1, h2, huv, zpow_one, zpow_zero, one_mul]

/-- **Torus Bézout fiber cardinality (`eq:zf1`)**: when $\gcd(s, t) = 1$ and $c, d \in F^*$,
the set $\{(x, y) \in F^* \times F^* \mid c + d \cdot x^s y^t = 0\}$ has exact cardinality
$|F| - 1$. -/
theorem card_bezout_torus_zero_set {s t : ℤ} (hcop : IsCoprime s t)
    {c d : F} (hc : c ≠ 0) (hd : d ≠ 0) :
    (Finset.univ.filter fun xy : Fˣ × Fˣ ↦
      c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F) = 0).card = Fintype.card F - 1 := by
  classical
  obtain ⟨u, v, huv⟩ := hcop
  let target : Fˣ := Units.mk0 (-c * d⁻¹) (by simp [hc, hd])
  have heq_cond : ∀ xy : Fˣ × Fˣ,
      (c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F) = 0) ↔ xy.1 ^ s * xy.2 ^ t = target := by
    intro xy
    constructor
    · intro h
      apply Units.ext
      change ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F) = -c * d⁻¹
      have h1 : d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F) = -c := by linear_combination h
      calc
        ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F) = d⁻¹ * (d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F)) := by
          rw [inv_mul_cancel_left₀ hd]
        _ = d⁻¹ * (-c) := by rw [h1]
        _ = -c * d⁻¹ := by ring
    · intro h
      have hv : ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F) = -c * d⁻¹ := congrArg Units.val h
      rw [hv, mul_comm (-c) d⁻¹, mul_inv_cancel_left₀ hd]
      ring
  have hfilter_eq : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦
      c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F) = 0) =
      Finset.univ.filter fun xy : Fˣ × Fˣ ↦ xy.1 ^ s * xy.2 ^ t = target := by
    ext xy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact heq_cond xy
  rw [hfilter_eq]
  have huv' : s * u + (-v) * (-t) = 1 := by linear_combination huv
  let ψ : (Fˣ × Fˣ) ≃ (Fˣ × Fˣ) :=
    { toFun := fun xy ↦ (xy.1 ^ s * xy.2 ^ t, xy.1 ^ (-v) * xy.2 ^ u)
      invFun := fun zw ↦ (zw.1 ^ u * zw.2 ^ (-t), zw.1 ^ v * zw.2 ^ s)
      left_inv := fun ⟨x, y⟩ ↦
        Prod.ext (bezout_torus_left_fst x y huv) (bezout_torus_left_snd x y huv)
      right_inv := fun ⟨z, w⟩ ↦ by
        have h1 : (z ^ u * w ^ (-t)) ^ s * (z ^ v * w ^ s) ^ t = z := by
          have hb := bezout_torus_left_fst z w huv'
          simpa only [neg_neg] using hb
        have h2 : (z ^ u * w ^ (-t)) ^ (-v) * (z ^ v * w ^ s) ^ u = w := by
          have hb := bezout_torus_left_snd z w huv'
          simpa only [neg_neg] using hb
        exact Prod.ext h1 h2 }
  have hmap : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ xy.1 ^ s * xy.2 ^ t = target).map
      ψ.toEmbedding = ({target} : Finset Fˣ) ×ˢ (Finset.univ : Finset Fˣ) := by
    ext zw
    rcases zw with ⟨z, w⟩
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding, Finset.mem_product, Finset.mem_singleton]
    constructor
    · rintro ⟨xy, hxy, hψ⟩
      have h1 : (ψ xy).1 = z := congrArg Prod.fst hψ
      exact ⟨h1.symm.trans hxy, trivial⟩
    · rintro ⟨hz, _⟩
      refine ⟨ψ.symm (z, w), ?_, ψ.apply_symm_apply (z, w)⟩
      have h1 : (ψ (ψ.symm (z, w))).1 = z := congrArg Prod.fst (ψ.apply_symm_apply (z, w))
      exact h1.trans hz
  rw [← Finset.card_map ψ.toEmbedding, hmap, Finset.card_product, Finset.card_singleton,
    one_mul, Finset.card_univ, Fintype.card_units]

/-- Sum of $y$-fiber sizes across all $x \in F^*$ equals $|F| - 1$ when $\gcd(s, t) = 1$
and $c, d \in F^*$. -/
theorem sum_fiber_bezout_torus_eq {s t : ℤ} (hcop : IsCoprime s t)
    {c d : F} (hc : c ≠ 0) (hd : d ≠ 0) :
    (∑ x : Fˣ, (Finset.univ.filter fun y : Fˣ ↦
      c + d * ((x ^ s * y ^ t : Fˣ) : F) = 0).card) = Fintype.card F - 1 := by
  classical
  rw [← Finset.card_sigma]
  let e : (Σ _ : Fˣ, Fˣ) ≃ Fˣ × Fˣ := Equiv.sigmaEquivProd Fˣ Fˣ
  have hmap : ((Finset.univ : Finset Fˣ).sigma fun x : Fˣ ↦
      Finset.univ.filter fun y : Fˣ ↦ c + d * ((x ^ s * y ^ t : Fˣ) : F) = 0).map e.toEmbedding =
      Finset.univ.filter fun xy : Fˣ × Fˣ ↦ c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F) = 0 := by
    ext ⟨x, y⟩
    simp [e]
  rw [← Finset.card_map e.toEmbedding, hmap]
  exact card_bezout_torus_zero_set F hcop hc hd

end BezoutTorus

/-! ### 3. Modular congruence relation $s_1 \equiv \pm s_2^{\pm 1} \pmod l$ -/

section ModularCongruence

/-- The equivalence relation $s_1 \equiv \pm s_2^{\pm 1} \pmod l$ on integers, meaning one of
$s_1 \equiv s_2$, $s_1 \equiv -s_2$, $s_1 s_2 \equiv 1$, or $s_1 s_2 \equiv -1$ holds modulo $l$. -/
def ModPMInv (l : ℕ) (s₁ s₂ : ℤ) : Prop :=
  (l : ℤ) ∣ (s₁ - s₂) ∨
  (l : ℤ) ∣ (s₁ + s₂) ∨
  (l : ℤ) ∣ (s₁ * s₂ - 1) ∨
  (l : ℤ) ∣ (s₁ * s₂ + 1)

theorem modPMInv_def (l : ℕ) (s₁ s₂ : ℤ) :
    ModPMInv l s₁ s₂ =
      ((l : ℤ) ∣ (s₁ - s₂) ∨ (l : ℤ) ∣ (s₁ + s₂) ∨
        (l : ℤ) ∣ (s₁ * s₂ - 1) ∨ (l : ℤ) ∣ (s₁ * s₂ + 1)) := rfl

theorem ModPMInv.refl (l : ℕ) (s : ℤ) : ModPMInv l s s :=
  Or.inl (by simp)

theorem ModPMInv.symm {l : ℕ} {s₁ s₂ : ℤ} (h : ModPMInv l s₁ s₂) : ModPMInv l s₂ s₁ := by
  rcases h with h | h | h | h
  · exact Or.inl (by simpa [neg_sub] using h.neg_right)
  · exact Or.inr (Or.inl (by rwa [add_comm]))
  · exact Or.inr (Or.inr (Or.inl (by rwa [mul_comm])))
  · exact Or.inr (Or.inr (Or.inr (by rwa [mul_comm])))

theorem ModPMInv.of_dvd_sub {l : ℕ} {s₁ s₂ : ℤ} (h : (l : ℤ) ∣ (s₁ - s₂)) : ModPMInv l s₁ s₂ :=
  Or.inl h

theorem ModPMInv.of_dvd_add {l : ℕ} {s₁ s₂ : ℤ} (h : (l : ℤ) ∣ (s₁ + s₂)) : ModPMInv l s₁ s₂ :=
  Or.inr (Or.inl h)

theorem ModPMInv.of_dvd_mul_sub_one {l : ℕ} {s₁ s₂ : ℤ} (h : (l : ℤ) ∣ (s₁ * s₂ - 1)) :
    ModPMInv l s₁ s₂ :=
  Or.inr (Or.inr (Or.inl h))

theorem ModPMInv.of_dvd_mul_add_one {l : ℕ} {s₁ s₂ : ℤ} (h : (l : ℤ) ∣ (s₁ * s₂ + 1)) :
    ModPMInv l s₁ s₂ :=
  Or.inr (Or.inr (Or.inr h))

/-- If $s_1 \equiv \pm s_2^{\pm 1} \pmod t$ and $l \mid t$, then
$s_1 \equiv \pm s_2^{\pm 1} \pmod l$. -/
theorem ModPMInv.of_dvd {l t : ℕ} (hlt : l ∣ t) {s₁ s₂ : ℤ} (h : ModPMInv t s₁ s₂) :
    ModPMInv l s₁ s₂ := by
  have hltZ : (l : ℤ) ∣ (t : ℤ) := Int.ofNat_dvd.mpr hlt
  rcases h with h | h | h | h
  · exact Or.inl (dvd_trans hltZ h)
  · exact Or.inr (Or.inl (dvd_trans hltZ h))
  · exact Or.inr (Or.inr (Or.inl (dvd_trans hltZ h)))
  · exact Or.inr (Or.inr (Or.inr (dvd_trans hltZ h)))

end ModularCongruence

end Papers.arxiv_2103_16763
