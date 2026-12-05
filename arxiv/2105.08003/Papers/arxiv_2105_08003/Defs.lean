module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Winterhof, Zibi Xiao, "Binary
   Sequences Derived From Differences of Consecutive Primitive Roots", arXiv:2105.08003,
   https://arxiv.org/abs/2105.08003, DOI: https://doi.org/10.1109/tit.2021.3088143. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Totient
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Binary Sequences Derived from Differences of Consecutive Primitive Roots: Core Carriers

This module defines the primitive-root carriers, the periodic binary difference-parity sequence,
the symbol, pattern, and sign-pattern counting functions, the consecutive-gap sign-pattern
bijections, and the period-sum evaluation for primes congruent to `1` modulo `4`.

All proofs in this module hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08003.primRootPeriod`, `Papers.arxiv_2105_08003.primRootDensity`,
  `even_totient_sub_one_of_five_le`:
  period `T = φ(p - 1) - 1`, evenness of `φ(p - 1)` for `p ≥ 5`, and primitive-root density
  `η(p) = φ(p - 1) / p`.
* `Papers.arxiv_2105_08003.primRootVals`, `Papers.arxiv_2105_08003.orderedPrimRoot`:
  the finset of primitive roots modulo `p` in `{0, …, p - 1}` and its strictly increasing
  enumeration `Fin (φ(p - 1)) ↪o ℕ`.
* `Papers.arxiv_2105_08003.primRootDiffSeq`: the `T`-periodic binary sequence `(s_n)` over
  `ZMod 2` given on its first period by `s_n ≡ g_{n+1} + g_{n+2} (mod 2)`.
* `Papers.arxiv_2105_08003.symbolCount`, `Papers.arxiv_2105_08003.patternCount`,
  `Papers.arxiv_2105_08003.primRootSign`, `Papers.arxiv_2105_08003.signPatternCount`:
  symbol counts `N(a)`, length-`ℓ` pattern counts, the primitive-root ±1 indicator `c`, and
  consecutive sign-pattern counts `M(ε)`.
* `Papers.arxiv_2105_08003.gapSignPattern`, `Papers.arxiv_2105_08003.multiGapSignPattern`,
  `Papers.arxiv_2105_08003.signPatternCount_gapSignPattern`,
  `Papers.arxiv_2105_08003.signPatternCount_multiGapSignPattern`:
  bijection between consecutive primitive-root gap configurations and sign-pattern occurrences.
* `Papers.arxiv_2105_08003.sum_primRootDiffSeq_eq_one_of_mod_four_eq_one`,
  `Papers.arxiv_2105_08003.sum_primRootDiffSeq_eleven`,
  `Papers.arxiv_2105_08003.sum_primRootDiffSeq_nineteen`:
  evaluation of the period sum `S(1) = ∑_{n=0}^{T-1} s_n` in `ZMod 2`.

## Source correspondence

* `main.tex` (`arXiv:2105.08003`), §1 (``),
  §2.1 (``), §2.2, and §3.1 (Lemma 2 and the following Remark).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_08003

/-! ### Period and primitive-root density -/

/-- The period `T = φ(p - 1) - 1` of the consecutive primitive-root parity sequence modulo `p`. -/
def primRootPeriod (p : ℕ) : ℕ :=
  Nat.totient (p - 1) - 1

theorem primRootPeriod_def (p : ℕ) : primRootPeriod p = Nat.totient (p - 1) - 1 := by
  rfl

/-- The density `η(p) = φ(p - 1) / p` of primitive roots modulo `p`. -/
noncomputable def primRootDensity (p : ℕ) : ℝ :=
  (Nat.totient (p - 1) : ℝ) / (p : ℝ)

theorem primRootDensity_def (p : ℕ) :
    primRootDensity p = (Nat.totient (p - 1) : ℝ) / (p : ℝ) := by
  rfl

/-- For any prime `p`, `primRootPeriod p + 1 = φ(p - 1)`. -/
theorem primRootPeriod_add_one (p : ℕ) [Fact p.Prime] :
    primRootPeriod p + 1 = Nat.totient (p - 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpos : 0 < Nat.totient (p - 1) := Nat.totient_pos.mpr (by omega)
  rw [primRootPeriod_def]
  omega

/-- For any `p ≥ 5`, `φ(p - 1)` is even. -/
theorem even_totient_sub_one_of_five_le {p : ℕ} (hp5 : 5 ≤ p) :
    Even (Nat.totient (p - 1)) :=
  Nat.totient_even (by omega)

/-- For any `p ≥ 5`, `2 ≤ φ(p - 1)`. -/
theorem two_le_totient_sub_one_of_five_le {p : ℕ} (hp5 : 5 ≤ p) :
    2 ≤ Nat.totient (p - 1) := by
  have hpos : 0 < Nat.totient (p - 1) := Nat.totient_pos.mpr (by omega)
  obtain ⟨k, hk⟩ := even_totient_sub_one_of_five_le hp5
  omega

/-- For any `p ≥ 5`, the period `primRootPeriod p` is strictly positive. -/
theorem primRootPeriod_pos_of_five_le {p : ℕ} (hp5 : 5 ≤ p) :
    0 < primRootPeriod p := by
  have h2 := two_le_totient_sub_one_of_five_le hp5
  rw [primRootPeriod_def]
  omega

/-- For any `p ≥ 5`, the period `primRootPeriod p` is odd. -/
theorem odd_primRootPeriod_of_five_le {p : ℕ} (hp5 : 5 ≤ p) :
    Odd (primRootPeriod p) := by
  have h2 := two_le_totient_sub_one_of_five_le hp5
  obtain ⟨k, hk⟩ := even_totient_sub_one_of_five_le hp5
  refine ⟨k - 1, ?_⟩
  rw [primRootPeriod_def]
  omega

/-- For any prime `p ≥ 11`, `4 ≤ φ(p - 1)`. -/
theorem four_le_totient_sub_one_of_eleven_le {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p) :
    4 ≤ Nat.totient (p - 1) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨m, rfl⟩ := hp_odd
  have hm5 : 5 ≤ m := by omega
  let a : ℕ := if m % 2 = 0 then m - 1 else m - 2
  have ha_bounds :
      1 < a ∧ a < 2 * m - 1 ∧ a % 2 = 1 ∧ (2 * m - 2 * a = 2 ∨ 2 * m - 2 * a = 4) := by
    dsimp [a]; split_ifs <;> omega
  rcases ha_bounds with ⟨ha1, ha_lt, ha_odd, ha_diff⟩
  have ha_cop : (2 * m).Coprime a := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := (2 * m).gcd a
    have hd_n : d ∣ 2 * m := Nat.gcd_dvd_left (2 * m) a
    have hd_a : d ∣ a := Nat.gcd_dvd_right (2 * m) a
    have hd_sub : d ∣ 2 * m - 2 * a := Nat.dvd_sub hd_n (dvd_mul_of_dvd_right hd_a 2)
    have hd4 : d ∣ 4 := by
      rcases ha_diff with h2 | h4
      · rw [h2] at hd_sub; exact dvd_trans hd_sub ⟨2, rfl⟩
      · rwa [h4] at hd_sub
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left a (by omega)
    have hd_le : d ≤ 4 := Nat.le_of_dvd (by omega) hd4
    have hd_odd : ¬ 2 ∣ d := fun h2d ↦ by
      have h2a : 2 ∣ a := dvd_trans h2d hd_a
      omega
    rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with hd1 | hd2 | hd3 | hd4
    · exact hd1
    · exact absurd (hd2 ▸ dvd_rfl) hd_odd
    · exfalso; have h34 : 3 ∣ 4 := hd3 ▸ hd4; omega
    · exact absurd (hd4 ▸ ⟨2, rfl⟩) hd_odd
  have hsub : ({1, a, 2 * m - 1} : Finset ℕ) ⊆ (Finset.range (2 * m)).filter (2 * m).Coprime := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hx with rfl | rfl | rfl
    · exact ⟨by omega, Nat.coprime_one_right (2 * m)⟩
    · exact ⟨by omega, ha_cop⟩
    · refine ⟨by omega, ?_⟩
      obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel]
      exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left k)
  have hcard3 : 3 ≤ ({1, a, 2 * m - 1} : Finset ℕ).card := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hle : 3 ≤ Nat.totient (2 * m + 1 - 1) := by
    change 3 ≤ Nat.totient (2 * m)
    rw [Nat.totient_eq_card_coprime]
    exact hcard3.trans (Finset.card_le_card hsub)
  obtain ⟨k, hk⟩ := even_totient_sub_one_of_five_le (p := 2 * m + 1) (by omega)
  omega

/-- For any prime `p ≥ 11`, `3 ≤ primRootPeriod p`. -/
theorem three_le_primRootPeriod_of_eleven_le {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p) :
    3 ≤ primRootPeriod p := by
  have h4 := four_le_totient_sub_one_of_eleven_le hp11
  rw [primRootPeriod_def]
  omega

/-- For any odd prime `p ≥ 3`, `φ(p - 1) ≤ (p - 1) / 2`. -/
theorem totient_sub_one_le_div_two {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    Nat.totient (p - 1) ≤ (p - 1) / 2 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨m, rfl⟩ := hp_odd
  have hsub : (Finset.range (2 * m)).filter (2 * m).Coprime ⊆
      (Finset.range m).image (fun k ↦ 2 * k + 1) := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    rcases hx with ⟨hx_lt, hx_cop⟩
    have hx_odd : x % 2 = 1 := by
      by_contra h
      have h2x : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
      have h2 : 2 ∣ Nat.gcd (2 * m) x := Nat.dvd_gcd (dvd_mul_right 2 m) h2x
      rw [hx_cop.gcd_eq_one] at h2
      omega
    exact Finset.mem_image.mpr ⟨x / 2, Finset.mem_range.mpr (by omega), by omega⟩
  have hcard : ((Finset.range m).image (fun k ↦ 2 * k + 1)).card = m := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
  change Nat.totient (2 * m) ≤ (2 * m + 1 - 1) / 2
  rw [Nat.totient_eq_card_coprime]
  exact (Finset.card_le_card hsub).trans_eq (hcard.trans (by omega))

/-- For any prime `p`, the primitive-root density `primRootDensity p` is strictly positive. -/
theorem primRootDensity_pos (p : ℕ) [Fact p.Prime] : 0 < primRootDensity p := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have htot : 0 < Nat.totient (p - 1) := Nat.totient_pos.mpr (by omega)
  rw [primRootDensity_def]
  positivity

/-- For any odd prime `p ≥ 3`, `primRootDensity p < 1 / 2`. -/
theorem primRootDensity_lt_half {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    primRootDensity p < 1 / 2 := by
  have hle := totient_sub_one_le_div_two hp3
  have h2R : (2 : ℝ) * (Nat.totient (p - 1) : ℝ) < (p : ℝ) := by
    exact_mod_cast (by omega : 2 * Nat.totient (p - 1) < p)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  rw [primRootDensity_def, div_lt_div_iff₀ hp_pos two_pos]
  linarith

/-! ### Ordered primitive roots modulo `p` -/

/-- The finset of natural numbers in `{0, …, p - 1}` that reduce to primitive roots modulo `p`. -/
noncomputable def primRootVals (p : ℕ) [Fact p.Prime] : Finset ℕ :=
  (primitiveRoots (p - 1) (ZMod p)).image ZMod.val

theorem primRootVals_def (p : ℕ) [Fact p.Prime] :
    primRootVals p = (primitiveRoots (p - 1) (ZMod p)).image ZMod.val := by
  rfl

@[simp]
theorem mem_primRootVals_iff {p : ℕ} [Fact p.Prime] {g : ℕ} :
    g ∈ primRootVals p ↔ g < p ∧ IsPrimitiveRoot (g : ZMod p) (p - 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : 0 < p - 1 := by omega
  rw [primRootVals_def, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_primitiveRoots hp1] at hx
    exact ⟨ZMod.val_lt x, (ZMod.natCast_zmod_val x).symm ▸ hx⟩
  · rintro ⟨hgp, hg⟩
    exact ⟨(g : ZMod p), (mem_primitiveRoots hp1).mpr hg, ZMod.val_natCast_of_lt hgp⟩

@[simp]
theorem card_primRootVals (p : ℕ) [Fact p.Prime] :
    (primRootVals p).card = Nat.totient (p - 1) := by
  rw [primRootVals_def, Finset.card_image_of_injective _ (ZMod.val_injective p)]
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf u = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
      Fintype.card_units, ZMod.card]
  have hprim : IsPrimitiveRoot (u : ZMod p) (p - 1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (hord ▸ IsPrimitiveRoot.orderOf u)
  exact hprim.card_primitiveRoots

/-- Every element of `primRootVals p` is strictly positive. -/
theorem pos_of_mem_primRootVals {p : ℕ} [Fact p.Prime] {g : ℕ} (hg : g ∈ primRootVals p) :
    0 < g := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [mem_primRootVals_iff] at hg
  rcases eq_or_ne g 0 with rfl | hne
  · have hpow := hg.2.pow_eq_one
    rw [Nat.cast_zero, zero_pow (by omega)] at hpow
    exact absurd hpow zero_ne_one
  · omega

/-- For any prime `p ≥ 3`, every primitive root representative `g ∈ primRootVals p` satisfies
`1 < g`. -/
theorem one_lt_of_mem_primRootVals {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {g : ℕ}
    (hg : g ∈ primRootVals p) : 1 < g := by
  have hpos := pos_of_mem_primRootVals hg
  rw [mem_primRootVals_iff] at hg
  rcases eq_or_ne g 1 with rfl | hne
  · have hle := Nat.le_of_dvd one_pos (hg.2.dvd_of_pow_eq_one 1 (by simp))
    omega
  · omega

/-- For any prime `p ≥ 5`, every primitive root representative `g ∈ primRootVals p` satisfies
`g < p - 1`. -/
theorem lt_sub_one_of_mem_primRootVals {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {g : ℕ}
    (hg : g ∈ primRootVals p) : g < p - 1 := by
  rw [mem_primRootVals_iff] at hg
  rcases hg with ⟨hgp, hprim⟩
  by_contra! hge
  have hg_eq : g = p - 1 := by omega
  subst hg_eq
  have hneg : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
  rw [hneg] at hprim
  have hle := Nat.le_of_dvd two_pos (hprim.dvd_of_pow_eq_one 2 (by norm_num))
  omega

/-- The strictly increasing order embedding `Fin (φ(p - 1)) ↪o ℕ` enumerating the primitive roots
modulo `p` in `{0, …, p - 1}`. -/
noncomputable def orderedPrimRoot (p : ℕ) [Fact p.Prime] :
    Fin (Nat.totient (p - 1)) ↪o ℕ :=
  (primRootVals p).orderEmbOfFin (card_primRootVals p)

theorem orderedPrimRoot_def (p : ℕ) [Fact p.Prime] :
    orderedPrimRoot p = (primRootVals p).orderEmbOfFin (card_primRootVals p) := by
  rfl

/-- `orderedPrimRoot p` is strictly monotone. -/
theorem orderedPrimRoot_strictMono (p : ℕ) [Fact p.Prime] :
    StrictMono (orderedPrimRoot p) :=
  (orderedPrimRoot p).strictMono

/-- Every value of `orderedPrimRoot p` belongs to `primRootVals p`. -/
theorem orderedPrimRoot_mem_primRootVals (p : ℕ) [Fact p.Prime]
    (i : Fin (Nat.totient (p - 1))) :
    orderedPrimRoot p i ∈ primRootVals p := by
  rw [orderedPrimRoot_def]
  exact Finset.orderEmbOfFin_mem (primRootVals p) (card_primRootVals p) i

@[simp]
theorem orderedPrimRoot_lt (p : ℕ) [Fact p.Prime] (i : Fin (Nat.totient (p - 1))) :
    orderedPrimRoot p i < p :=
  (mem_primRootVals_iff.mp (orderedPrimRoot_mem_primRootVals p i)).1

@[simp]
theorem isPrimitiveRoot_orderedPrimRoot (p : ℕ) [Fact p.Prime]
    (i : Fin (Nat.totient (p - 1))) :
    IsPrimitiveRoot (orderedPrimRoot p i : ZMod p) (p - 1) :=
  (mem_primRootVals_iff.mp (orderedPrimRoot_mem_primRootVals p i)).2

/-- Characterization of `primRootVals p` as the range of `orderedPrimRoot p`. -/
theorem mem_primRootVals_iff_exists_orderedPrimRoot {p : ℕ} [Fact p.Prime] {g : ℕ} :
    g ∈ primRootVals p ↔ ∃ i : Fin (Nat.totient (p - 1)), orderedPrimRoot p i = g := by
  rw [orderedPrimRoot_def, ← Finset.mem_coe,
    ← Finset.range_orderEmbOfFin (primRootVals p) (card_primRootVals p), Set.mem_range]

/-- Every value of `orderedPrimRoot p` is strictly positive. -/
theorem pos_orderedPrimRoot (p : ℕ) [Fact p.Prime] (i : Fin (Nat.totient (p - 1))) :
    0 < orderedPrimRoot p i :=
  pos_of_mem_primRootVals (orderedPrimRoot_mem_primRootVals p i)

/-- For any prime `p ≥ 5`, every value of `orderedPrimRoot p` is strictly greater than `1`. -/
theorem one_lt_orderedPrimRoot {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (i : Fin (Nat.totient (p - 1))) :
    1 < orderedPrimRoot p i :=
  one_lt_of_mem_primRootVals (by omega) (orderedPrimRoot_mem_primRootVals p i)

/-- For any prime `p ≥ 5`, every value of `orderedPrimRoot p` is strictly less than `p - 1`. -/
theorem orderedPrimRoot_lt_sub_one {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (i : Fin (Nat.totient (p - 1))) :
    orderedPrimRoot p i < p - 1 :=
  lt_sub_one_of_mem_primRootVals hp5 (orderedPrimRoot_mem_primRootVals p i)

/-! ### Binary difference/sum parity sequence `(s_n)` -/

/-- The periodic binary sequence `(s_n)` in `ZMod 2` derived from the parities of sums (or
differences) of consecutive primitive roots modulo `p`. -/
noncomputable def primRootDiffSeq (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod 2 :=
  if hT : 0 < primRootPeriod p then
    let m := n % primRootPeriod p
    have hm : m < primRootPeriod p := Nat.mod_lt n hT
    have hm0 : m < Nat.totient (p - 1) := by
      rw [primRootPeriod_def] at hm; omega
    have hm1 : m + 1 < Nat.totient (p - 1) := by
      rw [primRootPeriod_def] at hm; omega
    ((orderedPrimRoot p ⟨m, hm0⟩ + orderedPrimRoot p ⟨m + 1, hm1⟩ : ℕ) : ZMod 2)
  else 0

theorem primRootDiffSeq_def (p : ℕ) [Fact p.Prime] (n : ℕ) :
    primRootDiffSeq p n =
      if hT : 0 < primRootPeriod p then
        let m := n % primRootPeriod p
        have hm : m < primRootPeriod p := Nat.mod_lt n hT
        have hm0 : m < Nat.totient (p - 1) := by
          rw [primRootPeriod_def] at hm; omega
        have hm1 : m + 1 < Nat.totient (p - 1) := by
          rw [primRootPeriod_def] at hm; omega
        ((orderedPrimRoot p ⟨m, hm0⟩ + orderedPrimRoot p ⟨m + 1, hm1⟩ : ℕ) : ZMod 2)
      else 0 := by
  rfl

/-- The sequence `primRootDiffSeq p` is periodic with period `primRootPeriod p`. -/
theorem primRootDiffSeq_periodic (p : ℕ) [Fact p.Prime] :
    Function.Periodic (primRootDiffSeq p) (primRootPeriod p) := by
  intro n
  by_cases hT : 0 < primRootPeriod p
  · simp only [primRootDiffSeq_def, hT, ↓reduceDIte, Nat.add_mod_right]
  · have hT0 : primRootPeriod p = 0 := by omega
    rw [hT0, add_zero]

@[simp]
theorem primRootDiffSeq_apply_of_lt {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : n < primRootPeriod p) :
    primRootDiffSeq p n =
      ((orderedPrimRoot p ⟨n, by rw [primRootPeriod_def] at hn; omega⟩ +
        orderedPrimRoot p ⟨n + 1, by rw [primRootPeriod_def] at hn; omega⟩ : ℕ) : ZMod 2) := by
  have hT : 0 < primRootPeriod p := by omega
  simp only [primRootDiffSeq_def, hT, ↓reduceDIte]
  have hmod : n % primRootPeriod p = n := Nat.mod_eq_of_lt hn
  congr 2
  · exact congrArg (orderedPrimRoot p) (Fin.ext hmod)
  · exact congrArg (orderedPrimRoot p) (Fin.ext (by dsimp only; rw [hmod]))

/-- On the first period, `primRootDiffSeq p n` coincides with the parity of the consecutive gap
`g_{n+2} - g_{n+1}` in `ZMod 2`. -/
theorem primRootDiffSeq_eq_sub_of_lt {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : n < primRootPeriod p) :
    primRootDiffSeq p n =
      ((orderedPrimRoot p ⟨n + 1, by rw [primRootPeriod_def] at hn; omega⟩ -
        orderedPrimRoot p ⟨n, by rw [primRootPeriod_def] at hn; omega⟩ : ℕ) : ZMod 2) := by
  rw [primRootDiffSeq_apply_of_lt hn]
  set a := orderedPrimRoot p ⟨n, by rw [primRootPeriod_def] at hn; omega⟩
  set b := orderedPrimRoot p ⟨n + 1, by rw [primRootPeriod_def] at hn; omega⟩
  have hab : a ≤ b := (orderedPrimRoot p).monotone (Fin.mk_le_mk.mpr (by omega))
  have hsum : a + b = b - a + 2 * a := by omega
  rw [hsum, Nat.cast_add, Nat.cast_mul]
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, add_zero]

/-! ### Symbol counts, pattern counts, sign indicator, and consecutive-gap bijections -/

/-- The count `N(a)` of occurrences of `a ∈ ZMod 2` in one period of `primRootDiffSeq p`. -/
noncomputable def symbolCount (p : ℕ) [Fact p.Prime] (a : ZMod 2) : ℕ :=
  ((Finset.range (primRootPeriod p)).filter (fun n ↦ primRootDiffSeq p n = a)).card

theorem symbolCount_def (p : ℕ) [Fact p.Prime] (a : ZMod 2) :
    symbolCount p a =
      ((Finset.range (primRootPeriod p)).filter (fun n ↦ primRootDiffSeq p n = a)).card := by
  rfl

/-- The counts of `0` and `1` in one period sum to `primRootPeriod p`. -/
theorem symbolCount_zero_add_symbolCount_one (p : ℕ) [Fact p.Prime] :
    symbolCount p 0 + symbolCount p 1 = primRootPeriod p := by
  classical
  rw [symbolCount_def, symbolCount_def]
  set s₀ := (Finset.range (primRootPeriod p)).filter (fun n ↦ primRootDiffSeq p n = 0)
  set s₁ := (Finset.range (primRootPeriod p)).filter (fun n ↦ primRootDiffSeq p n = 1)
  have hdisj : Disjoint s₀ s₁ := by
    rw [Finset.disjoint_left]
    intro n hn₀ hn₁
    rw [Finset.mem_filter] at hn₀ hn₁
    have h01 : (0 : ZMod 2) = 1 := hn₀.2.symm.trans hn₁.2
    exact absurd h01 (by decide)
  have hunion : s₀ ∪ s₁ = Finset.range (primRootPeriod p) := by
    ext n
    simp only [s₀, s₁, Finset.mem_union, Finset.mem_filter, ← and_or_left]
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    simp [h01 (primRootDiffSeq p n)]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]

/-- Positive symbol count yields a period index realizing that symbol. -/
theorem exists_lt_primRootPeriod_eq_of_symbolCount_pos {p : ℕ} [Fact p.Prime] {a : ZMod 2}
    (ha : 0 < symbolCount p a) :
    ∃ n < primRootPeriod p, primRootDiffSeq p n = a := by
  rw [symbolCount_def, Finset.card_pos] at ha
  obtain ⟨n, hn⟩ := ha
  rw [Finset.mem_filter, Finset.mem_range] at hn
  exact ⟨n, hn.1, hn.2⟩

/-- The count of starting indices `n ∈ {0, …, T - ℓ}` where `(s_{n}, …, s_{n+ℓ-1}) = a`. -/
noncomputable def patternCount (p : ℕ) [Fact p.Prime] {ℓ : ℕ} (a : Fin ℓ → ZMod 2) : ℕ :=
  ((Finset.range (primRootPeriod p + 1 - ℓ)).filter
    (fun n ↦ ∀ i : Fin ℓ, primRootDiffSeq p (n + i.1) = a i)).card

theorem patternCount_def (p : ℕ) [Fact p.Prime] {ℓ : ℕ} (a : Fin ℓ → ZMod 2) :
    patternCount p a =
      ((Finset.range (primRootPeriod p + 1 - ℓ)).filter
        (fun n ↦ ∀ i : Fin ℓ, primRootDiffSeq p (n + i.1) = a i)).card := by
  rfl

@[simp]
theorem patternCount_singleton {p : ℕ} [Fact p.Prime] (a : ZMod 2) :
    patternCount p ![a] = symbolCount p a := by
  rw [patternCount_def, symbolCount_def, Nat.add_sub_cancel]
  congr 1
  ext n
  simp only [Finset.mem_filter, Fin.forall_fin_one, Fin.val_zero, add_zero,
    Matrix.cons_val_zero]

/-- The sum of `patternCount p a` over all `2^ℓ` binary patterns `a : Fin ℓ → ZMod 2` equals
`primRootPeriod p + 1 - ℓ`. -/
theorem sum_patternCount (p : ℕ) [Fact p.Prime] (ℓ : ℕ) :
    ∑ a : Fin ℓ → ZMod 2, patternCount p a = primRootPeriod p + 1 - ℓ := by
  classical
  simp_rw [patternCount_def, ← funext_iff]
  let pat : ℕ → Fin ℓ → ZMod 2 := fun n i ↦ primRootDiffSeq p (n + i.1)
  have h : (Finset.range (primRootPeriod p + 1 - ℓ)).card =
      ∑ a ∈ (Finset.range (primRootPeriod p + 1 - ℓ)).image pat,
        ((Finset.range (primRootPeriod p + 1 - ℓ)).filter (fun n ↦ pat n = a)).card :=
    Finset.card_eq_sum_card_image pat (Finset.range (primRootPeriod p + 1 - ℓ))
  rw [Finset.card_range] at h
  have hsub : (Finset.range (primRootPeriod p + 1 - ℓ)).image pat ⊆
      (Finset.univ : Finset (Fin ℓ → ZMod 2)) := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · exact h.symm
  · intro a _ ha
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro n hn hna
    exact ha (Finset.mem_image.mpr ⟨n, hn, hna⟩)

/-- The ±1 primitive-root indicator `c(x)` on `ZMod p`, equal to `1` if `x` is a primitive
`(p - 1)`-th root of unity and `-1` otherwise. -/
noncomputable def primRootSign (p : ℕ) [Fact p.Prime] (x : ZMod p) : ℤ :=
  if x ∈ primitiveRoots (p - 1) (ZMod p) then 1 else -1

theorem primRootSign_def (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    primRootSign p x = if x ∈ primitiveRoots (p - 1) (ZMod p) then 1 else -1 := by
  rfl

@[simp]
theorem primRootSign_eq_one_iff {p : ℕ} [Fact p.Prime] {x : ZMod p} :
    primRootSign p x = 1 ↔ IsPrimitiveRoot x (p - 1) := by
  have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  rw [primRootSign_def, ← mem_primitiveRoots hp1]
  split_ifs with h <;> simp [h]

@[simp]
theorem primRootSign_eq_neg_one_iff {p : ℕ} [Fact p.Prime] {x : ZMod p} :
    primRootSign p x = -1 ↔ ¬ IsPrimitiveRoot x (p - 1) := by
  have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  rw [primRootSign_def, ← mem_primitiveRoots hp1]
  split_ifs with h <;> simp [h]

/-- Conditional rewrite expressing `primRootSign p x` via `IsPrimitiveRoot x (p - 1)`. -/
theorem primRootSign_eq_ite {p : ℕ} [Fact p.Prime] (x : ZMod p)
    [Decidable (IsPrimitiveRoot x (p - 1))] :
    primRootSign p x = if IsPrimitiveRoot x (p - 1) then 1 else -1 := by
  split_ifs with h
  · exact primRootSign_eq_one_iff.mpr h
  · exact primRootSign_eq_neg_one_iff.mpr h

/-- Every value of `primRootSign p` is either `1` or `-1`. -/
theorem primRootSign_eq_one_or_neg_one (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    primRootSign p x = 1 ∨ primRootSign p x = -1 := by
  by_cases h : IsPrimitiveRoot x (p - 1)
  · exact Or.inl (primRootSign_eq_one_iff.mpr h)
  · exact Or.inr (primRootSign_eq_neg_one_iff.mpr h)

/-- The count `M(ε_1, …, ε_s)` of integers `j ∈ {1, …, p - s}` realizing the sign pattern `ε`. -/
noncomputable def signPatternCount (p : ℕ) [Fact p.Prime] {s : ℕ} (ε : Fin s → ℤ) : ℕ :=
  ((Finset.Icc 1 (p - s)).filter
    (fun j ↦ ∀ i : Fin s, primRootSign p ((j + i.1 : ℕ) : ZMod p) = ε i)).card

theorem signPatternCount_def (p : ℕ) [Fact p.Prime] {s : ℕ} (ε : Fin s → ℤ) :
    signPatternCount p ε =
      ((Finset.Icc 1 (p - s)).filter
        (fun j ↦ ∀ i : Fin s, primRootSign p ((j + i.1 : ℕ) : ZMod p) = ε i)).card := by
  rfl

/-- The single-gap sign pattern `(1, -1, …, -1, 1)` of length `k + 2` with `k` interior `-1`s. -/
def gapSignPattern (k : ℕ) : Fin (k + 2) → ℤ :=
  fun i ↦ if i.1 = 0 ∨ i.1 = k + 1 then 1 else -1

theorem gapSignPattern_def (k : ℕ) :
    gapSignPattern k = fun i ↦ if i.1 = 0 ∨ i.1 = k + 1 then 1 else -1 := by
  rfl

@[simp]
theorem gapSignPattern_apply (k : ℕ) (i : Fin (k + 2)) :
    gapSignPattern k i = if i.1 = 0 ∨ i.1 = k + 1 then 1 else -1 := by
  rfl

/-- Every coordinate of `gapSignPattern k` lies in `{1, -1}`. -/
theorem gapSignPattern_eq_one_or_neg_one (k : ℕ) (i : Fin (k + 2)) :
    gapSignPattern k i = 1 ∨ gapSignPattern k i = -1 := by
  rw [gapSignPattern_apply]
  split_ifs <;> simp

/-- Exactly `2` coordinates of `gapSignPattern k` equal `1`. -/
theorem card_filter_gapSignPattern_eq_one (k : ℕ) :
    (Finset.univ.filter (fun i : Fin (k + 2) ↦ gapSignPattern k i = 1)).card = 2 := by
  have hset : Finset.univ.filter (fun i : Fin (k + 2) ↦ gapSignPattern k i = 1) =
      {⟨0, by omega⟩, ⟨k + 1, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, gapSignPattern_apply,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
    · exact ⟨fun h1 ↦ absurd h1 (by decide), fun h' ↦ absurd h' h⟩
  rw [hset, Finset.card_pair]
  intro h
  have hv : (0 : ℕ) = k + 1 := congrArg Fin.val h
  omega

/-- Partial-sum checkpoint `∑_{i < r} (gaps i + 1)` locating the `r`-th `+1` in a multi-gap
sign pattern. -/
def gapCheckpoint {ℓ : ℕ} (gaps : Fin ℓ → ℕ) (r : Fin (ℓ + 1)) : ℕ :=
  ∑ i : Fin ℓ with i.1 < r.1, (gaps i + 1)

theorem gapCheckpoint_def {ℓ : ℕ} (gaps : Fin ℓ → ℕ) (r : Fin (ℓ + 1)) :
    gapCheckpoint gaps r = ∑ i : Fin ℓ with i.1 < r.1, (gaps i + 1) := by
  rfl

@[simp]
theorem gapCheckpoint_zero {ℓ : ℕ} (gaps : Fin ℓ → ℕ) :
    gapCheckpoint gaps 0 = 0 := by
  simp [gapCheckpoint_def]

@[simp]
theorem gapCheckpoint_succ {ℓ : ℕ} (gaps : Fin ℓ → ℕ) (i : Fin ℓ) :
    gapCheckpoint gaps i.succ = gapCheckpoint gaps i.castSucc + (gaps i + 1) := by
  rw [gapCheckpoint_def, gapCheckpoint_def]
  have hfilt : Finset.univ.filter (fun j : Fin ℓ ↦ j.1 < i.succ.1) =
      insert i (Finset.univ.filter (fun j : Fin ℓ ↦ j.1 < i.castSucc.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc,
      Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert]
  · ring
  · simp

@[simp]
theorem gapCheckpoint_last {ℓ : ℕ} (gaps : Fin ℓ → ℕ) :
    gapCheckpoint gaps (Fin.last ℓ) = (∑ i : Fin ℓ, gaps i) + ℓ := by
  rw [gapCheckpoint_def]
  have hfilt : Finset.univ.filter (fun i : Fin ℓ ↦ i.1 < (Fin.last ℓ).1) = Finset.univ := by
    ext i; simp [Fin.is_lt]
  rw [hfilt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

/-- `gapCheckpoint gaps` is strictly monotone on `Fin (ℓ + 1)`. -/
theorem gapCheckpoint_strictMono {ℓ : ℕ} (gaps : Fin ℓ → ℕ) :
    StrictMono (gapCheckpoint gaps) :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by rw [gapCheckpoint_succ]; omega

/-- Every checkpoint lies strictly below `(∑ i, gaps i) + ℓ + 1`. -/
theorem gapCheckpoint_lt {ℓ : ℕ} (gaps : Fin ℓ → ℕ) (r : Fin (ℓ + 1)) :
    gapCheckpoint gaps r < (∑ i : Fin ℓ, gaps i) + ℓ + 1 := by
  have hle : gapCheckpoint gaps r ≤ gapCheckpoint gaps (Fin.last ℓ) :=
    (gapCheckpoint_strictMono gaps).monotone (Fin.le_last r)
  rw [gapCheckpoint_last] at hle
  omega

/-- Multi-gap sign pattern of length `(∑ i, gaps i) + ℓ + 1`, taking value `1` at the partial
sum checkpoints `0, gaps 0 + 1, gaps 0 + gaps 1 + 2, …` and `-1` strictly in between. -/
def multiGapSignPattern {ℓ : ℕ} (gaps : Fin ℓ → ℕ) :
    Fin ((∑ i : Fin ℓ, gaps i) + ℓ + 1) → ℤ :=
  fun t ↦ if ∃ r : Fin (ℓ + 1), gapCheckpoint gaps r = t.1 then 1 else -1

theorem multiGapSignPattern_def {ℓ : ℕ} (gaps : Fin ℓ → ℕ) :
    multiGapSignPattern gaps =
      fun t ↦ if ∃ r : Fin (ℓ + 1), gapCheckpoint gaps r = t.1 then 1 else -1 := by
  rfl

@[simp]
theorem multiGapSignPattern_eq_one_iff {ℓ : ℕ} {gaps : Fin ℓ → ℕ}
    {t : Fin ((∑ i : Fin ℓ, gaps i) + ℓ + 1)} :
    multiGapSignPattern gaps t = 1 ↔ ∃ r : Fin (ℓ + 1), gapCheckpoint gaps r = t.1 := by
  rw [multiGapSignPattern_def]
  dsimp only
  split_ifs with h <;> simp [h]

@[simp]
theorem multiGapSignPattern_eq_neg_one_iff {ℓ : ℕ} {gaps : Fin ℓ → ℕ}
    {t : Fin ((∑ i : Fin ℓ, gaps i) + ℓ + 1)} :
    multiGapSignPattern gaps t = -1 ↔ ¬ ∃ r : Fin (ℓ + 1), gapCheckpoint gaps r = t.1 := by
  rw [multiGapSignPattern_def]
  dsimp only
  split_ifs with h <;> simp [h]

/-- Every coordinate of `multiGapSignPattern gaps` lies in `{1, -1}`. -/
theorem multiGapSignPattern_eq_one_or_neg_one {ℓ : ℕ} (gaps : Fin ℓ → ℕ)
    (t : Fin ((∑ i : Fin ℓ, gaps i) + ℓ + 1)) :
    multiGapSignPattern gaps t = 1 ∨ multiGapSignPattern gaps t = -1 := by
  rw [multiGapSignPattern_def]
  dsimp only
  split_ifs <;> simp

/-- Exactly `ℓ + 1` coordinates of `multiGapSignPattern gaps` equal `1`. -/
theorem card_filter_multiGapSignPattern_eq_one {ℓ : ℕ} (gaps : Fin ℓ → ℕ) :
    (Finset.univ.filter (fun t ↦ multiGapSignPattern gaps t = 1)).card = ℓ + 1 := by
  let emb : Fin (ℓ + 1) → Fin ((∑ i : Fin ℓ, gaps i) + ℓ + 1) :=
    fun r ↦ ⟨gapCheckpoint gaps r, gapCheckpoint_lt gaps r⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦
    (gapCheckpoint_strictMono gaps).injective (congrArg Fin.val h)
  have hset : Finset.univ.filter (fun t ↦ multiGapSignPattern gaps t = 1) =
      Finset.univ.image emb := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, multiGapSignPattern_eq_one_iff,
      Finset.mem_image, Fin.ext_iff, emb]
  rw [hset, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]

/-- Bijection identifying `signPatternCount p (multiGapSignPattern gaps)` with the number of
starting indices `n < T + 1 - ℓ` whose `ℓ` consecutive primitive-root gaps equal `gaps i + 1`. -/
theorem signPatternCount_multiGapSignPattern {p : ℕ} [Fact p.Prime] {ℓ : ℕ}
    (gaps : Fin ℓ → ℕ) :
    signPatternCount p (multiGapSignPattern gaps) =
      ((Finset.range (primRootPeriod p + 1 - ℓ)).filter (fun n ↦
        ∃ hn : n + ℓ < Nat.totient (p - 1), ∀ i : Fin ℓ,
          orderedPrimRoot p ⟨n + i.1 + 1, by omega⟩ -
            orderedPrimRoot p ⟨n + i.1, by omega⟩ = gaps i + 1)).card := by
  classical
  set s := (∑ i : Fin ℓ, gaps i) + ℓ + 1
  have hT1 : primRootPeriod p + 1 = Nat.totient (p - 1) := primRootPeriod_add_one p
  rw [signPatternCount_def]
  symm
  refine Finset.card_bij (fun n hn ↦
    orderedPrimRoot p ⟨n, by
      rw [Finset.mem_filter, Finset.mem_range, hT1] at hn
      omega⟩) ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_range, hT1] at hn
    rcases hn with ⟨hn_lt, hn_tot, hgaps⟩
    set j := orderedPrimRoot p ⟨n, by omega⟩
    have hstep : ∀ r : Fin (ℓ + 1),
        orderedPrimRoot p ⟨n + r.1, by omega⟩ = j + gapCheckpoint gaps r := by
      intro r
      induction r using Fin.induction with
      | zero => simp [j]
      | succ i ih =>
        simp only [Fin.val_castSucc] at ih
        have hi := hgaps i
        have hle : orderedPrimRoot p ⟨n + i.1, by omega⟩ ≤
            orderedPrimRoot p ⟨n + i.1 + 1, by omega⟩ :=
          (orderedPrimRoot p).monotone (Fin.mk_le_mk.mpr (by omega))
        have hadd : orderedPrimRoot p ⟨n + i.1 + 1, by omega⟩ =
            orderedPrimRoot p ⟨n + i.1, by omega⟩ + (gaps i + 1) := by omega
        have hidx : (⟨n + i.succ.1, by omega⟩ : Fin (Nat.totient (p - 1))) =
            ⟨n + i.1 + 1, by omega⟩ := Fin.ext (by simp [Fin.val_succ]; omega)
        rw [hidx, hadd, ih, gapCheckpoint_succ, add_assoc]
    have hj_pos : 1 ≤ j := pos_orderedPrimRoot p ⟨n, by omega⟩
    have hlast : j + ((∑ i : Fin ℓ, gaps i) + ℓ) < p := by
      have h1 := hstep (Fin.last ℓ)
      rw [gapCheckpoint_last] at h1
      rw [← h1]
      exact orderedPrimRoot_lt p _
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hj_pos, by omega⟩, fun t ↦ ?_⟩
    have hjt_lt : j + t.1 < p := by omega
    by_cases hr : ∃ r : Fin (ℓ + 1), gapCheckpoint gaps r = t.1
    · rw [multiGapSignPattern_eq_one_iff.mpr hr, primRootSign_eq_one_iff]
      rcases hr with ⟨r, hr_eq⟩
      rw [← hr_eq]
      have hmem : j + gapCheckpoint gaps r ∈ primRootVals p := by
        rw [← hstep r]
        exact orderedPrimRoot_mem_primRootVals p _
      exact (mem_primRootVals_iff.mp hmem).2
    · rw [multiGapSignPattern_eq_neg_one_iff.mpr hr, primRootSign_eq_neg_one_iff]
      intro hprim
      have hmem : j + t.1 ∈ primRootVals p := mem_primRootVals_iff.mpr ⟨hjt_lt, hprim⟩
      obtain ⟨m, hm⟩ := mem_primRootVals_iff_exists_orderedPrimRoot.mp hmem
      have hm_ge : n ≤ m.1 := by
        have hle : orderedPrimRoot p ⟨n, by omega⟩ ≤ orderedPrimRoot p m := by
          change j ≤ orderedPrimRoot p m; omega
        exact Fin.mk_le_mk.mp ((orderedPrimRoot p).le_iff_le.mp hle)
      have hm_le : m.1 ≤ n + ℓ := by
        have hle : orderedPrimRoot p m ≤ orderedPrimRoot p ⟨n + ℓ, by omega⟩ := by
          have h1 := hstep (Fin.last ℓ)
          simp only [Fin.val_last, gapCheckpoint_last] at h1
          omega
        exact Fin.mk_le_mk.mp ((orderedPrimRoot p).le_iff_le.mp hle)
      let r : Fin (ℓ + 1) := ⟨m.1 - n, by omega⟩
      have hmr : m = ⟨n + r.1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
      have h1 := hstep r
      rw [← hmr, hm] at h1
      exact hr ⟨r, by omega⟩
  · intro n₁ hn₁ n₂ hn₂ h
    exact Fin.mk.inj ((orderedPrimRoot p).injective h)
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    rcases hj with ⟨⟨hj1, hjp⟩, hsign⟩
    have hjs_le : j + s ≤ p := by omega
    have hmem_chk : ∀ r : Fin (ℓ + 1), j + gapCheckpoint gaps r ∈ primRootVals p := by
      intro r
      let t : Fin s := ⟨gapCheckpoint gaps r, gapCheckpoint_lt gaps r⟩
      have ht1 : multiGapSignPattern gaps t = 1 :=
        multiGapSignPattern_eq_one_iff.mpr ⟨r, rfl⟩
      have hpr : IsPrimitiveRoot ((j + gapCheckpoint gaps r : ℕ) : ZMod p) (p - 1) :=
        primRootSign_eq_one_iff.mp ((hsign t).trans ht1)
      have hlt : j + gapCheckpoint gaps r < p := by
        have := gapCheckpoint_lt gaps r; omega
      exact mem_primRootVals_iff.mpr ⟨hlt, hpr⟩
    obtain ⟨m₀, hm₀⟩ := mem_primRootVals_iff_exists_orderedPrimRoot.mp (hmem_chk 0)
    rw [gapCheckpoint_zero, add_zero] at hm₀
    set n := m₀.1
    have hind : ∀ r : Fin (ℓ + 1), ∃ hnr : n + r.1 < Nat.totient (p - 1),
        orderedPrimRoot p ⟨n + r.1, hnr⟩ = j + gapCheckpoint gaps r := by
      intro r
      induction r using Fin.induction with
      | zero => exact ⟨m₀.2, by simpa [n] using hm₀⟩
      | succ i ih =>
        rcases ih with ⟨hni, hi_eq⟩
        simp only [Fin.val_castSucc] at hni hi_eq
        obtain ⟨m, hm⟩ := mem_primRootVals_iff_exists_orderedPrimRoot.mp (hmem_chk i.succ)
        have hlt_val : orderedPrimRoot p ⟨n + i.1, hni⟩ < orderedPrimRoot p m := by
          rw [hi_eq, hm, gapCheckpoint_succ]; omega
        have hlt_idx : n + i.1 < m.1 :=
          Fin.mk_lt_mk.mp ((orderedPrimRoot p).lt_iff_lt.mp hlt_val)
        have hni1 : n + i.succ.1 < Nat.totient (p - 1) := by
          have := m.2; simp only [Fin.val_succ]; omega
        refine ⟨hni1, ?_⟩
        have hle_m : n + i.succ.1 ≤ m.1 := by simp only [Fin.val_succ]; omega
        rcases eq_or_lt_of_le hle_m with heq | hlt_strict
        · rw [show (⟨n + i.succ.1, hni1⟩ : Fin (Nat.totient (p - 1))) = m from Fin.ext heq, hm]
        · exfalso
          set y := orderedPrimRoot p ⟨n + i.succ.1, hni1⟩
          have hy_gt : j + gapCheckpoint gaps i.castSucc < y := by
            rw [← hi_eq]
            exact (orderedPrimRoot p).strictMono (Fin.mk_lt_mk.mpr (by simp [Fin.val_succ]))
          have hy_lt : y < j + gapCheckpoint gaps i.succ := by
            rw [← hm]
            exact (orderedPrimRoot p).strictMono (Fin.mk_lt_mk.mpr hlt_strict)
          let u : Fin s := ⟨y - j, by have := gapCheckpoint_lt gaps i.succ; omega⟩
          have hy_eq : j + u.1 = y := by dsimp [u]; omega
          have hy_prim : IsPrimitiveRoot ((j + u.1 : ℕ) : ZMod p) (p - 1) := by
            rw [hy_eq]; exact isPrimitiveRoot_orderedPrimRoot p _
          have hu_sign : multiGapSignPattern gaps u = 1 :=
            (hsign u).symm.trans (primRootSign_eq_one_iff.mpr hy_prim)
          obtain ⟨r', hr'⟩ := multiGapSignPattern_eq_one_iff.mp hu_sign
          have hi_lt_r' : i.castSucc < r' :=
            (gapCheckpoint_strictMono gaps).lt_iff_lt.mp (by rw [hr']; dsimp [u]; omega)
          have hr'_lt_succ : r' < i.succ :=
            (gapCheckpoint_strictMono gaps).lt_iff_lt.mp (by rw [hr']; dsimp [u]; omega)
          have h1 : i.1 < r'.1 := hi_lt_r'
          have h2 : r'.1 < i.1 + 1 := hr'_lt_succ
          omega
    obtain ⟨hn_last, _⟩ := hind (Fin.last ℓ)
    simp only [Fin.val_last] at hn_last
    refine ⟨n, ?_, by simpa [n] using hm₀⟩
    rw [Finset.mem_filter, Finset.mem_range, hT1]
    refine ⟨by omega, hn_last, fun i ↦ ?_⟩
    obtain ⟨h1, heq1⟩ := hind i.castSucc
    obtain ⟨h2, heq2⟩ := hind i.succ
    have hidx1 : (⟨n + i.1, by omega⟩ : Fin (Nat.totient (p - 1))) = ⟨n + i.castSucc.1, h1⟩ :=
      Fin.ext rfl
    have hidx2 : (⟨n + i.1 + 1, by omega⟩ : Fin (Nat.totient (p - 1))) = ⟨n + i.succ.1, h2⟩ :=
      Fin.ext (by simp [Fin.val_succ]; omega)
    rw [hidx1, hidx2, heq1, heq2, gapCheckpoint_succ]
    omega

private lemma gapCheckpoint_singleton (k : ℕ) (r : Fin 2) :
    gapCheckpoint (![k] : Fin 1 → ℕ) r = if r.1 = 0 then 0 else k + 1 := by
  fin_cases r
  · simp
  · change gapCheckpoint (![k] : Fin 1 → ℕ) (0 : Fin 1).succ = _
    rw [gapCheckpoint_succ]
    simp

/-- Bijection identifying `signPatternCount p (gapSignPattern k)` with the number of indices
`n < T` whose consecutive primitive-root gap `g_{n+2} - g_{n+1}` equals `k + 1`. -/
theorem signPatternCount_gapSignPattern {p : ℕ} [Fact p.Prime] (k : ℕ) :
    signPatternCount p (gapSignPattern k) =
      ((Finset.range (primRootPeriod p)).filter (fun n ↦
        ∃ hn : n + 1 < Nat.totient (p - 1),
          orderedPrimRoot p ⟨n + 1, hn⟩ -
            orderedPrimRoot p ⟨n, Nat.lt_of_succ_lt hn⟩ = k + 1)).card := by
  have hlen : (∑ i : Fin 1, (![k] : Fin 1 → ℕ) i) + 1 + 1 = k + 2 := by simp
  have heq_val : ∀ m (hm1 : m < k + 2)
      (hm2 : m < (∑ i : Fin 1, (![k] : Fin 1 → ℕ) i) + 1 + 1),
      gapSignPattern k ⟨m, hm1⟩ = multiGapSignPattern (![k] : Fin 1 → ℕ) ⟨m, hm2⟩ := by
    intro m hm1 hm2
    have hex : (∃ r : Fin 2, gapCheckpoint (![k] : Fin 1 → ℕ) r = m) ↔ m = 0 ∨ m = k + 1 := by
      simp_rw [gapCheckpoint_singleton]
      constructor
      · rintro ⟨r, hr⟩; fin_cases r <;> simp at hr <;> omega
      · rintro (rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
    by_cases h1 : m = 0 ∨ m = k + 1
    · have h2 : ∃ r : Fin 2, gapCheckpoint (![k] : Fin 1 → ℕ) r = m := hex.mpr h1
      rw [multiGapSignPattern_eq_one_iff.mpr h2, gapSignPattern_apply]
      simp [h1]
    · have h2 : ¬ ∃ r : Fin 2, gapCheckpoint (![k] : Fin 1 → ℕ) r = m := mt hex.mp h1
      rw [multiGapSignPattern_eq_neg_one_iff.mpr h2, gapSignPattern_apply]
      simp [h1]
  have hcast : signPatternCount p (gapSignPattern k) =
      signPatternCount p (multiGapSignPattern (![k] : Fin 1 → ℕ)) := by
    rw [signPatternCount_def, signPatternCount_def]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, hlen]
    refine and_congr_right fun _ ↦ ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
    · have ht : t.1 < k + 2 := Nat.lt_of_lt_of_eq t.2 hlen
      exact (h ⟨t.1, ht⟩).trans (heq_val t.1 ht t.2)
    · have ht : t.1 < (∑ i : Fin 1, (![k] : Fin 1 → ℕ) i) + 1 + 1 :=
        Nat.lt_of_lt_of_eq t.2 hlen.symm
      exact (h ⟨t.1, ht⟩).trans (heq_val t.1 t.2 ht).symm
  rw [hcast, signPatternCount_multiGapSignPattern (![k] : Fin 1 → ℕ), Nat.add_sub_cancel]
  congr 1
  ext n
  simp only [Finset.mem_filter, Fin.forall_fin_one, Fin.val_zero, add_zero, Matrix.cons_val_zero]

/-- Disjoint union lower bound relating `patternCount p a` to sums of `signPatternCount` over
parity-compatible multi-gap families. -/
theorem sum_signPatternCount_multiGapSignPattern_le_patternCount {p : ℕ} [Fact p.Prime]
    {ℓ : ℕ} (a : Fin ℓ → ZMod 2) (m : ℕ) :
    ∑ k ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ Finset.range (m + 1)),
      signPatternCount p
        (multiGapSignPattern (fun i ↦ 2 * k i + if a i = 1 then 0 else 1)) ≤
      patternCount p a := by
  classical
  let gOf : (Fin ℓ → ℕ) → Fin ℓ → ℕ := fun k i ↦ 2 * k i + if a i = 1 then 0 else 1
  let fib : (Fin ℓ → ℕ) → Finset ℕ := fun k ↦
    (Finset.range (primRootPeriod p + 1 - ℓ)).filter (fun n ↦
      ∃ hn : n + ℓ < Nat.totient (p - 1), ∀ i : Fin ℓ,
        orderedPrimRoot p ⟨n + i.1 + 1, by omega⟩ -
          orderedPrimRoot p ⟨n + i.1, by omega⟩ = gOf k i + 1)
  have hcard : ∀ k : Fin ℓ → ℕ,
      signPatternCount p
        (multiGapSignPattern (fun i ↦ 2 * k i + if a i = 1 then 0 else 1)) = (fib k).card :=
    fun k ↦ signPatternCount_multiGapSignPattern (gOf k)
  simp_rw [hcard]
  rw [← Finset.card_biUnion]
  · rw [patternCount_def]
    refine Finset.card_le_card fun n hn ↦ ?_
    rcases Finset.mem_biUnion.mp hn with ⟨k, _, hnk⟩
    rw [Finset.mem_filter] at hnk ⊢
    rcases hnk with ⟨hn_range, hn_tot, hgaps⟩
    refine ⟨hn_range, fun i ↦ ?_⟩
    have hlt_period : n + i.1 < primRootPeriod p := by
      have := primRootPeriod_add_one p; omega
    rw [primRootDiffSeq_eq_sub_of_lt hlt_period]
    have hcongr : orderedPrimRoot p
          ⟨n + i.1 + 1, by rw [primRootPeriod_def] at hlt_period; omega⟩ -
        orderedPrimRoot p ⟨n + i.1, by rw [primRootPeriod_def] at hlt_period; omega⟩ =
        gOf k i + 1 := hgaps i
    rw [hcongr]
    dsimp [gOf]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    split_ifs with ha1
    · rw [ha1, add_zero, Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add, Nat.cast_one]
    · have ha0 : a i = 0 := by
        have hcases : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
        exact hcases (a i) ha1
      rw [ha0, show 2 * k i + 1 + 1 = 2 * (k i + 1) by omega, Nat.cast_mul, h2, zero_mul]
  · intro k₁ _ k₂ _ hne
    exact Finset.disjoint_left.mpr fun n hn₁ hn₂ ↦ by
      rcases (Finset.mem_filter.mp hn₁).2 with ⟨_, hg₁⟩
      rcases (Finset.mem_filter.mp hn₂).2 with ⟨_, hg₂⟩
      apply hne
      ext i
      have hi : gOf k₁ i + 1 = gOf k₂ i + 1 := (hg₁ i).symm.trans (hg₂ i)
      dsimp [gOf] at hi
      omega

/-! ### Telescoping period sum and evaluation for `p ≡ 1 (mod 4)`, `p = 11`, and `p = 19` -/

private lemma sum_range_pair_zmod_two (f : ℕ → ℕ) :
    ∀ k : ℕ, 0 < k →
      ∑ n ∈ Finset.range k, ((f n + f (n + 1) : ℕ) : ZMod 2) =
        ((f 0 + f k : ℕ) : ZMod 2)
  | 0, hk => absurd hk (lt_irrefl 0)
  | 1, _ => by rw [Finset.range_one, Finset.sum_singleton]
  | k + 2, _ => by
    rw [Finset.sum_range_succ, sum_range_pair_zmod_two f (k + 1) (by omega)]
    push_cast
    have hself : (f (k + 1) : ZMod 2) + (f (k + 1) : ZMod 2) = 0 :=
      CharTwo.add_self_eq_zero _
    calc (f 0 : ZMod 2) + (f (k + 1) : ZMod 2) +
          ((f (k + 1) : ZMod 2) + (f (k + 2) : ZMod 2))
        = (f 0 : ZMod 2) + ((f (k + 1) : ZMod 2) + (f (k + 1) : ZMod 2)) +
            (f (k + 2) : ZMod 2) := by ring
      _ = (f 0 : ZMod 2) + (f (k + 2) : ZMod 2) := by rw [hself, add_zero]

/-- For any prime `p ≥ 5`, the period sum of `primRootDiffSeq p` telescopes to
`g_1 + g_{φ(p-1)}` modulo `2`. -/
theorem sum_primRootDiffSeq_eq_first_add_last {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∑ n ∈ Finset.range (primRootPeriod p), primRootDiffSeq p n =
      ((orderedPrimRoot p ⟨0, by have := two_le_totient_sub_one_of_five_le hp5; omega⟩ +
        orderedPrimRoot p
          ⟨Nat.totient (p - 1) - 1,
            by have := two_le_totient_sub_one_of_five_le hp5; omega⟩ : ℕ) : ZMod 2) := by
  have hT : 0 < primRootPeriod p := primRootPeriod_pos_of_five_le hp5
  let f : ℕ → ℕ := fun n ↦
    if hn : n < Nat.totient (p - 1) then orderedPrimRoot p ⟨n, hn⟩ else 0
  have hcongr : ∀ n ∈ Finset.range (primRootPeriod p),
      primRootDiffSeq p n = ((f n + f (n + 1) : ℕ) : ZMod 2) := by
    intro n hn
    rw [Finset.mem_range] at hn
    rw [primRootDiffSeq_apply_of_lt hn]
    have hn0 : n < Nat.totient (p - 1) := by rw [primRootPeriod_def] at hn; omega
    have hn1 : n + 1 < Nat.totient (p - 1) := by rw [primRootPeriod_def] at hn; omega
    simp [f, hn0, hn1]
  rw [Finset.sum_congr rfl hcongr, sum_range_pair_zmod_two f (primRootPeriod p) hT]
  have h0 : 0 < Nat.totient (p - 1) := by
    have := two_le_totient_sub_one_of_five_le hp5; omega
  have hlast : primRootPeriod p < Nat.totient (p - 1) := by
    have := two_le_totient_sub_one_of_five_le hp5
    rw [primRootPeriod_def]; omega
  simp only [f, h0, hlast, ↓reduceDIte]
  have hfin : (⟨primRootPeriod p, hlast⟩ : Fin (Nat.totient (p - 1))) =
      ⟨Nat.totient (p - 1) - 1, by omega⟩ := Fin.ext (primRootPeriod_def p)
  rw [hfin]

/-- For a prime `p ≡ 1 (mod 4)`, negation on `ZMod p` preserves primitive `(p - 1)`-th roots. -/
theorem isPrimitiveRoot_neg_iff_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (x : ZMod p) :
    IsPrimitiveRoot (-x) (p - 1) ↔ IsPrimitiveRoot x (p - 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp5 : 5 ≤ p := by omega
  suffices h : ∀ y : ZMod p, IsPrimitiveRoot y (p - 1) → IsPrimitiveRoot (-y) (p - 1) from
    ⟨fun hneg ↦ neg_neg x ▸ h (-x) hneg, h x⟩
  intro y hy
  have hsq : (y ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega]
    exact hy.pow_eq_one
  have half_eq_neg_one : y ^ ((p - 1) / 2) = -1 := by
    rcases sq_eq_one_iff.mp hsq with h1 | hneg1
    · exfalso
      have hle := Nat.le_of_dvd (by omega) (hy.dvd_of_pow_eq_one ((p - 1) / 2) h1)
      omega
    · exact hneg1
  have hpow_neg : y ^ ((p + 1) / 2) = -y := by
    rw [show (p + 1) / 2 = (p - 1) / 2 + 1 by omega, pow_succ, half_eq_neg_one, neg_one_mul]
  have hcop : Nat.Coprime ((p + 1) / 2) (p - 1) := by
    set q := p / 4
    rw [show (p + 1) / 2 = 2 * q + 1 by omega, show p - 1 = 2 * (2 * q) by omega]
    exact Nat.Coprime.mul_right (Nat.coprime_two_right.mpr ⟨q, rfl⟩)
      (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (2 * q)))
  rw [← hpow_neg]
  exact hy.pow_of_coprime ((p + 1) / 2) hcop

/-- For a prime `p ≡ 1 (mod 4)`, the sum of the smallest and largest primitive roots modulo `p`
equals `p`. -/
theorem first_add_last_orderedPrimRoot_eq_of_mod_four_eq_one {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) :
    orderedPrimRoot p
        ⟨0, by
          have hp2 := (Fact.out : p.Prime).two_le
          exact Nat.totient_pos.mpr (by omega)⟩ +
      orderedPrimRoot p
        ⟨Nat.totient (p - 1) - 1, by
          have hp2 := (Fact.out : p.Prime).two_le
          have hpos : 0 < Nat.totient (p - 1) := Nat.totient_pos.mpr (by omega)
          omega⟩ = p := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp5 : 5 ≤ p := by omega
  have htot : 2 ≤ Nat.totient (p - 1) := two_le_totient_sub_one_of_five_le hp5
  set i₀ : Fin (Nat.totient (p - 1)) := ⟨0, by omega⟩
  set i₁ : Fin (Nat.totient (p - 1)) := ⟨Nat.totient (p - 1) - 1, by omega⟩
  set g₀ := orderedPrimRoot p i₀
  set g₁ := orderedPrimRoot p i₁
  have hsub_mem : ∀ g ∈ primRootVals p, p - g ∈ primRootVals p := by
    intro g hg
    have hg_pos := pos_of_mem_primRootVals hg
    rw [mem_primRootVals_iff] at hg ⊢
    rcases hg with ⟨hgp, hprim⟩
    refine ⟨by omega, ?_⟩
    have hcast : ((p - g : ℕ) : ZMod p) = -(g : ZMod p) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    rw [hcast]
    exact (isPrimitiveRoot_neg_iff_of_mod_four_eq_one hp4 (g : ZMod p)).mpr hprim
  obtain ⟨j₁, hj₁⟩ := mem_primRootVals_iff_exists_orderedPrimRoot.mp
    (hsub_mem g₀ (orderedPrimRoot_mem_primRootVals p i₀))
  have hle₁ : p - g₀ ≤ g₁ := by
    rw [← hj₁]
    exact (orderedPrimRoot p).monotone (Fin.le_def.mpr (by simp [i₁]; omega))
  obtain ⟨j₀, hj₀⟩ := mem_primRootVals_iff_exists_orderedPrimRoot.mp
    (hsub_mem g₁ (orderedPrimRoot_mem_primRootVals p i₁))
  have hle₀ : g₀ ≤ p - g₁ := by
    rw [← hj₀]
    exact (orderedPrimRoot p).monotone (Fin.le_def.mpr (by simp [i₀]))
  have hg₀_lt : g₀ < p := orderedPrimRoot_lt p i₀
  have hg₁_lt : g₁ < p := orderedPrimRoot_lt p i₁
  change g₀ + g₁ = p
  omega

/-- For any prime `p ≡ 1 (mod 4)`, the sum of `primRootDiffSeq p` over one full period in
`ZMod 2` equals `1`. -/
theorem sum_primRootDiffSeq_eq_one_of_mod_four_eq_one {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) :
    ∑ n ∈ Finset.range (primRootPeriod p), primRootDiffSeq p n = 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp5 : 5 ≤ p := by omega
  rw [sum_primRootDiffSeq_eq_first_add_last hp5,
    first_add_last_orderedPrimRoot_eq_of_mod_four_eq_one hp4]
  have hp_mod2 : p % 2 = 1 := by omega
  rw [← ZMod.natCast_mod p 2, hp_mod2, Nat.cast_one]

scoped instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

scoped instance instFactPrimeNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩

private lemma isPrimitiveRoot_of_pow_and_forall_lt {p : ℕ} [Fact p.Prime] {g : ZMod p}
    (hp2 : 2 ≤ p) (h1 : g ^ (p - 1) = 1)
    (hlt : ∀ l : Fin (p - 1), 0 < l.1 → g ^ l.1 ≠ 1) :
    IsPrimitiveRoot g (p - 1) :=
  IsPrimitiveRoot.mk_of_lt g (by omega) h1 fun l hl0 hlp ↦ hlt ⟨l, hlp⟩ hl0

private lemma orderedPrimRoot_zero_eq_two {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (h2 : 2 ∈ primRootVals p)
    (h0 : 0 < Nat.totient (p - 1)) :
    orderedPrimRoot p ⟨0, h0⟩ = 2 := by
  have hge : 2 ≤ orderedPrimRoot p ⟨0, h0⟩ := one_lt_orderedPrimRoot hp5 ⟨0, h0⟩
  obtain ⟨j, hj⟩ := mem_primRootVals_iff_exists_orderedPrimRoot.mp h2
  have hle : orderedPrimRoot p ⟨0, h0⟩ ≤ 2 := by
    rw [← hj]
    exact (orderedPrimRoot p).monotone (Fin.le_def.mpr (by simp))
  omega

private lemma orderedPrimRoot_last_eq {p : ℕ} [Fact p.Prime] {g : ℕ} (hg : g ∈ primRootVals p)
    (hmax : ∀ x ∈ primRootVals p, x ≤ g)
    (hlast : Nat.totient (p - 1) - 1 < Nat.totient (p - 1)) :
    orderedPrimRoot p ⟨Nat.totient (p - 1) - 1, hlast⟩ = g := by
  obtain ⟨j, hj⟩ := mem_primRootVals_iff_exists_orderedPrimRoot.mp hg
  have hge : g ≤ orderedPrimRoot p ⟨Nat.totient (p - 1) - 1, hlast⟩ := by
    rw [← hj]
    exact (orderedPrimRoot p).monotone (Fin.le_def.mpr (by dsimp only; have := j.2; omega))
  have hle := hmax _ (orderedPrimRoot_mem_primRootVals p ⟨Nat.totient (p - 1) - 1, hlast⟩)
  omega

/-- For `p = 11 ≡ 3 (mod 4)`, the period sum of `primRootDiffSeq 11` equals `0` in `ZMod 2`. -/
theorem sum_primRootDiffSeq_eleven :
    ∑ n ∈ Finset.range (primRootPeriod 11), primRootDiffSeq 11 n = 0 := by
  rw [sum_primRootDiffSeq_eq_first_add_last (by decide)]
  have h2 : 2 ∈ primRootVals 11 := mem_primRootVals_iff.mpr
    ⟨by decide, isPrimitiveRoot_of_pow_and_forall_lt (by decide) (by decide) (by decide)⟩
  have h8 : 8 ∈ primRootVals 11 := mem_primRootVals_iff.mpr
    ⟨by decide, isPrimitiveRoot_of_pow_and_forall_lt (by decide) (by decide) (by decide)⟩
  have hmax : ∀ x ∈ primRootVals 11, x ≤ 8 := by
    intro x hx
    have hlt : x < 10 := lt_sub_one_of_mem_primRootVals (by decide) hx
    by_contra! hgt
    have hx9 : x = 9 := by omega
    subst hx9
    have hdvd := (mem_primRootVals_iff.mp hx).2.dvd_of_pow_eq_one 5 (by decide)
    omega
  rw [orderedPrimRoot_zero_eq_two (by decide) h2, orderedPrimRoot_last_eq h8 hmax]
  decide

/-- For `p = 19 ≡ 3 (mod 4)`, the period sum of `primRootDiffSeq 19` equals `1` in `ZMod 2`. -/
theorem sum_primRootDiffSeq_nineteen :
    ∑ n ∈ Finset.range (primRootPeriod 19), primRootDiffSeq 19 n = 1 := by
  rw [sum_primRootDiffSeq_eq_first_add_last (by decide)]
  have h2 : 2 ∈ primRootVals 19 := mem_primRootVals_iff.mpr
    ⟨by decide, isPrimitiveRoot_of_pow_and_forall_lt (by decide) (by decide) (by decide)⟩
  have h15 : 15 ∈ primRootVals 19 := mem_primRootVals_iff.mpr
    ⟨by decide, isPrimitiveRoot_of_pow_and_forall_lt (by decide) (by decide) (by decide)⟩
  have hmax : ∀ x ∈ primRootVals 19, x ≤ 15 := by
    intro x hx
    have hlt : x < 18 := lt_sub_one_of_mem_primRootVals (by decide) hx
    by_contra! hgt
    rcases (by omega : x = 16 ∨ x = 17) with rfl | rfl
    · have hdvd := (mem_primRootVals_iff.mp hx).2.dvd_of_pow_eq_one 9 (by decide)
      omega
    · have hdvd := (mem_primRootVals_iff.mp hx).2.dvd_of_pow_eq_one 9 (by decide)
      omega
  rw [orderedPrimRoot_zero_eq_two (by decide) h2, orderedPrimRoot_last_eq h15 hmax]
  decide

end Papers.arxiv_2105_08003
