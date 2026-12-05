module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "$\mu$-norm of an
   operator", arXiv:2112.15073, https://arxiv.org/abs/2112.15073, DOI:
   https://doi.org/10.1134/S008154382005020X. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.LiminfLimsup

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Technical Lemmas on Integer Intervals and `ρ(λ)`

This module formalizes integer intervals and the asymptotic quadratic mean functional `ρ(λ)`
from Section 9.2 (and Section 6.1) of the paper:

* `Papers.«arxiv-2112.15073».IntInterval`: nonempty integer intervals `[lo, hi] ∩ ℤ`.
* `Papers.«arxiv-2112.15073».IntInterval.atCardTop`: the filter `#I → ∞`.
* `Papers.«arxiv-2112.15073».rhoInterval`: `ρ_I(λ) = (#I)⁻¹ ∑ k ∈ I, ‖λ_k‖²`.
* `Papers.«arxiv-2112.15073».rho`: `ρ(λ) = limsup_{#I → ∞} ρ_I(λ)`.
* Lemma `lem:C<J<2C`: finding an interval `J` of controlled length `C ≤ #J ≤ 2C + 1` with
  `ρ_J(λ) > ρ(λ) - β`.
* Lemma `lem:rhoJ0`: lower bound on `ρ_{J₀}(λ)` for inner subintervals `J₀` obtained after
  removing boundary intervals of length `M'`.

All statements and proofs hold under standard Lean axioms.

## Source correspondence

* Section 6.1 (f), equation `(\ref{rho})`.
* Section 9.2, Lemmas `lem:C<J<2C` and `lem:rhoJ0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_15073

open Filter

/-- A nonempty finite integer interval `[lo, hi] ∩ ℤ`. -/
@[ext]
structure IntInterval where
  /-- Left endpoint of the integer interval. -/
  lo : ℤ
  /-- Right endpoint of the integer interval. -/
  hi : ℤ
  /-- Nonemptiness condition `lo ≤ hi`. -/
  hle : lo ≤ hi
  deriving DecidableEq

namespace IntInterval

/-- The underlying finite set `Finset.Icc lo hi` of integers. -/
def toFinset (I : IntInterval) : Finset ℤ :=
  Finset.Icc I.lo I.hi

theorem toFinset_def (I : IntInterval) : I.toFinset = Finset.Icc I.lo I.hi := by
  rw [toFinset]

/-- Number of integers `#I` in the interval. -/
def card (I : IntInterval) : ℕ :=
  (I.hi - I.lo + 1).toNat

theorem card_def (I : IntInterval) : I.card = (I.hi - I.lo + 1).toNat := by
  rw [card]

@[simp]
theorem toFinset_card (I : IntInterval) : I.toFinset.card = I.card := by
  rw [toFinset_def, card_def, Int.card_Icc]
  ring_nf

@[simp]
theorem card_pos (I : IntInterval) : 0 < I.card := by
  rw [card_def]
  have h : 0 < I.hi - I.lo + 1 := by linarith [I.hle]
  exact Int.lt_toNat.mpr h

@[simp]
theorem card_ne_zero (I : IntInterval) : I.card ≠ 0 :=
  I.card_pos.ne'

theorem mem_toFinset_iff (I : IntInterval) (k : ℤ) :
    k ∈ I.toFinset ↔ I.lo ≤ k ∧ k ≤ I.hi := by
  rw [toFinset_def, Finset.mem_Icc]

/-- Subinterval relation `I ⊆ J`. -/
def Subset (I J : IntInterval) : Prop :=
  J.lo ≤ I.lo ∧ I.hi ≤ J.hi

theorem subset_def (I J : IntInterval) : I.Subset J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := by
  rw [Subset]

theorem subset_iff_toFinset (I J : IntInterval) :
    I.Subset J ↔ I.toFinset ⊆ J.toFinset := by
  rw [subset_def]
  constructor
  · intro h k hk
    rw [mem_toFinset_iff] at hk ⊢
    exact ⟨h.1.trans hk.1, hk.2.trans h.2⟩
  · intro h
    have hlo : I.lo ∈ J.toFinset := h ((mem_toFinset_iff I I.lo).2 ⟨le_rfl, I.hle⟩)
    have hhi : I.hi ∈ J.toFinset := h ((mem_toFinset_iff I I.hi).2 ⟨I.hle, le_rfl⟩)
    rw [mem_toFinset_iff] at hlo hhi
    exact ⟨hlo.1, hhi.2⟩

theorem card_le_of_subset {I J : IntInterval} (h : I.Subset J) : I.card ≤ J.card := by
  rw [← toFinset_card, ← toFinset_card]
  exact Finset.card_le_card ((subset_iff_toFinset I J).1 h)

/-- Left subinterval `[I.lo, m]` for `I.lo ≤ m`. -/
def leftPrefix (I : IntInterval) (m : ℤ) (hlo : I.lo ≤ m) : IntInterval :=
  ⟨I.lo, m, hlo⟩

theorem leftPrefix_subset (I : IntInterval) (m : ℤ) (hlo : I.lo ≤ m) (hhi : m ≤ I.hi) :
    (I.leftPrefix m hlo).Subset I := by
  rw [leftPrefix, subset_def]
  exact ⟨le_rfl, hhi⟩

/-- Right subinterval `[m + 1, I.hi]` for `m + 1 ≤ I.hi`. -/
def rightSuffix (I : IntInterval) (m : ℤ) (hhi : m + 1 ≤ I.hi) : IntInterval :=
  ⟨m + 1, I.hi, hhi⟩

theorem rightSuffix_subset (I : IntInterval) (m : ℤ) (hlo : I.lo ≤ m + 1) (hhi : m + 1 ≤ I.hi) :
    (I.rightSuffix m hhi).Subset I := by
  rw [rightSuffix, subset_def]
  exact ⟨hlo, le_rfl⟩

/-- Translation `I + s` of an integer interval. -/
def shift (I : IntInterval) (s : ℤ) : IntInterval :=
  ⟨I.lo + s, I.hi + s, by linarith [I.hle]⟩

@[simp]
theorem shift_lo (I : IntInterval) (s : ℤ) : (I.shift s).lo = I.lo + s := by
  rw [shift]

@[simp]
theorem shift_hi (I : IntInterval) (s : ℤ) : (I.shift s).hi = I.hi + s := by
  rw [shift]

@[simp]
theorem shift_card (I : IntInterval) (s : ℤ) : (I.shift s).card = I.card := by
  simp [card_def]

@[simp]
theorem mem_shift_toFinset (I : IntInterval) (s k : ℤ) :
    k ∈ (I.shift s).toFinset ↔ k - s ∈ I.toFinset := by
  simp only [mem_toFinset_iff, shift_lo, shift_hi]
  omega

/-- Symmetric interval `[-B, B]`. -/
def symm (B : ℕ) : IntInterval :=
  ⟨-(B : ℤ), B, by omega⟩

@[simp]
theorem symm_lo (B : ℕ) : (symm B).lo = -(B : ℤ) := by
  rw [symm]

@[simp]
theorem symm_hi (B : ℕ) : (symm B).hi = B := by
  rw [symm]

@[simp]
theorem symm_card (B : ℕ) : (symm B).card = 2 * B + 1 := by
  simp only [card_def, symm_lo, symm_hi]
  omega

/-- Filter `#I → ∞` on integer intervals. -/
def atCardTop : Filter IntInterval :=
  comap card atTop

theorem atCardTop_def : atCardTop = comap card atTop := by
  rw [atCardTop]

instance instNeBotAtCardTop : atCardTop.NeBot := by
  rw [atCardTop_def, comap_neBot_iff]
  intro s hs
  rw [mem_atTop_sets] at hs
  obtain ⟨n, hn⟩ := hs
  refine ⟨⟨0, n, by positivity⟩, hn _ ?_⟩
  simp only [card_def, sub_zero]
  omega

theorem eventually_atCardTop_iff {p : IntInterval → Prop} :
    (∀ᶠ I in atCardTop, p I) ↔ ∃ N : ℕ, ∀ I : IntInterval, N ≤ I.card → p I := by
  rw [atCardTop_def, eventually_comap, eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun I hI ↦ hN I.card hI I rfl⟩
  · rintro ⟨N, hN⟩
    exact ⟨N, fun _ hb I hIb ↦ hN I (hIb ▸ hb)⟩

end IntInterval

section Rho

variable {E : Type*} [NormedAddCommGroup E]

/-- Quadratic mean `ρ_I(λ) = (#I)⁻¹ ∑ k ∈ I, ‖λ_k‖²` over an integer interval `I`. -/
def rhoInterval (lam : ℤ → E) (I : IntInterval) : ℝ :=
  (I.card : ℝ)⁻¹ * ∑ k ∈ I.toFinset, ‖lam k‖ ^ 2

theorem rhoInterval_def (lam : ℤ → E) (I : IntInterval) :
    rhoInterval lam I = (I.card : ℝ)⁻¹ * ∑ k ∈ I.toFinset, ‖lam k‖ ^ 2 := by
  rw [rhoInterval]

theorem rhoInterval_nonneg (lam : ℤ → E) (I : IntInterval) :
    0 ≤ rhoInterval lam I := by
  rw [rhoInterval_def]
  positivity

theorem rhoInterval_le_of_norm_le {lam : ℤ → E} {C : ℝ} (hC : ∀ k, ‖lam k‖ ≤ C)
    (hC0 : 0 ≤ C) (I : IntInterval) :
    rhoInterval lam I ≤ C ^ 2 := by
  rw [rhoInterval_def]
  have hsum : ∑ k ∈ I.toFinset, ‖lam k‖ ^ 2 ≤ (I.card : ℝ) * C ^ 2 := by
    calc
      ∑ k ∈ I.toFinset, ‖lam k‖ ^ 2 ≤ ∑ _k ∈ I.toFinset, C ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk := hC k
        nlinarith [norm_nonneg (lam k)]
      _ = (I.card : ℝ) * C ^ 2 := by simp
  have hpos : (0 : ℝ) < I.card := Nat.cast_pos.mpr I.card_pos
  calc
    (I.card : ℝ)⁻¹ * ∑ k ∈ I.toFinset, ‖lam k‖ ^ 2 ≤ (I.card : ℝ)⁻¹ * ((I.card : ℝ) * C ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = C ^ 2 := by field_simp

/-- Asymptotic maximal quadratic mean `ρ(λ) = limsup_{#I → ∞} ρ_I(λ)`. -/
def rho (lam : ℤ → E) : ℝ :=
  limsup (rhoInterval lam) IntInterval.atCardTop

theorem rho_def (lam : ℤ → E) :
    rho lam = limsup (rhoInterval lam) IntInterval.atCardTop := by
  rw [rho]

theorem rho_bddAbove_of_norm_le {lam : ℤ → E} {C : ℝ} (hC : ∀ k, ‖lam k‖ ≤ C) :
    IsBoundedUnder (· ≤ ·) IntInterval.atCardTop (rhoInterval lam) := by
  refine ⟨max C 0 ^ 2, eventually_map.2 ?_⟩
  rw [IntInterval.eventually_atCardTop_iff]
  exact ⟨0, fun I _ ↦ rhoInterval_le_of_norm_le (fun k ↦ (hC k).trans (le_max_left C 0))
    (le_max_right C 0) I⟩

theorem rho_bddBelow (lam : ℤ → E) :
    IsCoboundedUnder (· ≤ ·) IntInterval.atCardTop (rhoInterval lam) :=
  ⟨0, fun _ h ↦ by
    obtain ⟨I, hI⟩ := (eventually_map.1 h).exists
    exact (rhoInterval_nonneg lam I).trans hI⟩

theorem rho_nonneg {lam : ℤ → E} {C : ℝ} (hC : ∀ k, ‖lam k‖ ≤ C) :
    0 ≤ rho lam := by
  rw [rho_def]
  exact le_limsup_of_frequently_le (Eventually.frequently
    (Eventually.of_forall (rhoInterval_nonneg lam))) (rho_bddAbove_of_norm_le hC)

theorem rho_le_of_norm_le {lam : ℤ → E} {C : ℝ} (hC : ∀ k, ‖lam k‖ ≤ C) (hC0 : 0 ≤ C) :
    rho lam ≤ C ^ 2 := by
  rw [rho_def]
  exact limsup_le_of_le (rho_bddBelow lam)
    (Eventually.of_forall fun I ↦ rhoInterval_le_of_norm_le hC hC0 I)

theorem eventually_rhoInterval_le {lam : ℤ → E} {C : ℝ} (hC : ∀ k, ‖lam k‖ ≤ C)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ M' : ℕ, ∀ I : IntInterval, M' ≤ I.card → rhoInterval lam I ≤ rho lam + σ := by
  have hlt : limsup (rhoInterval lam) IntInterval.atCardTop < rho lam + σ := by
    rw [← rho_def]; linarith
  have hev := eventually_lt_of_limsup_lt hlt (rho_bddAbove_of_norm_le hC)
  rw [IntInterval.eventually_atCardTop_iff] at hev
  obtain ⟨M', hM'⟩ := hev
  exact ⟨M', fun I hI ↦ (hM' I hI).le⟩

theorem frequently_lt_rhoInterval {lam : ℤ → E} (hC : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C)
    {β : ℝ} (hβ : 0 < β) :
    ∀ N : ℕ, ∃ I : IntInterval, N ≤ I.card ∧ rho lam - β < rhoInterval lam I := by
  rcases hC with ⟨C, hC⟩
  have hlt : rho lam - β < limsup (rhoInterval lam) IntInterval.atCardTop := by
    rw [← rho_def]; linarith
  have hfreq := frequently_lt_of_lt_limsup (rho_bddBelow lam) hlt
  intro N
  have hev : ∀ᶠ I in IntInterval.atCardTop, N ≤ I.card :=
    IntInterval.eventually_atCardTop_iff.2 ⟨N, fun _ h ↦ h⟩
  exact (hfreq.and_eventually hev).exists.imp fun I ⟨h1, h2⟩ ↦ ⟨h2, h1⟩

private lemma split_interval_avg {lam : ℤ → E} {I : IntInterval} (h2 : 2 ≤ I.card) {b : ℝ}
    (hb : b < rhoInterval lam I) :
    ∃ I₁ : IntInterval, I₁.Subset I ∧ I₁.card ≤ (I.card + 1) / 2 ∧
      I.card / 2 ≤ I₁.card ∧ I₁.card < I.card ∧ b < rhoInterval lam I₁ := by
  let k : ℕ := I.card / 2
  have hkpos : 0 < k := Nat.div_pos h2 (by norm_num)
  have hkle : k < I.card := Nat.div_lt_self (by omega) (by norm_num)
  let m : ℤ := I.lo + k - 1
  have hm_lo : I.lo ≤ m := by omega
  have hm_hi : m + 1 ≤ I.hi := by
    have hcard : (I.hi - I.lo + 1).toNat = I.card := (IntInterval.card_def I).symm
    have hle : (I.hi - I.lo + 1) ≥ 0 := by linarith [I.hle]
    omega
  let J₁ : IntInterval := ⟨I.lo, m, hm_lo⟩
  let J₂ : IntInterval := ⟨m + 1, I.hi, hm_hi⟩
  have hsub1 : J₁.Subset I := (IntInterval.subset_def J₁ I).2 ⟨le_rfl, by dsimp [J₁]; omega⟩
  have hsub2 : J₂.Subset I := (IntInterval.subset_def J₂ I).2 ⟨by dsimp [J₂]; omega, le_rfl⟩
  have hc1 : J₁.card = k := by simp [J₁, IntInterval.card_def, m]; omega
  have hc2 : J₂.card = I.card - k := by
    have hI : (I.hi - I.lo + 1).toNat = I.card := (IntInterval.card_def I).symm
    simp only [J₂, IntInterval.card_def, m]
    omega
  have hdisj : Disjoint J₁.toFinset J₂.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [IntInterval.mem_toFinset_iff] at hx1 hx2
    dsimp [J₁, J₂] at hx1 hx2
    omega
  have hunion : J₁.toFinset ∪ J₂.toFinset = I.toFinset := by
    ext x
    simp only [Finset.mem_union, IntInterval.mem_toFinset_iff, J₁, J₂]
    omega
  have hsum : ∑ x ∈ I.toFinset, ‖lam x‖ ^ 2 =
      ∑ x ∈ J₁.toFinset, ‖lam x‖ ^ 2 + ∑ x ∈ J₂.toFinset, ‖lam x‖ ^ 2 := by
    rw [← hunion, Finset.sum_union hdisj]
  have hc_sum : (I.card : ℝ) = (J₁.card : ℝ) + (J₂.card : ℝ) := by
    exact_mod_cast (by omega : I.card = J₁.card + J₂.card)
  by_contra hnot
  push Not at hnot
  have hb1 : rhoInterval lam J₁ ≤ b := by
    by_contra hlt
    push Not at hlt
    exact hlt.not_ge (hnot J₁ hsub1 (by rw [hc1]; omega) (by rw [hc1]) (by rw [hc1]; omega))
  have hb2 : rhoInterval lam J₂ ≤ b := by
    by_contra hlt
    push Not at hlt
    exact hlt.not_ge (hnot J₂ hsub2 (by rw [hc2]; omega) (by rw [hc2]; omega) (by rw [hc2]; omega))
  have h1 : ∑ x ∈ J₁.toFinset, ‖lam x‖ ^ 2 ≤ (J₁.card : ℝ) * b := by
    have hpos : (0 : ℝ) < J₁.card := Nat.cast_pos.mpr J₁.card_pos
    rw [rhoInterval_def] at hb1
    have hmul := mul_le_mul_of_nonneg_left hb1 hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    exact hmul
  have h2' : ∑ x ∈ J₂.toFinset, ‖lam x‖ ^ 2 ≤ (J₂.card : ℝ) * b := by
    have hpos : (0 : ℝ) < J₂.card := Nat.cast_pos.mpr J₂.card_pos
    rw [rhoInterval_def] at hb2
    have hmul := mul_le_mul_of_nonneg_left hb2 hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    exact hmul
  have hI_mul : (I.card : ℝ) * b = (J₁.card : ℝ) * b + (J₂.card : ℝ) * b := by
    rw [hc_sum, add_mul]
  have htot : ∑ x ∈ I.toFinset, ‖lam x‖ ^ 2 ≤ (I.card : ℝ) * b := by linarith
  have hposI : (0 : ℝ) < I.card := Nat.cast_pos.mpr I.card_pos
  rw [rhoInterval_def] at hb
  have hlt : (I.card : ℝ) * b < ∑ x ∈ I.toFinset, ‖lam x‖ ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hb hposI
    rwa [← mul_assoc, mul_inv_cancel₀ hposI.ne', one_mul] at hmul
  linarith

/-- **Lemma `lem:C<J<2C`**: For any `β > 0` and any `C > 1`, there exists an integer interval
`J` with `C ≤ #J ≤ 2C + 1` and `ρ_J(λ) > ρ(λ) - β`. -/
theorem exists_intInterval_card_between {lam : ℤ → E} {B : ℝ} (hB : ∀ k, ‖lam k‖ ≤ B)
    {β C : ℝ} (hβ : 0 < β) (hC : 1 < C) :
    ∃ J : IntInterval, C ≤ (J.card : ℝ) ∧ (J.card : ℝ) ≤ 2 * C + 1 ∧
      rho lam - β < rhoInterval lam J := by
  let N : ℕ := Nat.ceil (2 * C + 1) + 1
  obtain ⟨I₀, hI₀N, hI₀rho⟩ := frequently_lt_rhoInterval ⟨B, hB⟩ hβ N
  have hNgt : 2 * C + 1 < (N : ℝ) := by
    have : 2 * C + 1 ≤ (Nat.ceil (2 * C + 1) : ℝ) := Nat.le_ceil _
    push_cast [N]
    linarith
  have hbase : ∀ n : ℕ, ∀ I : IntInterval, I.card ≤ n →
      C ≤ (I.card : ℝ) → rho lam - β < rhoInterval lam I →
      ∃ J : IntInterval, C ≤ (J.card : ℝ) ∧ (J.card : ℝ) ≤ 2 * C + 1 ∧
        rho lam - β < rhoInterval lam J := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro I hIn hIC hIrho
      by_cases hle : (I.card : ℝ) ≤ 2 * C + 1
      · exact ⟨I, hIC, hle, hIrho⟩
      · have hgt : 2 * C + 1 < (I.card : ℝ) := not_le.mp hle
        have h2 : 2 ≤ I.card := by
          have h3 : (2 : ℝ) < (I.card : ℝ) := by linarith
          exact_mod_cast h3.le
        obtain ⟨I₁, -, -, hhalf, hlt_card, hI₁rho⟩ := split_interval_avg h2 hIrho
        have hI₁C : C ≤ (I₁.card : ℝ) := by
          have hdiv : (I.card : ℝ) - 1 ≤ 2 * ((I.card / 2 : ℕ) : ℝ) := by
            have hmod : (I.card : ℝ) ≤ 2 * ((I.card / 2 : ℕ) : ℝ) + 1 := by
              exact_mod_cast (by omega : I.card ≤ 2 * (I.card / 2) + 1)
            linarith
          have hI₁real : ((I.card / 2 : ℕ) : ℝ) ≤ (I₁.card : ℝ) := Nat.cast_le.2 hhalf
          linarith
        exact ih I₁.card (hlt_card.trans_le hIn) I₁ le_rfl hI₁C hI₁rho
  exact hbase I₀.card I₀ le_rfl (by linarith [show (N : ℝ) ≤ (I₀.card : ℝ) from Nat.cast_le.2 hI₀N])
    hI₀rho

/-- **Lemma `lem:rhoJ0`**: Trimming `M'` elements from both ends of `J̃` gives an inner
subinterval `J` such that any subinterval `J₀ ⊆ J` satisfies
`ρ(λ) - ρ_{J₀}(λ) ≤ (σ̃ + σ) * (#J̃ / #J₀) - σ`. -/
theorem rho_sub_rhoInterval_subset_le {lam : ℤ → E} {M' : ℕ} {σ σtilde : ℝ}
    (hM' : ∀ I : IntInterval, M' ≤ I.card → rhoInterval lam I ≤ rho lam + σ)
    {Jtilde J₀ : IntInterval}
    (hJtilde_rho : rho lam - σtilde ≤ rhoInterval lam Jtilde)
    (hleft : Jtilde.lo + M' ≤ J₀.lo) (hright : J₀.hi + M' ≤ Jtilde.hi) :
    rho lam - rhoInterval lam J₀ ≤
      (σtilde + σ) * ((Jtilde.card : ℝ) / (J₀.card : ℝ)) - σ := by
  have hM'_pos_or_zero : M' = 0 ∨ 0 < M' := Nat.eq_zero_or_pos M'
  have hJ₀_sub : J₀.Subset Jtilde := (IntInterval.subset_def J₀ Jtilde).2 ⟨by omega, by omega⟩
  have hJ₀_le : J₀.card ≤ Jtilde.card := IntInterval.card_le_of_subset hJ₀_sub
  rcases hM'_pos_or_zero with rfl | hM'pos
  · have hcpos : (0 : ℝ) < J₀.card := Nat.cast_pos.2 J₀.card_pos
    have hM0 : ∀ I : IntInterval, rhoInterval lam I ≤ rho lam + σ := fun I ↦
      hM' I (Nat.zero_le _)
    have hrem : (Jtilde.card : ℝ) - J₀.card ≥ 0 := by
      have : (J₀.card : ℝ) ≤ Jtilde.card := Nat.cast_le.2 hJ₀_le
      linarith
    have hsum_all : ∑ k ∈ Jtilde.toFinset, ‖lam k‖ ^ 2 =
        ∑ k ∈ J₀.toFinset, ‖lam k‖ ^ 2 +
        ∑ k ∈ Jtilde.toFinset \ J₀.toFinset, ‖lam k‖ ^ 2 := by
      rw [← Finset.sum_sdiff ((IntInterval.subset_iff_toFinset _ _).1 hJ₀_sub)]
      ring
    have hsplit_sdiff : ∑ k ∈ Jtilde.toFinset \ J₀.toFinset, ‖lam k‖ ^ 2 ≤
        ((Jtilde.card : ℝ) - J₀.card) * (rho lam + σ) := by
      have hpart : Jtilde.toFinset \ J₀.toFinset =
          Finset.Icc Jtilde.lo (J₀.lo - 1) ∪ Finset.Icc (J₀.hi + 1) Jtilde.hi := by
        ext k
        simp only [Finset.mem_sdiff, IntInterval.mem_toFinset_iff, Finset.mem_union,
          Finset.mem_Icc]
        have := J₀.hle
        omega
      have hdisj : Disjoint (Finset.Icc Jtilde.lo (J₀.lo - 1))
          (Finset.Icc (J₀.hi + 1) Jtilde.hi) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Icc] at hk1 hk2
        have := J₀.hle
        omega
      rw [hpart, Finset.sum_union hdisj]
      have hL : ∑ k ∈ Finset.Icc Jtilde.lo (J₀.lo - 1), ‖lam k‖ ^ 2 ≤
          ((Finset.Icc Jtilde.lo (J₀.lo - 1)).card : ℝ) * (rho lam + σ) := by
        by_cases hne : Jtilde.lo ≤ J₀.lo - 1
        · let L : IntInterval := ⟨Jtilde.lo, J₀.lo - 1, hne⟩
          have hLle := hM0 L
          rw [rhoInterval_def] at hLle
          have hcL : (0 : ℝ) < L.card := Nat.cast_pos.2 L.card_pos
          have hL' : ∑ k ∈ L.toFinset, ‖lam k‖ ^ 2 ≤ (L.card : ℝ) * (rho lam + σ) := by
            have hmul := mul_le_mul_of_nonneg_left hLle hcL.le
            rwa [← mul_assoc, mul_inv_cancel₀ hcL.ne', one_mul] at hmul
          have hLset : L.toFinset = Finset.Icc Jtilde.lo (J₀.lo - 1) := L.toFinset_def
          have hLcard : L.card = (Finset.Icc Jtilde.lo (J₀.lo - 1)).card := by
            rw [← hLset, L.toFinset_card]
          rwa [hLset, hLcard] at hL'
        · have hemp : Finset.Icc Jtilde.lo (J₀.lo - 1) = ∅ := Finset.Icc_eq_empty hne
          simp [hemp]
      have hR : ∑ k ∈ Finset.Icc (J₀.hi + 1) Jtilde.hi, ‖lam k‖ ^ 2 ≤
          ((Finset.Icc (J₀.hi + 1) Jtilde.hi).card : ℝ) * (rho lam + σ) := by
        by_cases hne : J₀.hi + 1 ≤ Jtilde.hi
        · let R : IntInterval := ⟨J₀.hi + 1, Jtilde.hi, hne⟩
          have hRle := hM0 R
          rw [rhoInterval_def] at hRle
          have hcR : (0 : ℝ) < R.card := Nat.cast_pos.2 R.card_pos
          have hR' : ∑ k ∈ R.toFinset, ‖lam k‖ ^ 2 ≤ (R.card : ℝ) * (rho lam + σ) := by
            have hmul := mul_le_mul_of_nonneg_left hRle hcR.le
            rwa [← mul_assoc, mul_inv_cancel₀ hcR.ne', one_mul] at hmul
          have hRset : R.toFinset = Finset.Icc (J₀.hi + 1) Jtilde.hi := R.toFinset_def
          have hRcard : R.card = (Finset.Icc (J₀.hi + 1) Jtilde.hi).card := by
            rw [← hRset, R.toFinset_card]
          rwa [hRset, hRcard] at hR'
        · have hemp : Finset.Icc (J₀.hi + 1) Jtilde.hi = ∅ := Finset.Icc_eq_empty hne
          simp [hemp]
      have hcard_eq : (Finset.Icc Jtilde.lo (J₀.lo - 1)).card +
          (Finset.Icc (J₀.hi + 1) Jtilde.hi).card = Jtilde.card - J₀.card := by
        rw [← Finset.card_union_of_disjoint hdisj, ← hpart,
          Finset.card_sdiff_of_subset ((IntInterval.subset_iff_toFinset _ _).1 hJ₀_sub),
          IntInterval.toFinset_card, IntInterval.toFinset_card]
      have hcast : ((Finset.Icc Jtilde.lo (J₀.lo - 1)).card : ℝ) +
          ((Finset.Icc (J₀.hi + 1) Jtilde.hi).card : ℝ) = (Jtilde.card : ℝ) - (J₀.card : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) hcard_eq
        rw [Nat.cast_add, Nat.cast_sub hJ₀_le] at this
        exact this
      calc
        ∑ k ∈ Finset.Icc Jtilde.lo (J₀.lo - 1), ‖lam k‖ ^ 2 +
            ∑ k ∈ Finset.Icc (J₀.hi + 1) Jtilde.hi, ‖lam k‖ ^ 2
            ≤ ((Finset.Icc Jtilde.lo (J₀.lo - 1)).card : ℝ) * (rho lam + σ) +
              ((Finset.Icc (J₀.hi + 1) Jtilde.hi).card : ℝ) * (rho lam + σ) := add_le_add hL hR
        _ = (((Finset.Icc Jtilde.lo (J₀.lo - 1)).card : ℝ) +
              ((Finset.Icc (J₀.hi + 1) Jtilde.hi).card : ℝ)) * (rho lam + σ) :=
            (add_mul _ _ _).symm
        _ = ((Jtilde.card : ℝ) - (J₀.card : ℝ)) * (rho lam + σ) := by rw [hcast]
    have hJt_pos : (0 : ℝ) < Jtilde.card := Nat.cast_pos.2 Jtilde.card_pos
    rw [rhoInterval_def] at hJtilde_rho
    have hlow : (Jtilde.card : ℝ) * (rho lam - σtilde) ≤ ∑ k ∈ Jtilde.toFinset, ‖lam k‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hJtilde_rho hJt_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hJt_pos.ne', one_mul] at hmul
    have hJ₀_sum : (Jtilde.card : ℝ) * (rho lam - σtilde) -
        ((Jtilde.card : ℝ) - J₀.card) * (rho lam + σ) ≤ ∑ k ∈ J₀.toFinset, ‖lam k‖ ^ 2 := by
      linarith
    have hdist : (Jtilde.card : ℝ) * (rho lam - σtilde) -
        ((Jtilde.card : ℝ) - J₀.card) * (rho lam + σ) =
        (J₀.card : ℝ) * rho lam - (Jtilde.card : ℝ) * σtilde -
        ((Jtilde.card : ℝ) - J₀.card) * σ := by ring
    have hJ₀_norm : (J₀.card : ℝ) * rho lam - (Jtilde.card : ℝ) * σtilde -
        ((Jtilde.card : ℝ) - J₀.card) * σ ≤ (J₀.card : ℝ) * rhoInterval lam J₀ := by
      rw [rhoInterval_def]
      have : (J₀.card : ℝ) * ((J₀.card : ℝ)⁻¹ * ∑ k ∈ J₀.toFinset, ‖lam k‖ ^ 2) =
          ∑ k ∈ J₀.toFinset, ‖lam k‖ ^ 2 := by field_simp
      linarith
    have hmul : (J₀.card : ℝ) * (rho lam - rhoInterval lam J₀) ≤
        (σtilde + σ) * (Jtilde.card : ℝ) - σ * (J₀.card : ℝ) := by linarith
    calc
      rho lam - rhoInterval lam J₀
          ≤ ((σtilde + σ) * (Jtilde.card : ℝ) - σ * (J₀.card : ℝ)) / (J₀.card : ℝ) := by
            rw [le_div_iff₀ hcpos]; linarith
      _ = (σtilde + σ) * ((Jtilde.card : ℝ) / (J₀.card : ℝ)) - σ := by field_simp
  · have hLl : Jtilde.lo ≤ J₀.lo - 1 := by omega
    have hRr : J₀.hi + 1 ≤ Jtilde.hi := by omega
    let L : IntInterval := ⟨Jtilde.lo, J₀.lo - 1, hLl⟩
    let R : IntInterval := ⟨J₀.hi + 1, Jtilde.hi, hRr⟩
    have hLc : M' ≤ L.card := by
      simp only [L, IntInterval.card_def]
      omega
    have hRc : M' ≤ R.card := by
      simp only [R, IntInterval.card_def]
      omega
    have hLle := hM' L hLc
    have hRle := hM' R hRc
    have hcL : (0 : ℝ) < L.card := Nat.cast_pos.2 L.card_pos
    have hcR : (0 : ℝ) < R.card := Nat.cast_pos.2 R.card_pos
    rw [rhoInterval_def] at hLle hRle
    have hLs : ∑ k ∈ L.toFinset, ‖lam k‖ ^ 2 ≤ (L.card : ℝ) * (rho lam + σ) := by
      have hmul := mul_le_mul_of_nonneg_left hLle hcL.le
      rwa [← mul_assoc, mul_inv_cancel₀ hcL.ne', one_mul] at hmul
    have hRs : ∑ k ∈ R.toFinset, ‖lam k‖ ^ 2 ≤ (R.card : ℝ) * (rho lam + σ) := by
      have hmul := mul_le_mul_of_nonneg_left hRle hcR.le
      rwa [← mul_assoc, mul_inv_cancel₀ hcR.ne', one_mul] at hmul
    have hdisj1 : Disjoint L.toFinset J₀.toFinset := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      rw [IntInterval.mem_toFinset_iff] at hk1 hk2
      dsimp [L] at hk1
      omega
    have hdisj2 : Disjoint (L.toFinset ∪ J₀.toFinset) R.toFinset := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_union, IntInterval.mem_toFinset_iff] at hk1 hk2
      dsimp [L, R] at hk1 hk2
      rcases hk1 with hk1 | hk1 <;> [have := J₀.hle; skip] <;> omega
    have hunion : (L.toFinset ∪ J₀.toFinset) ∪ R.toFinset = Jtilde.toFinset := by
      ext k
      simp only [Finset.mem_union, IntInterval.mem_toFinset_iff, L, R]
      have := J₀.hle
      omega
    have hsum : ∑ k ∈ Jtilde.toFinset, ‖lam k‖ ^ 2 =
        ∑ k ∈ L.toFinset, ‖lam k‖ ^ 2 + ∑ k ∈ J₀.toFinset, ‖lam k‖ ^ 2 +
          ∑ k ∈ R.toFinset, ‖lam k‖ ^ 2 := by
      rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hcard_eq : (Jtilde.card : ℝ) = (L.card : ℝ) + (J₀.card : ℝ) + (R.card : ℝ) := by
      have : Jtilde.card = L.card + J₀.card + R.card := by
        rw [← IntInterval.toFinset_card, ← IntInterval.toFinset_card,
          ← IntInterval.toFinset_card, ← IntInterval.toFinset_card,
          ← hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
      exact_mod_cast this
    have hJt_pos : (0 : ℝ) < Jtilde.card := Nat.cast_pos.2 Jtilde.card_pos
    have hcpos : (0 : ℝ) < J₀.card := Nat.cast_pos.2 J₀.card_pos
    rw [rhoInterval_def] at hJtilde_rho
    have hlow : (Jtilde.card : ℝ) * (rho lam - σtilde) ≤ ∑ k ∈ Jtilde.toFinset, ‖lam k‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hJtilde_rho hJt_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hJt_pos.ne', one_mul] at hmul
    have hLR_eq : ((L.card : ℝ) + (R.card : ℝ)) = (Jtilde.card : ℝ) - (J₀.card : ℝ) := by
      linarith
    have hLR_sum : ∑ k ∈ L.toFinset, ‖lam k‖ ^ 2 + ∑ k ∈ R.toFinset, ‖lam k‖ ^ 2 ≤
        ((Jtilde.card : ℝ) - (J₀.card : ℝ)) * (rho lam + σ) := by
      rw [← hLR_eq, add_mul]
      exact add_le_add hLs hRs
    have hJ₀_sum : (Jtilde.card : ℝ) * (rho lam - σtilde) -
        ((Jtilde.card : ℝ) - (J₀.card : ℝ)) * (rho lam + σ) ≤
        ∑ k ∈ J₀.toFinset, ‖lam k‖ ^ 2 := by
      linarith
    have hdist : (Jtilde.card : ℝ) * (rho lam - σtilde) -
        ((Jtilde.card : ℝ) - (J₀.card : ℝ)) * (rho lam + σ) =
        (J₀.card : ℝ) * rho lam - (Jtilde.card : ℝ) * σtilde -
        ((Jtilde.card : ℝ) - J₀.card) * σ := by ring
    have hJ₀_norm : (J₀.card : ℝ) * rho lam - (Jtilde.card : ℝ) * σtilde -
        ((Jtilde.card : ℝ) - J₀.card) * σ ≤ (J₀.card : ℝ) * rhoInterval lam J₀ := by
      rw [rhoInterval_def]
      have hcancel : (J₀.card : ℝ) * ((J₀.card : ℝ)⁻¹ * ∑ k ∈ J₀.toFinset, ‖lam k‖ ^ 2) =
          ∑ k ∈ J₀.toFinset, ‖lam k‖ ^ 2 := by field_simp
      linarith
    have hmul : (J₀.card : ℝ) * (rho lam - rhoInterval lam J₀) ≤
        (σtilde + σ) * (Jtilde.card : ℝ) - σ * (J₀.card : ℝ) := by linarith
    calc
      rho lam - rhoInterval lam J₀
          ≤ ((σtilde + σ) * (Jtilde.card : ℝ) - σ * (J₀.card : ℝ)) / (J₀.card : ℝ) := by
            rw [le_div_iff₀ hcpos]; linarith
      _ = (σtilde + σ) * ((Jtilde.card : ℝ) / (J₀.card : ℝ)) - σ := by field_simp

end Rho

end Papers.arxiv_2112_15073
