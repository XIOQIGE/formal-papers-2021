module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Inkulu, A. Singh, "Vertex Fault-Tolerant
   Spanners for Weighted Points in Polygonal Domains", arXiv:2103.05931,
   https://arxiv.org/abs/2103.05931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05931.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1D Semi-Separated Pair Decompositions (`s`-SSPD) and Algorithm 2 (`IncludeEdgesUsingSSPD`)

This module proves unconditionally under standard Lean axioms:

1. **Existence of 1D `s`-SSPD of weight `O(s · n log n)` (`exists_oneDim_sspd`)**: using a
   2-shifted dyadic grid (`shift ∈ {0, (1/3) · 2^{K₀}}`, Chan's separation lemma via `3 ∤ 2^r`)
   and disjoint balanced centroid decomposition (`|Q_in|, |Q_out| ≤ 2|Q|/3`), every finite indexed
   real point configuration `(f, P)` admits an `s`-SSPD of weight at most
   `2 * (⌈12 * max s 1⌉₊ + 2) * P.card * (2 * Nat.log 2 P.card + 1)`.
2. **Algorithm 2 (`includeEdgesUsingSSPD`) edge-count and fault-tolerant 2-hop lemmas**:
   - `card_edgeFinset_includeEdgesUsingSSPD_le`: `|E(includeEdgesUsingSSPD k w' 𝒮)| ≤ (k + 1) *
     sspdWeight 𝒮`.
   - `includeEdgesUsingSSPD_exists_surviving_hop`: for every separated surviving pair `(p, q)` with
     `p ∈ A`, `q ∈ B` and `|F| ≤ k`, either `p — q` is an edge or there is a surviving hub
     `c ∈ A \ F` with `w' c ≤ w' p` connected to both `p` and `q`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2103_05931

/-! ### 1. Chan's 1D 2-Shift Dyadic Lemma -/

section DyadicShift

/-- A half-open 1D shifted dyadic cell `[shift + m · 2^k, shift + (m + 1) · 2^k)`. -/
private noncomputable def dyadicCell (shift : ℝ) (k : ℤ) (m : ℤ) : Set ℝ :=
  Set.Ico (shift + (m : ℝ) * (2 : ℝ) ^ k) (shift + ((m : ℝ) + 1) * (2 : ℝ) ^ k)

private lemma mem_dyadicCell_iff (shift : ℝ) (k m : ℤ) (x : ℝ) :
    x ∈ dyadicCell shift k m ↔ m = ⌊(x - shift) / (2 : ℝ) ^ k⌋ := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  constructor
  · rintro ⟨hlo, hhi⟩
    symm
    rw [Int.floor_eq_iff, le_div_iff₀ hpos, div_lt_iff₀ hpos]
    constructor <;> linarith
  · rintro rfl
    have h1 := Int.floor_le ((x - shift) / (2 : ℝ) ^ k)
    have h2 := Int.lt_floor_add_one ((x - shift) / (2 : ℝ) ^ k)
    rw [le_div_iff₀ hpos] at h1
    rw [div_lt_iff₀ hpos] at h2
    exact ⟨by linarith, by linarith⟩

private lemma dyadicCell_disjoint {shift : ℝ} {k m₁ m₂ : ℤ} (hne : m₁ ≠ m₂) :
    Disjoint (dyadicCell shift k m₁) (dyadicCell shift k m₂) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  rw [mem_dyadicCell_iff] at h1 h2
  exact hne (h1.trans h2.symm)

private lemma dyadicCell_split (shift : ℝ) (k m : ℤ) :
    dyadicCell shift (k + 1) m = dyadicCell shift k (2 * m) ∪ dyadicCell shift k (2 * m + 1) := by
  have h2pow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  ext x
  simp only [dyadicCell, Set.mem_union, Set.mem_Ico, h2pow, Int.cast_mul, Int.cast_ofNat,
    Int.cast_add, Int.cast_one]
  constructor
  · rintro ⟨hlo, hhi⟩
    rcases lt_or_ge x (shift + (2 * (m : ℝ) + 1) * (2 : ℝ) ^ k) with hlt | hge
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩)
    · have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
      exact ⟨by linarith, by linarith⟩
    · have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
      exact ⟨by linarith, by linarith⟩

private lemma dyadicCell_laminar {shift : ℝ} {k₁ k₂ m₁ m₂ : ℤ} (hk : k₁ ≤ k₂)
    {x : ℝ} (hx₁ : x ∈ dyadicCell shift k₁ m₁) (hx₂ : x ∈ dyadicCell shift k₂ m₂) :
    dyadicCell shift k₁ m₁ ⊆ dyadicCell shift k₂ m₂ := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hk)
  have hk2 : k₂ = k₁ + (d : ℤ) := by omega
  clear hk hd
  subst hk2
  induction d generalizing m₂ with
  | zero =>
    simp only [Int.ofNat_zero, add_zero] at hx₂ ⊢
    rw [mem_dyadicCell_iff] at hx₁ hx₂
    have hm : m₁ = m₂ := hx₁.trans hx₂.symm
    subst hm
    exact Set.Subset.rfl
  | succ d ih =>
    have hstep : k₁ + ((d + 1 : ℕ) : ℤ) = (k₁ + (d : ℤ)) + 1 := by push_cast; ring
    rw [hstep, dyadicCell_split] at hx₂ ⊢
    rcases hx₂ with hL | hR
    · exact (ih hL).trans Set.subset_union_left
    · exact (ih hR).trans Set.subset_union_right

private lemma three_not_dvd_two_pow (r : ℕ) : ¬ ((3 : ℤ) ∣ (2 : ℤ) ^ r) := by
  intro h
  have hmod : ((2 : ℤ) ^ r) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  have hne : ∀ t : ℕ, ((2 : ℤ) ^ t) % 3 = 1 ∨ ((2 : ℤ) ^ t) % 3 = 2 := by
    intro t
    induction t with
    | zero => left; norm_num
    | succ t ih =>
      rw [pow_succ, Int.mul_emod]
      rcases ih with h1 | h2
      · right; simp [h1]
      · left; simp [h2]
  rcases hne r with h1 | h2 <;> omega

private lemma dyadic_shift_boundary_sep {K₀ k : ℤ} (hk : k ≤ K₀) (m₁ m₂ : ℤ) :
    (1 / 3 : ℝ) * (2 : ℝ) ^ k ≤
      |(m₁ : ℝ) * (2 : ℝ) ^ k - ((1 / 3 : ℝ) * (2 : ℝ) ^ K₀ + (m₂ : ℝ) * (2 : ℝ) ^ k)| := by
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hk)
  have hK₀ : K₀ = k + (r : ℤ) := by omega
  have hpow : (2 : ℝ) ^ K₀ = (2 : ℝ) ^ k * ((2 : ℝ) ^ r) := by
    rw [hK₀, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  set z : ℤ := 3 * (m₁ - m₂) - (2 : ℤ) ^ r
  have hz_ne : z ≠ 0 := by
    intro h0
    have hdvd : (3 : ℤ) ∣ (2 : ℤ) ^ r := ⟨m₁ - m₂, by omega⟩
    exact three_not_dvd_two_pow r hdvd
  have hz_abs : (1 : ℝ) ≤ |(z : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
    exact_mod_cast h1
  have hpos : (0 : ℝ) < (1 / 3 : ℝ) * (2 : ℝ) ^ k := by
    have : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
    positivity
  have hfact :
      (m₁ : ℝ) * (2 : ℝ) ^ k - ((1 / 3 : ℝ) * (2 : ℝ) ^ K₀ + (m₂ : ℝ) * (2 : ℝ) ^ k) =
      ((1 / 3 : ℝ) * (2 : ℝ) ^ k) * (z : ℝ) := by
    rw [hpow]
    simp only [z, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_pow]
    ring
  rw [hfact, abs_mul, abs_of_pos hpos]
  nlinarith

/-- **Chan's 1D 2-Shift Lemma**: for any `K₀ : ℤ` and `x, y : ℝ` with `0 < |x - y|` and
`3 * |x - y| < 2 ^ K₀`, under at least one of the two shifts `0` or `(1/3) * 2 ^ K₀`, there is a
dyadic cell of width `2 ^ k ≤ 6 * |x - y|` (`k ≤ K₀`) containing both `x` and `y`. -/
private lemma exists_shift_same_dyadicCell {K₀ : ℤ} {x y : ℝ}
    (hpos : 0 < |x - y|) (hlt : 3 * |x - y| < (2 : ℝ) ^ K₀) :
    ∃ (σ : Bool) (k m : ℤ),
      k ≤ K₀ ∧
      (2 : ℝ) ^ k ≤ 6 * |x - y| ∧
      let s := if σ then (1 / 3 : ℝ) * (2 : ℝ) ^ K₀ else 0
      x ∈ dyadicCell s k m ∧ y ∈ dyadicCell s k m := by
  have h3pos : 0 < 3 * |x - y| := by positivity
  set k : ℤ := ⌊Real.logb 2 (3 * |x - y|)⌋ + 1
  have h2gt1 : (1 : ℝ) < 2 := by norm_num
  have hlog_lt_K₀ : Real.logb 2 (3 * |x - y|) < (K₀ : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow h2gt1 h3pos]
    simpa [Real.rpow_intCast] using hlt
  have hk_le : k ≤ K₀ := by
    have : ⌊Real.logb 2 (3 * |x - y|)⌋ < K₀ := Int.floor_lt.mpr hlog_lt_K₀
    omega
  have hk_low : (2 : ℝ) ^ (k - 1) ≤ 3 * |x - y| := by
    have h1 : ((k - 1 : ℤ) : ℝ) ≤ Real.logb 2 (3 * |x - y|) := by
      have : k - 1 = ⌊Real.logb 2 (3 * |x - y|)⌋ := by omega
      rw [this]
      exact Int.floor_le _
    have h2 := (Real.le_logb_iff_rpow_le h2gt1 h3pos).mp h1
    rwa [Real.rpow_intCast] at h2
  have hk_width : (2 : ℝ) ^ k ≤ 6 * |x - y| := by
    have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    linarith
  have hk_high : 3 * |x - y| < (2 : ℝ) ^ k := by
    have h1 : Real.logb 2 (3 * |x - y|) < (k : ℝ) := by
      dsimp only [k]
      push_cast
      exact Int.lt_floor_add_one _
    have h2 := (Real.logb_lt_iff_lt_rpow h2gt1 h3pos).mp h1
    simpa [Real.rpow_intCast] using h2
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  set s₁ : ℝ := (1 / 3 : ℝ) * (2 : ℝ) ^ K₀
  by_cases h0 : ⌊(x - 0) / (2 : ℝ) ^ k⌋ = ⌊(y - 0) / (2 : ℝ) ^ k⌋
  · refine ⟨false, k, ⌊(x - 0) / (2 : ℝ) ^ k⌋, hk_le, hk_width, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, mem_dyadicCell_iff]
    · simp only [Bool.false_eq_true, ↓reduceIte, mem_dyadicCell_iff, h0]
  · by_cases h1 : ⌊(x - s₁) / (2 : ℝ) ^ k⌋ = ⌊(y - s₁) / (2 : ℝ) ^ k⌋
    · refine ⟨true, k, ⌊(x - s₁) / (2 : ℝ) ^ k⌋, hk_le, hk_width, ?_, ?_⟩
      · simp only [↓reduceIte, mem_dyadicCell_iff]
      · simp only [↓reduceIte, mem_dyadicCell_iff, h1]
    · exfalso
      -- WLOG `a < b` where `{a, b} = {x, y}`: both grids have a boundary in `(a, b]`.
      have hcontra : ∀ a b : ℝ, a < b → b - a < (1 / 3 : ℝ) * (2 : ℝ) ^ k →
          ⌊a / (2 : ℝ) ^ k⌋ ≠ ⌊b / (2 : ℝ) ^ k⌋ →
          ⌊(a - s₁) / (2 : ℝ) ^ k⌋ ≠ ⌊(b - s₁) / (2 : ℝ) ^ k⌋ → False := by
        intro a b hab hdiff hn0 hn1
        have hm0_lt : ⌊a / (2 : ℝ) ^ k⌋ < ⌊b / (2 : ℝ) ^ k⌋ :=
          lt_of_le_of_ne (Int.floor_mono (div_le_div_of_nonneg_right hab.le hpow_pos.le)) hn0
        have hm1_lt : ⌊(a - s₁) / (2 : ℝ) ^ k⌋ < ⌊(b - s₁) / (2 : ℝ) ^ k⌋ :=
          lt_of_le_of_ne (Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hpow_pos.le)) hn1
        set m₀ : ℤ := ⌊a / (2 : ℝ) ^ k⌋ + 1
        set m₁ : ℤ := ⌊(a - s₁) / (2 : ℝ) ^ k⌋ + 1
        have ha_lt_b0 : a < (m₀ : ℝ) * (2 : ℝ) ^ k := by
          have : a / (2 : ℝ) ^ k < (m₀ : ℝ) := by
            dsimp only [m₀]; push_cast; exact Int.lt_floor_add_one _
          exact (div_lt_iff₀ hpow_pos).mp this
        have hb0_le_b : (m₀ : ℝ) * (2 : ℝ) ^ k ≤ b := by
          have hm : (m₀ : ℝ) ≤ (⌊b / (2 : ℝ) ^ k⌋ : ℝ) := by exact_mod_cast hm0_lt
          have : (m₀ : ℝ) ≤ b / (2 : ℝ) ^ k := hm.trans (Int.floor_le _)
          exact (le_div_iff₀ hpow_pos).mp this
        have ha_lt_b1 : a < s₁ + (m₁ : ℝ) * (2 : ℝ) ^ k := by
          have : (a - s₁) / (2 : ℝ) ^ k < (m₁ : ℝ) := by
            dsimp only [m₁]; push_cast; exact Int.lt_floor_add_one _
          have := (div_lt_iff₀ hpow_pos).mp this
          linarith
        have hb1_le_b : s₁ + (m₁ : ℝ) * (2 : ℝ) ^ k ≤ b := by
          have hm : (m₁ : ℝ) ≤ (⌊(b - s₁) / (2 : ℝ) ^ k⌋ : ℝ) := by exact_mod_cast hm1_lt
          have : (m₁ : ℝ) ≤ (b - s₁) / (2 : ℝ) ^ k := hm.trans (Int.floor_le _)
          have := (le_div_iff₀ hpow_pos).mp this
          linarith
        have hsep := dyadic_shift_boundary_sep hk_le m₀ m₁
        have hclose : |(m₀ : ℝ) * (2 : ℝ) ^ k - (s₁ + (m₁ : ℝ) * (2 : ℝ) ^ k)| ≤ b - a := by
          rw [abs_le]; constructor <;> linarith
        linarith
      rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp hpos)) with hxy | hyx
      · have hdiff : y - x < (1 / 3 : ℝ) * (2 : ℝ) ^ k := by
          have : |x - y| = y - x := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hxy)]
          linarith
        simp only [sub_zero] at h0
        exact hcontra x y hxy hdiff h0 h1
      · have hdiff : x - y < (1 / 3 : ℝ) * (2 : ℝ) ^ k := by
          have : |x - y| = x - y := abs_of_pos (sub_pos.mpr hyx)
          linarith
        simp only [sub_zero] at h0
        exact hcontra y x hyx hdiff (Ne.symm h0) (Ne.symm h1)

end DyadicShift

/-! ### 2. Weight and Recursion Helpers for 1D `s`-SSPD -/

section SSPDConstruction

section SSPDHelpers

variable {ι : Type*}

private lemma nat_log_sq_step {c m : ℕ} (hc : 1 ≤ c) (hle : 3 * c ≤ 2 * m) :
    Nat.log 2 (c ^ 2) + 1 ≤ Nat.log 2 (m ^ 2) := by
  have hsq : 2 * c ^ 2 ≤ m ^ 2 := by nlinarith
  have hc2 : c ^ 2 ≠ 0 := by positivity
  calc Nat.log 2 (c ^ 2) + 1
      = Nat.log 2 (c ^ 2 * 2) := (Nat.log_mul_base (b := 2) (by norm_num) hc2).symm
    _ = Nat.log 2 (2 * c ^ 2) := by rw [mul_comm]
    _ ≤ Nat.log 2 (m ^ 2) := Nat.log_mono_right hsq

private lemma nat_log_sq_le (n : ℕ) : Nat.log 2 (n ^ 2) ≤ 2 * Nat.log 2 n + 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hsq : n ^ 2 < 2 ^ (2 * Nat.log 2 n + 2) := by
      have h1 : n ^ 2 < (2 ^ (Nat.log 2 n + 1)) ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
      have h2 : (2 ^ (Nat.log 2 n + 1)) ^ 2 = 2 ^ (2 * Nat.log 2 n + 2) := by
        rw [← pow_mul]; congr 1; omega
      omega
    have hlog_lt : Nat.log 2 (n ^ 2) < 2 * Nat.log 2 n + 2 :=
      (Nat.log_lt_iff_lt_pow (by norm_num) (by positivity)).mpr hsq
    omega

private lemma realRadius_eq_zero_of_const {f : ι → ℝ} {A : Finset ι} {v : ℝ}
    (hconst : ∀ a ∈ A, f a = v) : realRadius f A = 0 := by
  by_cases hne : A.Nonempty
  · rw [realRadius_of_nonempty f hne]
    have hsup : A.sup' hne f = v :=
      le_antisymm (Finset.sup'_le hne f fun a ha ↦ (hconst a ha).le)
        (let ⟨a, ha⟩ := hne; (hconst a ha).symm.le.trans (Finset.le_sup' f ha))
    have hinf : A.inf' hne f = v :=
      le_antisymm (let ⟨a, ha⟩ := hne; (Finset.inf'_le f ha).trans (hconst a ha).le)
        (Finset.le_inf' hne f fun a ha ↦ (hconst a ha).symm.le)
    rw [hsup, hinf]
    ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, realRadius_empty]

/-- Equal-coordinate SSPD: when `f` is constant on `Q`, there is an `s`-SSPD of `Q` of weight at
most `Q.card * Nat.log 2 (Q.card ^ 2)` (every pair has radius `0`). -/
private lemma exists_equalCoord_sspd (f : ι → ℝ) (s : ℝ) :
    ∀ (m : ℕ) (Q : Finset ι), Q.card ≤ m →
      (∀ p ∈ Q, ∀ q ∈ Q, f p = f q) →
      ∃ 𝒮 : List (Finset ι × Finset ι),
        IsSSPD f Q s 𝒮 ∧ sspdWeight 𝒮 ≤ Q.card * Nat.log 2 (Q.card ^ 2) := by
  classical
  intro m
  induction m with
  | zero =>
    intro Q hQ _
    have hemp : Q = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hQ)
    subst hemp
    refine ⟨[], ⟨by simp, by simp, by simp, by simp, by simp⟩, by simp⟩
  | succ m ih =>
    intro Q hQ hconst
    by_cases hsmall : Q.card ≤ 1
    · refine ⟨[], ⟨by simp, by simp, by simp, by simp, ?_⟩, by simp⟩
      intro p hp q hq hpq
      exfalso
      have hcard := Finset.one_lt_card.mpr ⟨p, hp, q, hq, hpq⟩
      omega
    · have hge2 : 2 ≤ Q.card := by omega
      set c₁ : ℕ := Q.card / 2
      have hc1_pos : 1 ≤ c₁ := by omega
      have hc1_le : c₁ ≤ Q.card := Nat.div_le_self Q.card 2
      obtain ⟨Q₁, hQ₁_sub, hQ₁_card⟩ := Finset.exists_subset_card_eq hc1_le
      set Q₂ : Finset ι := Q \ Q₁
      have hQ₂_sub : Q₂ ⊆ Q := Finset.sdiff_subset
      have hQ₂_card : Q₂.card = Q.card - c₁ := by
        rw [Finset.card_sdiff_of_subset hQ₁_sub, hQ₁_card]
      have hc2_pos : 1 ≤ Q₂.card := by omega
      have h3c1 : 3 * Q₁.card ≤ 2 * Q.card := by omega
      have h3c2 : 3 * Q₂.card ≤ 2 * Q.card := by omega
      obtain ⟨𝒮₁, hS₁, hw₁⟩ := ih Q₁ (by omega) fun p hp q hq ↦
        hconst p (hQ₁_sub hp) q (hQ₁_sub hq)
      obtain ⟨𝒮₂, hS₂, hw₂⟩ := ih Q₂ (by omega) fun p hp q hq ↦
        hconst p (hQ₂_sub hp) q (hQ₂_sub hq)
      have hQ₁_ne : Q₁.Nonempty := Finset.card_pos.mp (by omega)
      have hQ₂_ne : Q₂.Nonempty := Finset.card_pos.mp (by omega)
      have ⟨p₀, hp₀⟩ := hQ₁_ne
      have hr1 : realRadius f Q₁ = 0 :=
        realRadius_eq_zero_of_const fun a ha ↦ hconst a (hQ₁_sub ha) p₀ (hQ₁_sub hp₀)
      have hr2 : realRadius f Q₂ = 0 :=
        realRadius_eq_zero_of_const fun a ha ↦ hconst a (hQ₂_sub ha) p₀ (hQ₁_sub hp₀)
      refine ⟨(Q₁, Q₂) :: (𝒮₁ ++ 𝒮₂), ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro pair hmem
          simp only [List.mem_cons, List.mem_append] at hmem
          rcases hmem with rfl | h1 | h2
          · exact ⟨hQ₁_ne, hQ₁_sub⟩
          · exact ⟨(hS₁.left_subset pair h1).1, (hS₁.left_subset pair h1).2.trans hQ₁_sub⟩
          · exact ⟨(hS₂.left_subset pair h2).1, (hS₂.left_subset pair h2).2.trans hQ₂_sub⟩
        · intro pair hmem
          simp only [List.mem_cons, List.mem_append] at hmem
          rcases hmem with rfl | h1 | h2
          · exact ⟨hQ₂_ne, hQ₂_sub⟩
          · exact ⟨(hS₁.right_subset pair h1).1, (hS₁.right_subset pair h1).2.trans hQ₁_sub⟩
          · exact ⟨(hS₂.right_subset pair h2).1, (hS₂.right_subset pair h2).2.trans hQ₂_sub⟩
        · intro pair hmem
          simp only [List.mem_cons, List.mem_append] at hmem
          rcases hmem with rfl | h1 | h2
          · rw [hr1, hr2]
          · exact hS₁.radius_le pair h1
          · exact hS₂.radius_le pair h2
        · intro pair hmem
          simp only [List.mem_cons, List.mem_append] at hmem
          rcases hmem with rfl | h1 | h2
          · rw [hr1, mul_zero]; exact realIntervalDist_nonneg f Q₁ Q₂
          · exact hS₁.semi_sep pair h1
          · exact hS₂.semi_sep pair h2
        · intro p hp q hq hpq
          by_cases hp1 : p ∈ Q₁ <;> by_cases hq1 : q ∈ Q₁
          · obtain ⟨pair, hmem, hcov⟩ := hS₁.covers p hp1 q hq1 hpq
            exact ⟨pair, List.mem_cons_of_mem _ (List.mem_append_left _ hmem), hcov⟩
          · exact ⟨(Q₁, Q₂), List.mem_cons_self, Or.inl ⟨hp1, Finset.mem_sdiff.mpr ⟨hq, hq1⟩⟩⟩
          · exact ⟨(Q₁, Q₂), List.mem_cons_self, Or.inr ⟨hq1, Finset.mem_sdiff.mpr ⟨hp, hp1⟩⟩⟩
          · obtain ⟨pair, hmem, hcov⟩ := hS₂.covers p (Finset.mem_sdiff.mpr ⟨hp, hp1⟩)
              q (Finset.mem_sdiff.mpr ⟨hq, hq1⟩) hpq
            exact ⟨pair, List.mem_cons_of_mem _ (List.mem_append_right _ hmem), hcov⟩
      · rw [sspdWeight_cons, sspdWeight_append]
        have hlog1 := nat_log_sq_step (by omega) h3c1
        have hlog2 := nat_log_sq_step hc2_pos h3c2
        have hsum_card : Q₁.card + Q₂.card = Q.card := by omega
        calc Q₁.card + Q₂.card + (sspdWeight 𝒮₁ + sspdWeight 𝒮₂)
            ≤ Q₁.card + Q₂.card +
                (Q₁.card * Nat.log 2 (Q₁.card ^ 2) + Q₂.card * Nat.log 2 (Q₂.card ^ 2)) := by
              omega
          _ = Q₁.card * (Nat.log 2 (Q₁.card ^ 2) + 1) +
                Q₂.card * (Nat.log 2 (Q₂.card ^ 2) + 1) := by ring
          _ ≤ Q₁.card * Nat.log 2 (Q.card ^ 2) + Q₂.card * Nat.log 2 (Q.card ^ 2) := by
              exact Nat.add_le_add (Nat.mul_le_mul_left _ hlog1) (Nat.mul_le_mul_left _ hlog2)
          _ = (Q₁.card + Q₂.card) * Nat.log 2 (Q.card ^ 2) := by ring
          _ = Q.card * Nat.log 2 (Q.card ^ 2) := by rw [hsum_card]

/-- Existence of a balanced dyadic centroid cell `(kc, mc)` inside `(K₀, m₀)` whenever no single
coordinate value contains more than `2/3` of `Q`. -/
private lemma exists_dyadic_centroid {g : ι → ℝ} {shift : ℝ} {K₀ m₀ : ℤ} {Q : Finset ι}
    (hge2 : 2 ≤ Q.card)
    (hroot : ∀ p ∈ Q, g p ∈ dyadicCell shift K₀ m₀)
    (hnofiber : ∀ x₀ ∈ Q, ∀ [DecidablePred (fun p : ι ↦ g p = g x₀)],
      3 * (Q.filter (fun p ↦ g p = g x₀)).card ≤ 2 * Q.card) :
    ∃ (kc mc : ℤ), kc ≤ K₀ ∧
      ∃ Q_in : Finset ι,
        (∀ p : ι, p ∈ Q_in ↔ p ∈ Q ∧ g p ∈ dyadicCell shift kc mc) ∧
        3 * Q_in.card ≤ 2 * Q.card ∧ Q.card < 3 * Q_in.card := by
  classical
  -- Find the minimum positive coordinate gap `d_min` among distinct `g`-values in `Q`.
  have hex_diff : ∃ p ∈ Q, ∃ q ∈ Q, g p ≠ g q := by
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
    have hlt : (Q.filter (fun p ↦ g p = g p₀)).card < Q.card := by
      have := hnofiber p₀ hp₀; omega
    have hne : (Q \ Q.filter (fun p ↦ g p = g p₀)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : Q ⊆ Q.filter (fun p ↦ g p = g p₀) := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      omega
    obtain ⟨q₀, hq₀⟩ := hne
    obtain ⟨hq₀Q, hq₀not⟩ := Finset.mem_sdiff.mp hq₀
    refine ⟨p₀, hp₀, q₀, hq₀Q, fun heq ↦ hq₀not (Finset.mem_filter.mpr ⟨hq₀Q, heq.symm⟩)⟩
  let diffs : Finset (ι × ι) := (Q ×ˢ Q).filter (fun pq ↦ g pq.1 ≠ g pq.2)
  have hdiffs_ne : diffs.Nonempty := by
    obtain ⟨p, hp, q, hq, hne⟩ := hex_diff
    exact ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hne⟩⟩
  obtain ⟨⟨p₁, q₁⟩, hmin_mem, hmin_le⟩ :=
    Finset.exists_min_image diffs (fun pq ↦ |g pq.1 - g pq.2|) hdiffs_ne
  set dmin : ℝ := |g p₁ - g q₁|
  have hdmin_pos : 0 < dmin := abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hmin_mem).2)
  -- Pick `N : ℕ` with `2 ^ (K₀ - N) < dmin`.
  have hpow0_pos : (0 : ℝ) < (2 : ℝ) ^ K₀ := zpow_pos (by norm_num) K₀
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) ^ K₀ / dmin)
  have hpow_lt_dmin : (2 : ℝ) ^ (K₀ - (N : ℤ)) < dmin := by
    have h2N : (N : ℝ) < (2 : ℝ) ^ N := by
      have hlt : N < 2 ^ N := Nat.lt_two_pow_self
      exact_mod_cast hlt
    have hdiv : (2 : ℝ) ^ K₀ / dmin < (2 : ℝ) ^ N := hN.trans h2N
    have hpow_eq : (2 : ℝ) ^ (K₀ - (N : ℤ)) = (2 : ℝ) ^ K₀ / (2 : ℝ) ^ N := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    rw [hpow_eq, div_lt_iff₀ (by positivity)]
    have hmul := (div_lt_iff₀ hdmin_pos).mp hdiv
    linarith
  -- At level `K₀ - N`, EVERY cell has `3 * |Q ∩ cell| ≤ 2 * |Q|`.
  have hdeep : ∀ m : ℤ,
      3 * (Q.filter (fun p ↦ g p ∈ dyadicCell shift (K₀ - (N : ℤ)) m)).card ≤ 2 * Q.card := by
    intro m
    set S := Q.filter (fun p ↦ g p ∈ dyadicCell shift (K₀ - (N : ℤ)) m)
    by_cases hne : S.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hx₀Q : x₀ ∈ Q := (Finset.mem_filter.mp hx₀).1
      have hx₀C : g x₀ ∈ dyadicCell shift (K₀ - (N : ℤ)) m := (Finset.mem_filter.mp hx₀).2
      have hsub : S ⊆ Q.filter (fun p ↦ g p = g x₀) := by
        intro p hp
        have hpQ : p ∈ Q := (Finset.mem_filter.mp hp).1
        have hpC : g p ∈ dyadicCell shift (K₀ - (N : ℤ)) m := (Finset.mem_filter.mp hp).2
        refine Finset.mem_filter.mpr ⟨hpQ, ?_⟩
        by_contra hne_g
        have hmem_d : (p, x₀) ∈ diffs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpQ, hx₀Q⟩, hne_g⟩
        have hge := hmin_le (p, x₀) hmem_d
        have hlt_cell : |g p - g x₀| < (2 : ℝ) ^ (K₀ - (N : ℤ)) := by
          simp only [dyadicCell, Set.mem_Ico] at hpC hx₀C
          rw [abs_lt]
          constructor <;> linarith
        linarith
      have hle := Finset.card_le_card hsub
      have hfib := hnofiber x₀ hx₀Q
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  -- Walk down by induction on remaining depth `d` from a heavy cell `(k, m)`.
  have hwalk : ∀ (d : ℕ) (k m : ℤ),
      k ≤ K₀ →
      (∀ m' : ℤ, 3 * (Q.filter (fun p ↦ g p ∈ dyadicCell shift (k - (d : ℤ)) m')).card ≤
        2 * Q.card) →
      2 * Q.card < 3 * (Q.filter (fun p ↦ g p ∈ dyadicCell shift k m)).card →
      ∃ (kc mc : ℤ), kc ≤ K₀ ∧
        3 * (Q.filter (fun p ↦ g p ∈ dyadicCell shift kc mc)).card ≤ 2 * Q.card ∧
        Q.card < 3 * (Q.filter (fun p ↦ g p ∈ dyadicCell shift kc mc)).card := by
    intro d
    induction d with
    | zero =>
      intro k m _ hbot hheavy
      have := hbot m
      simp only [Int.ofNat_zero, sub_zero] at this
      omega
    | succ d ih =>
      intro k m hk hbot hheavy
      set S := Q.filter (fun p ↦ g p ∈ dyadicCell shift k m)
      set SL := Q.filter (fun p ↦ g p ∈ dyadicCell shift (k - 1) (2 * m))
      set SR := Q.filter (fun p ↦ g p ∈ dyadicCell shift (k - 1) (2 * m + 1))
      have hsplit : dyadicCell shift k m =
          dyadicCell shift (k - 1) (2 * m) ∪ dyadicCell shift (k - 1) (2 * m + 1) := by
        simpa [sub_add_cancel] using dyadicCell_split shift (k - 1) m
      have hunion : S = SL ∪ SR := by
        ext p
        simp only [S, SL, SR, Finset.mem_union, Finset.mem_filter, hsplit, Set.mem_union]
        tauto
      have hdisj : Disjoint SL SR := by
        rw [Finset.disjoint_left]
        intro p hpL hpR
        have h1 := (Finset.mem_filter.mp hpL).2
        have h2 := (Finset.mem_filter.mp hpR).2
        exact Set.disjoint_left.mp (dyadicCell_disjoint (by omega : 2 * m ≠ 2 * m + 1)) h1 h2
      have hcard_sum : S.card = SL.card + SR.card := by
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hbot' : ∀ m' : ℤ,
          3 * (Q.filter (fun p ↦ g p ∈ dyadicCell shift ((k - 1) - (d : ℤ)) m')).card ≤
            2 * Q.card := by
        intro m'
        have heq : (k - 1) - (d : ℤ) = k - ((d + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [heq]
        exact hbot m'
      by_cases hL_heavy : 2 * Q.card < 3 * SL.card
      · exact ih (k - 1) (2 * m) (by omega) hbot' hL_heavy
      · by_cases hR_heavy : 2 * Q.card < 3 * SR.card
        · exact ih (k - 1) (2 * m + 1) (by omega) hbot' hR_heavy
        · -- Neither child has `> 2|Q|/3`, so the larger child has `> |Q|/3` and `≤ 2|Q|/3`!
          have hS_heavy : 2 * Q.card < 3 * S.card := hheavy
          rcases le_total SL.card SR.card with hle | hge
          · refine ⟨k - 1, 2 * m + 1, by omega, ?_, ?_⟩
            · change 3 * SR.card ≤ 2 * Q.card; omega
            · change Q.card < 3 * SR.card; omega
          · refine ⟨k - 1, 2 * m, by omega, ?_, ?_⟩
            · change 3 * SL.card ≤ 2 * Q.card; omega
            · change Q.card < 3 * SL.card; omega
  have hroot_heavy : 2 * Q.card < 3 * (Q.filter (fun p ↦ g p ∈ dyadicCell shift K₀ m₀)).card := by
    have heq : Q.filter (fun p ↦ g p ∈ dyadicCell shift K₀ m₀) = Q :=
      Finset.filter_true_of_mem hroot
    rw [heq]; omega
  obtain ⟨kc, mc, hkc, hhi, hlo⟩ := hwalk N K₀ m₀ le_rfl hdeep hroot_heavy
  exact ⟨kc, mc, hkc, Q.filter (fun p ↦ g p ∈ dyadicCell shift kc mc),
    fun p ↦ Finset.mem_filter, hhi, hlo⟩

/-- Helper to orient a nonempty pair `(A, B)` so `realRadius g pair.1 ≤ realRadius g pair.2`. -/
private noncomputable def orientPair (g : ι → ℝ) (A B : Finset ι) :
    List (Finset ι × Finset ι) :=
  if A.Nonempty ∧ B.Nonempty then
    if realRadius g A ≤ realRadius g B then [(A, B)] else [(B, A)]
  else []

private lemma sspdWeight_orientPair_le (g : ι → ℝ) (A B : Finset ι) :
    sspdWeight (orientPair g A B) ≤ A.card + B.card := by
  unfold orientPair
  split_ifs
  · simp
  · simp; omega
  · simp

/-- Single-shift centroid SSPD: covers all equal-coordinate pairs and all pairs sharing a
level-`k ≤ K₀` cell of width `2^k ≤ 6 |g p - g q|` in the fixed shifted dyadic grid `shift`. -/
private lemma exists_singleShift_sspd {g : ι → ℝ} {shift : ℝ} {K₀ m₀ : ℤ} {s : ℝ}
    (hs : 0 < s) :
    ∀ (m : ℕ) (Q : Finset ι), Q.card ≤ m →
      (∀ p ∈ Q, g p ∈ dyadicCell shift K₀ m₀) →
      ∃ 𝒮 : List (Finset ι × Finset ι),
        (∀ pair ∈ 𝒮, pair.1.Nonempty ∧ pair.1 ⊆ Q ∧ pair.2.Nonempty ∧ pair.2 ⊆ Q ∧
          realRadius g pair.1 ≤ realRadius g pair.2 ∧
          s * realRadius g pair.1 ≤ realIntervalDist g pair.1 pair.2) ∧
        sspdWeight 𝒮 ≤ (Nat.ceil (12 * max s 1) + 2) * Q.card * Nat.log 2 (Q.card ^ 2) ∧
        (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q →
          (g p = g q ∨
            ∃ k ≤ K₀, ∃ mc : ℤ, (2 : ℝ) ^ k ≤ 6 * |g p - g q| ∧
              g p ∈ dyadicCell shift k mc ∧ g q ∈ dyadicCell shift k mc) →
          ∃ pair ∈ 𝒮, (p ∈ pair.1 ∧ q ∈ pair.2) ∨ (q ∈ pair.1 ∧ p ∈ pair.2)) := by
  classical
  set M : ℕ := Nat.ceil (12 * max s 1)
  have hM_ge12 : 12 ≤ M := by
    have h1 : (12 : ℝ) ≤ 12 * max s 1 := by
      have : (1 : ℝ) ≤ max s 1 := le_max_right s 1
      linarith
    have h2 : (12 : ℝ) ≤ (M : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have h12s_le_M : 12 * s ≤ (M : ℝ) := by
    have h1 : 12 * s ≤ 12 * max s 1 := by nlinarith [le_max_left s 1]
    exact h1.trans (Nat.le_ceil _)
  intro m
  induction m with
  | zero =>
    intro Q hQ _
    have hemp : Q = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hQ)
    subst hemp
    exact ⟨[], by simp, by simp, by simp⟩
  | succ m ih =>
    intro Q hQ hroot
    by_cases hsmall : Q.card ≤ 1
    · refine ⟨[], by simp, by simp, ?_⟩
      intro p hp q hq hpq _
      exfalso
      have := Finset.one_lt_card.mpr ⟨p, hp, q, hq, hpq⟩
      omega
    · have hge2 : 2 ≤ Q.card := by omega
      by_cases hfib : ∃ x₀ ∈ Q, 2 * Q.card < 3 * (Q.filter (fun p ↦ g p = g x₀)).card
      · -- Case A: heavy equal-coordinate fiber `C`.
        obtain ⟨x₀, hx₀Q, hC_heavy⟩ := hfib
        set C := Q.filter (fun p ↦ g p = g x₀)
        have hC_sub : C ⊆ Q := Finset.filter_subset _ _
        have hC_const : ∀ p ∈ C, ∀ q ∈ C, g p = g q := fun p hp q hq ↦
          (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
        by_cases hCQ : C = Q
        · obtain ⟨𝒮, hS, hw⟩ := exists_equalCoord_sspd g s Q.card Q le_rfl
            (fun p hp q hq ↦ hC_const p (hCQ ▸ hp) q (hCQ ▸ hq))
          refine ⟨𝒮, ?_, ?_, fun p hp q hq hpq _ ↦ hS.covers p hp q hq hpq⟩
          · intro pair hmem
            exact ⟨(hS.left_subset pair hmem).1, (hS.left_subset pair hmem).2,
              (hS.right_subset pair hmem).1, (hS.right_subset pair hmem).2,
              hS.radius_le pair hmem, hS.semi_sep pair hmem⟩
          · calc sspdWeight 𝒮 ≤ Q.card * Nat.log 2 (Q.card ^ 2) := hw
              _ = 1 * Q.card * Nat.log 2 (Q.card ^ 2) := by ring
              _ ≤ (M + 2) * Q.card * Nat.log 2 (Q.card ^ 2) := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        · -- Proper heavy fiber: emit `(C, Q \ C)`, solve `C` by equalCoord, recurse on `Q \ C`.
          set Q' := Q \ C
          have hQ'_sub : Q' ⊆ Q := Finset.sdiff_subset
          have hC_ne : C.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀Q, rfl⟩⟩
          have hQ'_ne : Q'.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have hsub : Q ⊆ C := Finset.sdiff_eq_empty_iff_subset.mp hemp
            exact hCQ (Finset.Subset.antisymm hC_sub hsub)
          have hcard_sum : C.card + Q'.card = Q.card := by
            rw [Finset.card_sdiff_of_subset hC_sub]
            have := Finset.card_le_card hC_sub
            omega
          have hQ'_lt : Q'.card ≤ m := by
            have := hC_ne.card_pos; omega
          obtain ⟨𝒮_C, hS_C, hw_C⟩ := exists_equalCoord_sspd g s C.card C le_rfl hC_const
          obtain ⟨𝒮', hS'_valid, hw', hS'_cov⟩ :=
            ih Q' hQ'_lt fun p hp ↦ hroot p (hQ'_sub hp)
          have hrC : realRadius g C = 0 :=
            realRadius_eq_zero_of_const fun p hp ↦ (Finset.mem_filter.mp hp).2
          refine ⟨(C, Q') :: (𝒮_C ++ 𝒮'), ?_, ?_, ?_⟩
          · intro pair hmem
            simp only [List.mem_cons, List.mem_append] at hmem
            rcases hmem with rfl | h1 | h2
            · refine ⟨hC_ne, hC_sub, hQ'_ne, hQ'_sub, ?_, ?_⟩
              · rw [hrC]; exact realRadius_nonneg g Q'
              · rw [hrC, mul_zero]; exact realIntervalDist_nonneg g C Q'
            · exact ⟨(hS_C.left_subset pair h1).1, (hS_C.left_subset pair h1).2.trans hC_sub,
                (hS_C.right_subset pair h1).1, (hS_C.right_subset pair h1).2.trans hC_sub,
                hS_C.radius_le pair h1, hS_C.semi_sep pair h1⟩
            · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hS'_valid pair h2
              exact ⟨a1, a2.trans hQ'_sub, a3, a4.trans hQ'_sub, a5, a6⟩
          · rw [sspdWeight_cons, sspdWeight_append]
            have hlogC : Nat.log 2 (C.card ^ 2) ≤ Nat.log 2 (Q.card ^ 2) :=
              Nat.log_mono_right (Nat.pow_le_pow_left (Finset.card_le_card hC_sub) 2)
            have hlogQ' : Nat.log 2 (Q'.card ^ 2) ≤ Nat.log 2 (Q.card ^ 2) :=
              Nat.log_mono_right (Nat.pow_le_pow_left (Finset.card_le_card hQ'_sub) 2)
            have hlogQ_ge2 : 2 ≤ Nat.log 2 (Q.card ^ 2) := by
              have h4 : 2 ^ 2 ≤ Q.card ^ 2 := by nlinarith
              exact (Nat.le_log_iff_pow_le (by norm_num) (by positivity)).mpr h4
            have hslack : Q.card ≤ (M + 1) * C.card * Nat.log 2 (Q.card ^ 2) := by
              have h1 : Q.card ≤ 2 * C.card := by omega
              have h2 : 2 * C.card ≤ (M + 1) * C.card * Nat.log 2 (Q.card ^ 2) := by
                have hC_pos : 1 ≤ C.card := hC_ne.card_pos
                have hM_mul : 2 ≤ (M + 1) * Nat.log 2 (Q.card ^ 2) := by nlinarith
                calc 2 * C.card ≤ ((M + 1) * Nat.log 2 (Q.card ^ 2)) * C.card :=
                      Nat.mul_le_mul_right C.card hM_mul
                  _ = (M + 1) * C.card * Nat.log 2 (Q.card ^ 2) := by ring
              exact h1.trans h2
            calc C.card + Q'.card + (sspdWeight 𝒮_C + sspdWeight 𝒮')
                ≤ Q.card + (C.card * Nat.log 2 (C.card ^ 2) +
                    (M + 2) * Q'.card * Nat.log 2 (Q'.card ^ 2)) := by omega
              _ ≤ Q.card + (C.card * Nat.log 2 (Q.card ^ 2) +
                    (M + 2) * Q'.card * Nat.log 2 (Q.card ^ 2)) := by
                  exact Nat.add_le_add_left (Nat.add_le_add
                    (Nat.mul_le_mul_left _ hlogC)
                    (Nat.mul_le_mul_left _ hlogQ')) _
              _ ≤ (M + 1) * C.card * Nat.log 2 (Q.card ^ 2) +
                    (C.card * Nat.log 2 (Q.card ^ 2) +
                    (M + 2) * Q'.card * Nat.log 2 (Q.card ^ 2)) := Nat.add_le_add_right hslack _
              _ = (M + 2) * (C.card + Q'.card) * Nat.log 2 (Q.card ^ 2) := by ring
              _ = (M + 2) * Q.card * Nat.log 2 (Q.card ^ 2) := by rw [hcard_sum]
          · intro p hp q hq hpq hgood
            by_cases hpC : p ∈ C <;> by_cases hqC : q ∈ C
            · obtain ⟨pair, hmem, hcov⟩ := hS_C.covers p hpC q hqC hpq
              exact ⟨pair, List.mem_cons_of_mem _ (List.mem_append_left _ hmem), hcov⟩
            · exact ⟨(C, Q'), List.mem_cons_self, Or.inl ⟨hpC, Finset.mem_sdiff.mpr ⟨hq, hqC⟩⟩⟩
            · exact ⟨(C, Q'), List.mem_cons_self, Or.inr ⟨hqC, Finset.mem_sdiff.mpr ⟨hp, hpC⟩⟩⟩
            · obtain ⟨pair, hmem, hcov⟩ := hS'_cov p (Finset.mem_sdiff.mpr ⟨hp, hpC⟩)
                q (Finset.mem_sdiff.mpr ⟨hq, hqC⟩) hpq hgood
              exact ⟨pair, List.mem_cons_of_mem _ (List.mem_append_right _ hmem), hcov⟩
      · -- Case B: no heavy equal-coordinate fiber → balanced dyadic centroid cell `(kc, mc)`.
        push Not at hfib
        have hnofib : ∀ x₀ ∈ Q, ∀ [DecidablePred (fun p : ι ↦ g p = g x₀)],
            3 * (Q.filter (fun p ↦ g p = g x₀)).card ≤ 2 * Q.card := by
          intro x₀ hx₀ _
          have h1 := hfib x₀ hx₀
          convert h1 using 2
          congr 1
          ext p
          simp
        obtain ⟨kc, mc, hkc_le, Q_in', hQin'_mem, hQin'_hi, hQin'_lo⟩ :=
          exists_dyadic_centroid hge2 hroot hnofib
        set Q_in := Q.filter (fun p ↦ g p ∈ dyadicCell shift kc mc)
        have hQin_eq : Q_in = Q_in' := by
          ext p; rw [Finset.mem_filter, hQin'_mem]
        have hQin_hi : 3 * Q_in.card ≤ 2 * Q.card := hQin_eq ▸ hQin'_hi
        have hQin_lo : Q.card < 3 * Q_in.card := hQin_eq ▸ hQin'_lo
        set Q_out := Q \ Q_in
        have hQin_sub : Q_in ⊆ Q := Finset.filter_subset _ _
        have hQout_sub : Q_out ⊆ Q := Finset.sdiff_subset
        have hcard_sum : Q_in.card + Q_out.card = Q.card := by
          rw [Finset.card_sdiff_of_subset hQin_sub]
          have := Finset.card_le_card hQin_sub; omega
        have hQin_pos : 1 ≤ Q_in.card := by omega
        have hQout_pos : 1 ≤ Q_out.card := by omega
        have hQout_hi : 3 * Q_out.card ≤ 2 * Q.card := by omega
        have hQin_le_m : Q_in.card ≤ m := by omega
        have hQout_le_m : Q_out.card ≤ m := by omega
        obtain ⟨𝒮_in, hSin_valid, hwin, hSin_cov⟩ :=
          ih Q_in hQin_le_m fun p hp ↦ hroot p (hQin_sub hp)
        obtain ⟨𝒮_out, hSout_valid, hwout, hSout_cov⟩ :=
          ih Q_out hQout_le_m fun p hp ↦ hroot p (hQout_sub hp)
        set u : ℝ := shift + (mc : ℝ) * (2 : ℝ) ^ kc
        set L : ℝ := (2 : ℝ) ^ kc
        have hL_pos : 0 < L := zpow_pos (by norm_num) kc
        have hcell_eq : dyadicCell shift kc mc = Set.Ico u (u + L) := by
          simp only [dyadicCell, u, L]; congr 1; ring
        let A_cell (t : Fin M) : Finset ι :=
          Q_in.filter (fun p ↦ u + (t.val : ℝ) * (L / M) ≤ g p ∧
            g p < u + ((t.val : ℝ) + 1) * (L / M))
        let B_L (t : Fin M) : Finset ι :=
          Q_out.filter (fun q ↦ g q ≤ u + (t.val : ℝ) * (L / M) - L / 12)
        let B_R (t : Fin M) : Finset ι :=
          Q_out.filter (fun q ↦ u + ((t.val : ℝ) + 1) * (L / M) + L / 12 ≤ g q)
        let cross : List (Finset ι × Finset ι) :=
          (List.finRange M).flatMap fun t ↦
            orientPair g (A_cell t) (B_L t) ++ orientPair g (A_cell t) (B_R t)
        -- Helper: radius of `A_cell t` is `≤ L / (2 * M)`.
        have hrad_A : ∀ t : Fin M, realRadius g (A_cell t) ≤ L / (2 * (M : ℝ)) := by
          intro t
          by_cases hne : (A_cell t).Nonempty
          · rw [realRadius_of_nonempty g hne]
            have hsup : (A_cell t).sup' hne g ≤ u + ((t.val : ℝ) + 1) * (L / M) :=
              Finset.sup'_le hne g fun p hp ↦ (Finset.mem_filter.mp hp).2.2.le
            have hinf : u + (t.val : ℝ) * (L / M) ≤ (A_cell t).inf' hne g :=
              Finset.le_inf' hne g fun p hp ↦ (Finset.mem_filter.mp hp).2.1
            have hsub : (A_cell t).sup' hne g - (A_cell t).inf' hne g ≤ L / M := by linarith
            have : ((A_cell t).sup' hne g - (A_cell t).inf' hne g) / 2 ≤ (L / M) / 2 := by
              linarith
            simpa [div_div, mul_comm] using this
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, realRadius_empty]
            positivity
        -- Helper: interval distances from `A_cell t` to `B_L t` and `B_R t` are `≥ L / 12`.
        have hdist_BL : ∀ t : Fin M, (A_cell t).Nonempty → (B_L t).Nonempty →
            L / 12 ≤ realIntervalDist g (A_cell t) (B_L t) := by
          intro t hA hB
          rw [realIntervalDist_of_nonempty g hA hB]
          refine le_max_of_le_right (le_max_of_le_right ?_)
          have hinfA : u + (t.val : ℝ) * (L / M) ≤ (A_cell t).inf' hA g :=
            Finset.le_inf' hA g fun p hp ↦ (Finset.mem_filter.mp hp).2.1
          have hsupB : (B_L t).sup' hB g ≤ u + (t.val : ℝ) * (L / M) - L / 12 :=
            Finset.sup'_le hB g fun q hq ↦ (Finset.mem_filter.mp hq).2
          linarith
        have hdist_BR : ∀ t : Fin M, (A_cell t).Nonempty → (B_R t).Nonempty →
            L / 12 ≤ realIntervalDist g (A_cell t) (B_R t) := by
          intro t hA hB
          rw [realIntervalDist_of_nonempty g hA hB]
          refine le_max_of_le_right (le_max_of_le_left ?_)
          have hsupA : (A_cell t).sup' hA g ≤ u + ((t.val : ℝ) + 1) * (L / M) :=
            Finset.sup'_le hA g fun p hp ↦ (Finset.mem_filter.mp hp).2.2.le
          have hinfB : u + ((t.val : ℝ) + 1) * (L / M) + L / 12 ≤ (B_R t).inf' hB g :=
            Finset.le_inf' hB g fun q hq ↦ (Finset.mem_filter.mp hq).2
          linarith
        have hs_rad_le : ∀ t : Fin M, s * realRadius g (A_cell t) ≤ L / 12 := by
          intro t
          have h1 : s * realRadius g (A_cell t) ≤ s * (L / (2 * (M : ℝ))) :=
            mul_le_mul_of_nonneg_left (hrad_A t) hs.le
          have h2 : s * (L / (2 * (M : ℝ))) ≤ L / 12 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [h12s_le_M, hL_pos]
          exact h1.trans h2
        -- Disjoint partition of `Q_in` into `A_cell t`.
        have hA_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin M))) A_cell := by
          intro t₁ _ t₂ _ hne
          change Disjoint (A_cell t₁) (A_cell t₂)
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          have h1 := (Finset.mem_filter.mp hp1).2
          have h2 := (Finset.mem_filter.mp hp2).2
          have hstep_pos : 0 < L / (M : ℝ) := div_pos hL_pos hM_pos
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hcast : ((t₁.val : ℝ) + 1) ≤ (t₂.val : ℝ) := by exact_mod_cast hlt
            have : u + ((t₁.val : ℝ) + 1) * (L / M) ≤ u + (t₂.val : ℝ) * (L / M) := by
              nlinarith
            linarith
          · have hcast : ((t₂.val : ℝ) + 1) ≤ (t₁.val : ℝ) := by exact_mod_cast hgt
            have : u + ((t₂.val : ℝ) + 1) * (L / M) ≤ u + (t₁.val : ℝ) * (L / M) := by
              nlinarith
            linarith
        have hA_cover : ∀ p ∈ Q_in, ∃ t : Fin M, p ∈ A_cell t := by
          intro p hp
          have hgp : g p ∈ Set.Ico u (u + L) := by
            rw [← hcell_eq]; exact (Finset.mem_filter.mp hp).2
          have hstep_pos : 0 < L / (M : ℝ) := div_pos hL_pos hM_pos
          have hq_nn : 0 ≤ (g p - u) / (L / M) :=
            div_nonneg (sub_nonneg.mpr hgp.1) hstep_pos.le
          have hq_lt_M : (g p - u) / (L / M) < (M : ℝ) := by
            rw [div_lt_iff₀ hstep_pos]
            have hmul : (M : ℝ) * (L / (M : ℝ)) = L := mul_div_cancel₀ L (ne_of_gt hM_pos)
            linarith [hgp.2]
          set tval : ℕ := Nat.floor ((g p - u) / (L / M))
          have ht_lt : tval < M := by
            have h1 : (tval : ℝ) ≤ (g p - u) / (L / M) := Nat.floor_le hq_nn
            have h2 : (tval : ℝ) < (M : ℝ) := lt_of_le_of_lt h1 hq_lt_M
            exact_mod_cast h2
          refine ⟨⟨tval, ht_lt⟩, Finset.mem_filter.mpr ⟨hp, ?_, ?_⟩⟩
          · have h1 := (le_div_iff₀ hstep_pos).mp (Nat.floor_le hq_nn)
            change u + (tval : ℝ) * (L / M) ≤ g p
            dsimp only [tval]
            linarith
          · have h1 := (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one ((g p - u) / (L / M)))
            change g p < u + ((tval : ℝ) + 1) * (L / M)
            dsimp only [tval]
            linarith
        have hsum_A : ∑ t : Fin M, (A_cell t).card = Q_in.card := by
          rw [← Finset.card_biUnion hA_disj]
          congr 1
          ext p
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, ht⟩ ↦ (Finset.mem_filter.mp ht).1, hA_cover p⟩
        have hB_disj_card : ∀ t : Fin M, (B_L t).card + (B_R t).card ≤ Q_out.card := by
          intro t
          have hd : Disjoint (B_L t) (B_R t) := by
            rw [Finset.disjoint_left]
            intro q hqL hqR
            have h1 := (Finset.mem_filter.mp hqL).2
            have h2 := (Finset.mem_filter.mp hqR).2
            have hstep_pos : 0 < L / (M : ℝ) := div_pos hL_pos hM_pos
            linarith
          rw [← Finset.card_union_of_disjoint hd]
          exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
            (Finset.filter_subset _ _))
        have hweight_cross : sspdWeight cross ≤ (M + 2) * Q.card := by
          have hflat : ∀ (l : List (Fin M)),
              sspdWeight (l.flatMap fun t ↦
                orientPair g (A_cell t) (B_L t) ++ orientPair g (A_cell t) (B_R t)) ≤
              (l.map fun t ↦ 2 * (A_cell t).card + Q_out.card).sum := by
            intro l
            induction l with
            | nil => simp
            | cons t ts ih_l =>
              simp only [List.flatMap_cons, List.map_cons, List.sum_cons, sspdWeight_append]
              have h1 := sspdWeight_orientPair_le g (A_cell t) (B_L t)
              have h2 := sspdWeight_orientPair_le g (A_cell t) (B_R t)
              have h3 := hB_disj_card t
              omega
          have h1 := hflat (List.finRange M)
          have hmap_sum :
              ((List.finRange M).map fun t ↦ 2 * (A_cell t).card + Q_out.card).sum =
              ∑ t : Fin M, (2 * (A_cell t).card + Q_out.card) := by
            rw [Fin.sum_univ_def]
          rw [hmap_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_A, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
          change sspdWeight cross ≤ 2 * Q_in.card + M * Q_out.card at h1
          have h2 : 2 * Q_in.card + M * Q_out.card ≤ (M + 2) * (Q_in.card + Q_out.card) := by
            nlinarith
          rw [hcard_sum] at h2
          exact h1.trans h2
        refine ⟨cross ++ 𝒮_in ++ 𝒮_out, ?_, ?_, ?_⟩
        · -- Validity of every pair in `cross ++ 𝒮_in ++ 𝒮_out`.
          intro pair hmem
          simp only [List.mem_append] at hmem
          rcases hmem with (hcr | hin) | hout
          · simp only [cross, List.mem_flatMap, List.mem_append] at hcr
            obtain ⟨t, _, hor⟩ := hcr
            have hA_sub : A_cell t ⊆ Q := (Finset.filter_subset _ _).trans hQin_sub
            rcases hor with hL_mem | hR_mem
            · unfold orientPair at hL_mem
              split_ifs at hL_mem with hne hrad
              · simp only [List.mem_singleton] at hL_mem; subst hL_mem
                exact ⟨hne.1, hA_sub, hne.2, (Finset.filter_subset _ _).trans hQout_sub, hrad,
                  (hs_rad_le t).trans (hdist_BL t hne.1 hne.2)⟩
              · simp only [List.mem_singleton] at hL_mem; subst hL_mem
                have hrad_le : realRadius g (B_L t) ≤ realRadius g (A_cell t) :=
                  le_of_not_ge hrad
                refine ⟨hne.2, (Finset.filter_subset _ _).trans hQout_sub, hne.1, hA_sub,
                  hrad_le, ?_⟩
                rw [realIntervalDist_comm]
                exact (mul_le_mul_of_nonneg_left hrad_le hs.le).trans
                  ((hs_rad_le t).trans (hdist_BL t hne.1 hne.2))
              · simp at hL_mem
            · unfold orientPair at hR_mem
              split_ifs at hR_mem with hne hrad
              · simp only [List.mem_singleton] at hR_mem; subst hR_mem
                exact ⟨hne.1, hA_sub, hne.2, (Finset.filter_subset _ _).trans hQout_sub, hrad,
                  (hs_rad_le t).trans (hdist_BR t hne.1 hne.2)⟩
              · simp only [List.mem_singleton] at hR_mem; subst hR_mem
                have hrad_le : realRadius g (B_R t) ≤ realRadius g (A_cell t) :=
                  le_of_not_ge hrad
                refine ⟨hne.2, (Finset.filter_subset _ _).trans hQout_sub, hne.1, hA_sub,
                  hrad_le, ?_⟩
                rw [realIntervalDist_comm]
                exact (mul_le_mul_of_nonneg_left hrad_le hs.le).trans
                  ((hs_rad_le t).trans (hdist_BR t hne.1 hne.2))
              · simp at hR_mem
          · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hSin_valid pair hin
            exact ⟨a1, a2.trans hQin_sub, a3, a4.trans hQin_sub, a5, a6⟩
          · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hSout_valid pair hout
            exact ⟨a1, a2.trans hQout_sub, a3, a4.trans hQout_sub, a5, a6⟩
        · -- Weight bound: `(M + 2) * Q.card * Nat.log 2 (Q.card ^ 2)`.
          rw [sspdWeight_append, sspdWeight_append]
          have hlog_in := nat_log_sq_step hQin_pos hQin_hi
          have hlog_out := nat_log_sq_step hQout_pos hQout_hi
          calc sspdWeight cross + sspdWeight 𝒮_in + sspdWeight 𝒮_out
              ≤ (M + 2) * Q.card +
                  (M + 2) * Q_in.card * Nat.log 2 (Q_in.card ^ 2) +
                  (M + 2) * Q_out.card * Nat.log 2 (Q_out.card ^ 2) := by omega
            _ = (M + 2) * (Q_in.card * (Nat.log 2 (Q_in.card ^ 2) + 1) +
                  Q_out.card * (Nat.log 2 (Q_out.card ^ 2) + 1)) := by
                rw [← hcard_sum]; ring
            _ ≤ (M + 2) * (Q_in.card * Nat.log 2 (Q.card ^ 2) +
                  Q_out.card * Nat.log 2 (Q.card ^ 2)) := by
                exact Nat.mul_le_mul_left _ (Nat.add_le_add
                  (Nat.mul_le_mul_left _ hlog_in) (Nat.mul_le_mul_left _ hlog_out))
            _ = (M + 2) * (Q_in.card + Q_out.card) * Nat.log 2 (Q.card ^ 2) := by ring
            _ = (M + 2) * Q.card * Nat.log 2 (Q.card ^ 2) := by rw [hcard_sum]
        · -- Coverage of all good pairs `(p, q)` in `Q`.
          intro p hp q hq hpq hgood
          have hcross_cover : ∀ a b : ι, a ∈ Q_in → b ∈ Q_out →
              (g a = g b ∨ ∃ k ≤ K₀, ∃ m' : ℤ, (2 : ℝ) ^ k ≤ 6 * |g a - g b| ∧
                g a ∈ dyadicCell shift k m' ∧ g b ∈ dyadicCell shift k m') →
              ∃ pair ∈ cross, (a ∈ pair.1 ∧ b ∈ pair.2) ∨ (b ∈ pair.1 ∧ a ∈ pair.2) := by
            intro a b ha hb hgd
            have ha_cell : g a ∈ dyadicCell shift kc mc := (Finset.mem_filter.mp ha).2
            have hb_not_cell : g b ∉ dyadicCell shift kc mc := fun h ↦
              (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨hQout_sub hb, h⟩)
            rcases hgd with heq | ⟨k, _, m', hwidth, ha_k, hb_k⟩
            · exact absurd (heq ▸ ha_cell) hb_not_cell
            · -- Laminarity forces `kc < k`, hence `L = 2^kc ≤ 2^k / 2 ≤ 3 |g a - g b|`.
              have hkc_lt_k : kc < k := by
                by_contra hge
                push Not at hge
                exact hb_not_cell (dyadicCell_laminar hge ha_k ha_cell hb_k)
              have hL_le : L ≤ 3 * |g a - g b| := by
                have h2 : (2 : ℝ) ^ (kc + 1) ≤ (2 : ℝ) ^ k :=
                  zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
                have hstep : (2 : ℝ) ^ (kc + 1) = 2 * L := by
                  dsimp only [L]
                  rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
                linarith
              obtain ⟨t, hat⟩ := hA_cover a ha
              have hat_rng := (Finset.mem_filter.mp hat).2
              have hLM_le : L / (M : ℝ) ≤ L / 12 := by
                have h12 : (12 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge12
                exact div_le_div_of_nonneg_left hL_pos.le (by norm_num) h12
              have hmem_orient : ∀ (B : Finset ι) (hbB : b ∈ B),
                  ∃ pair ∈ orientPair g (A_cell t) B,
                    (a ∈ pair.1 ∧ b ∈ pair.2) ∨ (b ∈ pair.1 ∧ a ∈ pair.2) := by
                intro B hbB
                unfold orientPair
                split_ifs with h1 h2
                · exact ⟨(A_cell t, B), List.mem_singleton_self _, Or.inl ⟨hat, hbB⟩⟩
                · exact ⟨(B, A_cell t), List.mem_singleton_self _, Or.inr ⟨hbB, hat⟩⟩
                · exact absurd ⟨⟨a, hat⟩, ⟨b, hbB⟩⟩ h1
              rcases lt_or_ge (g b) (g a) with hlt | hge
              · have habs : |g a - g b| = g a - g b := abs_of_pos (sub_pos.mpr hlt)
                have hbBL : b ∈ B_L t := by
                  refine Finset.mem_filter.mpr ⟨hb, ?_⟩
                  linarith [hat_rng.2, hL_le, habs, hLM_le]
                obtain ⟨pair, hpm, hcov⟩ := hmem_orient (B_L t) hbBL
                refine ⟨pair, ?_, hcov⟩
                simp only [cross, List.mem_flatMap, List.mem_append]
                exact ⟨t, List.mem_finRange t, Or.inl hpm⟩
              · have habs : |g a - g b| = g b - g a := by
                  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)]
                have hbBR : b ∈ B_R t := by
                  refine Finset.mem_filter.mpr ⟨hb, ?_⟩
                  linarith [hat_rng.1, hL_le, habs, hLM_le]
                obtain ⟨pair, hpm, hcov⟩ := hmem_orient (B_R t) hbBR
                refine ⟨pair, ?_, hcov⟩
                simp only [cross, List.mem_flatMap, List.mem_append]
                exact ⟨t, List.mem_finRange t, Or.inr hpm⟩
          by_cases hpin : p ∈ Q_in <;> by_cases hqin : q ∈ Q_in
          · obtain ⟨pair, hmem, hcov⟩ := hSin_cov p hpin q hqin hpq hgood
            exact ⟨pair, List.mem_append_left _ (List.mem_append_right _ hmem), hcov⟩
          · obtain ⟨pair, hmem, hcov⟩ :=
              hcross_cover p q hpin (Finset.mem_sdiff.mpr ⟨hq, hqin⟩) hgood
            exact ⟨pair, List.mem_append_left _ (List.mem_append_left _ hmem), hcov⟩
          · have hgood_sym : g q = g p ∨ ∃ k ≤ K₀, ∃ m' : ℤ, (2 : ℝ) ^ k ≤ 6 * |g q - g p| ∧
                g q ∈ dyadicCell shift k m' ∧ g p ∈ dyadicCell shift k m' := by
              rcases hgood with heq | ⟨k, hk, m', hw, hp', hq'⟩
              · exact Or.inl heq.symm
              · exact Or.inr ⟨k, hk, m', by rwa [abs_sub_comm], hq', hp'⟩
            obtain ⟨pair, hmem, hcov⟩ :=
              hcross_cover q p hqin (Finset.mem_sdiff.mpr ⟨hp, hpin⟩) hgood_sym
            exact ⟨pair, List.mem_append_left _ (List.mem_append_left _ hmem), hcov.symm⟩
          · obtain ⟨pair, hmem, hcov⟩ := hSout_cov p (Finset.mem_sdiff.mpr ⟨hp, hpin⟩)
              q (Finset.mem_sdiff.mpr ⟨hq, hqin⟩) hpq hgood
            exact ⟨pair, List.mem_append_right _ hmem, hcov⟩

end SSPDHelpers

/-- **Unconditional 1D `s`-SSPD of weight `O(s · n log n)`**: for any finite real-valued point set
`(f, P)` and any separation factor `s > 0`, there exists an `s`-SSPD `𝒮` of `(f, P)` with
`sspdWeight 𝒮 ≤ 2 * (⌈12 * max s 1⌉₊ + 2) * P.card * (2 * Nat.log 2 P.card + 1)`.
Discharges the 1D SSPD existence lemma cited from Abam–de Berg–Farshi–Gudmundsson (2009) in
`main.tex` §1 (lines 175–178) under standard Lean axioms. -/
theorem exists_oneDim_sspd {ι : Type*} (f : ι → ℝ) (P : Finset ι) {s : ℝ} (hs : 0 < s) :
    ∃ 𝒮 : List (Finset ι × Finset ι),
      IsSSPD f P s 𝒮 ∧
      sspdWeight 𝒮 ≤ 2 * (Nat.ceil (12 * max s 1) + 2) * P.card * (2 * Nat.log 2 P.card + 1) := by
  classical
  by_cases hPne : P.Nonempty
  · set xmin : ℝ := P.inf' hPne f
    set xmax : ℝ := P.sup' hPne f
    let g : ι → ℝ := fun p ↦ f p - xmin
    have hg_rad : ∀ A : Finset ι, realRadius g A = realRadius f A :=
      fun A ↦ realRadius_sub_const f xmin A
    have hg_dist : ∀ A B : Finset ι, realIntervalDist g A B = realIntervalDist f A B :=
      fun A B ↦ realIntervalDist_sub_const f xmin A B
    have hg_bounds : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ xmax - xmin := fun p hp ↦
      ⟨sub_nonneg.mpr (Finset.inf'_le f hp), sub_le_sub_right (Finset.le_sup' f hp) xmin⟩
    obtain ⟨Knat, hKnat⟩ := exists_nat_gt (6 * (xmax - xmin) + 1)
    set K₀ : ℤ := (Knat : ℤ)
    have h2K₀_gt : 6 * (xmax - xmin) + 1 < (2 : ℝ) ^ K₀ := by
      have hlt : (Knat : ℝ) < (2 : ℝ) ^ Knat := by exact_mod_cast Nat.lt_two_pow_self
      simpa [K₀, zpow_natCast] using hKnat.trans hlt
    have hroot0 : ∀ p ∈ P, g p ∈ dyadicCell 0 K₀ 0 := by
      intro p hp
      obtain ⟨hlo, hhi⟩ := hg_bounds p hp
      simp only [dyadicCell, Set.mem_Ico, Int.cast_zero, zero_mul, add_zero, zero_add, one_mul]
      exact ⟨hlo, by linarith⟩
    have hroot1 : ∀ p ∈ P, g p ∈ dyadicCell ((1 / 3 : ℝ) * (2 : ℝ) ^ K₀) K₀ (-1) := by
      intro p hp
      obtain ⟨hlo, hhi⟩ := hg_bounds p hp
      simp only [dyadicCell, Set.mem_Ico, Int.cast_neg, Int.cast_one, neg_add_cancel, zero_mul,
        add_zero]
      constructor <;> linarith
    obtain ⟨𝒮₀, hS₀_val, hw₀, hS₀_cov⟩ := exists_singleShift_sspd hs P.card P le_rfl hroot0
    obtain ⟨𝒮₁, hS₁_val, hw₁, hS₁_cov⟩ := exists_singleShift_sspd hs P.card P le_rfl hroot1
    refine ⟨𝒮₀ ++ 𝒮₁, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro pair hmem
        rcases List.mem_append.mp hmem with h | h
        · exact ⟨(hS₀_val pair h).1, (hS₀_val pair h).2.1⟩
        · exact ⟨(hS₁_val pair h).1, (hS₁_val pair h).2.1⟩
      · intro pair hmem
        rcases List.mem_append.mp hmem with h | h
        · exact ⟨(hS₀_val pair h).2.2.1, (hS₀_val pair h).2.2.2.1⟩
        · exact ⟨(hS₁_val pair h).2.2.1, (hS₁_val pair h).2.2.2.1⟩
      · intro pair hmem
        rw [← hg_rad, ← hg_rad]
        rcases List.mem_append.mp hmem with h | h
        · exact (hS₀_val pair h).2.2.2.2.1
        · exact (hS₁_val pair h).2.2.2.2.1
      · intro pair hmem
        rw [← hg_rad, ← hg_dist]
        rcases List.mem_append.mp hmem with h | h
        · exact (hS₀_val pair h).2.2.2.2.2
        · exact (hS₁_val pair h).2.2.2.2.2
      · intro p hp q hq hpq
        by_cases heq : g p = g q
        · obtain ⟨pair, hmem, hcov⟩ := hS₀_cov p hp q hq hpq (Or.inl heq)
          exact ⟨pair, List.mem_append_left _ hmem, hcov⟩
        · have hpos : 0 < |g p - g q| := abs_pos.mpr (sub_ne_zero.mpr heq)
          have hdiff_le : |g p - g q| ≤ xmax - xmin := by
            obtain ⟨hp0, hp1⟩ := hg_bounds p hp
            obtain ⟨hq0, hq1⟩ := hg_bounds q hq
            rw [abs_le]; constructor <;> linarith
          have h3lt : 3 * |g p - g q| < (2 : ℝ) ^ K₀ := by linarith
          obtain ⟨σ, k, mc, hk_le, hwidth, hpc, hqc⟩ := exists_shift_same_dyadicCell hpos h3lt
          cases σ
          · simp only [Bool.false_eq_true, ↓reduceIte] at hpc hqc
            obtain ⟨pair, hmem, hcov⟩ :=
              hS₀_cov p hp q hq hpq (Or.inr ⟨k, hk_le, mc, hwidth, hpc, hqc⟩)
            exact ⟨pair, List.mem_append_left _ hmem, hcov⟩
          · simp only [↓reduceIte] at hpc hqc
            obtain ⟨pair, hmem, hcov⟩ :=
              hS₁_cov p hp q hq hpq (Or.inr ⟨k, hk_le, mc, hwidth, hpc, hqc⟩)
            exact ⟨pair, List.mem_append_right _ hmem, hcov⟩
    · rw [sspdWeight_append]
      have hlog := nat_log_sq_le P.card
      calc sspdWeight 𝒮₀ + sspdWeight 𝒮₁
          ≤ 2 * ((Nat.ceil (12 * max s 1) + 2) * P.card * Nat.log 2 (P.card ^ 2)) := by omega
        _ = 2 * (Nat.ceil (12 * max s 1) + 2) * P.card * Nat.log 2 (P.card ^ 2) := by ring
        _ ≤ 2 * (Nat.ceil (12 * max s 1) + 2) * P.card * (2 * Nat.log 2 P.card + 1) :=
            Nat.mul_le_mul_left _ hlog
  · rw [Finset.not_nonempty_iff_eq_empty.mp hPne]
    exact ⟨[], ⟨by simp, by simp, by simp, by simp, by simp⟩, by simp⟩

end SSPDConstruction

/-! ### 3. Algorithm 2 (`includeEdgesUsingSSPD`) Edge Count and 2-Hop Fault-Tolerance -/

section Algorithm2Properties

variable {ι : Type*}

/-- Finiteness of `(SimpleGraph.fromRel (fun p q ↦ p ∈ U ∧ q ∈ V)).edgeSet`. -/
private lemma finite_edgeSet_fromRel_prod (U V : Finset ι) :
    (SimpleGraph.fromRel (fun p q ↦ p ∈ U ∧ q ∈ V)).edgeSet.Finite := by
  classical
  refine ((U ×ˢ V).image (fun pq : ι × ι ↦ s(pq.1, pq.2))).finite_toSet.subset ?_
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj] at he
    rw [Finset.mem_coe, Finset.mem_image]
    rcases he.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
    · exact ⟨(v, u), Finset.mem_product.mpr ⟨hv, hu⟩, Sym2.eq_swap⟩

/-- Edge count of `SimpleGraph.fromRel (fun p q ↦ p ∈ U ∧ q ∈ V)` is at most `U.card * V.card`. -/
private lemma card_edgeFinset_fromRel_prod_le (U V : Finset ι)
    [Fintype (SimpleGraph.fromRel (fun p q ↦ p ∈ U ∧ q ∈ V)).edgeSet] :
    (SimpleGraph.fromRel (fun p q ↦ p ∈ U ∧ q ∈ V)).edgeFinset.card ≤ U.card * V.card := by
  classical
  let G := SimpleGraph.fromRel (fun p q ↦ p ∈ U ∧ q ∈ V)
  have hsub : G.edgeFinset ⊆ (U ×ˢ V).image (fun pq : ι × ι ↦ s(pq.1, pq.2)) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      simp only [G, SimpleGraph.fromRel_adj] at he
      rw [Finset.mem_image]
      rcases he.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
      · exact ⟨(v, u), Finset.mem_product.mpr ⟨hv, hu⟩, Sym2.eq_swap⟩
  calc G.edgeFinset.card
      ≤ ((U ×ˢ V).image (fun pq : ι × ι ↦ s(pq.1, pq.2))).card := Finset.card_le_card hsub
    _ ≤ (U ×ˢ V).card := Finset.card_image_le
    _ = U.card * V.card := Finset.card_product U V

/-- Edge count of a single SSPD pair `(A, B)` in Algorithm 2 is at most `(k + 1) * (|A| + |B|)`. -/
theorem card_edgeFinset_pairEdgesSSPD_le (k : ℕ) (w' : ι → ℝ) (pair : Finset ι × Finset ι)
    [Fintype (pairEdgesSSPD k w' pair).edgeSet] :
    (pairEdgesSSPD k w' pair).edgeFinset.card ≤ (k + 1) * (pair.1.card + pair.2.card) := by
  classical
  by_cases hlt : pair.1.card < k + 1
  · have hpe := pairEdgesSSPD_of_lt (w' := w') hlt
    let _ : Fintype (SimpleGraph.fromRel (fun p q ↦ p ∈ pair.1 ∧ q ∈ pair.2)).edgeSet :=
      (finite_edgeSet_fromRel_prod pair.1 pair.2).fintype
    have heq_ef : (pairEdgesSSPD k w' pair).edgeFinset =
        (SimpleGraph.fromRel (fun p q ↦ p ∈ pair.1 ∧ q ∈ pair.2)).edgeFinset := by
      ext e
      simp [SimpleGraph.mem_edgeFinset, hpe]
    have h1 : (pairEdgesSSPD k w' pair).edgeFinset.card ≤ pair.1.card * pair.2.card := by
      rw [heq_ef]
      exact card_edgeFinset_fromRel_prod_le pair.1 pair.2
    have h2 : pair.1.card * pair.2.card ≤ (k + 1) * pair.2.card :=
      Nat.mul_le_mul_right _ hlt.le
    have h3 : (k + 1) * pair.2.card ≤ (k + 1) * (pair.1.card + pair.2.card) :=
      Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    exact h1.trans (h2.trans h3)
  · have hge : k + 1 ≤ pair.1.card := le_of_not_gt hlt
    have hpe := pairEdgesSSPD_of_ge (w' := w') hge
    set A' := selectMinWeighted w' pair.1 (k + 1)
    have hrel : pairEdgesSSPD k w' pair =
        SimpleGraph.fromRel (fun p q ↦ p ∈ pair.1 ∪ pair.2 ∧ q ∈ A') := by
      rw [hpe]; congr 1; ext p q; simp [Finset.mem_union]
    let _ : Fintype (SimpleGraph.fromRel (fun p q ↦ p ∈ pair.1 ∪ pair.2 ∧ q ∈ A')).edgeSet :=
      (finite_edgeSet_fromRel_prod (pair.1 ∪ pair.2) A').fintype
    have heq_ef : (pairEdgesSSPD k w' pair).edgeFinset =
        (SimpleGraph.fromRel (fun p q ↦ p ∈ pair.1 ∪ pair.2 ∧ q ∈ A')).edgeFinset := by
      ext e
      simp [SimpleGraph.mem_edgeFinset, hrel]
    have h1 : (pairEdgesSSPD k w' pair).edgeFinset.card ≤ (pair.1 ∪ pair.2).card * A'.card := by
      rw [heq_ef]
      exact card_edgeFinset_fromRel_prod_le (pair.1 ∪ pair.2) A'
    have hcard_A' : A'.card ≤ k + 1 := by
      rw [card_selectMinWeighted]; exact min_le_right _ _
    have hcard_u : (pair.1 ∪ pair.2).card ≤ pair.1.card + pair.2.card :=
      Finset.card_union_le _ _
    have h2 : (pair.1 ∪ pair.2).card * A'.card ≤ (pair.1.card + pair.2.card) * (k + 1) :=
      Nat.mul_le_mul hcard_u hcard_A'
    have h3 : (pair.1.card + pair.2.card) * (k + 1) = (k + 1) * (pair.1.card + pair.2.card) :=
      Nat.mul_comm _ _
    exact h1.trans (h2.trans_eq h3)

/-- Finiteness of `(pairEdgesSSPD k w' pair).edgeSet`. -/
private lemma finite_edgeSet_pairEdgesSSPD (k : ℕ) (w' : ι → ℝ) (pair : Finset ι × Finset ι) :
    (pairEdgesSSPD k w' pair).edgeSet.Finite := by
  classical
  by_cases hlt : pair.1.card < k + 1
  · rw [pairEdgesSSPD_of_lt hlt]
    exact finite_edgeSet_fromRel_prod pair.1 pair.2
  · have hge : k + 1 ≤ pair.1.card := le_of_not_gt hlt
    rw [pairEdgesSSPD_of_ge hge]
    have hrel : SimpleGraph.fromRel
          (fun p q ↦ (p ∈ pair.1 ∨ p ∈ pair.2) ∧ q ∈ selectMinWeighted w' pair.1 (k + 1)) =
        SimpleGraph.fromRel
          (fun p q ↦ p ∈ pair.1 ∪ pair.2 ∧ q ∈ selectMinWeighted w' pair.1 (k + 1)) := by
      congr 1; ext p q; simp [Finset.mem_union]
    rw [hrel]
    exact finite_edgeSet_fromRel_prod (pair.1 ∪ pair.2) (selectMinWeighted w' pair.1 (k + 1))

/-- Finiteness of `(includeEdgesUsingSSPD k w' 𝒮).edgeSet`. -/
private lemma finite_edgeSet_includeEdgesUsingSSPD (k : ℕ) (w' : ι → ℝ)
    (𝒮 : List (Finset ι × Finset ι)) :
    (includeEdgesUsingSSPD k w' 𝒮).edgeSet.Finite := by
  induction 𝒮 with
  | nil =>
    rw [includeEdgesUsingSSPD_nil]
    simp
  | cons pair rest ih =>
    rw [includeEdgesUsingSSPD_cons, SimpleGraph.edgeSet_sup]
    exact (finite_edgeSet_pairEdgesSSPD k w' pair).union ih

/-- **Algorithm 2 edge-count bound**:
`|E(includeEdgesUsingSSPD k w' 𝒮)| ≤ (k + 1) * sspdWeight 𝒮`. -/
theorem card_edgeFinset_includeEdgesUsingSSPD_le (k : ℕ) (w' : ι → ℝ)
    (𝒮 : List (Finset ι × Finset ι))
    [Fintype (includeEdgesUsingSSPD k w' 𝒮).edgeSet] :
    (includeEdgesUsingSSPD k w' 𝒮).edgeFinset.card ≤ (k + 1) * sspdWeight 𝒮 := by
  classical
  have hgen : ∀ (L : List (Finset ι × Finset ι))
      [Fintype (includeEdgesUsingSSPD k w' L).edgeSet],
      (includeEdgesUsingSSPD k w' L).edgeFinset.card ≤ (k + 1) * sspdWeight L := by
    intro L
    induction L with
    | nil =>
      intro _
      have hbot : includeEdgesUsingSSPD k w' [] = ⊥ := includeEdgesUsingSSPD_nil k w'
      have h0 : (includeEdgesUsingSSPD k w' []).edgeFinset = ∅ := by
        ext e
        simp [SimpleGraph.mem_edgeFinset, hbot]
      rw [h0, Finset.card_empty]
      exact Nat.zero_le _
    | cons pair rest ih =>
      intro _
      have hcons := includeEdgesUsingSSPD_cons k w' pair rest
      rw [sspdWeight_cons, Nat.mul_add]
      let _ : Fintype (pairEdgesSSPD k w' pair).edgeSet :=
        (finite_edgeSet_pairEdgesSSPD k w' pair).fintype
      let _ : Fintype (includeEdgesUsingSSPD k w' rest).edgeSet :=
        (finite_edgeSet_includeEdgesUsingSSPD k w' rest).fintype
      have hsub : (includeEdgesUsingSSPD k w' (pair :: rest)).edgeFinset ⊆
          (pairEdgesSSPD k w' pair).edgeFinset ∪ (includeEdgesUsingSSPD k w' rest).edgeFinset := by
        intro e he
        rw [SimpleGraph.mem_edgeFinset, hcons, SimpleGraph.edgeSet_sup, Set.mem_union] at he
        rw [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
        exact he
      have hle1 : (includeEdgesUsingSSPD k w' (pair :: rest)).edgeFinset.card ≤
          (pairEdgesSSPD k w' pair).edgeFinset.card +
          (includeEdgesUsingSSPD k w' rest).edgeFinset.card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hpair := card_edgeFinset_pairEdgesSSPD_le k w' pair
      have hrest := ih
      exact hle1.trans (Nat.add_le_add hpair hrest)
  exact hgen 𝒮

/-- Every pair in `𝒮` contributes a subgraph of `includeEdgesUsingSSPD k w' 𝒮`. -/
theorem pairEdgesSSPD_le_includeEdgesUsingSSPD {k : ℕ} {w' : ι → ℝ}
    {𝒮 : List (Finset ι × Finset ι)} {pair : Finset ι × Finset ι} (hpair : pair ∈ 𝒮) :
    pairEdgesSSPD k w' pair ≤ includeEdgesUsingSSPD k w' 𝒮 := by
  induction 𝒮 with
  | nil => simp at hpair
  | cons hd tl ih =>
    rw [includeEdgesUsingSSPD_cons]
    rcases List.mem_cons.mp hpair with rfl | htl
    · exact le_sup_left
    · exact (ih htl).trans le_sup_right

/-- **Algorithm 2 fault-tolerant 2-hop property**: if `(A, B) ∈ 𝒮`, `p ∈ A`, `q ∈ B`, `p ≠ q`,
and `F : Finset ι` has `F.card ≤ k`, then in `G = includeEdgesUsingSSPD k w' 𝒮`, either `G.Adj p q`
directly, or there is a surviving hub `c ∈ A \ F` with `c ≠ p`, `c ≠ q`, `w' c ≤ w' p`,
`G.Adj p c`, and `G.Adj c q`. -/
theorem includeEdgesUsingSSPD_exists_surviving_hop {k : ℕ} {w' : ι → ℝ}
    {𝒮 : List (Finset ι × Finset ι)} {pair : Finset ι × Finset ι} (hpair : pair ∈ 𝒮)
    {p q : ι} (hp : p ∈ pair.1) (hq : q ∈ pair.2) (hpq : p ≠ q)
    {F : Finset ι} (hF : F.card ≤ k) :
    (includeEdgesUsingSSPD k w' 𝒮).Adj p q ∨
      ∃ c ∈ pair.1, c ∉ F ∧ c ≠ p ∧ c ≠ q ∧ w' c ≤ w' p ∧
        (includeEdgesUsingSSPD k w' 𝒮).Adj p c ∧ (includeEdgesUsingSSPD k w' 𝒮).Adj c q := by
  classical
  have hle := pairEdgesSSPD_le_includeEdgesUsingSSPD (k := k) (w' := w') hpair
  by_cases hlt : pair.1.card < k + 1
  · left
    apply hle
    rw [pairEdgesSSPD_of_lt hlt, SimpleGraph.fromRel_adj]
    exact ⟨hpq, Or.inl ⟨hp, hq⟩⟩
  · have hge : k + 1 ≤ pair.1.card := le_of_not_gt hlt
    set A' := selectMinWeighted w' pair.1 (k + 1)
    by_cases hpA' : p ∈ A'
    · left
      apply hle
      rw [pairEdgesSSPD_of_ge hge, SimpleGraph.fromRel_adj]
      exact ⟨hpq, Or.inr ⟨Or.inr hq, hpA'⟩⟩
    · have hcardA' : A'.card = k + 1 := by
        rw [card_selectMinWeighted, min_eq_right hge]
      have hne_diff : (A' \ F).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : A' ⊆ F := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        omega
      obtain ⟨c, hc⟩ := hne_diff
      obtain ⟨hcA', hcF⟩ := Finset.mem_sdiff.mp hc
      have hcA : c ∈ pair.1 := selectMinWeighted_subset w' pair.1 (k + 1) hcA'
      have hcp : c ≠ p := fun h ↦ hpA' (h ▸ hcA')
      have hwc : w' c ≤ w' p := selectMinWeighted_le hcA' hp hpA'
      by_cases hcq : c = q
      · left
        subst hcq
        apply hle
        rw [pairEdgesSSPD_of_ge hge, SimpleGraph.fromRel_adj]
        exact ⟨hpq, Or.inl ⟨Or.inl hp, hcA'⟩⟩
      · right
        refine ⟨c, hcA, hcF, hcp, hcq, hwc, ?_, ?_⟩
        · apply hle
          rw [pairEdgesSSPD_of_ge hge, SimpleGraph.fromRel_adj]
          exact ⟨hcp.symm, Or.inl ⟨Or.inl hp, hcA'⟩⟩
        · apply hle
          rw [pairEdgesSSPD_of_ge hge, SimpleGraph.fromRel_adj]
          exact ⟨hcq, Or.inr ⟨Or.inr hq, hcA'⟩⟩

end Algorithm2Properties

end Papers.arxiv_2103_05931
