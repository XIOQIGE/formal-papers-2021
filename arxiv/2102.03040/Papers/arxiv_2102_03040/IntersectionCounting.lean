module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalia Popescu, Philippe Jacquet, Bernard
   Mans, "Connecting flying backhauls of UAVs to enhance vehicular networks with fixed 5G NR
   infrastructure", arXiv:2102.03040 (v1), https://arxiv.org/abs/2102.03040. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03040.HyperfractalGrid

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Dyadic Street Intersection Counting and Threshold Bounds

Lattice-point counting estimates for perpendicular street intersections along hyperfractal streets
(`Section 3.1` and `Section 3.2` of `arXiv:2102.03040v1`):

1. **Exact lower bound on `[0, 1]`**: `⌊2^V * R⌋ ≤ coveredIntersectionsCount V x R` for `0 < R ≤ 1`
   and `x ∈ [0, 1]`, plus dyadic scale threshold bounds both for `radioRange n` (`dyadicThreshold`)
   and for general radius `R ∈ (0, 1]` (`dyadicRadiusThreshold`).
2. **Sharp upper bounds**: `coveredIntersectionsCount V x R ≤ ⌊2^(V+1) * R⌋ + 1` for all `R > 0`,
   yielding `≤ 2^(V - V_n + 2)` for `V ≥ V_n`, `≤ 2` for `V < V_n`, and `≤ 1` for `V + 1 < V_n`.

## Main declarations

- `Papers.«arxiv-2102.03040».coveredIntersectionsCount`,
  `Papers.«arxiv-2102.03040».coveredIntersectionsCountClosed`.
- `Papers.«arxiv-2102.03040».floor_two_pow_mul_le_coveredIntersectionsCount`,
  `Papers.«arxiv-2102.03040».coveredIntersectionsCount_le_floor_add_one`.
- `Papers.«arxiv-2102.03040».dyadicThreshold`, `Papers.«arxiv-2102.03040».dyadicRadiusThreshold`.
- `Papers.«arxiv-2102.03040».coveredIntersectionsCount_le_two_pow_add_two`,
  `Papers.«arxiv-2102.03040».coveredIntersectionsCount_le_two_of_lt`,
  `Papers.«arxiv-2102.03040».coveredIntersectionsCount_le_one_of_add_one_lt`.

## Source correspondence

- `Section 3.1` (`lines 546–550, 586–602`, `\label{lem1}`, `\label{lem2}`):
  `coveredIntersectionsCount`, `floor_two_pow_mul_le_coveredIntersectionsCount`,
  `coveredIntersectionsCount_le_floor_add_one`, `dyadicThreshold`,
  `coveredIntersectionsCount_le_two_pow_add_two`, `coveredIntersectionsCount_le_two_of_lt`,
  `coveredIntersectionsCount_le_one_of_add_one_lt`.
- `Section 3.2` (`lines 635–660`): `dyadicRadiusThreshold`,
  `two_pow_sub_le_coveredIntersectionsCount_radius`.

## Formalization notes

- In `Section 3.1` (`Lemma 2` `\label{lem1}` and `Lemma 3` `\label{lem2}`), with
  `V_n = ⌈log₂ √n⌉`, `N_V(x)` can reach `2^(V - V_n + 2)` for `V ≥ V_n` (e.g.
  `n = 5, V = 2, x = 1/2`) and `2` for `V < V_n` (e.g. `n = 9, V = 1, x = 1/2`) because the
  coverage interval `(x - R_n, x + R_n)` has width `2 R_n` rather than `R_n`. Sharp bounds for
  all regimes are proved here; explicit counterexamples are in `Papers.«arxiv-2102.03040».Errata`.
-/

@[expose] public section

namespace Papers.arxiv_2102_03040

open Set Real

/-! ### 1. Intersection counts in open and closed street intervals -/

/-- Number `N_V(x)` of level-`V` perpendicular street intersections within strict distance `< R` of
abscissa `x` along a street. -/
noncomputable def coveredIntersectionsCount (V : ℕ) (x R : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin (2 ^ V) ↦ |dyadicCoord V i - x| < R).card

/-- Function-level unfolding equation for `coveredIntersectionsCount`. -/
theorem coveredIntersectionsCount_def :
    coveredIntersectionsCount = fun (V : ℕ) (x R : ℝ) ↦
      (Finset.univ.filter fun i : Fin (2 ^ V) ↦ |dyadicCoord V i - x| < R).card := rfl

/-- Number of level-`V` perpendicular street intersections within closed distance `≤ R` of `x`. -/
noncomputable def coveredIntersectionsCountClosed (V : ℕ) (x R : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin (2 ^ V) ↦ |dyadicCoord V i - x| ≤ R).card

/-- Function-level unfolding equation for `coveredIntersectionsCountClosed`. -/
theorem coveredIntersectionsCountClosed_def :
    coveredIntersectionsCountClosed = fun (V : ℕ) (x R : ℝ) ↦
      (Finset.univ.filter fun i : Fin (2 ^ V) ↦ |dyadicCoord V i - x| ≤ R).card := rfl

/-- Strict-distance intersection count is bounded above by closed-distance intersection count. -/
theorem coveredIntersectionsCount_le_coveredIntersectionsCountClosed (V : ℕ) (x R : ℝ) :
    coveredIntersectionsCount V x R ≤ coveredIntersectionsCountClosed V x R :=
  Finset.card_le_card fun _ hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.le

/-- Monotonicity of `coveredIntersectionsCount V x R` in the radius `R`. -/
theorem coveredIntersectionsCount_mono (V : ℕ) (x : ℝ) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    coveredIntersectionsCount V x R₁ ≤ coveredIntersectionsCount V x R₂ :=
  Finset.card_le_card fun _ hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans_le hR

/-- Trivial upper bound `coveredIntersectionsCount V x R ≤ 2 ^ V`. -/
theorem coveredIntersectionsCount_le_two_pow (V : ℕ) (x R : ℝ) :
    coveredIntersectionsCount V x R ≤ 2 ^ V :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin (2 ^ V))

private lemma coveredIntersectionsCount_lower_aux {V : ℕ} {x R : ℝ}
    (_hx0 : 0 ≤ x) (_hx1 : x ≤ 1) (hR0 : 0 < R) (hR1 : R ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) (hm_le : (m : ℝ) ≤ (2 ^ V : ℝ) * R) :
    m ≤ coveredIntersectionsCount V x R := by
  classical
  let u : ℝ := max 0 (x - R)
  let v : ℝ := min 1 (x + R)
  have hu0 : 0 ≤ u := le_max_left 0 _
  have hv1 : v ≤ 1 := min_le_left 1 _
  have hvu_ge : R ≤ v - u := by
    dsimp [u, v]
    rw [le_sub_iff_add_le, add_max]
    simp only [add_zero]
    exact max_le (le_min hR1 (by linarith)) (le_min (by linarith) (by linarith))
  let A : ℝ := (2 ^ V : ℝ) * u - 1 / 2
  let B : ℝ := (2 ^ V : ℝ) * v - 1 / 2
  have hA_ge : -(1 / 2 : ℝ) ≤ A := by
    have h1 : 0 ≤ (2 ^ V : ℝ) * u := mul_nonneg (by positivity) hu0
    dsimp [A]
    linarith
  have hB_le : B ≤ (2 ^ V : ℝ) - 1 / 2 := by
    have h1 : (2 ^ V : ℝ) * v ≤ (2 ^ V : ℝ) := mul_le_of_le_one_right (by positivity) hv1
    dsimp [B]
    linarith
  have hBA_ge : (m : ℝ) ≤ B - A := by
    have h1 : (2 ^ V : ℝ) * R ≤ (2 ^ V : ℝ) * (v - u) :=
      mul_le_mul_of_nonneg_left hvu_ge (by positivity)
    dsimp [A, B]
    linarith
  let k0 : ℕ := Nat.floor (A + 1)
  have hk0_gt : A < (k0 : ℝ) := by
    have hlt := Nat.lt_floor_add_one (A + 1)
    linarith
  have hk0_add_lt_B : ∀ j : ℕ, j < m → ((k0 + j : ℕ) : ℝ) < B := by
    intro j hj
    have hj_le : (j : ℝ) ≤ (m : ℝ) - 1 := by
      have : j + 1 ≤ m := hj
      have : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    have hk0_le : (k0 : ℝ) ≤ A + 1 := Nat.floor_le (by linarith)
    rcases eq_or_lt_of_le hu0 with hu_zero | hu_pos
    · have hA_eq : A = -(1 / 2 : ℝ) := by simp [A, ← hu_zero]
      have hk0_zero : k0 = 0 := by
        rw [Nat.floor_eq_zero]
        linarith
      simp only [hk0_zero, zero_add]
      linarith
    · rcases eq_or_lt_of_le hv1 with hv_one | hv_lt_one
      · have hB_eq : B = (2 ^ V : ℝ) - 1 / 2 := by simp [B, hv_one]
        have hle_B : ((k0 + j : ℕ) : ℝ) ≤ B := by
          push_cast
          linarith
        have hlt2V : ((k0 + j : ℕ) : ℝ) < (2 ^ V : ℝ) := by linarith
        have hlt_nat : k0 + j < 2 ^ V := by exact_mod_cast hlt2V
        have hcast_le : ((k0 + j : ℕ) : ℝ) ≤ (2 ^ V : ℝ) - 1 := by
          have : k0 + j + 1 ≤ 2 ^ V := by omega
          have : ((k0 + j : ℕ) : ℝ) + 1 ≤ (2 ^ V : ℝ) := by exact_mod_cast this
          linarith
        linarith
      · have hxR_pos : 0 < x - R := by
          by_contra hle
          have h1 : u = 0 := max_eq_left (not_lt.mp hle)
          linarith
        have hxR_lt1 : x + R < 1 := by
          by_contra hle
          have h1 : v = 1 := min_eq_left (not_lt.mp hle)
          linarith
        have hu_eq : u = x - R := max_eq_right hxR_pos.le
        have hv_eq : v = x + R := min_eq_right hxR_lt1.le
        have hvu_two : v - u = 2 * R := by linarith
        have hBA_two : 2 * (m : ℝ) ≤ B - A := by
          have h1 : 2 * ((2 ^ V : ℝ) * R) ≤ (2 ^ V : ℝ) * (v - u) := by
            rw [hvu_two]; ring_nf; exact le_rfl
          dsimp [A, B]
          linarith
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        push_cast
        linarith
  have hlt_two_pow : ∀ j : ℕ, j < m → k0 + j < 2 ^ V := by
    intro j hj
    have hltB := hk0_add_lt_B j hj
    have hlt2V : ((k0 + j : ℕ) : ℝ) < (2 ^ V : ℝ) := by
      have : B ≤ (2 ^ V : ℝ) - 1 / 2 := hB_le
      linarith
    exact_mod_cast hlt2V
  let f : Fin m → Fin (2 ^ V) := fun j ↦ ⟨k0 + (j : ℕ), hlt_two_pow (j : ℕ) j.isLt⟩
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    ext
    have := congr_arg Fin.val h
    dsimp [f] at this
    omega
  have hf_mem : ∀ j : Fin m, |dyadicCoord V (f j) - x| < R := by
    intro j
    have hA_lt : A < ((k0 + (j : ℕ) : ℕ) : ℝ) := by
      push_cast
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      linarith
    have hB_gt : ((k0 + (j : ℕ) : ℕ) : ℝ) < B := hk0_add_lt_B (j : ℕ) j.isLt
    have hu_lt : u < dyadicCoord V (f j) := by
      rw [dyadicCoord_apply, lt_div_iff₀ (by positivity)]
      dsimp [f]
      push_cast
      rw [pow_succ']
      have hA' : (2 ^ V : ℝ) * u < ((k0 + (j : ℕ) : ℕ) : ℝ) + 1 / 2 := by
        dsimp [A] at hA_lt; linarith
      push_cast at hA'
      linarith
    have hv_gt : dyadicCoord V (f j) < v := by
      rw [dyadicCoord_apply, div_lt_iff₀ (by positivity)]
      dsimp [f]
      push_cast
      rw [pow_succ']
      have hB' : ((k0 + (j : ℕ) : ℕ) : ℝ) + 1 / 2 < (2 ^ V : ℝ) * v := by
        dsimp [B] at hB_gt; linarith
      push_cast at hB'
      linarith
    rw [abs_sub_lt_iff]
    have hxR_lt : x - R < dyadicCoord V (f j) := lt_of_le_of_lt (le_max_right 0 (x - R)) hu_lt
    have hlt_xR : dyadicCoord V (f j) < x + R := lt_of_lt_of_le hv_gt (min_le_right 1 (x + R))
    exact ⟨by linarith, by linarith⟩
  calc m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
    _ ≤ (Finset.univ.filter fun i : Fin (2 ^ V) ↦ |dyadicCoord V i - x| < R).card := by
      refine Finset.card_le_card_of_injOn f (fun j _ ↦ ?_) (fun j₁ _ j₂ _ h ↦ hf_inj h)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hf_mem j

/-- Lower bound on the number of level-`V` intersections within distance `< R` on `[0, 1]`:
`⌊2 ^ V * R⌋ ≤ coveredIntersectionsCount V x R` whenever `x ∈ [0, 1]` and `0 < R ≤ 1`. -/
theorem floor_two_pow_mul_le_coveredIntersectionsCount {V : ℕ} {x R : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hR0 : 0 < R) (hR1 : R ≤ 1) :
    Nat.floor ((2 ^ V : ℝ) * R) ≤ coveredIntersectionsCount V x R := by
  rcases Nat.eq_zero_or_pos (Nat.floor ((2 ^ V : ℝ) * R)) with hm0 | hmpos
  · rw [hm0]; exact Nat.zero_le _
  · exact coveredIntersectionsCount_lower_aux hx0 hx1 hR0 hR1 hmpos
      (Nat.floor_le (by positivity))

private lemma coveredIntersectionsCount_upper_strict_aux {V : ℕ} {x R : ℝ} (hR : 0 < R)
    {M : ℕ} (hM : (2 ^ (V + 1) : ℝ) * R ≤ (M : ℝ)) :
    coveredIntersectionsCount V x R ≤ M := by
  classical
  let L : ℝ := (2 ^ V : ℝ) * (x - R) - 1 / 2
  let k1 : ℕ := Nat.ceil L
  let S := Finset.univ.filter fun i : Fin (2 ^ V) ↦ |dyadicCoord V i - x| < R
  have hi_ge : ∀ i ∈ S, k1 ≤ (i : ℕ) := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, abs_sub_lt_iff] at hi
    have hgt : L < ((i : ℕ) : ℝ) := by
      have hdiv : x - R < dyadicCoord V i := by linarith
      rw [dyadicCoord_apply, lt_div_iff₀ (by positivity), pow_succ'] at hdiv
      push_cast at hdiv
      dsimp [L]
      linarith
    exact Nat.ceil_le.mpr hgt.le
  have hi_sub_lt : ∀ i ∈ S, (i : ℕ) - k1 < M := by
    intro i hi
    have hik : k1 ≤ (i : ℕ) := hi_ge i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, abs_sub_lt_iff] at hi
    have hlt_R : ((i : ℕ) : ℝ) < (2 ^ V : ℝ) * (x + R) - 1 / 2 := by
      have hdiv : dyadicCoord V i < x + R := by linarith
      rw [dyadicCoord_apply, div_lt_iff₀ (by positivity), pow_succ'] at hdiv
      push_cast at hdiv
      linarith
    have hL_le : L ≤ (k1 : ℝ) := Nat.le_ceil L
    have h2V : (2 ^ (V + 1) : ℝ) = 2 * (2 ^ V : ℝ) := pow_succ' (2 : ℝ) V
    have h_expand : ((2 ^ V : ℝ) * (x + R) - 1 / 2) - ((2 ^ V : ℝ) * (x - R) - 1 / 2) =
        (2 ^ (V + 1) : ℝ) * R := by
      rw [h2V]
      ring
    have hdiff_lt : (((i : ℕ) - k1 : ℕ) : ℝ) < (2 ^ (V + 1) : ℝ) * R := by
      rw [Nat.cast_sub hik]
      have hL' : (2 ^ V : ℝ) * (x - R) - 1 / 2 ≤ (k1 : ℝ) := hL_le
      linarith
    have hlt_M : (((i : ℕ) - k1 : ℕ) : ℝ) < (M : ℝ) := lt_of_lt_of_le hdiff_lt hM
    exact_mod_cast hlt_M
  have hM_pos : 0 < M := by
    by_contra hM0
    have hM_zero : M = 0 := Nat.eq_zero_of_not_pos hM0
    subst hM_zero
    have hpos : (0 : ℝ) < (2 ^ (V + 1) : ℝ) * R := by positivity
    rw [Nat.cast_zero] at hM
    linarith
  let g : Fin (2 ^ V) → Fin M := fun i ↦
    if h : i ∈ S then ⟨(i : ℕ) - k1, hi_sub_lt i h⟩ else ⟨0, hM_pos⟩
  calc S.card ≤ (Finset.univ : Finset (Fin M)).card := by
        refine Finset.card_le_card_of_injOn g (fun i _ ↦ Finset.mem_univ _) ?_
        intro i₁ hi₁ i₂ hi₂ h
        have hi₁' : i₁ ∈ S := hi₁
        have hi₂' : i₂ ∈ S := hi₂
        have hk₁ : k1 ≤ (i₁ : ℕ) := hi_ge i₁ hi₁'
        have hk₂ : k1 ≤ (i₂ : ℕ) := hi_ge i₂ hi₂'
        have hval := congr_arg Fin.val h
        simp only [g, dite_eq_left hi₁', dite_eq_left hi₂'] at hval
        ext
        omega
    _ = M := Finset.card_fin M

/-- General upper bound on `coveredIntersectionsCount V x R`:
`coveredIntersectionsCount V x R ≤ Nat.floor (2 ^ (V + 1) * R) + 1` for any `0 < R`. -/
theorem coveredIntersectionsCount_le_floor_add_one (V : ℕ) (x R : ℝ) (hR : 0 < R) :
    coveredIntersectionsCount V x R ≤ Nat.floor ((2 ^ (V + 1) : ℝ) * R) + 1 := by
  refine coveredIntersectionsCount_upper_strict_aux hR ?_
  have hlt := Nat.lt_floor_add_one ((2 ^ (V + 1) : ℝ) * R)
  push_cast
  exact hlt.le

/-! ### 2. Dyadic scale thresholds for `radioRange n` and general radius `R` -/

/-- Dyadic scale threshold `⌈log₂ √n⌉` realized via `Nat.clog 2 (Nat.ceil (Real.sqrt n))`. -/
noncomputable def dyadicThreshold (n : ℕ) : ℕ :=
  Nat.clog 2 (Nat.ceil (Real.sqrt n))

/-- Function-level unfolding equation for `dyadicThreshold`. -/
theorem dyadicThreshold_def :
    dyadicThreshold = fun n : ℕ ↦ Nat.clog 2 (Nat.ceil (Real.sqrt n)) := rfl

/-- Key defining lower bound `√n ≤ 2 ^ (dyadicThreshold n)`. -/
theorem sqrt_le_two_pow_dyadicThreshold (n : ℕ) :
    Real.sqrt n ≤ (2 ^ dyadicThreshold n : ℝ) := by
  have h1 : Real.sqrt n ≤ (Nat.ceil (Real.sqrt n) : ℝ) := Nat.le_ceil _
  have h2 : Nat.ceil (Real.sqrt n) ≤ 2 ^ dyadicThreshold n :=
    Nat.le_pow_clog (by norm_num) (Nat.ceil (Real.sqrt n))
  exact h1.trans (by exact_mod_cast h2)

/-- Strict upper bound `2 ^ (dyadicThreshold n) < 2 * √n` for all `n ≥ 1`. -/
theorem two_pow_dyadicThreshold_lt_two_mul_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (2 ^ dyadicThreshold n : ℝ) < 2 * Real.sqrt n := by
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
  rcases eq_or_lt_of_le hsqrt1 with h1 | hgt1
  · have hclog : dyadicThreshold n = 0 := by
      rw [dyadicThreshold, ← h1, Nat.ceil_one, Nat.clog_one_right]
    rw [hclog, pow_zero]
    linarith
  · have hceil_gt : 1 < Nat.ceil (Real.sqrt n) := by
      by_contra hle
      have h1 : (Nat.ceil (Real.sqrt n) : ℝ) ≤ 1 := by exact_mod_cast not_lt.mp hle
      have h2 : Real.sqrt n ≤ 1 := (Nat.le_ceil _).trans h1
      linarith
    have hpos : 0 < dyadicThreshold n := Nat.clog_pos (by norm_num) hceil_gt
    have hlt_ceil : 2 ^ (dyadicThreshold n - 1) < Nat.ceil (Real.sqrt n) :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (Nat.sub_lt hpos zero_lt_one)
    have hlt_sqrt : (2 ^ (dyadicThreshold n - 1) : ℝ) < Real.sqrt n := by
      simpa using (Nat.lt_ceil.mp hlt_ceil)
    have hsplit : dyadicThreshold n = (dyadicThreshold n - 1) + 1 := by omega
    rw [hsplit, pow_succ']
    linarith

/-- For `V < dyadicThreshold n`, `2 ^ V < √n`. -/
theorem two_pow_lt_sqrt_of_lt_dyadicThreshold {n V : ℕ} (hV : V < dyadicThreshold n) :
    (2 ^ V : ℝ) < Real.sqrt n := by
  have hlt_ceil : 2 ^ V < Nat.ceil (Real.sqrt n) :=
    (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hV
  simpa using (Nat.lt_ceil.mp hlt_ceil)

/-- Sharp upper bound for all `V ≥ dyadicThreshold n`:
`coveredIntersectionsCount V x (radioRange n) ≤ 2 ^ (V - dyadicThreshold n + 2)`. -/
theorem coveredIntersectionsCount_le_two_pow_add_two {n V : ℕ} (hn : 1 ≤ n)
    (hV : dyadicThreshold n ≤ V) (x : ℝ) :
    coveredIntersectionsCount V x (radioRange n) ≤ 2 ^ (V - dyadicThreshold n + 2) := by
  refine coveredIntersectionsCount_upper_strict_aux (radioRange_pos hn) ?_
  rw [radioRange_apply, mul_one_div, div_le_iff₀ (by positivity)]
  have hsqrt : (2 ^ dyadicThreshold n : ℝ) < 2 * Real.sqrt n :=
    two_pow_dyadicThreshold_lt_two_mul_sqrt hn
  have hpow_nat : 2 ^ (V + 1) = 2 * 2 ^ (V - dyadicThreshold n) * 2 ^ dyadicThreshold n := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have hpow : (2 ^ (V + 1) : ℝ) =
      2 * (2 ^ (V - dyadicThreshold n) : ℝ) * (2 ^ dyadicThreshold n : ℝ) := by
    exact_mod_cast hpow_nat
  have hpowR : ((2 ^ (V - dyadicThreshold n + 2) : ℕ) : ℝ) * Real.sqrt n =
      2 * (2 ^ (V - dyadicThreshold n) : ℝ) * (2 * Real.sqrt n) := by
    push_cast
    rw [pow_succ, pow_succ']
    ring
  rw [hpow, hpowR]
  exact mul_le_mul_of_nonneg_left hsqrt.le (by positivity)

/-- Sharp upper bound for all `V < dyadicThreshold n`:
`coveredIntersectionsCount V x (radioRange n) ≤ 2`. -/
theorem coveredIntersectionsCount_le_two_of_lt {n V : ℕ} (hn : 1 ≤ n)
    (hV : V < dyadicThreshold n) (x : ℝ) :
    coveredIntersectionsCount V x (radioRange n) ≤ 2 := by
  refine coveredIntersectionsCount_upper_strict_aux (radioRange_pos hn) ?_
  rw [radioRange_apply, mul_one_div, div_le_iff₀ (by positivity)]
  have h2V : ((2 : ℕ) : ℝ) * Real.sqrt n = 2 * Real.sqrt n := by norm_num
  rw [h2V, pow_succ']
  linarith [two_pow_lt_sqrt_of_lt_dyadicThreshold hV]

/-- Strong upper bound for `V + 1 < dyadicThreshold n`:
`coveredIntersectionsCount V x (radioRange n) ≤ 1`. -/
theorem coveredIntersectionsCount_le_one_of_add_one_lt {n V : ℕ} (hn : 1 ≤ n)
    (hV : V + 1 < dyadicThreshold n) (x : ℝ) :
    coveredIntersectionsCount V x (radioRange n) ≤ 1 := by
  refine coveredIntersectionsCount_upper_strict_aux (radioRange_pos hn) ?_
  rw [radioRange_apply, mul_one_div, div_le_iff₀ (by positivity), Nat.cast_one, one_mul]
  exact (two_pow_lt_sqrt_of_lt_dyadicThreshold hV).le

/-- Lower bound `2 ^ (V - dyadicThreshold n) ≤ coveredIntersectionsCount V x (radioRange n)`
for `V ≥ dyadicThreshold n` and `x ∈ [0, 1]`. -/
theorem two_pow_sub_le_coveredIntersectionsCount {n V : ℕ} (hn : 1 ≤ n)
    (hV : dyadicThreshold n ≤ V) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    2 ^ (V - dyadicThreshold n) ≤ coveredIntersectionsCount V x (radioRange n) := by
  have hsqrt_le : Real.sqrt n ≤ (2 ^ dyadicThreshold n : ℝ) :=
    sqrt_le_two_pow_dyadicThreshold n
  have hpow_nat : 2 ^ V = 2 ^ (V - dyadicThreshold n) * 2 ^ dyadicThreshold n := by
    rw [← pow_add]
    congr 1
    omega
  have hle_mul : ((2 ^ (V - dyadicThreshold n) : ℕ) : ℝ) ≤ (2 ^ V : ℝ) * radioRange n := by
    rw [radioRange_apply, mul_one_div, le_div_iff₀ (by positivity)]
    have hpow_real : (2 ^ V : ℝ) =
        ((2 ^ (V - dyadicThreshold n) : ℕ) : ℝ) * (2 ^ dyadicThreshold n : ℝ) := by
      exact_mod_cast hpow_nat
    rw [hpow_real]
    exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
  exact (Nat.le_floor hle_mul).trans
    (floor_two_pow_mul_le_coveredIntersectionsCount hx.1 hx.2
      (radioRange_pos hn) (radioRange_le_one hn))

/-- General dyadic radius threshold `⌈log₂(1 / R)⌉` realized via `Nat.clog 2 (Nat.ceil (1 / R))`
for `R ∈ (0, 1]`. -/
noncomputable def dyadicRadiusThreshold (R : ℝ) : ℕ :=
  Nat.clog 2 (Nat.ceil (1 / R))

/-- Function-level unfolding equation for `dyadicRadiusThreshold`. -/
theorem dyadicRadiusThreshold_def :
    dyadicRadiusThreshold = fun R : ℝ ↦ Nat.clog 2 (Nat.ceil (1 / R)) := rfl

/-- Agreement `dyadicRadiusThreshold (radioRange n) = dyadicThreshold n` for `1 ≤ n`. -/
theorem dyadicRadiusThreshold_radioRange {n : ℕ} (hn : 1 ≤ n) :
    dyadicRadiusThreshold (radioRange n) = dyadicThreshold n := by
  have hpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  simp [dyadicRadiusThreshold, dyadicThreshold, radioRange_apply]

/-- Defining lower bound `1 / R ≤ 2 ^ (dyadicRadiusThreshold R)` for any `R : ℝ`. -/
theorem one_div_le_two_pow_dyadicRadiusThreshold (R : ℝ) :
    1 / R ≤ (2 ^ dyadicRadiusThreshold R : ℝ) := by
  have h1 : 1 / R ≤ (Nat.ceil (1 / R) : ℝ) := Nat.le_ceil _
  have h2 : Nat.ceil (1 / R) ≤ 2 ^ dyadicRadiusThreshold R :=
    Nat.le_pow_clog (by norm_num) (Nat.ceil (1 / R))
  exact h1.trans (by exact_mod_cast h2)

/-- Strict upper bound `2 ^ (dyadicRadiusThreshold R) < 2 / R` for `0 < R ≤ 1`. -/
theorem two_pow_dyadicRadiusThreshold_lt_two_div {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) :
    (2 ^ dyadicRadiusThreshold R : ℝ) < 2 / R := by
  have hinv1 : 1 ≤ 1 / R := one_le_div hR0 |>.mpr hR1
  rcases eq_or_lt_of_le hinv1 with h1 | hgt1
  · have hclog : dyadicRadiusThreshold R = 0 := by
      rw [dyadicRadiusThreshold, ← h1, Nat.ceil_one, Nat.clog_one_right]
    rw [hclog, pow_zero]
    have h2 : 2 / R = 2 * (1 / R) := by ring
    linarith
  · have hceil_gt : 1 < Nat.ceil (1 / R) := by
      by_contra hle
      have h1 : (Nat.ceil (1 / R) : ℝ) ≤ 1 := by exact_mod_cast not_lt.mp hle
      have h2 : 1 / R ≤ 1 := (Nat.le_ceil _).trans h1
      linarith
    have hpos : 0 < dyadicRadiusThreshold R := Nat.clog_pos (by norm_num) hceil_gt
    have hlt_ceil : 2 ^ (dyadicRadiusThreshold R - 1) < Nat.ceil (1 / R) :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (Nat.sub_lt hpos zero_lt_one)
    have hlt_inv : (2 ^ (dyadicRadiusThreshold R - 1) : ℝ) < 1 / R := by
      simpa using (Nat.lt_ceil.mp hlt_ceil)
    have hsplit : dyadicRadiusThreshold R = (dyadicRadiusThreshold R - 1) + 1 := by omega
    rw [hsplit, pow_succ']
    have h2 : 2 / R = 2 * (1 / R) := by ring
    linarith

/-- Lower bound `2 ^ (V - dyadicRadiusThreshold R) ≤ coveredIntersectionsCount V x R`
for `0 < R ≤ 1`, `x ∈ [0, 1]`, and `V ≥ dyadicRadiusThreshold R`. -/
theorem two_pow_sub_le_coveredIntersectionsCount_radius {V : ℕ} {x R : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hR0 : 0 < R) (hR1 : R ≤ 1)
    (hV : dyadicRadiusThreshold R ≤ V) :
    2 ^ (V - dyadicRadiusThreshold R) ≤ coveredIntersectionsCount V x R := by
  have hinv_le : 1 / R ≤ (2 ^ dyadicRadiusThreshold R : ℝ) :=
    one_div_le_two_pow_dyadicRadiusThreshold R
  have hpow_nat : 2 ^ V = 2 ^ (V - dyadicRadiusThreshold R) * 2 ^ dyadicRadiusThreshold R := by
    rw [← pow_add]
    congr 1
    omega
  have hle_mul : ((2 ^ (V - dyadicRadiusThreshold R) : ℕ) : ℝ) ≤ (2 ^ V : ℝ) * R := by
    have h1 : 1 ≤ (2 ^ dyadicRadiusThreshold R : ℝ) * R := (div_le_iff₀ hR0).mp hinv_le
    have hpow_real : (2 ^ V : ℝ) =
        ((2 ^ (V - dyadicRadiusThreshold R) : ℕ) : ℝ) * (2 ^ dyadicRadiusThreshold R : ℝ) := by
      exact_mod_cast hpow_nat
    calc ((2 ^ (V - dyadicRadiusThreshold R) : ℕ) : ℝ)
        = ((2 ^ (V - dyadicRadiusThreshold R) : ℕ) : ℝ) * 1 := (mul_one _).symm
      _ ≤ ((2 ^ (V - dyadicRadiusThreshold R) : ℕ) : ℝ) *
            ((2 ^ dyadicRadiusThreshold R : ℝ) * R) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 ^ V : ℝ) * R := by rw [hpow_real, mul_assoc]
  exact (Nat.le_floor hle_mul).trans
    (floor_two_pow_mul_le_coveredIntersectionsCount hx.1 hx.2 hR0 hR1)

end Papers.arxiv_2102_03040
