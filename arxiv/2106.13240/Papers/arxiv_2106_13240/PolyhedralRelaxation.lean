module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sleiman Mhanna, Isam Saedi, Pierluigi
   Mancarella, "Iterative LP-based Methods for the Multiperiod Optimal Electricity and Gas Flow
   Problem", arXiv:2106.13240 (v1), https://arxiv.org/abs/2106.13240, DOI:
   https://doi.org/10.1109/TPWRS.2021.3092760. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Papers.arxiv_2106_13240.Model
public import Papers.arxiv_2106_13240.PolyhedralEnvelopes

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifted Polyhedral RSOC Approximation and LP Relaxation of the MOEGF Problem

Formalization of Sections IV-D and IV-E (`(26)`–`(27g)`, ``, ``)
of `arXiv:2106.13240v1`:

1. **Ben-Tal–Nemirovski / Mhanna lifted polyhedral outer approximation (`(26)`,
   ``)**: `IsBtnLorentzLifted`, `lorentz2DLiftedPolyhedron`, and
   `rsocLiftedPolyhedron` targeting `ProperCone.rotatedSecondOrderCone`, with both inner cone
   inclusion (`mem_lorentz2DLiftedPolyhedron_of_sq_add_sq_le`,
   `mem_rsocLiftedPolyhedron_of_sq_add_sq_le`,
   `mem_rsocLiftedPolyhedron_of_mem_rotatedSecondOrderCone`) and outer-approximation accuracy
   bounds (`norm_le_of_mem_lorentz2DLiftedPolyhedron`,
   `sq_add_sq_le_of_mem_rsocLiftedPolyhedron`).
2. **Generator-pair partition (`N = ⌊|G|/2⌋ + ⌈|G|/2 - ⌊|G|/2⌋⌉`)**: `GenPairPartition`,
   `nat_pair_count_eq_floor_ceil`, `canonicalGenPairPartition`, `sampleGenPairPartition`, and
   the odd-cardinality witness `oddFiveGenPairPartition`.
3. **Polyhedral LP relaxation `OEGF_Poly` (`(27a)`–`(27g)`, ``)**:
   `PolyDispatch`, `polyObjective`, `IsPolyFeasible`, `isPolyFeasible_of_isMoegfFeasible`,
   `poly_relaxation_lower_bound`, `poly_relaxation_lower_bound_canonical`, and
   `isPolyFeasible_sampleDispatch`.

## Source correspondence (`arXiv:2106.13240v1`)

* Equation `(26)` (``, Section IV-D): `btnAngle`, `IsBtnLorentzLifted`,
  `lorentz2DLiftedPolyhedron`, `rsocLiftedPolyhedron`,
  `mem_lorentz2DLiftedPolyhedron_of_sq_add_sq_le`, `norm_le_of_mem_lorentz2DLiftedPolyhedron`,
  `mem_rsocLiftedPolyhedron_of_sq_add_sq_le`, `sq_add_sq_le_of_mem_rsocLiftedPolyhedron`,
  `mem_rsocLiftedPolyhedron_of_mem_rotatedSecondOrderCone`,
  `mem_rsocLiftedPolyhedron_of_half_rotatedSecondOrderCone`, `GenPairPartition`,
  `nat_pair_count_eq_floor_ceil`, `canonicalGenPairPartition`, `oddFiveGenPairPartition`.
* Problem `(27)` (``, `(27a)`–`(27g)`, Section IV-E): `PolyDispatch`,
  `polyObjective`, `IsPolyFeasible`, `isPolyFeasible_of_isMoegfFeasible`,
  `poly_relaxation_lower_bound`, `poly_relaxation_lower_bound_canonical`,
  `sampleGenPairPartition`, `isPolyFeasible_sampleDispatch`.

## Formalization Notes

* Section IV-E lines 456–457 (`(27e)`, ``): omits outer parentheses
  around `conv((℘_m^t)^2) - conv((℘_n^t)^2)` multiplied by `Φ_{mn}`.
-/

namespace Papers.arxiv_2106_13240

@[expose] public section

open Set

section LiftedPolyhedralRSOC

/-! ### IV-D. Ben-Tal–Nemirovski Lifted RSOC Approximation (`(26)`, ``) -/

/-- Step angle `θ_j = π / 2^(j + 2)` in the Ben-Tal–Nemirovski lifted polyhedral outer
approximation of the 2D Lorentz cone `‖(x, y)‖_2 ≤ t`. -/
noncomputable def btnAngle (j : ℕ) : ℝ := Real.pi / (2 : ℝ) ^ (j + 2)

/-- Lifted linear constraints defining the Ben-Tal–Nemirovski `K`-step polyhedral outer
approximation of `{(x, y, t) | √(x^2 + y^2) ≤ t}`, closed at level `K` by the two supporting
tangent halfspaces `ξ_K ≤ t` and `cos(π / 2^(K + 1)) ξ_K + sin(π / 2^(K + 1)) η_K ≤ t`. -/
def IsBtnLorentzLifted (K : ℕ) (x y t : ℝ) (ξ η : Fin (K + 1) → ℝ) : Prop :=
  x ≤ ξ 0 ∧ -x ≤ ξ 0 ∧ y ≤ η 0 ∧ -y ≤ η 0 ∧
  (∀ j : Fin K,
    ξ j.succ = Real.cos (btnAngle j.val) * ξ j.castSucc +
      Real.sin (btnAngle j.val) * η j.castSucc ∧
    -Real.sin (btnAngle j.val) * ξ j.castSucc +
      Real.cos (btnAngle j.val) * η j.castSucc ≤ η j.succ ∧
    Real.sin (btnAngle j.val) * ξ j.castSucc -
      Real.cos (btnAngle j.val) * η j.castSucc ≤ η j.succ) ∧
  ξ (Fin.last K) ≤ t ∧
  Real.cos (Real.pi / (2 : ℝ) ^ (K + 1)) * ξ (Fin.last K) +
    Real.sin (Real.pi / (2 : ℝ) ^ (K + 1)) * η (Fin.last K) ≤ t

/-- Projected Ben-Tal–Nemirovski polyhedral outer approximation of the 2D Lorentz cone. -/
def lorentz2DLiftedPolyhedron (K : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ ξ η : Fin (K + 1) → ℝ, IsBtnLorentzLifted K q.1 q.2.1 q.2.2 ξ η}

/-- Lifted Ben-Tal–Nemirovski / Mhanna polyhedral outer approximation of the rotated second-order
cone `{ (p_1, p_2, δ) | p_1^2 + p_2^2 ≤ δ }`. -/
def rsocLiftedPolyhedron (K : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {q | 0 ≤ q.2.2 ∧ ∃ r : ℝ,
    (q.1, q.2.1, r) ∈ lorentz2DLiftedPolyhedron K ∧
    (r, (q.2.2 - 1) / 2, (q.2.2 + 1) / 2) ∈ lorentz2DLiftedPolyhedron K}

private lemma btnAngle_pos (j : ℕ) : 0 < btnAngle j := by
  unfold btnAngle
  have hpi := Real.pi_pos
  positivity

private lemma btnAngle_le_pi_div_four (j : ℕ) : btnAngle j ≤ Real.pi / 4 := by
  unfold btnAngle
  apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
  have hpow : (4 : ℝ) = (2 : ℝ) ^ (0 + 2) := by norm_num
  rw [hpow]
  exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (Nat.zero_le j) 2)

private lemma sin_btnAngle_pos (j : ℕ) : 0 < Real.sin (btnAngle j) :=
  Real.sin_pos_of_pos_of_lt_pi (btnAngle_pos j)
    ((btnAngle_le_pi_div_four j).trans_lt (by linarith [Real.pi_pos]))

/-- Strict positivity of `cos (btnAngle j)` for every lifting level `j : ℕ`. -/
lemma cos_btnAngle_pos (j : ℕ) : 0 < Real.cos (btnAngle j) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [btnAngle_pos j, Real.pi_pos],
    (btnAngle_le_pi_div_four j).trans_lt (by linarith [Real.pi_pos])⟩

private noncomputable def btnPairSeq (x y : ℝ) : ℕ → ℝ × ℝ
  | 0 => (|x|, |y|)
  | j + 1 =>
      let prev := btnPairSeq x y j
      (Real.cos (btnAngle j) * prev.1 + Real.sin (btnAngle j) * prev.2,
       |-Real.sin (btnAngle j) * prev.1 + Real.cos (btnAngle j) * prev.2|)

/-- Inner Lorentz-cone inclusion: every `(x, y, t)` with `0 ≤ t` and `x^2 + y^2 ≤ t^2` lies inside
`lorentz2DLiftedPolyhedron K`. -/
theorem mem_lorentz2DLiftedPolyhedron_of_sq_add_sq_le (K : ℕ) {x y t : ℝ}
    (ht : 0 ≤ t) (hsq : x ^ 2 + y ^ 2 ≤ t ^ 2) :
    (x, y, t) ∈ lorentz2DLiftedPolyhedron K := by
  let ξSeq : ℕ → ℝ := fun j ↦ (btnPairSeq x y j).1
  let ηSeq : ℕ → ℝ := fun j ↦ (btnPairSeq x y j).2
  have hinv : ∀ j : ℕ, 0 ≤ ξSeq j ∧ 0 ≤ ηSeq j ∧ ξSeq j ^ 2 + ηSeq j ^ 2 = x ^ 2 + y ^ 2 := by
    intro j
    induction j with
    | zero =>
        simp only [ξSeq, ηSeq, btnPairSeq, abs_nonneg, sq_abs, true_and]
    | succ j ih =>
        rcases ih with ⟨hξj, hηj, hsum⟩
        have hs := (sin_btnAngle_pos j).le
        have hc := (cos_btnAngle_pos j).le
        refine ⟨add_nonneg (mul_nonneg hc hξj) (mul_nonneg hs hηj), by simp [ηSeq, btnPairSeq], ?_⟩
        simp only [ξSeq, ηSeq, btnPairSeq, sq_abs]
        have hsc := Real.sin_sq_add_cos_sq (btnAngle j)
        calc
          (Real.cos (btnAngle j) * (btnPairSeq x y j).1 +
              Real.sin (btnAngle j) * (btnPairSeq x y j).2) ^ 2 +
            (-Real.sin (btnAngle j) * (btnPairSeq x y j).1 +
              Real.cos (btnAngle j) * (btnPairSeq x y j).2) ^ 2
              = (Real.sin (btnAngle j) ^ 2 + Real.cos (btnAngle j) ^ 2) *
                  ((btnPairSeq x y j).1 ^ 2 + (btnPairSeq x y j).2 ^ 2) := by ring
          _ = x ^ 2 + y ^ 2 := by rw [hsc, one_mul]; exact hsum
  refine ⟨fun j ↦ ξSeq j.val, fun j ↦ ηSeq j.val, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fin.val_zero, ξSeq, btnPairSeq, le_abs_self]
  · simp only [Fin.val_zero, ξSeq, btnPairSeq, neg_le_abs]
  · simp only [Fin.val_zero, ηSeq, btnPairSeq, le_abs_self]
  · simp only [Fin.val_zero, ηSeq, btnPairSeq, neg_le_abs]
  · intro j
    simp only [Fin.val_succ, Fin.val_castSucc, ξSeq, ηSeq, btnPairSeq, true_and]
    exact ⟨le_abs_self _, (le_of_eq (by ring)).trans (neg_le_abs _)⟩
  · simp only [Fin.val_last]
    rcases hinv K with ⟨hξK, hηK, _⟩
    exact (sq_le_sq₀ hξK ht).mp (by nlinarith [sq_nonneg (ηSeq K)])
  · simp only [Fin.val_last]
    rcases hinv K with ⟨hξK, hηK, hsum⟩
    let α := Real.pi / (2 : ℝ) ^ (K + 1)
    have hα_pos : 0 < α := by unfold α; have := Real.pi_pos; positivity
    have hα_le : α ≤ Real.pi / 2 := by
      unfold α
      apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      have h2 : (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
      nth_rw 1 [h2]
      exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le K))
    have hcα : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hα_le⟩
    have hsα : 0 ≤ Real.sin α :=
      Real.sin_nonneg_of_nonneg_of_le_pi hα_pos.le (by linarith [Real.pi_pos])
    have hcomb_nn : 0 ≤ Real.cos α * ξSeq K + Real.sin α * ηSeq K := by positivity
    have hcomb_sq : (Real.cos α * ξSeq K + Real.sin α * ηSeq K) ^ 2 ≤ t ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq α
      have hcs : (Real.cos α * ξSeq K + Real.sin α * ηSeq K) ^ 2 +
          (Real.sin α * ξSeq K - Real.cos α * ηSeq K) ^ 2 =
          (Real.sin α ^ 2 + Real.cos α ^ 2) * (ξSeq K ^ 2 + ηSeq K ^ 2) := by ring
      rw [hsc, one_mul, hsum] at hcs
      nlinarith [sq_nonneg (Real.sin α * ξSeq K - Real.cos α * ηSeq K)]
    exact (sq_le_sq₀ hcomb_nn ht).mp hcomb_sq

/-- Outer-approximation accuracy bound for `lorentz2DLiftedPolyhedron`: every `(x, y, t)` in
`lorentz2DLiftedPolyhedron K` satisfies `0 ≤ t` and
`√(x^2 + y^2) * cos (π / 2^(K + 2)) ≤ t`. -/
theorem norm_le_of_mem_lorentz2DLiftedPolyhedron (K : ℕ) {x y t : ℝ}
    (hmem : (x, y, t) ∈ lorentz2DLiftedPolyhedron K) :
    0 ≤ t ∧ Real.sqrt (x ^ 2 + y ^ 2) * Real.cos (btnAngle K) ≤ t := by
  rcases hmem with ⟨ξ, η, hx1, hx2, hy1, hy2, hstep, htop0, htop1⟩
  dsimp only at hx1 hx2 hy1 hy2 htop0 htop1
  let Δ : ℝ := Real.pi / (2 : ℝ) ^ (K + 1)
  have hΔ_pos : 0 < Δ := by unfold Δ; have := Real.pi_pos; positivity
  have hη_nn : ∀ j : Fin (K + 1), 0 ≤ η j := by
    intro ⟨j, hj⟩
    cases j with
    | zero =>
        have h0 : (⟨0, hj⟩ : Fin (K + 1)) = 0 := rfl
        rw [h0]; linarith
    | succ m =>
        have hmK : m < K := Nat.lt_of_succ_lt_succ hj
        have hprev := hstep ⟨m, hmK⟩
        have hsucc : (⟨m + 1, hj⟩ : Fin (K + 1)) = (⟨m, hmK⟩ : Fin K).succ := rfl
        rw [hsucc]
        linarith [hprev.2.1, hprev.2.2]
  have hξ_nn : ∀ j : Fin (K + 1), 0 ≤ ξ j := by
    intro ⟨j, hj⟩
    induction j with
    | zero =>
        have h0 : (⟨0, hj⟩ : Fin (K + 1)) = 0 := rfl
        rw [h0]; linarith
    | succ j ih =>
        have hjK : j < K := Nat.lt_of_succ_lt_succ hj
        have hst := hstep ⟨j, hjK⟩
        have hc := (cos_btnAngle_pos j).le
        have hs := (sin_btnAngle_pos j).le
        have hξj : 0 ≤ ξ (⟨j, hjK⟩ : Fin K).castSucc := ih (Nat.lt_trans hjK (Nat.lt_succ_self K))
        have hηj : 0 ≤ η (⟨j, hjK⟩ : Fin K).castSucc := hη_nn _
        have hsucc : (⟨j + 1, hj⟩ : Fin (K + 1)) = (⟨j, hjK⟩ : Fin K).succ := rfl
        rw [hsucc, hst.1]
        positivity
  have ht_nn : 0 ≤ t := (hξ_nn (Fin.last K)).trans htop0
  have hrays : ∀ d : ℕ, (hd : d ≤ K) → ∀ r : ℕ, r ≤ 2 ^ d →
      Real.cos ((r : ℝ) * Δ) * ξ ⟨K - d, Nat.lt_succ_of_le (Nat.sub_le K d)⟩ +
        Real.sin ((r : ℝ) * Δ) * η ⟨K - d, Nat.lt_succ_of_le (Nat.sub_le K d)⟩ ≤ t := by
    intro d hd
    induction d with
    | zero =>
        intro r hr
        have hr_cases : r = 0 ∨ r = 1 := by omega
        rcases hr_cases with rfl | rfl
        · simpa [Fin.last] using htop0
        · simpa [Δ, Fin.last] using htop1
    | succ d ih =>
        intro r hr
        have hd_lt : d < K := Nat.lt_of_succ_le hd
        let m : ℕ := K - (d + 1)
        have hm_lt : m < K := by omega
        have hm_succ : m + 1 = K - d := by omega
        have hst := hstep ⟨m, hm_lt⟩
        have hθ_eq : btnAngle m = (2 ^ d : ℝ) * Δ := by
          simp only [btnAngle, Δ]
          have hK : K + 1 = (m + 2) + d := by omega
          have hpow : (2 : ℝ) ^ (K + 1) = (2 : ℝ) ^ (m + 2) * (2 : ℝ) ^ d := by
            rw [hK, pow_add]
          have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
          rw [hpow, mul_div_assoc', mul_comm (2 ^ d : ℝ) Real.pi,
            mul_div_mul_right Real.pi ((2 : ℝ) ^ (m + 2)) h2d]
        let q : ℕ := 2 ^ d
        have hsin_nonneg : ∀ u : ℕ, u ≤ 2 * q → 0 ≤ Real.sin ((u : ℝ) * Δ) := by
          intro u hu
          apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          have hu_le : (u : ℝ) ≤ (2 ^ (K + 1) : ℝ) := by
            have hu_nat : u ≤ 2 ^ (K + 1) := hu.trans (by
              have h2q : 2 * q = 2 ^ (d + 1) := by simp [q, Nat.pow_succ, Nat.mul_comm]
              rw [h2q]
              exact Nat.pow_le_pow_right (by norm_num) (Nat.le_trans hd (Nat.le_succ K)))
            exact_mod_cast hu_nat
          calc (u : ℝ) * Δ ≤ (2 ^ (K + 1) : ℝ) * (Real.pi / (2 ^ (K + 1) : ℝ)) :=
                mul_le_mul_of_nonneg_right hu_le hΔ_pos.le
            _ = Real.pi := mul_div_cancel₀ _ (by positivity)
        by_cases hrq : r ≤ q
        · let s : ℕ := q - r
          have hs_le : s ≤ 2 ^ d := Nat.sub_le q r
          have hih := ih hd_lt.le s hs_le
          have hsub_angle : btnAngle m - (s : ℝ) * Δ = (r : ℝ) * Δ := by
            rw [hθ_eq]
            have hsr : (q : ℝ) - (s : ℝ) = (r : ℝ) := by
              exact_mod_cast (by omega : q - s = r)
            calc (2 ^ d : ℝ) * Δ - (s : ℝ) * Δ = ((q : ℝ) - (s : ℝ)) * Δ := by simp [q]; ring
              _ = (r : ℝ) * Δ := by rw [hsr]
          have hsin_s : 0 ≤ Real.sin ((s : ℝ) * Δ) :=
            hsin_nonneg s (hs_le.trans (Nat.le_mul_of_pos_left _ (by norm_num)))
          have hη_lb : Real.sin (btnAngle m) * ξ ⟨m, Nat.lt_succ_of_lt hm_lt⟩ -
              Real.cos (btnAngle m) * η ⟨m, Nat.lt_succ_of_lt hm_lt⟩ ≤
              η ⟨m + 1, Nat.succ_lt_succ hm_lt⟩ := hst.2.2
          have hξ_eq : ξ ⟨m + 1, Nat.succ_lt_succ hm_lt⟩ =
              Real.cos (btnAngle m) * ξ ⟨m, Nat.lt_succ_of_lt hm_lt⟩ +
              Real.sin (btnAngle m) * η ⟨m, Nat.lt_succ_of_lt hm_lt⟩ := hst.1
          have hidx1 : (⟨K - d, Nat.lt_succ_of_le (Nat.sub_le K d)⟩ : Fin (K + 1)) =
              ⟨m + 1, Nat.succ_lt_succ hm_lt⟩ := by ext; exact hm_succ.symm
          rw [hidx1, hξ_eq] at hih
          have htrig : Real.cos ((s : ℝ) * Δ) *
              (Real.cos (btnAngle m) * ξ ⟨m, Nat.lt_succ_of_lt hm_lt⟩ +
                Real.sin (btnAngle m) * η ⟨m, Nat.lt_succ_of_lt hm_lt⟩) +
              Real.sin ((s : ℝ) * Δ) *
                (Real.sin (btnAngle m) * ξ ⟨m, Nat.lt_succ_of_lt hm_lt⟩ -
                  Real.cos (btnAngle m) * η ⟨m, Nat.lt_succ_of_lt hm_lt⟩) =
              Real.cos (btnAngle m - (s : ℝ) * Δ) * ξ ⟨m, Nat.lt_succ_of_lt hm_lt⟩ +
              Real.sin (btnAngle m - (s : ℝ) * Δ) * η ⟨m, Nat.lt_succ_of_lt hm_lt⟩ := by
            rw [Real.cos_sub, Real.sin_sub]; ring
          have hstep_le : Real.cos ((r : ℝ) * Δ) * ξ ⟨m, Nat.lt_succ_of_lt hm_lt⟩ +
              Real.sin ((r : ℝ) * Δ) * η ⟨m, Nat.lt_succ_of_lt hm_lt⟩ ≤ t := by
            rw [← hsub_angle, ← htrig]
            nlinarith [mul_le_mul_of_nonneg_left hη_lb hsin_s]
          simpa [m] using hstep_le
        · push Not at hrq
          let s : ℕ := r - q
          have hs_le : s ≤ 2 ^ d := by
            have : r ≤ 2 * q := by simpa [q, Nat.pow_succ, Nat.mul_comm] using hr
            omega
          have hih := ih hd_lt.le s hs_le
          have hadd_angle : btnAngle m + (s : ℝ) * Δ = (r : ℝ) * Δ := by
            rw [hθ_eq]
            have hsr : (q : ℝ) + (s : ℝ) = (r : ℝ) := by
              exact_mod_cast (by omega : q + s = r)
            calc (2 ^ d : ℝ) * Δ + (s : ℝ) * Δ = ((q : ℝ) + (s : ℝ)) * Δ := by simp [q]; ring
              _ = (r : ℝ) * Δ := by rw [hsr]
          have hsin_s : 0 ≤ Real.sin ((s : ℝ) * Δ) :=
            hsin_nonneg s (hs_le.trans (Nat.le_mul_of_pos_left _ (by norm_num)))
          have hη_lb : -Real.sin (btnAngle m) * ξ ⟨m, Nat.lt_succ_of_lt hm_lt⟩ +
              Real.cos (btnAngle m) * η ⟨m, Nat.lt_succ_of_lt hm_lt⟩ ≤
              η ⟨m + 1, Nat.succ_lt_succ hm_lt⟩ := hst.2.1
          have hξ_eq : ξ ⟨m + 1, Nat.succ_lt_succ hm_lt⟩ =
              Real.cos (btnAngle m) * ξ ⟨m, Nat.lt_succ_of_lt hm_lt⟩ +
              Real.sin (btnAngle m) * η ⟨m, Nat.lt_succ_of_lt hm_lt⟩ := hst.1
          have hidx1 : (⟨K - d, Nat.lt_succ_of_le (Nat.sub_le K d)⟩ : Fin (K + 1)) =
              ⟨m + 1, Nat.succ_lt_succ hm_lt⟩ := by ext; exact hm_succ.symm
          rw [hidx1, hξ_eq] at hih
          have htrig : Real.cos ((s : ℝ) * Δ) *
              (Real.cos (btnAngle m) * ξ ⟨m, Nat.lt_succ_of_lt hm_lt⟩ +
                Real.sin (btnAngle m) * η ⟨m, Nat.lt_succ_of_lt hm_lt⟩) +
              Real.sin ((s : ℝ) * Δ) *
                (-Real.sin (btnAngle m) * ξ ⟨m, Nat.lt_succ_of_lt hm_lt⟩ +
                  Real.cos (btnAngle m) * η ⟨m, Nat.lt_succ_of_lt hm_lt⟩) =
              Real.cos (btnAngle m + (s : ℝ) * Δ) * ξ ⟨m, Nat.lt_succ_of_lt hm_lt⟩ +
              Real.sin (btnAngle m + (s : ℝ) * Δ) * η ⟨m, Nat.lt_succ_of_lt hm_lt⟩ := by
            rw [Real.cos_add, Real.sin_add]; ring
          have hstep_le : Real.cos ((r : ℝ) * Δ) * ξ ⟨m, Nat.lt_succ_of_lt hm_lt⟩ +
              Real.sin ((r : ℝ) * Δ) * η ⟨m, Nat.lt_succ_of_lt hm_lt⟩ ≤ t := by
            rw [← hadd_angle, ← htrig]
            nlinarith [mul_le_mul_of_nonneg_left hη_lb hsin_s]
          simpa [m] using hstep_le
  have hrays0 : ∀ r : ℕ, r ≤ 2 ^ K →
      Real.cos ((r : ℝ) * Δ) * |x| + Real.sin ((r : ℝ) * Δ) * |y| ≤ t := by
    intro r hr
    have h0 := hrays K le_rfl r hr
    simp only [Nat.sub_self] at h0
    have hcos_nn : 0 ≤ Real.cos ((r : ℝ) * Δ) := by
      apply Real.cos_nonneg_of_mem_Icc
      refine ⟨by linarith [Real.pi_pos, show 0 ≤ (r : ℝ) * Δ by positivity], ?_⟩
      have hr_le : (r : ℝ) ≤ (2 ^ K : ℝ) := by exact_mod_cast hr
      calc (r : ℝ) * Δ ≤ (2 ^ K : ℝ) * (Real.pi / (2 ^ (K + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_right hr_le hΔ_pos.le
        _ = Real.pi / 2 := by rw [pow_succ]; field_simp
    have hsin_nn : 0 ≤ Real.sin ((r : ℝ) * Δ) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      have hr_le : (r : ℝ) ≤ (2 ^ K : ℝ) := by exact_mod_cast hr
      calc (r : ℝ) * Δ ≤ (2 ^ K : ℝ) * (Real.pi / (2 ^ (K + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_right hr_le hΔ_pos.le
        _ = Real.pi / 2 := by rw [pow_succ]; field_simp
        _ ≤ Real.pi := by linarith [Real.pi_pos]
    have hx_abs : |x| ≤ ξ 0 := abs_le.mpr ⟨by linarith [hx2], hx1⟩
    have hy_abs : |y| ≤ η 0 := abs_le.mpr ⟨by linarith [hy2], hy1⟩
    have h1 := mul_le_mul_of_nonneg_left hx_abs hcos_nn
    have h2 := mul_le_mul_of_nonneg_left hy_abs hsin_nn
    have hzero : (⟨0, Nat.lt_succ_of_le (Nat.zero_le K)⟩ : Fin (K + 1)) = 0 := rfl
    rw [hzero] at h0
    linarith
  refine ⟨ht_nn, ?_⟩
  let R : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
  by_cases hR : R = 0
  · rw [show Real.sqrt (x ^ 2 + y ^ 2) = 0 from hR, zero_mul]; exact ht_nn
  · have hR_pos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR)
    let φ : ℝ := if x = 0 then Real.pi / 2 else Real.arctan (|y| / |x|)
    have hφ_bounds : 0 ≤ φ ∧ φ ≤ Real.pi / 2 := by
      dsimp only [φ]
      split_ifs with hx0
      · exact ⟨by positivity, le_rfl⟩
      · exact ⟨Real.arctan_nonneg.mpr (by positivity), (Real.arctan_lt_pi_div_two _).le⟩
    have hpolar : |x| = R * Real.cos φ ∧ |y| = R * Real.sin φ := by
      dsimp only [φ]
      split_ifs with hx0
      · subst hx0
        simp only [abs_zero, Real.cos_pi_div_two, mul_zero, Real.sin_pi_div_two, mul_one, true_and]
        dsimp only [R]
        rw [zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq_eq_abs]
      · have hx_pos : 0 < |x| := abs_pos.mpr hx0
        have hden : Real.sqrt (1 + (|y| / |x|) ^ 2) = R / |x| := by
          have h1 : 1 + (|y| / |x|) ^ 2 = (x ^ 2 + y ^ 2) / |x| ^ 2 := by
            field_simp [hx_pos.ne']
            rw [sq_abs, sq_abs]
          rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hx_pos.le]
        rw [Real.cos_arctan, Real.sin_arctan, hden]
        constructor <;> field_simp [hx_pos.ne', hR_pos.ne']
    let r : ℕ := min ⌊φ / Δ + 1 / 2⌋₊ (2 ^ K)
    have hr_le : r ≤ 2 ^ K := Nat.min_le_right _ _
    have hgrid : |φ - (r : ℝ) * Δ| ≤ btnAngle K := by
      have hhalf : btnAngle K = Δ / 2 := by
        simp only [btnAngle, Δ, show K + 2 = (K + 1) + 1 by omega, pow_succ]
        ring
      rw [hhalf, abs_le]
      have hφ_div_le : φ / Δ ≤ (2 ^ K : ℝ) := by
        calc φ / Δ ≤ (Real.pi / 2) / (Real.pi / (2 : ℝ) ^ (K + 1)) :=
              div_le_div_of_nonneg_right hφ_bounds.2 hΔ_pos.le
          _ = (2 ^ K : ℝ) := by rw [pow_succ]; field_simp
      by_cases hfl : ⌊φ / Δ + 1 / 2⌋₊ ≤ 2 ^ K
      · have hr_eq : r = ⌊φ / Δ + 1 / 2⌋₊ := Nat.min_eq_left hfl
        rw [hr_eq]
        have hnn : 0 ≤ φ / Δ + 1 / 2 := by positivity
        have hlb := Nat.floor_le hnn
        have hub := (Nat.lt_floor_add_one (φ / Δ + 1 / 2)).le
        constructor
        · have : (⌊φ / Δ + 1 / 2⌋₊ : ℝ) * Δ ≤ (φ / Δ + 1 / 2) * Δ :=
            mul_le_mul_of_nonneg_right hlb hΔ_pos.le
          rw [add_mul, div_mul_cancel₀ _ hΔ_pos.ne'] at this
          linarith
        · have : (φ / Δ + 1 / 2) * Δ ≤ ((⌊φ / Δ + 1 / 2⌋₊ : ℝ) + 1) * Δ :=
            mul_le_mul_of_nonneg_right hub hΔ_pos.le
          rw [add_mul, div_mul_cancel₀ _ hΔ_pos.ne', add_mul, one_mul] at this
          linarith
      · push Not at hfl
        have hr_eq : r = 2 ^ K := Nat.min_eq_right hfl.le
        rw [hr_eq]
        have hgt : (2 ^ K : ℝ) + 1 ≤ φ / Δ + 1 / 2 := by
          have hsucc : 2 ^ K + 1 ≤ ⌊φ / Δ + 1 / 2⌋₊ := hfl
          have hcast : ((2 ^ K + 1 : ℕ) : ℝ) ≤ (⌊φ / Δ + 1 / 2⌋₊ : ℝ) := by exact_mod_cast hsucc
          have hlb := Nat.floor_le (by positivity : 0 ≤ φ / Δ + 1 / 2)
          push_cast at hcast
          linarith
        linarith
    have hcos_mono : Real.cos (btnAngle K) ≤ Real.cos (φ - (r : ℝ) * Δ) := by
      rw [← Real.cos_abs (φ - (r : ℝ) * Δ)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        ((btnAngle_le_pi_div_four K).trans (by linarith [Real.pi_pos])) hgrid
    have hray := hrays0 r hr_le
    rw [hpolar.1, hpolar.2] at hray
    have hprod : R * Real.cos (φ - (r : ℝ) * Δ) =
        Real.cos ((r : ℝ) * Δ) * (R * Real.cos φ) +
          Real.sin ((r : ℝ) * Δ) * (R * Real.sin φ) := by
      rw [Real.cos_sub]; ring
    nlinarith [mul_le_mul_of_nonneg_left hcos_mono hR_pos.le]

/-- Inner rotated-SOC inclusion: for every `K : ℕ`, any `(p_1, p_2, δ)` satisfying
`p_1^2 + p_2^2 ≤ δ` belongs to `rsocLiftedPolyhedron K`. -/
theorem mem_rsocLiftedPolyhedron_of_sq_add_sq_le (K : ℕ) {p1 p2 delta : ℝ}
    (hle : p1 ^ 2 + p2 ^ 2 ≤ delta) :
    (p1, p2, delta) ∈ rsocLiftedPolyhedron K := by
  have hdelta : 0 ≤ delta := by nlinarith [sq_nonneg p1, sq_nonneg p2]
  refine ⟨hdelta, Real.sqrt (p1 ^ 2 + p2 ^ 2), ?_, ?_⟩
  · refine mem_lorentz2DLiftedPolyhedron_of_sq_add_sq_le K (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (by positivity)]
  · refine mem_lorentz2DLiftedPolyhedron_of_sq_add_sq_le K (by linarith) ?_
    rw [Real.sq_sqrt (by positivity)]
    nlinarith

/-- Outer-approximation quadratic bound for `rsocLiftedPolyhedron`: every `(p_1, p_2, δ)` in
`rsocLiftedPolyhedron K` satisfies `0 ≤ δ` and
`(p_1^2 + p_2^2) cos(π / 2^(K + 2))^4 ≤ δ + (1 - cos(π / 2^(K + 2))^2) ((δ + 1) / 2)^2`. -/
theorem sq_add_sq_le_of_mem_rsocLiftedPolyhedron (K : ℕ) {p1 p2 delta : ℝ}
    (hmem : (p1, p2, delta) ∈ rsocLiftedPolyhedron K) :
    0 ≤ delta ∧
      (p1 ^ 2 + p2 ^ 2) * Real.cos (btnAngle K) ^ 4 ≤
        delta + (1 - Real.cos (btnAngle K) ^ 2) * ((delta + 1) / 2) ^ 2 := by
  rcases hmem with ⟨hdelta, r, hr1, hr2⟩
  dsimp only at hdelta hr1 hr2
  obtain ⟨_, hbound1⟩ := norm_le_of_mem_lorentz2DLiftedPolyhedron K hr1
  obtain ⟨_, hbound2⟩ := norm_le_of_mem_lorentz2DLiftedPolyhedron K hr2
  let c := Real.cos (btnAngle K)
  have hc_pos : 0 < c := cos_btnAngle_pos K
  have hc_le : c ≤ 1 := Real.cos_le_one _
  have hsq1 : (p1 ^ 2 + p2 ^ 2) * c ^ 2 ≤ r ^ 2 := by
    have hmul := mul_self_le_mul_self (by positivity) hbound1
    calc (p1 ^ 2 + p2 ^ 2) * c ^ 2
        = (Real.sqrt (p1 ^ 2 + p2 ^ 2) * c) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ r ^ 2 := by simpa [sq] using hmul
  have hsq2 : (r ^ 2 + ((delta - 1) / 2) ^ 2) * c ^ 2 ≤ ((delta + 1) / 2) ^ 2 := by
    have hmul := mul_self_le_mul_self (by positivity) hbound2
    calc (r ^ 2 + ((delta - 1) / 2) ^ 2) * c ^ 2
        = (Real.sqrt (r ^ 2 + ((delta - 1) / 2) ^ 2) * c) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ ((delta + 1) / 2) ^ 2 := by simpa [sq] using hmul
  refine ⟨hdelta, ?_⟩
  have hsq1_c : (p1 ^ 2 + p2 ^ 2) * c ^ 4 ≤ r ^ 2 * c ^ 2 := by
    have hpow4 : (p1 ^ 2 + p2 ^ 2) * c ^ 4 = ((p1 ^ 2 + p2 ^ 2) * c ^ 2) * c ^ 2 := by ring
    rw [hpow4]
    exact mul_le_mul_of_nonneg_right hsq1 (sq_nonneg c)
  have hident : ((delta + 1) / 2) ^ 2 - ((delta - 1) / 2) ^ 2 * c ^ 2 =
      c ^ 2 * delta + (1 - c ^ 2) * ((delta + 1) / 2) ^ 2 := by ring
  have hc2_le : c ^ 2 ≤ 1 := by nlinarith
  have hcd_le : c ^ 2 * delta ≤ delta := by nlinarith
  change (p1 ^ 2 + p2 ^ 2) * c ^ 4 ≤ delta + (1 - c ^ 2) * ((delta + 1) / 2) ^ 2
  linarith

/-- Link between `ProperCone.rotatedSecondOrderCone` and `rsocLiftedPolyhedron`: every cone element
`z` projects to `(z.snd.fst, z.snd.snd, 2 * z.fst.fst * z.fst.snd) ∈ rsocLiftedPolyhedron K`. -/
theorem mem_rsocLiftedPolyhedron_of_mem_rotatedSecondOrderCone (K : ℕ)
    {z : WithLp 2 (WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ))}
    (hz : z ∈ ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ))) :
    (z.snd.fst, z.snd.snd, 2 * z.fst.fst * z.fst.snd) ∈ rsocLiftedPolyhedron K := by
  rw [ProperCone.mem_rotatedSecondOrderCone_iff, WithLp.prod_norm_sq_eq_of_L2] at hz
  simp only [Real.norm_eq_abs, sq_abs] at hz
  exact mem_rsocLiftedPolyhedron_of_sq_add_sq_le K hz.2.2

/-- Specialization of `mem_rsocLiftedPolyhedron_of_mem_rotatedSecondOrderCone` for
`((δ, 1 / 2), (p_1, p_2)) ∈ ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ))`. -/
theorem mem_rsocLiftedPolyhedron_of_half_rotatedSecondOrderCone (K : ℕ) {p1 p2 delta : ℝ}
    (hz : WithLp.toLp 2 (WithLp.toLp 2 (delta, (1 / 2 : ℝ)), WithLp.toLp 2 (p1, p2)) ∈
      ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ))) :
    (p1, p2, delta) ∈ rsocLiftedPolyhedron K := by
  have hmem := mem_rsocLiftedPolyhedron_of_mem_rotatedSecondOrderCone K hz
  simpa only [WithLp.toLp_fst, WithLp.toLp_snd, mul_one_div,
    show 2 * delta / 2 = delta by ring] using hmem

end LiftedPolyhedralRSOC

section PolyhedralMOEGF

/-! ### IV-E. Polyhedral LP Relaxation (`(27a)`–`(27g)`, ``) -/

/-- Pairing scheme grouping all electrical generators `Gg ⊕ Gng` into `numPairs` pairs
`(g_1, Option g_2)` for the rotated-SOC quadratic cost lifting. -/
structure GenPairPartition (Gg Gng : Type*) where
  /-- Number of generator pairs `N`. -/
  numPairs : ℕ
  /-- First generator in pair `n`. -/
  fstGen : Fin numPairs → Gg ⊕ Gng
  /-- Optional second generator in pair `n` (`none` for an unpaired odd generator). -/
  sndGen : Fin numPairs → Option (Gg ⊕ Gng)
  /-- Coverage and disjointness: every generator appears in exactly one pair slot. -/
  cover : ∀ g : Gg ⊕ Gng,
    (∃! n : Fin numPairs, fstGen n = g ∨ sndGen n = some g) ∧
    (∀ n : Fin numPairs, ¬ (fstGen n = g ∧ sndGen n = some g))

/-- Equivalence between `(M + 1) / 2` and the floor-plus-ceiling pair count
`⌊M / 2⌋ + ⌈M / 2 - ⌊M / 2⌋⌉`. -/
theorem nat_pair_count_eq_floor_ceil (M : ℕ) :
    (M + 1) / 2 = ⌊(M : ℝ) / 2⌋₊ + ⌈(M : ℝ) / 2 - (⌊(M : ℝ) / 2⌋₊ : ℝ)⌉₊ := by
  rcases Nat.even_or_odd' M with ⟨k, rfl | rfl⟩
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    have hfl : ⌊((2 * k : ℕ) : ℝ) / 2⌋₊ = k := by
      have : ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
      rw [this, Nat.floor_natCast]
    rw [hdiv, hfl]
    have hsub : ((2 * k : ℕ) : ℝ) / 2 - (k : ℝ) = 0 := by push_cast; ring
    rw [hsub, Nat.ceil_zero, add_zero]
  · have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have hfl : ⌊((2 * k + 1 : ℕ) : ℝ) / 2⌋₊ = k := by
      rw [Nat.floor_eq_iff (by positivity)]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hdiv, hfl]
    have hsub : ((2 * k + 1 : ℕ) : ℝ) / 2 - (k : ℝ) = 1 / 2 := by push_cast; ring
    have hcl : ⌈(1 / 2 : ℝ)⌉₊ = 1 := by
      rw [Nat.ceil_eq_iff (by norm_num)]
      norm_num
    rw [hsub, hcl]

/-- Canonical generator-pair partition for arbitrary finite generator index sets `Gg` and `Gng`
into `N = (|G| + 1) / 2 = ⌊|G| / 2⌋ + ⌈|G| / 2 - ⌊|G| / 2⌋⌉` pairs, leaving the last pair's
second slot `none` when `|G|` is odd. -/
noncomputable def canonicalGenPairPartition (Gg Gng : Type*) [Fintype Gg] [Fintype Gng] :
    GenPairPartition Gg Gng :=
  let M := Fintype.card (Gg ⊕ Gng)
  let eqv := Fintype.equivFin (Gg ⊕ Gng)
  { numPairs := (M + 1) / 2
    fstGen := fun n ↦ eqv.symm ⟨2 * n.val, by have := n.isLt; omega⟩
    sndGen := fun n ↦
      if hlt : 2 * n.val + 1 < M then
        some (eqv.symm ⟨2 * n.val + 1, hlt⟩)
      else
        none
    cover := fun g ↦ by
      let idx := eqv g
      let n0 : Fin ((M + 1) / 2) := ⟨idx.val / 2, by have := idx.isLt; omega⟩
      refine ⟨⟨n0, ?_, ?_⟩, ?_⟩
      · by_cases heven : idx.val % 2 = 0
        · left
          have hval : 2 * n0.val = idx.val := by dsimp [n0]; omega
          have hfin : (⟨2 * n0.val, by have := n0.isLt; omega⟩ : Fin M) = idx := Fin.ext hval
          rw [hfin]
          exact eqv.symm_apply_apply g
        · right
          have hval : 2 * n0.val + 1 = idx.val := by dsimp [n0]; omega
          have hlt : 2 * n0.val + 1 < M := by rw [hval]; exact idx.isLt
          simp only [hlt, ↓reduceDIte]
          congr 1
          have hfin : (⟨2 * n0.val + 1, hlt⟩ : Fin M) = idx := Fin.ext hval
          rw [hfin]
          exact eqv.symm_apply_apply g
      · intro n hn
        rcases hn with hfst | hsnd
        · have happ := congrArg eqv hfst
          simp only [Equiv.apply_symm_apply] at happ
          have hval : 2 * n.val = idx.val := congrArg Fin.val happ
          ext; dsimp [n0]; omega
        · split_ifs at hsnd with hlt
          · injection hsnd with hsnd'
            have happ := congrArg eqv hsnd'
            simp only [Equiv.apply_symm_apply] at happ
            have hval : 2 * n.val + 1 = idx.val := congrArg Fin.val happ
            ext; dsimp [n0]; omega
      · intro n ⟨hfst, hsnd⟩
        split_ifs at hsnd with hlt
        · injection hsnd with hsnd'
          have h1 := congrArg eqv hfst
          have h2 := congrArg eqv hsnd'
          simp only [Equiv.apply_symm_apply] at h1 h2
          have hv1 : 2 * n.val = (eqv g).val := congrArg Fin.val h1
          have hv2 : 2 * n.val + 1 = (eqv g).val := congrArg Fin.val h2
          omega }

/-- Decision vector for the polyhedral LP relaxation of the MOEGF problem, extending
`MoegfDispatch` with lifted polyhedral envelope variables `v_{ij}^t`, `v_m^t`, `w_{mn}^t`,
`u_{mn}^t`, scaled generator costs `p_g^t`, and pair epigraph variables `δ_n^t`. -/
structure PolyDispatch {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S) (numPairs : ℕ) extends MoegfDispatch net where
  /-- Scaled generator output `p_g^t = Δt √(c_{2,gi}) p_{gi}^t`. -/
  pScaled : Gg ⊕ Gng → Fin net.horizon → ℝ
  /-- Rotated-SOC quadratic cost epigraph variable `δ_n^t`. -/
  deltaCost : Fin numPairs → Fin net.horizon → ℝ
  /-- Auxiliary square surrogate `v_{ij}^t ≈ (θ_{ij}^t)^2`. -/
  vAngle : L → Fin net.horizon → ℝ
  /-- Auxiliary square surrogate `v_m^t ≈ (℘_m^t)^2`. -/
  vPressure : N → Fin net.horizon → ℝ
  /-- Auxiliary average-pressure surrogate `w_{mn}^t ≈ -℘_m^t ℘_n^t / (℘_m^t + ℘_n^t)`. -/
  wAvg : P → Fin net.horizon → ℝ
  /-- Auxiliary signed-square surrogate `u_{mn}^t ≈ φ_{mn}^t |φ_{mn}^t|`. -/
  uPipe : P → Fin net.horizon → ℝ

/-- Linearized objective of the polyhedral LP relaxation, summing rotated-SOC epigraph variables
`δ_n^t`, affine electrical generation costs, and gas supply costs across the horizon. -/
def polyObjective {B L Gg Gng N P C R S : Type*} [Fintype Gg] [Fintype Gng] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S) {numPairs : ℕ}
    (y : PolyDispatch net numPairs) : ℝ :=
  ∑ t : Fin net.horizon,
    ((∑ n : Fin numPairs, y.deltaCost n t) +
      (∑ g : Gg ⊕ Gng, (net.c1 g * (y.pGen g t * net.dt) + net.c0 g * net.dt)) +
      ∑ s : S, gasSupplyCost net s (y.phiSup s t))

lemma polyObjective_def {B L Gg Gng N P C R S : Type*} [Fintype Gg] [Fintype Gng] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S) {numPairs : ℕ}
    (y : PolyDispatch net numPairs) :
    polyObjective net y =
      ∑ t : Fin net.horizon,
        ((∑ n : Fin numPairs, y.deltaCost n t) +
          (∑ g : Gg ⊕ Gng, (net.c1 g * (y.pGen g t * net.dt) + net.c0 g * net.dt)) +
          ∑ s : S, gasSupplyCost net s (y.phiSup s t)) := rfl

/-- Feasibility predicate for the polyhedral LP relaxation of the MOEGF problem. -/
structure IsPolyFeasible {B L Gg Gng N P C R S : Type*}
    [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype P] [Fintype C] [Fintype R] [Fintype S]
    [DecidableEq B] [DecidableEq N]
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (part : GenPairPartition Gg Gng) (K l : ℕ)
    (anglePts : L → Fin l → ℝ) (wpPts : N → Fin l → ℝ)
    (y : PolyDispatch net part.numPairs) : Prop where
  pGen_min : ∀ g t, net.pGenMin g ≤ y.pGen g t
  pGen_max : ∀ g t, y.pGen g t ≤ net.pGenMax g
  ramp_down : ∀ g t, -(net.pRampDown g * net.dt) ≤ y.pGen g t - prevPGen net y.toMoegfDispatch g t
  ramp_up : ∀ g t, y.pGen g t - prevPGen net y.toMoegfDispatch g t ≤ net.pRampUp g * net.dt
  pFwd_bounds : ∀ e t, -net.pLineMax e ≤ y.pFwd e t ∧ y.pFwd e t ≤ net.pLineMax e
  pRev_bounds : ∀ e t, -net.pLineMax e ≤ y.pRev e t ∧ y.pRev e t ≤ net.pLineMax e
  angle_min : ∀ e t, net.thetaMin e ≤ branchAngleDiff net y.toMoegfDispatch e t
  angle_max : ∀ e t, branchAngleDiff net y.toMoegfDispatch e t ≤ net.thetaMax e
  kcl : ∀ i t,
    (∑ g : Gg ⊕ Gng, if net.genBus g = i then y.pGen g t else 0) =
      net.pDemand i t +
        (∑ e : L, if net.fromBus e = i then y.pFwd e t else 0) +
        (∑ e : L, if net.toBus e = i then y.pRev e t else 0) + net.gShunt i
  coupling : IsCouplingFeasible net y.toMoegfDispatch
  sup_bounds : ∀ s t, net.phiSupMin s ≤ y.phiSup s t ∧ y.phiSup s t ≤ net.phiSupMax s
  wp_bounds : ∀ m t, net.wpMin m ≤ y.wp m t ∧ y.wp m t ≤ net.wpMax m
  nodal_balance : ∀ m t,
    (∑ s : S, if net.supNode s = m then y.phiSup s t else 0) =
      (∑ e : P, if net.pipeFrom e = m then y.phiIn e t else 0) -
        (∑ e : P, if net.pipeTo e = m then y.phiOut e t else 0) +
        (∑ e : C ⊕ R, if net.elemFrom e = m then y.phiElem e t else 0) -
        (∑ e : C ⊕ R, if net.elemTo e = m then y.phiElem e t else 0) +
        (∑ g : Gg, if net.gpgNode g = m then y.phiGpg g t else 0) + net.phiDemand m t
  pipe_avg_flow : ∀ e t, y.phiPipe e t = 0.5 * (y.phiIn e t + y.phiOut e t)
  pipe_linepack : ∀ e t, y.linepack e t = net.linepackPsi e * y.wpAvg e t
  pipe_continuity : ∀ e t,
    y.linepack e t =
      prevLinepack net y.toMoegfDispatch e t + net.dtau * (y.phiIn e t - y.phiOut e t)
  pipe_flow_bounds : ∀ e t,
    -net.phiPipeMax e ≤ y.phiPipe e t ∧ y.phiPipe e t ≤ net.phiPipeMax e ∧
    -net.phiPipeMax e ≤ y.phiIn e t ∧ y.phiIn e t ≤ net.phiPipeMax e ∧
    -net.phiPipeMax e ≤ y.phiOut e t ∧ y.phiOut e t ≤ net.phiPipeMax e
  non_pipe : IsNonPipeRelaxedFeasible net y.toMoegfDispatch
  non_pipe_box : IsNonPipeUnitBox net y.toMoegfDispatch
  pScaled_eq : ∀ g t, y.pScaled g t = net.dt * Real.sqrt (net.c2 g) * y.pGen g t
  rsoc_poly : ∀ n t,
    (y.pScaled (part.fstGen n) t,
      Option.elim (part.sndGen n) 0 (fun g ↦ y.pScaled g t),
      y.deltaCost n t) ∈ rsocLiftedPolyhedron K
  angle_conv : ∀ e t,
    (branchAngleDiff net y.toMoegfDispatch e t, y.vAngle e t) ∈
      convVPoly (net.thetaMin e) (net.thetaMax e) (anglePts e)
  pFwd_poly : ∀ e t,
    y.pFwd e t = 0.5 * net.gLineFwd e * y.vAngle e t +
      net.bLineFwd e * branchAngleDiff net y.toMoegfDispatch e t
  pRev_poly : ∀ e t,
    y.pRev e t = 0.5 * net.gLineRev e * y.vAngle e t -
      net.bLineRev e * branchAngleDiff net y.toMoegfDispatch e t
  wp_conv : ∀ m t,
    (y.wp m t, y.vPressure m t) ∈ convVPoly (net.wpMin m) (net.wpMax m) (wpPts m)
  pipe_u_conv : ∀ e t,
    (y.phiPipe e t, y.uPipe e t) ∈ convUPoly (-net.phiPipeMax e) (net.phiPipeMax e)
  pipe_weymouth_poly : ∀ e t,
    y.uPipe e t =
      net.weymouthPhi e * (y.vPressure (net.pipeFrom e) t - y.vPressure (net.pipeTo e) t)
  pipe_w_conv : ∀ e t,
    (y.wp (net.pipeFrom e) t, y.wp (net.pipeTo e) t, y.wAvg e t) ∈
      convWPoly (net.wpMin (net.pipeFrom e)) (net.wpMax (net.pipeFrom e))
        (net.wpMin (net.pipeTo e)) (net.wpMax (net.pipeTo e))
  pipe_avg_pressure_poly : ∀ e t,
    y.wpAvg e t = (2 / 3 : ℝ) * (y.wp (net.pipeFrom e) t + y.wp (net.pipeTo e) t + y.wAvg e t)

private lemma sum_pairs_eq_sum_gens {Gg Gng : Type*} [Fintype Gg] [Fintype Gng]
    (part : GenPairPartition Gg Gng) (f : (Gg ⊕ Gng) → ℝ) :
    (∑ n : Fin part.numPairs, (f (part.fstGen n) + Option.elim (part.sndGen n) 0 f)) =
      ∑ g : Gg ⊕ Gng, f g := by
  classical
  have h1 : (∑ n : Fin part.numPairs, f (part.fstGen n)) =
      ∑ g : Gg ⊕ Gng, if ∃ n, part.fstGen n = g then f g else 0 := by
    have hinj : Function.Injective part.fstGen := by
      intro n₁ n₂ h
      have huniq := (part.cover (part.fstGen n₁)).1
      obtain ⟨n₀, _, hn₀⟩ := huniq
      exact (hn₀ n₁ (Or.inl rfl)).trans (hn₀ n₂ (Or.inl h.symm)).symm
    rw [← Finset.sum_image (f := f) (fun n₁ _ n₂ _ h ↦ hinj h)]
    rw [← Finset.sum_filter]
    congr 1
    ext g
    simp
  have h2 : (∑ n : Fin part.numPairs, Option.elim (part.sndGen n) 0 f) =
      ∑ g : Gg ⊕ Gng, if ∃ n, part.sndGen n = some g then f g else 0 := by
    let S2 : Finset (Fin part.numPairs) := Finset.univ.filter fun n ↦ (part.sndGen n).isSome
    have hsplit : (∑ n : Fin part.numPairs, Option.elim (part.sndGen n) 0 f) =
        ∑ n ∈ S2, Option.elim (part.sndGen n) 0 f := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun n ↦ (part.sndGen n).isSome)]
      have hz : (∑ n ∈ Finset.univ.filter (fun n ↦ ¬ (part.sndGen n).isSome),
          Option.elim (part.sndGen n) 0 f) = 0 := by
        apply Finset.sum_eq_zero
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true,
          Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hn
        rw [hn]; rfl
      rw [hz, add_zero]
    rw [hsplit]
    have hbij : Finset.sum S2 (fun n ↦ Option.elim (part.sndGen n) 0 f) =
        ∑ g : Gg ⊕ Gng, if ∃ n, part.sndGen n = some g then f g else 0 := by
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij'
        (fun g hg ↦ Classical.choose (Finset.mem_filter.mp hg).2)
        (fun n hn ↦ Option.get _ (Finset.mem_filter.mp hn).2) ?_ ?_ ?_ ?_ ?_
      · intro g hg
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
        have hs := Classical.choose_spec (Finset.mem_filter.mp hg).2
        rw [hs]; rfl
      · intro n hn
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hn
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨n, Option.some_get hn |>.symm⟩
      · intro g hg
        have hs := Classical.choose_spec (Finset.mem_filter.mp hg).2
        simp [hs]
      · intro n hn
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hn
        set g := Option.get (part.sndGen n) hn
        have hs' := Option.some_get hn
        have hs : part.sndGen (Classical.choose (⟨n, hs'.symm⟩ : ∃ m, part.sndGen m = some g)) =
            some g :=
          Classical.choose_spec (⟨n, hs'.symm⟩ : ∃ m, part.sndGen m = some g)
        have huniq := (part.cover g).1
        obtain ⟨n₀, _, hn₀⟩ := huniq
        exact (hn₀ _ (Or.inr hs)).trans (hn₀ n (Or.inr hs'.symm)).symm
      · intro g hg
        have hs := Classical.choose_spec (Finset.mem_filter.mp hg).2
        simp [hs]
    exact hbij
  rw [Finset.sum_add_distrib, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  obtain ⟨⟨n₀, hmem, _⟩, hdisj⟩ := part.cover g
  rcases hmem with hfst | hsnd
  · have hno : ¬ ∃ n, part.sndGen n = some g := by
      rintro ⟨n, hn⟩
      have huniq := (part.cover g).1
      obtain ⟨m, _, hm⟩ := huniq
      have heq : n = n₀ := (hm n (Or.inr hn)).trans (hm n₀ (Or.inl hfst)).symm
      subst heq
      exact hdisj n ⟨hfst, hn⟩
    have hyes : ∃ n, part.fstGen n = g := ⟨n₀, hfst⟩
    simp only [hyes, ↓reduceIte, hno, add_zero]
  · have hno : ¬ ∃ n, part.fstGen n = g := by
      rintro ⟨n, hn⟩
      have huniq := (part.cover g).1
      obtain ⟨m, _, hm⟩ := huniq
      have heq : n = n₀ := (hm n (Or.inl hn)).trans (hm n₀ (Or.inr hsnd)).symm
      subst heq
      exact hdisj n ⟨hn, hsnd⟩
    have hyes : ∃ n, part.sndGen n = some g := ⟨n₀, hsnd⟩
    simp only [hno, ↓reduceIte, hyes, zero_add]

/-- Lift any feasible MOEGF dispatch `x` (with positive pressure bounds, nondegenerate nodal
pressure boxes, positive pipe flow bounds, and nonnegative quadratic cost coefficients) to a
feasible polyhedral LP dispatch `y` with equal objective value. -/
theorem isPolyFeasible_of_isMoegfFeasible {B L Gg Gng N P C R S : Type*}
    [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype P] [Fintype C] [Fintype R] [Fintype S]
    [DecidableEq B] [DecidableEq N]
    {net : MoegfNetwork B L Gg Gng N P C R S}
    (part : GenPairPartition Gg Gng) (K l : ℕ)
    (anglePts : L → Fin l → ℝ) (wpPts : N → Fin l → ℝ)
    (hwp_pos : ∀ m, 0 < net.wpMin m)
    (hwp_strict : ∀ m, net.wpMin m < net.wpMax m)
    (hpipe_pos : ∀ e, 0 < net.phiPipeMax e)
    (hc2 : ∀ g, 0 ≤ net.c2 g)
    {x : MoegfDispatch net} (hx : IsMoegfFeasible net x) :
    ∃ y : PolyDispatch net part.numPairs,
      y.toMoegfDispatch = x ∧ IsPolyFeasible net part K l anglePts wpPts y ∧
        polyObjective net y = moegfObjective net x := by
  let pSc : (Gg ⊕ Gng) → Fin net.horizon → ℝ :=
    fun g t ↦ net.dt * Real.sqrt (net.c2 g) * x.pGen g t
  let δ : Fin part.numPairs → Fin net.horizon → ℝ :=
    fun n t ↦ pSc (part.fstGen n) t ^ 2 +
      Option.elim (part.sndGen n) 0 (fun g ↦ pSc g t) ^ 2
  let y : PolyDispatch net part.numPairs :=
    { x with
      pScaled := pSc
      deltaCost := δ
      vAngle := fun e t ↦ (branchAngleDiff net x e t) ^ 2
      vPressure := fun m t ↦ (x.wp m t) ^ 2
      wAvg := fun e t ↦ avgPressureRatio (x.wp (net.pipeFrom e) t, x.wp (net.pipeTo e) t)
      uPipe := fun e t ↦ x.phiPipe e t * |x.phiPipe e t| }
  have hfeas : IsPolyFeasible net part K l anglePts wpPts y := by
    refine ⟨hx.elec.pGen_min, hx.elec.pGen_max, hx.elec.ramp_down, hx.elec.ramp_up,
      hx.elec.pFwd_bounds, hx.elec.pRev_bounds, hx.elec.angle_min, hx.elec.angle_max,
      hx.elec.kcl, hx.coupling, hx.gas.sup_bounds, hx.gas.wp_bounds, hx.gas.nodal_balance,
      hx.gas.pipe_avg_flow, hx.gas.pipe_linepack, hx.gas.pipe_continuity,
      hx.gas.pipe_flow_bounds, hx.gas.non_pipe,
      (isMoegfContinuousFeasible_of_isMoegfFeasible net hx).box,
      fun g t ↦ rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n t
      exact mem_rsocLiftedPolyhedron_of_sq_add_sq_le K le_rfl
    · intro e t
      exact mem_convVPoly_sq (anglePts e) ⟨hx.elec.angle_min e t, hx.elec.angle_max e t⟩
    · intro e t
      exact sub_eq_zero.mp (hx.elec.pFwd_eq e t)
    · intro e t
      exact sub_eq_zero.mp (hx.elec.pRev_eq e t)
    · intro m t
      exact mem_convVPoly_sq (wpPts m) (hx.gas.wp_bounds m t)
    · intro e t
      exact mem_convUPoly_mul_abs_symmetric (hpipe_pos e)
        ⟨(hx.gas.pipe_flow_bounds e t).1, (hx.gas.pipe_flow_bounds e t).2.1⟩
    · intro e t
      exact sub_eq_zero.mp (hx.gas.pipe_weymouth e t)
    · intro e t
      exact mem_convWPoly_avgPressureRatio (hwp_pos (net.pipeFrom e)) (hwp_pos (net.pipeTo e))
        (hwp_strict (net.pipeFrom e)) (hwp_strict (net.pipeTo e))
        (hx.gas.wp_bounds (net.pipeFrom e) t) (hx.gas.wp_bounds (net.pipeTo e) t)
    · intro e t
      have hres := sub_eq_zero.mp (hx.gas.pipe_avg_pressure e t)
      simp only [y, avgPressureRatio_def, neg_div, sub_eq_add_neg] at hres ⊢
      exact hres
  have hobj : polyObjective net y = moegfObjective net x := by
    simp only [polyObjective, moegfObjective_def, genCost_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hsq : ∀ g : Gg ⊕ Gng,
        pSc g t ^ 2 = net.c2 g * (x.pGen g t * net.dt) ^ 2 := fun g ↦ by
      simp only [pSc, mul_pow, Real.sq_sqrt (hc2 g)]
      ring
    have hsum_sq : (∑ n : Fin part.numPairs, δ n t) =
        ∑ g : Gg ⊕ Gng, net.c2 g * (x.pGen g t * net.dt) ^ 2 := by
      have h1 : (∑ n : Fin part.numPairs, δ n t) =
          ∑ n : Fin part.numPairs, (pSc (part.fstGen n) t ^ 2 +
            Option.elim (part.sndGen n) 0 (fun g ↦ pSc g t ^ 2)) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        cases h : part.sndGen n with
        | none => simp [δ, h]
        | some g => simp [δ, h]
      rw [h1, sum_pairs_eq_sum_gens part (fun g ↦ pSc g t ^ 2)]
      exact Finset.sum_congr rfl fun g _ ↦ hsq g
    rw [hsum_sq]
    simp only [y]
    simp_rw [Finset.sum_add_distrib]
    ring
  exact ⟨y, rfl, hfeas, hobj⟩

/-- Lower-bound property of the polyhedral LP relaxation: when bounded below, the infimum of
`polyObjective` over `IsPolyFeasible` lower-bounds every feasible MOEGF objective value. -/
theorem poly_relaxation_lower_bound {B L Gg Gng N P C R S : Type*}
    [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype P] [Fintype C] [Fintype R] [Fintype S]
    [DecidableEq B] [DecidableEq N]
    {net : MoegfNetwork B L Gg Gng N P C R S}
    (part : GenPairPartition Gg Gng) (K l : ℕ)
    (anglePts : L → Fin l → ℝ) (wpPts : N → Fin l → ℝ)
    (hwp_pos : ∀ m, 0 < net.wpMin m)
    (hwp_strict : ∀ m, net.wpMin m < net.wpMax m)
    (hpipe_pos : ∀ e, 0 < net.phiPipeMax e)
    (hc2 : ∀ g, 0 ≤ net.c2 g)
    (hbdd : BddBelow {v | ∃ y : PolyDispatch net part.numPairs,
      IsPolyFeasible net part K l anglePts wpPts y ∧ v = polyObjective net y})
    {x : MoegfDispatch net} (hx : IsMoegfFeasible net x) :
    sInf {v | ∃ y : PolyDispatch net part.numPairs,
      IsPolyFeasible net part K l anglePts wpPts y ∧ v = polyObjective net y} ≤
      moegfObjective net x := by
  obtain ⟨y, _, hy_feas, hy_obj⟩ :=
    isPolyFeasible_of_isMoegfFeasible part K l anglePts wpPts hwp_pos hwp_strict hpipe_pos hc2 hx
  rw [← hy_obj]
  exact csInf_le hbdd ⟨y, hy_feas, rfl⟩

/-- Canonical lower-bound theorem for the polyhedral LP relaxation using
`canonicalGenPairPartition Gg Gng`, requiring no external pairing witness. -/
theorem poly_relaxation_lower_bound_canonical {B L Gg Gng N P C R S : Type*}
    [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype P] [Fintype C] [Fintype R] [Fintype S]
    [DecidableEq B] [DecidableEq N]
    {net : MoegfNetwork B L Gg Gng N P C R S}
    (K l : ℕ)
    (anglePts : L → Fin l → ℝ) (wpPts : N → Fin l → ℝ)
    (hwp_pos : ∀ m, 0 < net.wpMin m)
    (hwp_strict : ∀ m, net.wpMin m < net.wpMax m)
    (hpipe_pos : ∀ e, 0 < net.phiPipeMax e)
    (hc2 : ∀ g, 0 ≤ net.c2 g)
    (hbdd : BddBelow {v | ∃ y : PolyDispatch net (canonicalGenPairPartition Gg Gng).numPairs,
      IsPolyFeasible net (canonicalGenPairPartition Gg Gng) K l anglePts wpPts y ∧
        v = polyObjective net y})
    {x : MoegfDispatch net} (hx : IsMoegfFeasible net x) :
    sInf {v | ∃ y : PolyDispatch net (canonicalGenPairPartition Gg Gng).numPairs,
      IsPolyFeasible net (canonicalGenPairPartition Gg Gng) K l anglePts wpPts y ∧
        v = polyObjective net y} ≤
      moegfObjective net x :=
  poly_relaxation_lower_bound (canonicalGenPairPartition Gg Gng) K l anglePts wpPts
    hwp_pos hwp_strict hpipe_pos hc2 hbdd hx

/-- Concrete generator-pair partition on `sampleNetwork` pairing its gas-powered generator
`Sum.inl 0` with its non-gas generator `Sum.inr 0`. -/
def sampleGenPairPartition : GenPairPartition (Fin 1) (Fin 1) where
  numPairs := 1
  fstGen _ := Sum.inl 0
  sndGen _ := some (Sum.inr 0)
  cover g := by
    refine ⟨⟨0, ?_, fun m _ ↦ Fin.eq_zero m⟩, fun _ h ↦ ?_⟩
    · rcases g with g | g <;> fin_cases g <;> simp
    · rcases h with ⟨rfl, h2⟩
      simp at h2

/-- Odd-cardinality 5-generator partition (`2` gas-powered + `3` non-gas generators) yielding
`3` pairs with an unpaired third slot (`sndGen 2 = none`). -/
noncomputable def oddFiveGenPairPartition : GenPairPartition (Fin 2) (Fin 3) :=
  canonicalGenPairPartition (Fin 2) (Fin 3)

/-- Verification that `oddFiveGenPairPartition` forms `3` pairs and leaves its last pair's second
generator slot empty (`none`). -/
theorem oddFiveGenPairPartition_spec :
    oddFiveGenPairPartition.numPairs = 3 ∧
      oddFiveGenPairPartition.sndGen ⟨2, by
        change 2 < (Fintype.card (Fin 2 ⊕ Fin 3) + 1) / 2
        simp⟩ = none := by
  have hcard : Fintype.card (Fin 2 ⊕ Fin 3) = 5 := by simp
  refine ⟨by simp [oddFiveGenPairPartition, canonicalGenPairPartition, hcard], ?_⟩
  simp [oddFiveGenPairPartition, canonicalGenPairPartition, hcard]

/-- Joint satisfiability of `IsPolyFeasible` and `GenPairPartition` on the coupled witness
`sampleNetwork` / `sampleDispatch`. -/
theorem isPolyFeasible_sampleDispatch (K l : ℕ)
    (anglePts : Fin 1 → Fin l → ℝ) (wpPts : Fin 3 → Fin l → ℝ) :
    ∃ y : PolyDispatch sampleNetwork sampleGenPairPartition.numPairs,
      y.toMoegfDispatch = sampleDispatch ∧
        IsPolyFeasible sampleNetwork sampleGenPairPartition K l anglePts wpPts y ∧
        polyObjective sampleNetwork y = moegfObjective sampleNetwork sampleDispatch :=
  isPolyFeasible_of_isMoegfFeasible sampleGenPairPartition K l anglePts wpPts
    (fun _ ↦ by change (0 : ℝ) < 2; norm_num)
    (fun _ ↦ by change (2 : ℝ) < 10; norm_num)
    (fun _ ↦ by change (0 : ℝ) < 10; norm_num)
    (fun _ ↦ by change (0 : ℝ) ≤ 0.1; norm_num)
    isMoegfFeasible_sampleDispatch

end PolyhedralMOEGF

end

end Papers.arxiv_2106_13240
