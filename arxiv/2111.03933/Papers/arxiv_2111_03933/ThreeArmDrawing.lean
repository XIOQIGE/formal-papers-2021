module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Jiaxi Nie, Jacques
   Verstraëte, Alexandra Wesolek, "On Asymptotic Packing of Geometric Graphs", arXiv:2111.03933,
   https://arxiv.org/abs/2111.03933. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2111_03933.MainGeometricTheorems

/-!
# Three-Arm Configuration `threeArmPos` and Crossing Obstructions

Formalizes the `3m`-vertex three-arm parabolic configuration (`Figure~\ref{fig:GeneralC4}`) and
combinatorial crossing bounds from Section 3 (``) of Cranston, Nie,
Verstraëte, and Wesolek (*On Asymptotic Packing of Geometric Graphs*, `arXiv:2111.03933`) under
standard Lean axioms:

- **Rotation & base arm**: `rot120`, `arm0Pos`, `threeArmPos`, `armIdx`, `armRank`.
- **General position**: `inGeneralPosition_threeArmPos`.
- **Strict-convexity obstruction**: `not_inStrictlyConvexPosition_of_three_arms` — no four points
  of `threeArmPos m` meeting all three arms lie in strictly convex position.
- **Bipartite crossing & intra-arm edge bounds**: `antitone_bipartite_edge_bound`,
  `cross_inter_arm`, and `card_intraArmEdges_le`.
-/

public section

namespace Papers.arxiv_2111_03933

open Set
open scoped Real InnerProductSpace EuclideanSpace

/-! ### Section 1: The Three-Arm Point Configuration `threeArmPos m` -/

section ThreeArmConstruction

/-- Counterclockwise rotation by `120°` around the origin in `ℝ²`. -/
@[expose] noncomputable def rot120 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-(1 / 2 : ℝ) * v 0 - (Real.sqrt 3 / 2) * v 1, (Real.sqrt 3 / 2) * v 0 - (1 / 2 : ℝ) * v 1]

@[simp]
lemma rot120_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    rot120 v 0 = -(1 / 2 : ℝ) * v 0 - (Real.sqrt 3 / 2) * v 1 := by
  simp [rot120]

@[simp]
lemma rot120_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    rot120 v 1 = (Real.sqrt 3 / 2) * v 0 - (1 / 2 : ℝ) * v 1 := by
  simp [rot120]

private lemma rot120_rot120_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    rot120 (rot120 v) 0 = -(1 / 2 : ℝ) * v 0 + (Real.sqrt 3 / 2) * v 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [rot120_apply_zero, rot120_apply_one]
  linear_combination (-(1 / 4 : ℝ) * v 0) * hsq

private lemma rot120_rot120_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    rot120 (rot120 v) 1 = -(Real.sqrt 3 / 2) * v 0 - (1 / 2 : ℝ) * v 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [rot120_apply_zero, rot120_apply_one]
  linear_combination (-(1 / 4 : ℝ) * v 1) * hsq

private lemma rot120_add (u v : EuclideanSpace ℝ (Fin 2)) :
    rot120 (u + v) = rot120 u + rot120 v := by
  ext i; fin_cases i <;> simp [rot120] <;> ring

private lemma rot120_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot120 (c • v) = c • rot120 v := by
  ext i; fin_cases i <;> simp [rot120] <;> ring

lemma rot120_sub (u v : EuclideanSpace ℝ (Fin 2)) : rot120 (u - v) = rot120 u - rot120 v := by
  ext i; fin_cases i <;> simp [rot120] <;> ring

lemma rot120_cube (v : EuclideanSpace ℝ (Fin 2)) : rot120 (rot120 (rot120 v)) = v := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i
  · change rot120 (rot120 (rot120 v)) 0 = v 0
    rw [rot120_apply_zero, rot120_rot120_apply_zero, rot120_rot120_apply_one]
    linear_combination ((1 / 4 : ℝ) * v 0) * hsq
  · change rot120 (rot120 (rot120 v)) 1 = v 1
    rw [rot120_apply_one, rot120_rot120_apply_zero, rot120_rot120_apply_one]
    linear_combination ((1 / 4 : ℝ) * v 1) * hsq

private lemma rot120_injective : Function.Injective rot120 := fun _ _ h ↦ by
  have := congrArg (fun x ↦ rot120 (rot120 x)) h
  simpa only [rot120_cube] using this

lemma planarCross_rot120 (u v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.planarCross (rot120 u) (rot120 v) = EuclideanGeometry.planarCross u v := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [EuclideanGeometry.planarCross_def, EuclideanGeometry.planarCross_def]
  simp only [rot120_apply_zero, rot120_apply_one]
  linear_combination ((1 / 4 : ℝ) * (u 0 * v 1 - u 1 * v 0)) * hsq

/-- Base parabolic arm `v_r = (r + 1, (r + 1)^2 / (2 (3m)^2))` for `0 ≤ r < m`. -/
@[expose] noncomputable def arm0Pos (m r : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[((r + 1 : ℕ) : ℝ), (((r + 1 : ℕ) : ℝ) ^ 2) / (2 * (((3 * m : ℕ) : ℝ) ^ 2))]

@[simp]
lemma arm0Pos_apply_zero (m r : ℕ) : arm0Pos m r 0 = ((r + 1 : ℕ) : ℝ) := by
  simp [arm0Pos]

@[simp]
lemma arm0Pos_apply_one (m r : ℕ) :
    arm0Pos m r 1 = (((r + 1 : ℕ) : ℝ) ^ 2) / (2 * (((3 * m : ℕ) : ℝ) ^ 2)) := by
  simp [arm0Pos]

/-- The `3m`-point configuration formed by placing `m` parabolic points on each of three arms
rotated by `0°`, `120°`, and `240°` around the origin (`Section~\ref{sec:geometric}`). -/
@[expose] noncomputable def threeArmPos (m : ℕ) (i : Fin (3 * m)) : EuclideanSpace ℝ (Fin 2) :=
  match i.val / m with
  | 0 => arm0Pos m (i.val % m)
  | 1 => rot120 (arm0Pos m (i.val % m))
  | _ => rot120 (rot120 (arm0Pos m (i.val % m)))

/-- Arm index (`0`, `1`, or `2`) of vertex `i : Fin (3 * m)` in `threeArmPos m`. -/
@[expose] def armIdx {m : ℕ} (i : Fin (3 * m)) : Fin 3 :=
  ⟨i.val / m, by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact i.elim0
    · exact Nat.div_lt_of_lt_mul (by omega : i.val < m * 3)⟩

/-- Within-arm rank (`0 ≤ armRank i < m`) of vertex `i : Fin (3 * m)`. -/
@[expose] def armRank {m : ℕ} (i : Fin (3 * m)) : ℕ := i.val % m

lemma armIdx_val {m : ℕ} (i : Fin (3 * m)) : (armIdx i).val = i.val / m := rfl

lemma armRank_def {m : ℕ} (i : Fin (3 * m)) : armRank i = i.val % m := rfl

private lemma armRank_lt {m : ℕ} (i : Fin (3 * m)) : armRank i < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact i.elim0
  · exact Nat.mod_lt _ hm

lemma armIdx_armRank_inj {m : ℕ} {i j : Fin (3 * m)}
    (ha : armIdx i = armIdx j) (hr : armRank i = armRank j) : i = j := by
  ext
  have ha' : i.val / m = j.val / m := congrArg Fin.val ha
  have hr' : i.val % m = j.val % m := hr
  rw [← Nat.div_add_mod i.val m, ← Nat.div_add_mod j.val m, ha', hr']

private lemma threeArmPos_eq_iter_rot120 {m : ℕ} (i : Fin (3 * m)) :
    threeArmPos m i = (rot120^[i.val / m]) (arm0Pos m (armRank i)) := by
  unfold threeArmPos armRank
  obtain ⟨d, hd_eq⟩ : ∃ d, i.val / m = d := ⟨_, rfl⟩
  have hlt : d < 3 := by rw [← hd_eq]; simpa [armIdx_val] using (armIdx i).isLt
  rw [hd_eq]
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> simp

private lemma threeArmPos_cycle {m : ℕ} (hm : 0 < m) (i : Fin (3 * m)) :
    ∃ j : Fin (3 * m), armIdx j = armIdx i + 1 ∧ armRank j = armRank i ∧
      threeArmPos m j = rot120 (threeArmPos m i) := by
  obtain ⟨d, hd_eq⟩ : ∃ d, i.val / m = d := ⟨_, rfl⟩
  have ha_lt : d < 3 := by rw [← hd_eq]; simpa [armIdx_val] using (armIdx i).isLt
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  have hr_lt : i.val % m < m := armRank_lt i
  let a' : ℕ := (d + 1) % 3
  have ha'_lt : a' < 3 := Nat.mod_lt _ (by omega)
  let j : Fin (3 * m) := ⟨a' * m + i.val % m, by nlinarith⟩
  have hj_div : j.val / m = a' := by
    change (a' * m + i.val % m) / m = a'
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hr_lt, zero_add]
  have hj_mod : j.val % m = i.val % m := by
    change (a' * m + i.val % m) % m = i.val % m
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
  refine ⟨j, ?_, hj_mod, ?_⟩
  · ext; simp [armIdx, hj_div, a', hd_eq, Fin.val_add]
  · rw [threeArmPos_eq_iter_rot120, threeArmPos_eq_iter_rot120]
    unfold armRank; rw [hj_div, hj_mod, hd_eq]
    rcases hd_cases with h | h | h
    · have ha' : a' = 1 := by dsimp only [a']; rw [h]
      simp [h, ha']
    · have ha' : a' = 2 := by dsimp only [a']; rw [h]
      rw [h, ha', Function.iterate_one]
      rfl
    · have ha' : a' = 0 := by dsimp only [a']; rw [h]
      rw [h, ha', Function.iterate_zero, id_eq]
      change arm0Pos m (i.val % m) = rot120 (rot120 (rot120 (arm0Pos m (i.val % m))))
      exact (rot120_cube _).symm

private lemma half_lt_sqrt_three_div_two : (1 / 2 : ℝ) < Real.sqrt 3 / 2 := by
  have : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma sqrt_three_div_two_lt_one : Real.sqrt 3 / 2 < 1 := by
  have : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma arm0Pos_bounds {m r : ℕ} (hm : 1 ≤ m) (hr : r < m) :
    1 ≤ arm0Pos m r 0 ∧ arm0Pos m r 0 ≤ (m : ℝ) ∧
    0 < arm0Pos m r 1 ∧ 18 * (m : ℝ) * arm0Pos m r 1 ≤ arm0Pos m r 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hr_ge : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + 1)
  have hr_le : ((r + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ m)
  have hden_pos : (0 : ℝ) < 2 * (((3 * m : ℕ) : ℝ) ^ 2) := by positivity
  simp only [arm0Pos_apply_zero, arm0Pos_apply_one]
  refine ⟨hr_ge, hr_le, div_pos (sq_pos_of_pos (by linarith)) hden_pos, ?_⟩
  rw [mul_div_assoc', div_le_iff₀ hden_pos]
  have hcast : ((3 * m : ℕ) : ℝ) = 3 * (m : ℝ) := by push_cast; ring
  have hsq : ((r + 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) * ((r + 1 : ℕ) : ℝ) := by
    nlinarith
  rw [hcast]
  nlinarith

private lemma cross_arm0_arm0_arm0 {m r₁ r₂ r₃ : ℕ} (hm : 1 ≤ m)
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃) :
    EuclideanGeometry.planarCross (arm0Pos m r₂ - arm0Pos m r₁)
      (arm0Pos m r₃ - arm0Pos m r₁) ≠ 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hden_ne : (2 * (((3 * m : ℕ) : ℝ) ^ 2)) ≠ 0 := by positivity
  rw [EuclideanGeometry.planarCross_def]
  simp only [PiLp.sub_apply, arm0Pos_apply_zero, arm0Pos_apply_one]
  have hx12 : ((r₂ + 1 : ℕ) : ℝ) - ((r₁ + 1 : ℕ) : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne (by omega))
  have hx13 : ((r₃ + 1 : ℕ) : ℝ) - ((r₁ + 1 : ℕ) : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne (by omega))
  have hx23 : ((r₃ + 1 : ℕ) : ℝ) - ((r₂ + 1 : ℕ) : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne (by omega))
  have hid : (((r₂ + 1 : ℕ) : ℝ) - ((r₁ + 1 : ℕ) : ℝ)) *
      ((((r₃ + 1 : ℕ) : ℝ) ^ 2) / (2 * (((3 * m : ℕ) : ℝ) ^ 2)) -
       (((r₁ + 1 : ℕ) : ℝ) ^ 2) / (2 * (((3 * m : ℕ) : ℝ) ^ 2))) -
      ((((r₂ + 1 : ℕ) : ℝ) ^ 2) / (2 * (((3 * m : ℕ) : ℝ) ^ 2)) -
       (((r₁ + 1 : ℕ) : ℝ) ^ 2) / (2 * (((3 * m : ℕ) : ℝ) ^ 2))) *
      (((r₃ + 1 : ℕ) : ℝ) - ((r₁ + 1 : ℕ) : ℝ)) =
      ((((r₂ + 1 : ℕ) : ℝ) - ((r₁ + 1 : ℕ) : ℝ)) *
       (((r₃ + 1 : ℕ) : ℝ) - ((r₁ + 1 : ℕ) : ℝ)) *
       (((r₃ + 1 : ℕ) : ℝ) - ((r₂ + 1 : ℕ) : ℝ))) /
      (2 * (((3 * m : ℕ) : ℝ) ^ 2)) := by
    field_simp; ring
  rw [hid]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hx12 hx13) hx23) hden_ne

private lemma cross_arm0_arm0_arm1_pos {m r₁ r₂ r₃ : ℕ} (hm : 1 ≤ m)
    (h12 : r₁ < r₂) (hr₂ : r₂ < m) (hr₃ : r₃ < m) :
    0 < EuclideanGeometry.planarCross (arm0Pos m r₂ - arm0Pos m r₁)
      (rot120 (arm0Pos m r₃) - arm0Pos m r₁) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨hx1_ge, hx1_le, hy1_pos, hy1_le⟩ := arm0Pos_bounds hm (lt_trans h12 hr₂)
  obtain ⟨hx2_ge, hx2_le, hy2_pos, hy2_le⟩ := arm0Pos_bounds hm hr₂
  obtain ⟨hx3_ge, hx3_le, hy3_pos, hy3_le⟩ := arm0Pos_bounds hm hr₃
  have hs3_gt := half_lt_sqrt_three_div_two
  have hy1_ub : 18 * arm0Pos m r₁ 1 ≤ 1 := by
    have hmul : (m : ℝ) * (18 * arm0Pos m r₁ 1) ≤ (m : ℝ) * 1 := by linarith
    exact le_of_mul_le_mul_left hmul hm_pos
  have hy3_ub : 18 * arm0Pos m r₃ 1 ≤ arm0Pos m r₃ 0 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hx12 : arm0Pos m r₁ 0 < arm0Pos m r₂ 0 := by
    simp only [arm0Pos_apply_zero]; exact_mod_cast (by omega : r₁ + 1 < r₂ + 1)
  have hy12 : arm0Pos m r₁ 1 < arm0Pos m r₂ 1 := by
    simp only [arm0Pos_apply_one]
    have hden_pos : (0 : ℝ) < 2 * (((3 * m : ℕ) : ℝ) ^ 2) := by positivity
    refine div_lt_div_of_pos_right ?_ hden_pos
    have h1 : ((r₁ + 1 : ℕ) : ℝ) < ((r₂ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : r₁ + 1 < r₂ + 1)
    nlinarith
  have hq0_neg : rot120 (arm0Pos m r₃) 0 < 0 := by
    rw [rot120_apply_zero]; nlinarith
  have hq1_gt : arm0Pos m r₁ 1 < rot120 (arm0Pos m r₃) 1 := by
    rw [rot120_apply_one]
    have hlo : (17 / 36 : ℝ) * arm0Pos m r₃ 0 <
        (Real.sqrt 3 / 2) * arm0Pos m r₃ 0 - (1 / 2 : ℝ) * arm0Pos m r₃ 1 := by
      nlinarith
    linarith
  rw [EuclideanGeometry.planarCross_def]
  simp only [PiLp.sub_apply]
  have hterm1 : 0 < (arm0Pos m r₂ 0 - arm0Pos m r₁ 0) *
      (rot120 (arm0Pos m r₃) 1 - arm0Pos m r₁ 1) :=
    mul_pos (sub_pos.mpr hx12) (sub_pos.mpr hq1_gt)
  have hterm2 : 0 < (arm0Pos m r₂ 1 - arm0Pos m r₁ 1) *
      (arm0Pos m r₁ 0 - rot120 (arm0Pos m r₃) 0) :=
    mul_pos (sub_pos.mpr hy12) (by linarith)
  linarith

private lemma cross_arm0_arm0_arm2_neg {m r₁ r₂ r₃ : ℕ} (hm : 1 ≤ m)
    (h12 : r₁ < r₂) (hr₂ : r₂ < m) (hr₃ : r₃ < m) :
    EuclideanGeometry.planarCross (arm0Pos m r₂ - arm0Pos m r₁)
      (rot120 (rot120 (arm0Pos m r₃)) - arm0Pos m r₁) < 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  obtain ⟨hx1_ge, hx1_le, hy1_pos, hy1_le⟩ := arm0Pos_bounds hm (lt_trans h12 hr₂)
  obtain ⟨hx2_ge, hx2_le, hy2_pos, hy2_le⟩ := arm0Pos_bounds hm hr₂
  obtain ⟨hx3_ge, hx3_le, hy3_pos, hy3_le⟩ := arm0Pos_bounds hm hr₃
  have hs3_gt := half_lt_sqrt_three_div_two
  have hs3_lt := sqrt_three_div_two_lt_one
  have hy3_ub : 18 * arm0Pos m r₃ 1 ≤ arm0Pos m r₃ 0 := by nlinarith
  have hx12 : arm0Pos m r₁ 0 < arm0Pos m r₂ 0 := by
    simp only [arm0Pos_apply_zero]; exact_mod_cast (by omega : r₁ + 1 < r₂ + 1)
  have hy12 : arm0Pos m r₁ 1 < arm0Pos m r₂ 1 := by
    simp only [arm0Pos_apply_one]
    have hden_pos : (0 : ℝ) < 2 * (((3 * m : ℕ) : ℝ) ^ 2) := by positivity
    refine div_lt_div_of_pos_right ?_ hden_pos
    have h1 : ((r₁ + 1 : ℕ) : ℝ) < ((r₂ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : r₁ + 1 < r₂ + 1)
    nlinarith
  have hslope : (arm0Pos m r₂ 1 - arm0Pos m r₁ 1) * (3 * (m : ℝ)) ≤
      arm0Pos m r₂ 0 - arm0Pos m r₁ 0 := by
    simp only [arm0Pos_apply_zero, arm0Pos_apply_one]
    have hden_pos : (0 : ℝ) < 2 * (((3 * m : ℕ) : ℝ) ^ 2) := by positivity
    rw [← sub_div, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    have hcast : ((3 * m : ℕ) : ℝ) = 3 * (m : ℝ) := by push_cast; ring
    rw [hcast]
    have h1 : ((r₁ + 1 : ℕ) : ℝ) < ((r₂ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : r₁ + 1 < r₂ + 1)
    have hle1 : ((r₁ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by simpa using hx1_le
    have hle2 : ((r₂ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by simpa using hx2_le
    have h2 : ((r₁ + 1 : ℕ) : ℝ) + ((r₂ + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by linarith
    have hfac : ((r₂ + 1 : ℕ) : ℝ) ^ 2 - ((r₁ + 1 : ℕ) : ℝ) ^ 2 =
        (((r₂ + 1 : ℕ) : ℝ) - ((r₁ + 1 : ℕ) : ℝ)) *
        (((r₁ + 1 : ℕ) : ℝ) + ((r₂ + 1 : ℕ) : ℝ)) := by ring
    rw [hfac]
    have h1_le : (((r₁ + 1 : ℕ) : ℝ) + ((r₂ + 1 : ℕ) : ℝ)) * (3 * (m : ℝ)) ≤
        2 * (3 * (m : ℝ)) ^ 2 := by nlinarith
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1_le (sub_pos.mpr h1).le
  have hq0_bound : -(1 / 2 : ℝ) * (m : ℝ) ≤ rot120 (rot120 (arm0Pos m r₃)) 0 ∧
      rot120 (rot120 (arm0Pos m r₃)) 0 < 0 := by
    rw [rot120_rot120_apply_zero]
    constructor <;> nlinarith
  have hq1_bound : rot120 (rot120 (arm0Pos m r₃)) 1 < -(1 / 2 : ℝ) := by
    rw [rot120_rot120_apply_one]
    nlinarith
  rw [EuclideanGeometry.planarCross_def]
  simp only [PiLp.sub_apply]
  have h1 : (arm0Pos m r₂ 0 - arm0Pos m r₁ 0) *
      (rot120 (rot120 (arm0Pos m r₃)) 1 - arm0Pos m r₁ 1) <
      -(1 / 2 : ℝ) * (arm0Pos m r₂ 0 - arm0Pos m r₁ 0) := by
    have hdy_lt : rot120 (rot120 (arm0Pos m r₃)) 1 - arm0Pos m r₁ 1 < -(1 / 2 : ℝ) := by linarith
    nlinarith
  have h2 : (arm0Pos m r₂ 1 - arm0Pos m r₁ 1) *
      (arm0Pos m r₁ 0 - rot120 (rot120 (arm0Pos m r₃)) 0) ≤
      (1 / 2 : ℝ) * (arm0Pos m r₂ 0 - arm0Pos m r₁ 0) := by
    have hdx_le : arm0Pos m r₁ 0 - rot120 (rot120 (arm0Pos m r₃)) 0 ≤ 3 / 2 * (m : ℝ) := by
      linarith
    have hmul1 : (arm0Pos m r₂ 1 - arm0Pos m r₁ 1) *
        (arm0Pos m r₁ 0 - rot120 (rot120 (arm0Pos m r₃)) 0) ≤
        (arm0Pos m r₂ 1 - arm0Pos m r₁ 1) * (3 / 2 * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hdx_le (sub_pos.mpr hy12).le
    have hmul2 : (arm0Pos m r₂ 1 - arm0Pos m r₁ 1) * (3 / 2 * (m : ℝ)) ≤
        (1 / 2 : ℝ) * (arm0Pos m r₂ 0 - arm0Pos m r₁ 0) := by linarith
    exact hmul1.trans hmul2
  linarith

private lemma cross_arm0_arm1_arm2_pos {m r₀ r₁ r₂ : ℕ} (hm : 1 ≤ m)
    (hr₀ : r₀ < m) (hr₁ : r₁ < m) (hr₂ : r₂ < m) :
    0 < EuclideanGeometry.planarCross (rot120 (arm0Pos m r₁) - arm0Pos m r₀)
      (rot120 (rot120 (arm0Pos m r₂)) - arm0Pos m r₀) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  obtain ⟨hx0_ge, _, hy0_pos, hy0_le⟩ := arm0Pos_bounds hm hr₀
  obtain ⟨hx1_ge, _, hy1_pos, hy1_le⟩ := arm0Pos_bounds hm hr₁
  obtain ⟨hx2_ge, _, hy2_pos, hy2_le⟩ := arm0Pos_bounds hm hr₂
  have hs3_gt := half_lt_sqrt_three_div_two
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hssq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, hsq]; norm_num
  rw [EuclideanGeometry.planarCross_def]
  simp only [PiLp.sub_apply]
  rw [rot120_rot120_apply_zero, rot120_rot120_apply_one, rot120_apply_zero, rot120_apply_one]
  set x0 := arm0Pos m r₀ 0; set y0 := arm0Pos m r₀ 1
  set x1 := arm0Pos m r₁ 0; set y1 := arm0Pos m r₁ 1
  set x2 := arm0Pos m r₂ 0; set y2 := arm0Pos m r₂ 1
  have hid : (-(1 / 2 : ℝ) * x1 - (Real.sqrt 3 / 2) * y1 - x0) *
      (-(Real.sqrt 3 / 2) * x2 - (1 / 2 : ℝ) * y2 - y0) -
      ((Real.sqrt 3 / 2) * x1 - (1 / 2 : ℝ) * y1 - y0) *
      (-(1 / 2 : ℝ) * x2 + (Real.sqrt 3 / 2) * y2 - x0) =
      (Real.sqrt 3 / 2) * (x0 * x1 + x1 * x2 + x2 * x0 + y0 * y1 + y1 * y2 + y2 * y0) +
      (1 / 2 : ℝ) * (x1 * y0 - y1 * x0 + x2 * y1 - y2 * x1 + x0 * y2 - y0 * x2) := by
    linear_combination (x2 * y1 - x1 * y2) * hssq
  rw [hid]
  have hyx0 : 18 * y0 ≤ x0 := by nlinarith
  have hyx1 : 18 * y1 ≤ x1 := by nlinarith
  have hyx2 : 18 * y2 ≤ x2 := by nlinarith
  have hsum_pos : 0 < x0 * x1 + x1 * x2 + x2 * x0 + y0 * y1 + y1 * y2 + y2 * y0 := by nlinarith
  have hs_mul : (1 / 2 : ℝ) * (x0 * x1 + x1 * x2 + x2 * x0 + y0 * y1 + y1 * y2 + y2 * y0) <
      (Real.sqrt 3 / 2) * (x0 * x1 + x1 * x2 + x2 * x0 + y0 * y1 + y1 * y2 + y2 * y0) :=
    mul_lt_mul_of_pos_right hs3_gt hsum_pos
  nlinarith

/-- The `3m`-point family `threeArmPos m` (`m ≥ 1`) is in general position in `ℝ²`. -/
theorem inGeneralPosition_threeArmPos (m : ℕ) :
    EuclideanSpace.InGeneralPosition (threeArmPos m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro s _; have : Subsingleton s := ⟨fun x ↦ x.1.elim0⟩
    exact affineIndependent_of_subsingleton ℝ _
  have hcyc : ∀ (i j l : Fin (3 * m)), i ≠ j → i ≠ l → j ≠ l →
      EuclideanGeometry.planarCross (threeArmPos m j - threeArmPos m i)
        (threeArmPos m l - threeArmPos m i) ≠ 0 := by
    have hrot_cross : ∀ (i j l : Fin (3 * m)),
        (∃ i' j' l' : Fin (3 * m), armIdx i' = armIdx i + 1 ∧ armIdx j' = armIdx j + 1 ∧
          armIdx l' = armIdx l + 1 ∧ armRank i' = armRank i ∧ armRank j' = armRank j ∧
          armRank l' = armRank l ∧
          EuclideanGeometry.planarCross (threeArmPos m j' - threeArmPos m i')
            (threeArmPos m l' - threeArmPos m i') =
          EuclideanGeometry.planarCross (threeArmPos m j - threeArmPos m i)
            (threeArmPos m l - threeArmPos m i)) := by
      intro i j l
      obtain ⟨i', hai, hri, hpi⟩ := threeArmPos_cycle hm i
      obtain ⟨j', haj, hrj, hpj⟩ := threeArmPos_cycle hm j
      obtain ⟨l', hal, hrl, hpl⟩ := threeArmPos_cycle hm l
      refine ⟨i', j', l', hai, haj, hal, hri, hrj, hrl, ?_⟩
      rw [hpi, hpj, hpl, ← rot120_sub, ← rot120_sub, planarCross_rot120]
    have hcase_two_arm0 : ∀ (x y z : Fin (3 * m)), armIdx x = 0 → armIdx y = 0 →
        (armIdx z = 1 ∨ armIdx z = 2) → x ≠ y →
        EuclideanGeometry.planarCross (threeArmPos m y - threeArmPos m x)
          (threeArmPos m z - threeArmPos m x) ≠ 0 := by
      intro x y z hax hay haz hxy
      have hpx : threeArmPos m x = arm0Pos m (armRank x) := by
        rw [threeArmPos_eq_iter_rot120]; have h : x.val / m = 0 := congrArg Fin.val hax
        rw [h, Function.iterate_zero, id_eq]
      have hpy : threeArmPos m y = arm0Pos m (armRank y) := by
        rw [threeArmPos_eq_iter_rot120]; have h : y.val / m = 0 := congrArg Fin.val hay
        rw [h, Function.iterate_zero, id_eq]
      have hrxy : armRank x ≠ armRank y := fun h ↦ hxy (armIdx_armRank_inj (hax.trans hay.symm) h)
      have hswap_xy :
          EuclideanGeometry.planarCross (threeArmPos m y - threeArmPos m x)
            (threeArmPos m z - threeArmPos m x) =
          -EuclideanGeometry.planarCross (threeArmPos m x - threeArmPos m y)
            (threeArmPos m z - threeArmPos m y) := by
        rw [EuclideanGeometry.planarCross_def, EuclideanGeometry.planarCross_def]
        simp only [PiLp.sub_apply]; ring
      rcases haz with hz1 | hz2
      · have hpz : threeArmPos m z = rot120 (arm0Pos m (armRank z)) := by
          rw [threeArmPos_eq_iter_rot120]; have h : z.val / m = 1 := congrArg Fin.val hz1
          rw [h, Function.iterate_one]
        rcases lt_or_gt_of_ne hrxy with hlt | hgt
        · rw [hpx, hpy, hpz]
          exact ne_of_gt (cross_arm0_arm0_arm1_pos hm hlt (armRank_lt y) (armRank_lt z))
        · rw [hswap_xy, hpx, hpy, hpz]
          exact neg_ne_zero.mpr
            (ne_of_gt (cross_arm0_arm0_arm1_pos hm hgt (armRank_lt x) (armRank_lt z)))
      · have hpz : threeArmPos m z = rot120 (rot120 (arm0Pos m (armRank z))) := by
          rw [threeArmPos_eq_iter_rot120]; have h : z.val / m = 2 := congrArg Fin.val hz2
          rw [h, show (rot120^[2] : EuclideanSpace ℝ (Fin 2) → _) = fun v ↦ rot120 (rot120 v)
            from rfl]
        rcases lt_or_gt_of_ne hrxy with hlt | hgt
        · rw [hpx, hpy, hpz]
          exact ne_of_lt (cross_arm0_arm0_arm2_neg hm hlt (armRank_lt y) (armRank_lt z))
        · rw [hswap_xy, hpx, hpy, hpz]
          exact neg_ne_zero.mpr
            (ne_of_lt (cross_arm0_arm0_arm2_neg hm hgt (armRank_lt x) (armRank_lt z)))
    have hcase0 : ∀ (i j l : Fin (3 * m)), armIdx i = 0 → i ≠ j → i ≠ l → j ≠ l →
        EuclideanGeometry.planarCross (threeArmPos m j - threeArmPos m i)
          (threeArmPos m l - threeArmPos m i) ≠ 0 := by
      intro i j l hai hij hil hjl
      have hpi : threeArmPos m i = arm0Pos m (armRank i) := by
        rw [threeArmPos_eq_iter_rot120]; have : i.val / m = 0 := congrArg Fin.val hai; simp [this]
      have hswap_jl : ∀ (a b : Fin (3 * m)),
          EuclideanGeometry.planarCross (threeArmPos m b - threeArmPos m i)
            (threeArmPos m a - threeArmPos m i) =
          -EuclideanGeometry.planarCross (threeArmPos m a - threeArmPos m i)
            (threeArmPos m b - threeArmPos m i) := fun a b ↦ by
        rw [EuclideanGeometry.planarCross_def, EuclideanGeometry.planarCross_def]
        simp only [PiLp.sub_apply]; ring
      generalize haj : armIdx j = aj; generalize hal : armIdx l = al
      fin_cases aj <;> fin_cases al
      · have hpj : threeArmPos m j = arm0Pos m (armRank j) := by
          rw [threeArmPos_eq_iter_rot120]; have : j.val / m = 0 := congrArg Fin.val haj; simp [this]
        have hpl : threeArmPos m l = arm0Pos m (armRank l) := by
          rw [threeArmPos_eq_iter_rot120]; have : l.val / m = 0 := congrArg Fin.val hal; simp [this]
        rw [hpi, hpj, hpl]
        exact cross_arm0_arm0_arm0 hm
          (fun h ↦ hij (armIdx_armRank_inj (hai.trans haj.symm) h))
          (fun h ↦ hil (armIdx_armRank_inj (hai.trans hal.symm) h))
          (fun h ↦ hjl (armIdx_armRank_inj (haj.trans hal.symm) h))
      · exact hcase_two_arm0 i j l hai haj (Or.inl hal) hij
      · exact hcase_two_arm0 i j l hai haj (Or.inr hal) hij
      · rw [hswap_jl]
        exact neg_ne_zero.mpr (hcase_two_arm0 i l j hai hal (Or.inl haj) hil)
      · obtain ⟨i1, j1, l1, hai1, haj1, hal1, _, hrj1, hrl1, hcr1⟩ := hrot_cross i j l
        obtain ⟨i2, j2, l2, hai2, haj2, hal2, _, hrj2, hrl2, hcr2⟩ := hrot_cross i1 j1 l1
        rw [← hcr1, ← hcr2]
        have hj0 : armIdx j2 = 0 := by rw [haj2, haj1, haj]; decide
        have hl0 : armIdx l2 = 0 := by rw [hal2, hal1, hal]; decide
        have hi2 : armIdx i2 = 2 := by rw [hai2, hai1, hai]; decide
        have hcyc_shift :
            EuclideanGeometry.planarCross (threeArmPos m j2 - threeArmPos m i2)
              (threeArmPos m l2 - threeArmPos m i2) =
            EuclideanGeometry.planarCross (threeArmPos m l2 - threeArmPos m j2)
              (threeArmPos m i2 - threeArmPos m j2) := by
          rw [EuclideanGeometry.planarCross_def, EuclideanGeometry.planarCross_def]
          simp only [PiLp.sub_apply]; ring
        rw [hcyc_shift]
        have hjl' : j2 ≠ l2 := fun h ↦
          hjl (armIdx_armRank_inj (haj.trans hal.symm) (by rw [← hrj1, ← hrj2, h, hrl2, hrl1]))
        exact hcase_two_arm0 j2 l2 i2 hj0 hl0 (Or.inr hi2) hjl'
      · have hpj : threeArmPos m j = rot120 (arm0Pos m (armRank j)) := by
          rw [threeArmPos_eq_iter_rot120]; have : j.val / m = 1 := congrArg Fin.val haj; simp [this]
        have hpl : threeArmPos m l = rot120 (rot120 (arm0Pos m (armRank l))) := by
          rw [threeArmPos_eq_iter_rot120]; have : l.val / m = 2 := congrArg Fin.val hal; simp [this]
        rw [hpi, hpj, hpl]
        exact ne_of_gt (cross_arm0_arm1_arm2_pos hm (armRank_lt i) (armRank_lt j) (armRank_lt l))
      · rw [hswap_jl]
        exact neg_ne_zero.mpr (hcase_two_arm0 i l j hai hal (Or.inr haj) hil)
      · rw [hswap_jl]
        have hpj : threeArmPos m j = rot120 (rot120 (arm0Pos m (armRank j))) := by
          rw [threeArmPos_eq_iter_rot120]; have : j.val / m = 2 := congrArg Fin.val haj; simp [this]
        have hpl : threeArmPos m l = rot120 (arm0Pos m (armRank l)) := by
          rw [threeArmPos_eq_iter_rot120]; have : l.val / m = 1 := congrArg Fin.val hal; simp [this]
        rw [hpi, hpj, hpl]
        exact neg_ne_zero.mpr
          (ne_of_gt (cross_arm0_arm1_arm2_pos hm (armRank_lt i) (armRank_lt l) (armRank_lt j)))
      · obtain ⟨i1, j1, l1, hai1, haj1, hal1, _, hrj1, hrl1, hcr1⟩ := hrot_cross i j l
        rw [← hcr1]
        have hj0 : armIdx j1 = 0 := by rw [haj1, haj]; decide
        have hl0 : armIdx l1 = 0 := by rw [hal1, hal]; decide
        have hi1 : armIdx i1 = 1 := by rw [hai1, hai]; decide
        have hcyc_shift :
            EuclideanGeometry.planarCross (threeArmPos m j1 - threeArmPos m i1)
              (threeArmPos m l1 - threeArmPos m i1) =
            EuclideanGeometry.planarCross (threeArmPos m l1 - threeArmPos m j1)
              (threeArmPos m i1 - threeArmPos m j1) := by
          rw [EuclideanGeometry.planarCross_def, EuclideanGeometry.planarCross_def]
          simp only [PiLp.sub_apply]; ring
        rw [hcyc_shift]
        have hjl' : j1 ≠ l1 := fun h ↦
          hjl (armIdx_armRank_inj (haj.trans hal.symm) (by rw [← hrj1, h, hrl1]))
        exact hcase_two_arm0 j1 l1 i1 hj0 hl0 (Or.inl hi1) hjl'
    intro i j l hij hil hjl
    generalize hai : armIdx i = ai
    fin_cases ai
    · exact hcase0 i j l hai hij hil hjl
    · obtain ⟨i1, j1, l1, hai1, haj1, hal1, hri1, hrj1, hrl1, hcr1⟩ := hrot_cross i j l
      obtain ⟨i2, j2, l2, hai2, haj2, hal2, hri2, hrj2, hrl2, hcr2⟩ := hrot_cross i1 j1 l1
      rw [← hcr1, ← hcr2]
      have h0 : armIdx i2 = 0 := by rw [hai2, hai1, hai]; decide
      refine hcase0 i2 j2 l2 h0 ?_ ?_ ?_
      · intro e; apply hij (armIdx_armRank_inj _ (by rw [← hri1, ← hri2, e, hrj2, hrj1]))
        have := congrArg armIdx e; rw [hai2, hai1, haj2, haj1] at this
        exact add_right_cancel (add_right_cancel this)
      · intro e; apply hil (armIdx_armRank_inj _ (by rw [← hri1, ← hri2, e, hrl2, hrl1]))
        have := congrArg armIdx e; rw [hai2, hai1, hal2, hal1] at this
        exact add_right_cancel (add_right_cancel this)
      · intro e; apply hjl (armIdx_armRank_inj _ (by rw [← hrj1, ← hrj2, e, hrl2, hrl1]))
        have := congrArg armIdx e; rw [haj2, haj1, hal2, hal1] at this
        exact add_right_cancel (add_right_cancel this)
    · obtain ⟨i1, j1, l1, hai1, haj1, hal1, hri1, hrj1, hrl1, hcr1⟩ := hrot_cross i j l
      rw [← hcr1]
      have h0 : armIdx i1 = 0 := by rw [hai1, hai]; decide
      refine hcase0 i1 j1 l1 h0 ?_ ?_ ?_
      · intro e; apply hij (armIdx_armRank_inj _ (by rw [← hri1, e, hrj1]))
        have := congrArg armIdx e; rw [hai1, haj1] at this; exact add_right_cancel this
      · intro e; apply hil (armIdx_armRank_inj _ (by rw [← hri1, e, hrl1]))
        have := congrArg armIdx e; rw [hai1, hal1] at this; exact add_right_cancel this
      · intro e; apply hjl (armIdx_armRank_inj _ (by rw [← hrj1, e, hrl1]))
        have := congrArg armIdx e; rw [haj1, hal1] at this; exact add_right_cancel this
  have hinj : Function.Injective (threeArmPos m) := by
    intro i j hij
    apply armIdx_armRank_inj
    · have hsign : ∀ a : Fin (3 * m),
          (armIdx a = 0 ∧ 0 < threeArmPos m a 0) ∨
          (armIdx a = 1 ∧ threeArmPos m a 0 < 0 ∧ 0 < threeArmPos m a 1) ∨
          (armIdx a = 2 ∧ threeArmPos m a 0 < 0 ∧ threeArmPos m a 1 < 0) := by
        intro a
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hs3_gt := half_lt_sqrt_three_div_two
        have hs3_lt := sqrt_three_div_two_lt_one
        obtain ⟨hx_ge, _, hy_pos, hy_le⟩ := arm0Pos_bounds hm (armRank_lt a)
        have hy_ub : 18 * arm0Pos m (armRank a) 1 ≤ arm0Pos m (armRank a) 0 := by nlinarith
        generalize ha : armIdx a = aa
        fin_cases aa
        · left; refine ⟨rfl, ?_⟩
          rw [threeArmPos_eq_iter_rot120]; have hdiv : a.val / m = 0 := congrArg Fin.val ha
          rw [hdiv, Function.iterate_zero, id_eq]; linarith
        · right; left; refine ⟨rfl, ?_, ?_⟩
          · rw [threeArmPos_eq_iter_rot120]; have hdiv : a.val / m = 1 := congrArg Fin.val ha
            rw [hdiv, Function.iterate_one, rot120_apply_zero]; nlinarith
          · rw [threeArmPos_eq_iter_rot120]; have hdiv : a.val / m = 1 := congrArg Fin.val ha
            rw [hdiv, Function.iterate_one, rot120_apply_one]; nlinarith
        · right; right; refine ⟨rfl, ?_, ?_⟩
          · rw [threeArmPos_eq_iter_rot120]; have hdiv : a.val / m = 2 := congrArg Fin.val ha
            rw [hdiv, show (rot120^[2] : EuclideanSpace ℝ (Fin 2) → _) = fun x ↦ rot120 (rot120 x)
              from rfl]
            dsimp only; rw [rot120_rot120_apply_zero]; nlinarith
          · rw [threeArmPos_eq_iter_rot120]; have hdiv : a.val / m = 2 := congrArg Fin.val ha
            rw [hdiv, show (rot120^[2] : EuclideanSpace ℝ (Fin 2) → _) = fun x ↦ rot120 (rot120 x)
              from rfl]
            dsimp only; rw [rot120_rot120_apply_one]; nlinarith
      rcases hsign i with ⟨hi0, hix⟩ | ⟨hi1, hix, hiy⟩ | ⟨hi2, hix, hiy⟩ <;>
      rcases hsign j with ⟨hj0, hjx⟩ | ⟨hj1, hjx, hjy⟩ | ⟨hj2, hjx, hjy⟩ <;>
      rw [hij] at * <;> first | exact hi0.trans hj0.symm | exact hi1.trans hj1.symm |
        exact hi2.trans hj2.symm | linarith
    · have hnorm : ∀ a : Fin (3 * m),
          threeArmPos m a 0 ^ 2 + threeArmPos m a 1 ^ 2 =
          arm0Pos m (armRank a) 0 ^ 2 + arm0Pos m (armRank a) 1 ^ 2 := by
        intro a
        have hrot_n : ∀ v : EuclideanSpace ℝ (Fin 2),
            rot120 v 0 ^ 2 + rot120 v 1 ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
          intro v; have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          simp only [rot120_apply_zero, rot120_apply_one]
          linear_combination ((1 / 4 : ℝ) * (v 0 ^ 2 + v 1 ^ 2)) * hsq
        rw [threeArmPos_eq_iter_rot120]
        obtain ⟨d, hd_eq⟩ : ∃ d, a.val / m = d := ⟨_, rfl⟩
        have hlt : d < 3 := by rw [← hd_eq]; simpa [armIdx_val] using (armIdx a).isLt
        rw [hd_eq]
        rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
        · rw [Function.iterate_zero, id_eq]
        · rw [Function.iterate_one]; exact hrot_n _
        · rw [show (rot120^[2] : EuclideanSpace ℝ (Fin 2) → _) = fun x ↦ rot120 (rot120 x)
            from rfl]
          dsimp only; rw [hrot_n, hrot_n]
      have hsq_eq := hnorm i
      rw [hij, hnorm j] at hsq_eq
      obtain ⟨hxi_ge, _, hyi_pos, hyi_le⟩ := arm0Pos_bounds hm (armRank_lt i)
      obtain ⟨hxj_ge, _, hyj_pos, hyj_le⟩ := arm0Pos_bounds hm (armRank_lt j)
      have hx_eq : arm0Pos m (armRank i) 0 = arm0Pos m (armRank j) 0 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hy_lt : arm0Pos m (armRank i) 1 < arm0Pos m (armRank j) 1 := by
            simp only [arm0Pos_apply_zero, arm0Pos_apply_one] at hlt ⊢
            have hden : (0 : ℝ) < 2 * (((3 * m : ℕ) : ℝ) ^ 2) := by positivity
            exact div_lt_div_of_pos_right (by nlinarith) hden
          nlinarith
        · have hy_gt : arm0Pos m (armRank j) 1 < arm0Pos m (armRank i) 1 := by
            simp only [arm0Pos_apply_zero, arm0Pos_apply_one] at hgt ⊢
            have hden : (0 : ℝ) < 2 * (((3 * m : ℕ) : ℝ) ^ 2) := by positivity
            exact div_lt_div_of_pos_right (by nlinarith) hden
          nlinarith
      simp only [arm0Pos_apply_zero, Nat.cast_inj] at hx_eq
      omega
  intro s hs
  by_cases hs2 : s.card ≤ 2
  · by_cases hs0 : s = ∅
    · subst hs0; exact affineIndependent_of_subsingleton ℝ _
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs0
      have hsub : Subsingleton {x : s // x ≠ ⟨a, ha⟩} := ⟨fun x y ↦ Subtype.ext <| Subtype.ext <|
        Finset.card_le_one.mp (show (s.erase a).card ≤ 1 by rw [Finset.card_erase_of_mem ha]; omega)
          _ (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr x.2, x.1.2⟩)
          _ (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr y.2, y.1.2⟩)⟩
      rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (⟨a, ha⟩ : s)]
      refine linearIndependent_iff'.mpr fun t g hg i hi ↦ ?_
      have herase : t.erase i = ∅ := Finset.eq_empty_of_forall_notMem fun j hj ↦
        (Finset.ne_of_mem_erase hj) (Subsingleton.elim j i)
      rw [← Finset.add_sum_erase t _ hi, herase, Finset.sum_empty, add_zero, smul_eq_zero] at hg
      exact hg.resolve_right (sub_ne_zero.mpr fun h ↦ i.2 (Subtype.ext (hinj h)))
  · have hs3 : s.card = 3 := Nat.le_antisymm hs (Nat.lt_of_not_ge hs2)
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs3
    let f : ({a, b, c} : Finset (Fin (3 * m))) → Fin 3 :=
      fun x ↦ if x.1 = a then 0 else if x.1 = b then 1 else 2
    have hfinj : Function.Injective f := fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      dsimp only [f] at hxy
      split_ifs at hxy <;> simp_all
    have hf_surj : Function.Surjective f := fun i ↦ by
      fin_cases i
      · exact ⟨⟨a, by simp⟩, by simp [f]⟩
      · exact ⟨⟨b, by simp⟩, by simp [f, hab.symm]⟩
      · exact ⟨⟨c, by simp⟩, by simp [f, hac.symm, hbc.symm]⟩
    let e3 : ({a, b, c} : Finset (Fin (3 * m))) ≃ Fin 3 := Equiv.ofBijective f ⟨hfinj, hf_surj⟩
    have haff : AffineIndependent ℝ ![threeArmPos m a, threeArmPos m b, threeArmPos m c] :=
      (EuclideanGeometry.planarCross_ne_zero_iff_affineIndependent _ _ _).mp
        (hcyc a b c hab hac hbc)
    have hcomp : (fun x : ({a, b, c} : Finset (Fin (3 * m))) ↦ threeArmPos m x.1) =
        ![threeArmPos m a, threeArmPos m b, threeArmPos m c] ∘ e3 := by
      ext ⟨x, hx⟩ i
      change threeArmPos m x i =
        ![threeArmPos m a, threeArmPos m b, threeArmPos m c] (f ⟨x, hx⟩) i
      dsimp only [f]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · simp
      · simp [hab.symm]
      · simp [hac.symm, hbc.symm]
    rw [hcomp]
    exact haff.comp_embedding e3.toEmbedding

private lemma threeArm_rot_step {m : ℕ} (hm : 0 < m) (g : Fin 4 → Fin (3 * m))
    (hg : InStrictlyConvexPosition (threeArmPos m ∘ g)) :
    ∃ g' : Fin 4 → Fin (3 * m),
      (∀ j, armIdx (g' j) = armIdx (g j) + 1) ∧
      (∀ j, armRank (g' j) = armRank (g j)) ∧
      InStrictlyConvexPosition (threeArmPos m ∘ g') := by
  choose g' hag' hrg' hpg' using fun j ↦ threeArmPos_cycle hm (g j)
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofLinearMap
      ⟨⟨rot120, rot120_add⟩, rot120_smul⟩
      ⟨⟨fun v ↦ rot120 (rot120 v), fun u v ↦ by simp [rot120_add]⟩,
        fun c v ↦ by simp [rot120_smul]⟩
      (by ext v i; simp [rot120_cube])
      (by ext v i; simp [rot120_cube])
  have hgp' : EuclideanSpace.InGeneralPosition (threeArmPos m ∘ g') := by
    intro s hs
    have hcomp : (fun x : s ↦ (threeArmPos m ∘ g') x.1) =
        L.toAffineEquiv ∘ (fun x : s ↦ (threeArmPos m ∘ g) x.1) := by
      ext x i; simp [L, hpg']
    rw [hcomp]
    exact L.toAffineEquiv.affineIndependent_iff.mpr (hg.1 s hs)
  refine ⟨g', hag', hrg', hgp', fun i hmem ↦ ?_⟩
  have hcomp : threeArmPos m ∘ g' = rot120 ∘ (threeArmPos m ∘ g) := funext hpg'
  rw [hcomp] at hmem
  have himg : (rot120 ∘ (threeArmPos m ∘ g)) '' {j | j ≠ i} =
      rot120 '' ((threeArmPos m ∘ g) '' {j | j ≠ i}) := Set.image_comp _ _ _
  rw [himg] at hmem
  have hL_coe :
      (L.toLinearMap.toAffineMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
        rot120 := rfl
  have hlin : rot120 '' convexHull ℝ ((threeArmPos m ∘ g) '' {j | j ≠ i}) =
      convexHull ℝ (rot120 '' ((threeArmPos m ∘ g) '' {j | j ≠ i})) := by
    rw [← hL_coe, AffineMap.image_convexHull]
  rw [← hlin] at hmem
  rcases hmem with ⟨q, hq, hq_eq⟩
  have hq' := congrArg (fun v ↦ rot120 (rot120 v)) hq_eq
  simp only [Function.comp_apply, rot120_cube] at hq'
  rw [hq'] at hq
  exact hg.2 i hq

private lemma threeArm_sort_arm0 {m : ℕ} {g : Fin 4 → Fin (3 * m)} {x y : Fin 4}
    (hxy : x ≠ y) (hax : armIdx (g x) = 0) (hay : armIdx (g y) = 0)
    (h3g : ∀ a : Fin 3, ∃ j : Fin 4, armIdx (g j) = a)
    (hg : InStrictlyConvexPosition (threeArmPos m ∘ g)) :
    ∃ a b c d : Fin 4, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      armIdx (g a) = 0 ∧ armIdx (g b) = 0 ∧ armIdx (g c) = 1 ∧ armIdx (g d) = 2 ∧
      armRank (g a) < armRank (g b) := by
  obtain ⟨c, hc⟩ := h3g 1
  obtain ⟨d, hd⟩ := h3g 2
  have hxc : x ≠ c := fun h ↦ by rw [h, hc] at hax; exact absurd hax (by decide)
  have hxd : x ≠ d := fun h ↦ by rw [h, hd] at hax; exact absurd hax (by decide)
  have hyc : y ≠ c := fun h ↦ by rw [h, hc] at hay; exact absurd hay (by decide)
  have hyd : y ≠ d := fun h ↦ by rw [h, hd] at hay; exact absurd hay (by decide)
  have hcd : c ≠ d := fun h ↦ by rw [h, hd] at hc; exact absurd hc (by decide)
  have hrxy : armRank (g x) ≠ armRank (g y) := fun h ↦
    hxy (hg.1.injective (by decide) (by
      have h1 := armIdx_armRank_inj (hax.trans hay.symm) h
      simp [h1]))
  rcases lt_or_gt_of_ne hrxy with hlt | hgt
  · exact ⟨x, y, c, d, hxy, hxc, hxd, hyc, hyd, hcd, hax, hay, hc, hd, hlt⟩
  · exact ⟨y, x, c, d, hxy.symm, hyc, hyd, hxc, hxd, hcd, hay, hax, hc, hd, hgt⟩

/-- No four points of `threeArmPos m` intersecting all three arms are in strictly convex
position (`Section~\ref{sec:geometric}`). -/
theorem not_inStrictlyConvexPosition_of_three_arms {m : ℕ} {f : Fin 4 → Fin (3 * m)}
    (hf_inj : Function.Injective f) (h3 : ∀ a : Fin 3, ∃ j : Fin 4, armIdx (f j) = a) :
    ¬ InStrictlyConvexPosition (threeArmPos m ∘ f) := by
  intro hconv
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact (f 0).elim0
  have hm : 1 ≤ m := hm_pos
  obtain ⟨j₁, _, j₂, _, hj₁₂, harm_eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (Finset.univ : Finset (Fin 4))) (t := (Finset.univ : Finset (Fin 3)))
    (f := fun j ↦ armIdx (f j)) (by simp) (fun j _ ↦ Finset.mem_univ _)
  have hex_arm0 : ∃ (g : Fin 4 → Fin (3 * m)) (a b c d : Fin 4),
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      armIdx (g a) = 0 ∧ armIdx (g b) = 0 ∧ armIdx (g c) = 1 ∧ armIdx (g d) = 2 ∧
      armRank (g a) < armRank (g b) ∧
      InStrictlyConvexPosition (threeArmPos m ∘ g) := by
    generalize ha1 : armIdx (f j₁) = a1
    fin_cases a1
    · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ha, hb, hc, hd, hlt⟩ :=
        threeArm_sort_arm0 hj₁₂ ha1 (harm_eq.symm.trans ha1) h3 hconv
      exact ⟨f, a, b, c, d, hab, hac, had, hbc, hbd, hcd, ha, hb, hc, hd, hlt, hconv⟩
    · obtain ⟨g1, hag1, _, hg1⟩ := threeArm_rot_step hm_pos f hconv
      obtain ⟨g2, hag2, _, hg2⟩ := threeArm_rot_step hm_pos g1 hg1
      have h3g2 : ∀ a : Fin 3, ∃ j : Fin 4, armIdx (g2 j) = a := fun a ↦ by
        obtain ⟨j, hj⟩ := h3 (a + 1)
        refine ⟨j, ?_⟩; rw [hag2, hag1, hj]; fin_cases a <;> decide
      have ha_j1 : armIdx (g2 j₁) = 0 := by rw [hag2, hag1, ha1]; decide
      have ha_j2 : armIdx (g2 j₂) = 0 := by rw [hag2, hag1, ← harm_eq, ha1]; decide
      obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ha, hb, hc, hd, hlt⟩ :=
        threeArm_sort_arm0 hj₁₂ ha_j1 ha_j2 h3g2 hg2
      exact ⟨g2, a, b, c, d, hab, hac, had, hbc, hbd, hcd, ha, hb, hc, hd, hlt, hg2⟩
    · obtain ⟨g1, hag1, _, hg1⟩ := threeArm_rot_step hm_pos f hconv
      have h3g1 : ∀ a : Fin 3, ∃ j : Fin 4, armIdx (g1 j) = a := fun a ↦ by
        obtain ⟨j, hj⟩ := h3 (a + 2)
        refine ⟨j, ?_⟩; rw [hag1, hj]; fin_cases a <;> decide
      have ha_j1 : armIdx (g1 j₁) = 0 := by rw [hag1, ha1]; decide
      have ha_j2 : armIdx (g1 j₂) = 0 := by rw [hag1, ← harm_eq, ha1]; decide
      obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ha, hb, hc, hd, hlt⟩ :=
        threeArm_sort_arm0 hj₁₂ ha_j1 ha_j2 h3g1 hg1
      exact ⟨g1, a, b, c, d, hab, hac, had, hbc, hbd, hcd, ha, hb, hc, hd, hlt, hg1⟩
  obtain ⟨g, a, b, c, d, hab, hac, had, hbc, hbd, hcd, ha, hb, hc, hd, hlt, hg⟩ := hex_arm0
  have hpa : threeArmPos m (g a) = arm0Pos m (armRank (g a)) := by
    rw [threeArmPos_eq_iter_rot120]; have : (g a).val / m = 0 := congrArg Fin.val ha; simp [this]
  have hpb : threeArmPos m (g b) = arm0Pos m (armRank (g b)) := by
    rw [threeArmPos_eq_iter_rot120]; have : (g b).val / m = 0 := congrArg Fin.val hb; simp [this]
  have hpc : threeArmPos m (g c) = rot120 (arm0Pos m (armRank (g c))) := by
    rw [threeArmPos_eq_iter_rot120]; have : (g c).val / m = 1 := congrArg Fin.val hc; simp [this]
  have hpd : threeArmPos m (g d) = rot120 (rot120 (arm0Pos m (armRank (g d)))) := by
    rw [threeArmPos_eq_iter_rot120]; have : (g d).val / m = 2 := congrArg Fin.val hd; simp [this]
  set p₁ := arm0Pos m (armRank (g a))
  set p₂ := arm0Pos m (armRank (g b))
  set q₁ := rot120 (arm0Pos m (armRank (g c)))
  set q₂ := rot120 (rot120 (arm0Pos m (armRank (g d))))
  set α := EuclideanGeometry.planarCross (p₂ - p₁) (q₁ - p₁)
  set β := -EuclideanGeometry.planarCross (p₂ - p₁) (q₂ - p₁)
  have hα : 0 < α := cross_arm0_arm0_arm1_pos hm hlt (armRank_lt _) (armRank_lt _)
  have hβ : 0 < β := neg_pos.mpr (cross_arm0_arm0_arm2_neg hm hlt (armRank_lt _) (armRank_lt _))
  have hαβ : 0 < α + β := by linarith
  let u : EuclideanSpace ℝ (Fin 2) := (β / (α + β)) • q₁ + (α / (α + β)) • q₂
  have hcross_u : EuclideanGeometry.planarCross (p₂ - p₁) (u - p₁) = 0 := by
    have hu_sub : u - p₁ = (β / (α + β)) • (q₁ - p₁) + (α / (α + β)) • (q₂ - p₁) := by
      have hw : (1 : ℝ) = β / (α + β) + α / (α + β) := by field_simp; ring
      calc u - p₁ = ((β / (α + β)) • q₁ + (α / (α + β)) • q₂) -
            (β / (α + β) + α / (α + β)) • p₁ := by rw [← hw, one_smul]
        _ = (β / (α + β)) • (q₁ - p₁) + (α / (α + β)) • (q₂ - p₁) := by module
    rw [hu_sub, EuclideanGeometry.planarCross_add_right, EuclideanGeometry.planarCross_smul_right,
      EuclideanGeometry.planarCross_smul_right]
    dsimp [α, β]; field_simp; ring
  have hu0_neg : u 0 < 0 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hs3_gt := half_lt_sqrt_three_div_two
    have hs3_lt := sqrt_three_div_two_lt_one
    obtain ⟨hxc_ge, _, hyc_pos, hyc_le⟩ := arm0Pos_bounds hm (armRank_lt (g c))
    obtain ⟨hxd_ge, _, hyd_pos, hyd_le⟩ := arm0Pos_bounds hm (armRank_lt (g d))
    have hyd_ub : 18 * arm0Pos m (armRank (g d)) 1 ≤ arm0Pos m (armRank (g d)) 0 := by nlinarith
    have hq1_0 : q₁ 0 < 0 := by dsimp [q₁]; rw [rot120_apply_zero]; nlinarith
    have hq2_0 : q₂ 0 < 0 := by
      dsimp [q₂]; rw [rot120_rot120_apply_zero]; nlinarith
    change (β / (α + β)) * q₁ 0 + (α / (α + β)) * q₂ 0 < 0
    nlinarith [div_pos hβ hαβ, div_pos hα hαβ]
  have hp1_0 : 1 ≤ p₁ 0 := (arm0Pos_bounds hm (armRank_lt (g a))).1
  have hp12_0 : p₁ 0 < p₂ 0 := by
    dsimp [p₁, p₂]; simp only [arm0Pos_apply_zero]
    exact_mod_cast (by omega : armRank (g a) + 1 < armRank (g b) + 1)
  have hden0 : p₂ 0 - u 0 ≠ 0 := by linarith
  have hden0_pos : 0 < p₂ 0 - u 0 := by linarith
  let t₁ : ℝ := (p₂ 0 - p₁ 0) / (p₂ 0 - u 0)
  let t₂ : ℝ := (p₁ 0 - u 0) / (p₂ 0 - u 0)
  have hp1_comb : t₁ • u + t₂ • p₂ = p₁ := by
    have hp21_ne : p₂ 0 - p₁ 0 ≠ 0 := by linarith
    have hy_rel : (p₂ 0 - p₁ 0) * (u 1 - p₁ 1) = (p₂ 1 - p₁ 1) * (u 0 - p₁ 0) := by
      rw [EuclideanGeometry.planarCross_def] at hcross_u
      simp only [PiLp.sub_apply] at hcross_u; linarith
    ext idx; fin_cases idx
    · change t₁ * u 0 + t₂ * p₂ 0 = p₁ 0
      dsimp [t₁, t₂]
      field_simp; ring
    · change t₁ * u 1 + t₂ * p₂ 1 = p₁ 1
      dsimp [t₁, t₂]
      field_simp; linarith
  let S : Set (EuclideanSpace ℝ (Fin 2)) := (threeArmPos m ∘ g) '' {j | j ≠ a}
  have hpb_mem : p₂ ∈ convexHull ℝ S := subset_convexHull ℝ S ⟨b, hab.symm, hpb⟩
  have hqc_mem : q₁ ∈ convexHull ℝ S := subset_convexHull ℝ S ⟨c, hac.symm, hpc⟩
  have hqd_mem : q₂ ∈ convexHull ℝ S := subset_convexHull ℝ S ⟨d, had.symm, hpd⟩
  have hu_mem : u ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S) hqc_mem hqd_mem (div_nonneg hβ.le hαβ.le) (div_nonneg hα.le hαβ.le)
      (by field_simp; ring)
  have hp1_mem : p₁ ∈ convexHull ℝ S := by
    rw [← hp1_comb]
    exact (convex_convexHull ℝ S) hu_mem hpb_mem
      (div_nonneg (by linarith) hden0_pos.le) (div_nonneg (by linarith) hden0_pos.le)
      (by dsimp [t₁, t₂]; field_simp; ring)
  have hmem_ga : threeArmPos m (g a) ∈ convexHull ℝ S := hpa.symm ▸ hp1_mem
  exact hg.2 a hmem_ga

/-- Any non-crossing bipartite edge set `E ⊆ ℕ × ℕ` on `(E.image fst).card + (E.image snd).card ≤ N`
vertices has at most `N - 1` edges. -/
lemma antitone_bipartite_edge_bound :
    ∀ (N : ℕ) (E : Finset (ℕ × ℕ)),
      (∀ p q, p ∈ E → q ∈ E → ¬ (p.1 < q.1 ∧ q.2 < p.2)) →
      (E.image Prod.fst).card + (E.image Prod.snd).card ≤ N →
      E.card ≤ N - 1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro E hanti hcard
    by_cases hE : E = ∅
    · subst hE; simp
    have hEne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
    let A := E.image Prod.fst
    let B := E.image Prod.snd
    have hAne : A.Nonempty := hEne.image Prod.fst
    have hBne : B.Nonempty := hEne.image Prod.snd
    let a₀ := A.min' hAne
    let b₀ := B.min' hBne
    have ha₀_mem : a₀ ∈ A := Finset.min'_mem A hAne
    have hb₀_mem : b₀ ∈ B := Finset.min'_mem B hBne
    have hN2 : 2 ≤ N := by
      have ha1 : 1 ≤ (E.image Prod.fst).card := Finset.card_pos.mpr hAne
      have hb1 : 1 ≤ (E.image Prod.snd).card := Finset.card_pos.mpr hBne
      omega
    have hdeg1 : (E.filter (fun p ↦ p.1 = a₀)).card ≤ 1 ∨
        (E.filter (fun p ↦ p.2 = b₀)).card ≤ 1 := by
      by_contra hboth; push Not at hboth
      obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := Finset.one_lt_card.mp hboth.1
      obtain ⟨q₁, hq₁, q₂, hq₂, hq₁₂⟩ := Finset.one_lt_card.mp hboth.2
      simp only [Finset.mem_filter] at hp₁ hp₂ hq₁ hq₂
      have hp_snd_ne : p₁.2 ≠ p₂.2 := fun h ↦ hp₁₂ (Prod.ext (hp₁.2.trans hp₂.2.symm) h)
      have hq_fst_ne : q₁.1 ≠ q₂.1 := fun h ↦ hq₁₂ (Prod.ext h (hq₁.2.trans hq₂.2.symm))
      obtain ⟨p, hpE, hpa, hpb_gt⟩ : ∃ p ∈ E, p.1 = a₀ ∧ b₀ < p.2 := by
        have hb1 : b₀ ≤ p₁.2 := Finset.min'_le B p₁.2 (Finset.mem_image.mpr ⟨p₁, hp₁.1, rfl⟩)
        have hb2 : b₀ ≤ p₂.2 := Finset.min'_le B p₂.2 (Finset.mem_image.mpr ⟨p₂, hp₂.1, rfl⟩)
        rcases eq_or_lt_of_le hb1 with e1 | gt1
        · exact ⟨p₂, hp₂.1, hp₂.2, by omega⟩
        · exact ⟨p₁, hp₁.1, hp₁.2, gt1⟩
      obtain ⟨q, hqE, hqa_gt, hqb⟩ : ∃ q ∈ E, a₀ < q.1 ∧ q.2 = b₀ := by
        have ha1 : a₀ ≤ q₁.1 := Finset.min'_le A q₁.1 (Finset.mem_image.mpr ⟨q₁, hq₁.1, rfl⟩)
        have ha2 : a₀ ≤ q₂.1 := Finset.min'_le A q₂.1 (Finset.mem_image.mpr ⟨q₂, hq₂.1, rfl⟩)
        rcases eq_or_lt_of_le ha1 with e1 | gt1
        · exact ⟨q₂, hq₂.1, by omega, hq₂.2⟩
        · exact ⟨q₁, hq₁.1, gt1, hq₁.2⟩
      exact hanti p q hpE hqE ⟨by omega, by omega⟩
    rcases hdeg1 with ha_le1 | hb_le1
    · let E' := E.filter (fun p ↦ p.1 ≠ a₀)
      have hpart : (E.filter (fun p ↦ p.1 = a₀)).card + E'.card = E.card := by
        simpa only [E', ne_eq] using
          Finset.card_filter_add_card_filter_not (s := E) (p := fun p ↦ p.1 = a₀)
      have hsubA : E'.image Prod.fst ⊆ A.erase a₀ := by
        rintro x hx; rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        simp only [E', Finset.mem_filter] at hp
        exact Finset.mem_erase.mpr ⟨hp.2, Finset.mem_image.mpr ⟨p, hp.1, rfl⟩⟩
      have hsubB : E'.image Prod.snd ⊆ B :=
        Finset.image_subset_image (Finset.filter_subset _ E)
      have hcA : (E'.image Prod.fst).card ≤ (E.image Prod.fst).card - 1 :=
        (Finset.card_le_card hsubA).trans_eq (Finset.card_erase_of_mem ha₀_mem)
      have hcB : (E'.image Prod.snd).card ≤ (E.image Prod.snd).card :=
        Finset.card_le_card hsubB
      have ha_pos : 1 ≤ (E.image Prod.fst).card := Finset.card_pos.mpr hAne
      have hcard' : (E'.image Prod.fst).card + (E'.image Prod.snd).card ≤ N - 1 := by omega
      have hih := ih (N - 1) (by omega) E'
        (fun p q hp hq ↦ hanti p q (Finset.filter_subset _ E hp) (Finset.filter_subset _ E hq))
        hcard'
      omega
    · let E' := E.filter (fun p ↦ p.2 ≠ b₀)
      have hpart : (E.filter (fun p ↦ p.2 = b₀)).card + E'.card = E.card := by
        simpa only [E', ne_eq] using
          Finset.card_filter_add_card_filter_not (s := E) (p := fun p ↦ p.2 = b₀)
      have hsubB : E'.image Prod.snd ⊆ B.erase b₀ := by
        rintro x hx; rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        simp only [E', Finset.mem_filter] at hp
        exact Finset.mem_erase.mpr ⟨hp.2, Finset.mem_image.mpr ⟨p, hp.1, rfl⟩⟩
      have hsubA : E'.image Prod.fst ⊆ A :=
        Finset.image_subset_image (Finset.filter_subset _ E)
      have hcB : (E'.image Prod.snd).card ≤ (E.image Prod.snd).card - 1 :=
        (Finset.card_le_card hsubB).trans_eq (Finset.card_erase_of_mem hb₀_mem)
      have hcA : (E'.image Prod.fst).card ≤ (E.image Prod.fst).card :=
        Finset.card_le_card hsubA
      have hb_pos : 1 ≤ (E.image Prod.snd).card := Finset.card_pos.mpr hBne
      have hcard' : (E'.image Prod.fst).card + (E'.image Prod.snd).card ≤ N - 1 := by omega
      have hih := ih (N - 1) (by omega) E'
        (fun p q hp hq ↦ hanti p q (Finset.filter_subset _ E hp) (Finset.filter_subset _ E hq))
        hcard'
      omega

private lemma image_openSegment_rot120 (a b : EuclideanSpace ℝ (Fin 2)) :
    rot120 '' openSegment ℝ a b = openSegment ℝ (rot120 a) (rot120 b) := by
  ext z; constructor
  · rintro ⟨w, ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩, rfl⟩
    exact ⟨t₁, t₂, ht₁, ht₂, hsum, by rw [rot120_add, rot120_smul, rot120_smul]⟩
  · rintro ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
    refine ⟨t₁ • a + t₂ • b, ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩, ?_⟩
    rw [rot120_add, rot120_smul, rot120_smul]

private lemma segmentsCross_rot120_iff (a b c d : EuclideanSpace ℝ (Fin 2)) :
    SegmentsCross (rot120 a) (rot120 b) (rot120 c) (rot120 d) ↔ SegmentsCross a b c d := by
  simp only [SegmentsCross_def, ← image_openSegment_rot120,
    ← Set.image_inter rot120_injective, Set.image_nonempty]

/-- Inter-arm edges `(u, v)` and `(u', v')` with `armRank u < armRank u'` and
`armRank v' < armRank v` cross in `threeArmPos m`. -/
lemma cross_inter_arm {m : ℕ} (hm : 1 ≤ m)
    {u u' v v' : Fin (3 * m)} (ha : armIdx u = armIdx u') (hb : armIdx v = armIdx v')
    (hab : armIdx u ≠ armIdx v) (hu : armRank u < armRank u') (hv : armRank v' < armRank v) :
    SegmentsCross (threeArmPos m u) (threeArmPos m v)
      (threeArmPos m u') (threeArmPos m v') := by
  have hrot : ∀ (x y x' y' : Fin (3 * m)),
      (∃ x1 y1 x1' y1' : Fin (3 * m),
        armIdx x1 = armIdx x + 1 ∧ armIdx y1 = armIdx y + 1 ∧
        armIdx x1' = armIdx x' + 1 ∧ armIdx y1' = armIdx y' + 1 ∧
        armRank x1 = armRank x ∧ armRank y1 = armRank y ∧
        armRank x1' = armRank x' ∧ armRank y1' = armRank y' ∧
        (SegmentsCross (threeArmPos m x1) (threeArmPos m y1)
          (threeArmPos m x1') (threeArmPos m y1') ↔
         SegmentsCross (threeArmPos m x) (threeArmPos m y)
          (threeArmPos m x') (threeArmPos m y'))) := by
    intro x y x' y'
    obtain ⟨x1, hx1, hrx1, hpx1⟩ := threeArmPos_cycle (by omega : 0 < m) x
    obtain ⟨y1, hy1, hry1, hpy1⟩ := threeArmPos_cycle (by omega : 0 < m) y
    obtain ⟨x1', hx1', hrx1', hpx1'⟩ := threeArmPos_cycle (by omega : 0 < m) x'
    obtain ⟨y1', hy1', hry1', hpy1'⟩ := threeArmPos_cycle (by omega : 0 < m) y'
    refine ⟨x1, y1, x1', y1', hx1, hy1, hx1', hy1', hrx1, hry1, hrx1', hry1', ?_⟩
    rw [hpx1, hpy1, hpx1', hpy1']
    exact segmentsCross_rot120_iff _ _ _ _
  have hcase01 : ∀ (x y x' y' : Fin (3 * m)),
      armIdx x = 0 → armIdx x' = 0 → armIdx y = 1 → armIdx y' = 1 →
      armRank x < armRank x' → armRank y' < armRank y →
      SegmentsCross (threeArmPos m x) (threeArmPos m y)
        (threeArmPos m x') (threeArmPos m y') := by
    intro x y x' y' hx hx' hy hy' hrx hry
    have hux : x ≠ x' := fun h ↦ by rw [h] at hrx; exact lt_irrefl _ hrx
    have huy : y ≠ y' := fun h ↦ by rw [h] at hry; exact lt_irrefl _ hry
    have hxy : x ≠ y := fun h ↦ by rw [h, hy] at hx; exact absurd hx (by decide)
    have hxy' : x ≠ y' := fun h ↦ by rw [h, hy'] at hx; exact absurd hx (by decide)
    have hx'y : x' ≠ y := fun h ↦ by rw [h, hy] at hx'; exact absurd hx' (by decide)
    have hx'y' : x' ≠ y' := fun h ↦ by rw [h, hy'] at hx'; exact absurd hx' (by decide)
    have hidx_inj : Function.Injective ![x, y, x', y'] := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    have hvec_eq : (threeArmPos m ∘ ![x, y, x', y']) =
        ![threeArmPos m x, threeArmPos m y, threeArmPos m x', threeArmPos m y'] := by
      ext i; fin_cases i <;> rfl
    have hgp4 : EuclideanSpace.InGeneralPosition
        ![threeArmPos m x, threeArmPos m y, threeArmPos m x', threeArmPos m y'] :=
      hvec_eq ▸ ((inGeneralPosition_threeArmPos m).comp_injective hidx_inj)
    rw [segmentsCross_iff_planarCross_neg hgp4]
    have hpx : threeArmPos m x = arm0Pos m (armRank x) := by
      rw [threeArmPos_eq_iter_rot120]; have : x.val / m = 0 := congrArg Fin.val hx; simp [this]
    have hpx' : threeArmPos m x' = arm0Pos m (armRank x') := by
      rw [threeArmPos_eq_iter_rot120]; have : x'.val / m = 0 := congrArg Fin.val hx'; simp [this]
    have hpy : threeArmPos m y = rot120 (arm0Pos m (armRank y)) := by
      rw [threeArmPos_eq_iter_rot120]; have : y.val / m = 1 := congrArg Fin.val hy; simp [this]
    have hpy' : threeArmPos m y' = rot120 (arm0Pos m (armRank y')) := by
      rw [threeArmPos_eq_iter_rot120]; have : y'.val / m = 1 := congrArg Fin.val hy'; simp [this]
    rw [hpx, hpx', hpy, hpy']
    set ax := arm0Pos m (armRank x)
    set ax' := arm0Pos m (armRank x')
    set ay := arm0Pos m (armRank y)
    set ay' := arm0Pos m (armRank y')
    have hc1 : EuclideanGeometry.planarCross (rot120 ay - ax) (ax' - ax) < 0 := by
      have hp := cross_arm0_arm0_arm1_pos hm hrx (armRank_lt x') (armRank_lt y)
      have hswap : EuclideanGeometry.planarCross (rot120 ay - ax) (ax' - ax) =
          -EuclideanGeometry.planarCross (ax' - ax) (rot120 ay - ax) := by
        rw [EuclideanGeometry.planarCross_def, EuclideanGeometry.planarCross_def]; ring
      linarith
    have hc2 : 0 < EuclideanGeometry.planarCross (rot120 ay - ax) (rot120 ay' - ax) := by
      have hp := cross_arm0_arm0_arm2_neg hm hry (armRank_lt y) (armRank_lt x)
      have hrot2 : EuclideanGeometry.planarCross (rot120 ay - ax) (rot120 ay' - ax) =
          EuclideanGeometry.planarCross (ay - rot120 (rot120 ax))
            (ay' - rot120 (rot120 ax)) := by
        calc EuclideanGeometry.planarCross (rot120 ay - ax) (rot120 ay' - ax)
            = EuclideanGeometry.planarCross (rot120 (rot120 (rot120 ay - ax)))
                (rot120 (rot120 (rot120 ay' - ax))) := by
              rw [planarCross_rot120, planarCross_rot120]
          _ = EuclideanGeometry.planarCross (ay - rot120 (rot120 ax))
                (ay' - rot120 (rot120 ax)) := by
              simp only [rot120_sub, rot120_cube]
      have hid : EuclideanGeometry.planarCross (ay - rot120 (rot120 ax))
          (ay' - rot120 (rot120 ax)) =
          -EuclideanGeometry.planarCross (ay - ay') (rot120 (rot120 ax) - ay') := by
        rw [EuclideanGeometry.planarCross_def, EuclideanGeometry.planarCross_def]
        simp only [PiLp.sub_apply]; ring
      linarith
    have hc3 : 0 < EuclideanGeometry.planarCross (rot120 ay' - ax') (ax - ax') := by
      have hp := cross_arm0_arm0_arm1_pos hm hrx (armRank_lt x') (armRank_lt y')
      have hid : EuclideanGeometry.planarCross (rot120 ay' - ax') (ax - ax') =
          EuclideanGeometry.planarCross (ax' - ax) (rot120 ay' - ax) := by
        rw [EuclideanGeometry.planarCross_def, EuclideanGeometry.planarCross_def]
        simp only [PiLp.sub_apply]; ring
      linarith
    have hc4 : EuclideanGeometry.planarCross (rot120 ay' - ax') (rot120 ay - ax') < 0 := by
      have hp := cross_arm0_arm0_arm2_neg hm hry (armRank_lt y) (armRank_lt x')
      have hrot2 : EuclideanGeometry.planarCross (rot120 ay' - ax') (rot120 ay - ax') =
          EuclideanGeometry.planarCross (ay' - rot120 (rot120 ax'))
            (ay - rot120 (rot120 ax')) := by
        calc EuclideanGeometry.planarCross (rot120 ay' - ax') (rot120 ay - ax')
            = EuclideanGeometry.planarCross (rot120 (rot120 (rot120 ay' - ax')))
                (rot120 (rot120 (rot120 ay - ax'))) := by
              rw [planarCross_rot120, planarCross_rot120]
          _ = EuclideanGeometry.planarCross (ay' - rot120 (rot120 ax'))
                (ay - rot120 (rot120 ax')) := by
              simp only [rot120_sub, rot120_cube]
      have hid : EuclideanGeometry.planarCross (ay' - rot120 (rot120 ax'))
          (ay - rot120 (rot120 ax')) =
          EuclideanGeometry.planarCross (ay - ay') (rot120 (rot120 ax') - ay') := by
        rw [EuclideanGeometry.planarCross_def, EuclideanGeometry.planarCross_def]
        simp only [PiLp.sub_apply]; ring
      linarith
    exact ⟨mul_neg_of_neg_of_pos hc1 hc2, mul_neg_of_pos_of_neg hc3 hc4⟩
  generalize hau : armIdx u = au; generalize hbv : armIdx v = bv
  fin_cases au <;> fin_cases bv
  · exact absurd (hau.trans hbv.symm) hab
  · exact hcase01 u v u' v' hau (ha.symm.trans hau) hbv (hb.symm.trans hbv) hu hv
  · obtain ⟨u1, v1, u1', v1', hau1, hbv1, hau1', hbv1', hru1, hrv1, hru1', hrv1', hiff1⟩ :=
      hrot u v u' v'
    rw [← hiff1, segmentsCross_comm_left, segmentsCross_comm_right, segmentsCross_symm]
    refine hcase01 v1' u1' v1 u1 ?_ ?_ ?_ ?_ (by rw [hrv1', hrv1]; exact hv)
      (by rw [hru1, hru1']; exact hu)
    · rw [hbv1', ← hb, hbv]; decide
    · rw [hbv1, hbv]; decide
    · rw [hau1', ← ha, hau]; decide
    · rw [hau1, hau]; decide
  · rw [segmentsCross_comm_left, segmentsCross_comm_right, segmentsCross_symm]
    exact hcase01 v' u' v u (hb.symm.trans hbv) hbv (ha.symm.trans hau) hau hv hu
  · exact absurd (hau.trans hbv.symm) hab
  · obtain ⟨u1, v1, u1', v1', hau1, hbv1, hau1', hbv1', hru1, hrv1, hru1', hrv1', hiff1⟩ :=
      hrot u v u' v'
    obtain ⟨u2, v2, u2', v2', hau2, hbv2, hau2', hbv2', hru2, hrv2, hru2', hrv2', hiff2⟩ :=
      hrot u1 v1 u1' v1'
    rw [← hiff1, ← hiff2]
    refine hcase01 u2 v2 u2' v2' ?_ ?_ ?_ ?_ (by rw [hru2, hru1, hru2', hru1']; exact hu)
      (by rw [hrv2', hrv1', hrv2, hrv1]; exact hv)
    · rw [hau2, hau1, hau]; decide
    · rw [hau2', hau1', ← ha, hau]; decide
    · rw [hbv2, hbv1, hbv]; decide
    · rw [hbv2', hbv1', ← hb, hbv]; decide
  · obtain ⟨u1, v1, u1', v1', hau1, hbv1, hau1', hbv1', hru1, hrv1, hru1', hrv1', hiff1⟩ :=
      hrot u v u' v'
    rw [← hiff1]
    refine hcase01 u1 v1 u1' v1' ?_ ?_ ?_ ?_ (by rw [hru1, hru1']; exact hu)
      (by rw [hrv1', hrv1]; exact hv)
    · rw [hau1, hau]; decide
    · rw [hau1', ← ha, hau]; decide
    · rw [hbv1, hbv]; decide
    · rw [hbv1', ← hb, hbv]; decide
  · obtain ⟨u1, v1, u1', v1', hau1, hbv1, hau1', hbv1', hru1, hrv1, hru1', hrv1', hiff1⟩ :=
      hrot u v u' v'
    obtain ⟨u2, v2, u2', v2', hau2, hbv2, hau2', hbv2', hru2, hrv2, hru2', hrv2', hiff2⟩ :=
      hrot u1 v1 u1' v1'
    rw [← hiff1, ← hiff2, segmentsCross_comm_left, segmentsCross_comm_right, segmentsCross_symm]
    refine hcase01 v2' u2' v2 u2 ?_ ?_ ?_ ?_ (by rw [hrv2', hrv1', hrv2, hrv1]; exact hv)
      (by rw [hru2, hru1, hru2', hru1']; exact hu)
    · rw [hbv2', hbv1', ← hb, hbv]; decide
    · rw [hbv2, hbv1, hbv]; decide
    · rw [hau2', hau1', ← ha, hau]; decide
    · rw [hau2, hau1, hau]; decide
  · exact absurd (hau.trans hbv.symm) hab

/-- The number of intra-arm edges of `K_{3(m+1)}` is at most `3 * (m + 1).choose 2`. -/
lemma card_intraArmEdges_le {m : ℕ}
    {_dec : DecidablePred (Sym2.lift ⟨fun x y : Fin (3 * (m + 1)) ↦ armIdx x = armIdx y,
      fun _ _ ↦ propext eq_comm⟩)} :
    ((⊤ : SimpleGraph (Fin (3 * (m + 1)))).edgeFinset.filter
      (Sym2.lift ⟨fun x y ↦ armIdx x = armIdx y, fun _ _ ↦ propext eq_comm⟩)).card ≤
      3 * (m + 1).choose 2 := by
  let N := 3 * (m + 1)
  let E_all := (⊤ : SimpleGraph (Fin N)).edgeFinset.filter
    (Sym2.lift ⟨fun x y ↦ armIdx x = armIdx y, fun _ _ ↦ propext eq_comm⟩)
  let armSet : Fin 3 → Finset (Fin N) := fun a ↦ Finset.univ.filter (fun x ↦ armIdx x = a)
  have harm_card : ∀ a : Fin 3, (armSet a).card = m + 1 := by
    intro a
    let f : Fin (m + 1) → Fin N := fun r ↦
      ⟨a.val * (m + 1) + r.val, by
        dsimp only [N]; nlinarith [a.isLt, r.isLt]⟩
    have hf_inj : Function.Injective f := fun r₁ r₂ h ↦ by
      ext; have := congrArg Fin.val h; dsimp only [f] at this; omega
    have harm_eq : armSet a = Finset.univ.image f := by
      ext x
      simp only [armSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx
        have hlt : x.val % (m + 1) < m + 1 := Nat.mod_lt _ (by omega)
        refine ⟨⟨x.val % (m + 1), hlt⟩, ?_⟩
        ext; dsimp only [f]
        have hdiv : x.val / (m + 1) = a.val := congrArg Fin.val hx
        have hdm := Nat.div_add_mod x.val (m + 1)
        rw [hdiv, mul_comm] at hdm
        omega
      · rintro ⟨r, rfl⟩
        ext; dsimp only [armIdx, f]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt r.isLt, zero_add]
    rw [harm_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  classical
  let armEdgeFinset : Fin 3 → Finset (Sym2 (Fin N)) := fun a ↦
    (⊤ : SimpleGraph (armSet a)).edgeFinset.image (Sym2.map Subtype.val)
  have hsub : E_all ⊆ Finset.univ.biUnion armEdgeFinset := by
    intro edge hedge
    simp only [E_all, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hedge
    induction edge using Sym2.ind with
    | _ x y =>
      simp only [Sym2.lift_mk] at hedge
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, armEdgeFinset, Finset.mem_image,
        SimpleGraph.mem_edgeFinset]
      have hx_mem : x ∈ armSet (armIdx x) := by simp [armSet]
      have hy_mem : y ∈ armSet (armIdx x) := by simp [armSet, hedge.2]
      refine ⟨armIdx x, s(⟨x, hx_mem⟩, ⟨y, hy_mem⟩), ?_, rfl⟩
      simpa using hedge.1
  have hcard_arm : ∀ a : Fin 3, (armEdgeFinset a).card = (m + 1).choose 2 := by
    intro a
    rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.coe_injective),
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe, harm_card a]
  calc E_all.card ≤ (Finset.univ.biUnion armEdgeFinset).card := Finset.card_le_card hsub
    _ ≤ ∑ a : Fin 3, (armEdgeFinset a).card := Finset.card_biUnion_le
    _ = 3 * (m + 1).choose 2 := by simp [hcard_arm]

end ThreeArmConstruction

end Papers.arxiv_2111_03933
