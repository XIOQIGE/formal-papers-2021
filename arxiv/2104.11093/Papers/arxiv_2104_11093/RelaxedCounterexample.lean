module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Lock and Tomas McKelvey,
   "Undiscounted Control Policy Generation for Continuous-Valued Optimal Control by Approximate
   Dynamic Programming", arXiv:2104.11093 (v1), https://arxiv.org/abs/2104.11093. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2104_11093.EquilibriumRelaxation

/-!
# Counterexample to Unconditional Setpoint Realization

This module constructs a continuous, globally bounded 2D discrete-time control system satisfying
all four standing assumptions (`IsContBoundedProblem`, `HasUniqueOptimalTraj`,
`IsStationaryOptimalPolicy`, `HasEquilibriumConvergence`) on a nontrivial feasible initial set
`{ p | max |p 0| |p 1| ≤ 1 / 4 }`, together with an initial condition in
`relaxedFeasibleInitSet` whose unique relaxed-optimal trajectory at `lam = 0` follows a
four-quadrant heteroclinic cycle with exponentially growing quadrant dwell times, so its Cesàro
stage averages of `fa` fail to converge.

## Main declarations

- `exists_counterexample_theorem7_relaxedOptimal_diverge`: proves that `\label{enu:relaxed-optimal}`
  in `\label{thm:relaxed}` (`paper_rev_arxiv.tex`, lines 399–420)
  requires the Cesàro limit `\label{eq:relaxed_alpha_def}` of the relaxed-optimal trajectory to
  exist.
-/

@[expose] public section

namespace Papers.arxiv_2104_11093

section RelaxedCesaroCounterexample

private def unitClamp (t : ℝ) : ℝ := max (-1) (min 1 t)

private lemma continuous_unitClamp : Continuous unitClamp :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma abs_unitClamp_le_one (t : ℝ) : |unitClamp t| ≤ 1 :=
  abs_le.mpr ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 t)⟩

private lemma unitClamp_eq_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : unitClamp t = t := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  simp [unitClamp, min_eq_right h2, max_eq_right h1]

private lemma unitClamp_nonpos_iff {t : ℝ} : unitClamp t ≤ 0 ↔ t ≤ 0 := by
  rw [unitClamp, max_le_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ht ↦ ⟨by norm_num, (min_le_right 1 t).trans ht⟩⟩
  rcases le_total 1 t with h1 | h1
  · rw [min_eq_left h1] at h; linarith
  · rwa [min_eq_right h1] at h

private def rotCW (p : Fin 2 → ℝ) : Fin 2 → ℝ := ![p 1, -p 0]

private lemma continuous_rotCW : Continuous rotCW :=
  continuous_pi fun j ↦ by
    fin_cases j <;> [exact continuous_apply 1; exact (continuous_apply 0).neg]

private lemma rotCW_four (p : Fin 2 → ℝ) : rotCW (rotCW (rotCW (rotCW p))) = p := by
  ext j; fin_cases j <;> simp [rotCW]

private lemma rotCW_max_abs (p : Fin 2 → ℝ) :
    max |(rotCW p) 0| |(rotCW p) 1| = max |p 0| |p 1| := by
  simp [rotCW, max_comm]

private lemma rotCW_injective : Function.Injective rotCW := by
  intro p₁ p₂ hp; ext j; fin_cases j
  · have h := congr_fun hp 1
    simp only [rotCW, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    exact neg_inj.mp h
  · have h := congr_fun hp 0
    simp only [rotCW, Matrix.cons_val_zero] at h
    exact h

private noncomputable def bowenQuad1 (x y : ℝ) : Fin 2 → ℝ :=
  let sx := min 1 (4 * x)
  let sy := min 1 (4 * y)
  ![(1 - sy) * max 0 (2 * x - 1) + sy * ((7 + x) / 8),
    (1 - sx) * max 0 (2 * y - 1) + sx * ((15 * y - 7) / 8)]

private lemma continuous_bowenQuad1_comp {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a ↦ bowenQuad1 (f a) (g a) := by
  refine continuous_pi fun j ↦ ?_
  fin_cases j
  · exact (((continuous_const.sub (continuous_const.min (continuous_const.mul hg))).mul
      (continuous_const.max ((continuous_const.mul hf).sub continuous_const))).add
      ((continuous_const.min (continuous_const.mul hg)).mul
        ((continuous_const.add hf).div_const 8)))
  · exact (((continuous_const.sub (continuous_const.min (continuous_const.mul hf))).mul
      (continuous_const.max ((continuous_const.mul hg).sub continuous_const))).add
      ((continuous_const.min (continuous_const.mul hf)).mul
        (((continuous_const.mul hg).sub continuous_const).div_const 8)))

private lemma rotCW_bowenQuad1_zero (t : ℝ) : rotCW (bowenQuad1 0 t) = bowenQuad1 t 0 := by
  ext j; fin_cases j <;> simp [rotCW, bowenQuad1]; ring

private lemma bowenQuad1_linear {x y : ℝ} (hx : 1 / 4 ≤ x) (hy : 1 / 4 ≤ y) :
    bowenQuad1 x y = ![(7 + x) / 8, (15 * y - 7) / 8] := by
  have hsx : min 1 (4 * x) = 1 := min_eq_left (by linarith)
  have hsy : min 1 (4 * y) = 1 := min_eq_left (by linarith)
  ext j; fin_cases j <;> simp [bowenQuad1, hsx, hsy]

private lemma bowenQuad1_bounds {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |bowenQuad1 x y 0| ≤ 1 ∧ |bowenQuad1 x y 1| ≤ 1 := by
  have hsx0 : 0 ≤ min 1 (4 * x) := le_min zero_le_one (by linarith)
  have hsx1 : min 1 (4 * x) ≤ 1 := min_le_left _ _
  have hsy0 : 0 ≤ min 1 (4 * y) := le_min zero_le_one (by linarith)
  have hsy1 : min 1 (4 * y) ≤ 1 := min_le_left _ _
  have hmx0 : 0 ≤ max 0 (2 * x - 1) := le_max_left _ _
  have hmx1 : max 0 (2 * x - 1) ≤ 1 := max_le zero_le_one (by linarith)
  have hmy0 : 0 ≤ max 0 (2 * y - 1) := le_max_left _ _
  have hmy1 : max 0 (2 * y - 1) ≤ 1 := max_le zero_le_one (by linarith)
  rw [abs_le, abs_le]; dsimp only [bowenQuad1, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

private lemma bowenQuad1_max_ge_half {x y : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (_hy1 : y ≤ 1) (hmax : 1 / 2 ≤ max x y) :
    1 / 2 ≤ max |bowenQuad1 x y 0| |bowenQuad1 x y 1| := by
  by_cases hy4 : 1 / 4 ≤ y
  · refine le_max_of_le_left ?_
    have hsy : min 1 (4 * y) = 1 := min_eq_left (by linarith)
    dsimp only [bowenQuad1, Matrix.cons_val_zero]; rw [hsy]
    simp only [sub_self, zero_mul, zero_add, one_mul]
    exact le_trans (by linarith) (le_abs_self _)
  · have hx2 : 1 / 2 ≤ x := by rcases le_max_iff.mp hmax with h | h <;> linarith
    have hsx : min 1 (4 * x) = 1 := min_eq_left (by linarith)
    by_cases hy7 : 1 / 7 ≤ y
    · refine le_max_of_le_left ?_
      have hsy : min 1 (4 * y) = 4 * y := min_eq_right (by linarith)
      have hmx : max 0 (2 * x - 1) = 2 * x - 1 := max_eq_right (by linarith)
      dsimp only [bowenQuad1, Matrix.cons_val_zero]; rw [hsy, hmx]
      have h0 : 0 ≤ (1 - 4 * y) * (2 * x - 1) := mul_nonneg (by linarith) (by linarith)
      have h1 : 1 / 2 ≤ 4 * y * ((7 + x) / 8) := by nlinarith
      exact le_trans (by linarith) (le_abs_self _)
    · refine le_max_of_le_right ?_
      dsimp only [bowenQuad1, Matrix.cons_val_one, Matrix.head_cons]; rw [hsx]
      simp only [sub_self, zero_mul, zero_add, one_mul, Matrix.cons_val_zero]
      exact le_trans (by linarith) (neg_le_abs _)

private noncomputable def bowenRight (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if 0 ≤ p 1 then bowenQuad1 (min 1 |p 0|) (min 1 |p 1|)
  else rotCW (bowenQuad1 (min 1 |p 1|) (min 1 |p 0|))

private noncomputable def bowenLeft (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if 0 ≤ p 1 then rotCW (rotCW (rotCW (bowenQuad1 (min 1 |p 1|) (min 1 |p 0|))))
  else rotCW (rotCW (bowenQuad1 (min 1 |p 0|) (min 1 |p 1|)))

private noncomputable def bowenMap (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if 0 ≤ p 0 then bowenRight p else bowenLeft p

private lemma continuous_bowenMap : Continuous bowenMap := by
  have hax : Continuous fun p : Fin 2 → ℝ ↦ min 1 |p 0| :=
    continuous_const.min (continuous_apply 0).abs
  have hay : Continuous fun p : Fin 2 → ℝ ↦ min 1 |p 1| :=
    continuous_const.min (continuous_apply 1).abs
  have hf1 := continuous_bowenQuad1_comp hax hay
  have hf2 := continuous_bowenQuad1_comp hay hax
  have hright : Continuous bowenRight := by
    refine Continuous.if (fun p hp ↦ ?_) hf1 (continuous_rotCW.comp hf2)
    have hp1 : p 1 = 0 := (frontier_le_subset_eq continuous_const (continuous_apply 1) hp).symm
    simp [hp1, rotCW_bowenQuad1_zero]
  have hleft : Continuous bowenLeft := by
    refine Continuous.if (fun p hp ↦ ?_)
      (continuous_rotCW.comp (continuous_rotCW.comp (continuous_rotCW.comp hf2)))
      (continuous_rotCW.comp (continuous_rotCW.comp hf1))
    have hp1 : p 1 = 0 := (frontier_le_subset_eq continuous_const (continuous_apply 1) hp).symm
    simp [hp1, rotCW_bowenQuad1_zero]
  refine Continuous.if (fun p hp ↦ ?_) hright hleft
  have hp0 : p 0 = 0 := (frontier_le_subset_eq continuous_const (continuous_apply 0) hp).symm
  dsimp only [bowenRight, bowenLeft]; rw [hp0, abs_zero, min_eq_right zero_le_one]
  split_ifs
  · rw [← rotCW_bowenQuad1_zero, rotCW_four]
  · rw [← rotCW_bowenQuad1_zero]

private lemma bowenMap_eq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    bowenMap ![x, y] = bowenQuad1 (min 1 x) (min 1 y) := by
  simp [bowenMap, bowenRight, hx, hy, abs_of_nonneg hx, abs_of_nonneg hy]

private lemma bowenMap_rotCW (p : Fin 2 → ℝ) : bowenMap (rotCW p) = rotCW (bowenMap p) := by
  rcases lt_trichotomy (p 0) 0 with hx | hx | hx <;> rcases lt_trichotomy (p 1) 0 with hy | hy | hy
  · ext j; fin_cases j <;>
      simp [bowenMap, bowenLeft, rotCW, not_le.mpr hx, not_le.mpr hy,
        show 0 ≤ -p 0 by linarith, abs_of_neg hx, abs_of_neg hy]
  · ext j; fin_cases j <;>
      simp [bowenMap, bowenRight, bowenLeft, rotCW, not_le.mpr hx, hy,
        show 0 ≤ -p 0 by linarith, abs_of_neg hx, bowenQuad1]
  · ext j; fin_cases j <;>
      simp [bowenMap, bowenRight, bowenLeft, rotCW, not_le.mpr hx, hy.le,
        show 0 ≤ -p 0 by linarith, abs_of_neg hx, abs_of_pos hy]
  · ext j; fin_cases j
    · simp [bowenMap, bowenRight, bowenLeft, rotCW, hx, hy.not_ge, abs_of_neg hy, bowenQuad1]
    · simp [bowenMap, bowenRight, bowenLeft, rotCW, hx, hy.not_ge, abs_of_neg hy, bowenQuad1]
      ring
  · ext j; fin_cases j <;>
      simp [bowenMap, bowenRight, rotCW, hx, hy, bowenQuad1]
  · ext j; fin_cases j
    · simp [bowenMap, bowenRight, rotCW, hx, hy.le, abs_of_pos hy, bowenQuad1]
    · simp [bowenMap, bowenRight, rotCW, hx, hy.le, abs_of_pos hy, bowenQuad1]; ring
  · ext j; fin_cases j <;>
      simp [bowenMap, bowenRight, bowenLeft, rotCW, hx.le, not_le.mpr hy,
        show ¬ 0 ≤ -p 0 by linarith, abs_of_pos hx, abs_of_neg hy]
  · ext j; fin_cases j <;>
      simp [bowenMap, bowenRight, rotCW, hx.le, hy,
        show ¬ 0 ≤ -p 0 by linarith, abs_of_pos hx, bowenQuad1]
  · ext j; fin_cases j <;>
      simp [bowenMap, bowenRight, rotCW, hx.le, hy.le,
        show ¬ 0 ≤ -p 0 by linarith, abs_of_pos hx, abs_of_pos hy]

private lemma bowenMap_rotCW_iterate (n : ℕ) (p : Fin 2 → ℝ) :
    bowenMap (rotCW^[n] p) = rotCW^[n] (bowenMap p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, bowenMap_rotCW]

private lemma bowenMap_iterate_rotCW (n k : ℕ) (p : Fin 2 → ℝ) :
    bowenMap^[k] (rotCW^[n] p) = rotCW^[n] (bowenMap^[k] p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, bowenMap_rotCW_iterate, ih]

private lemma bowenMap_bounds (p : Fin 2 → ℝ) :
    |bowenMap p 0| ≤ 1 ∧ |bowenMap p 1| ≤ 1 := by
  have hax : 0 ≤ min 1 |p 0| ∧ min 1 |p 0| ≤ 1 :=
    ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩
  have hay : 0 ≤ min 1 |p 1| ∧ min 1 |p 1| ≤ 1 :=
    ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩
  have hb1 := bowenQuad1_bounds hax.1 hax.2 hay.1 hay.2
  have hb2 := bowenQuad1_bounds hay.1 hay.2 hax.1 hax.2
  dsimp only [bowenMap, bowenRight, bowenLeft]
  split_ifs <;> simp [rotCW, hb1.1, hb1.2, hb2.1, hb2.2]

private lemma bowenMap_max_ge_half {p : Fin 2 → ℝ} (hmax : 1 / 2 ≤ max |p 0| |p 1|) :
    1 / 2 ≤ max |bowenMap p 0| |bowenMap p 1| := by
  have hax : 0 ≤ min 1 |p 0| ∧ min 1 |p 0| ≤ 1 :=
    ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩
  have hay : 0 ≤ min 1 |p 1| ∧ min 1 |p 1| ≤ 1 :=
    ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩
  have hmin : 1 / 2 ≤ max (min 1 |p 0|) (min 1 |p 1|) := by
    rcases le_max_iff.mp hmax with h | h
    · exact le_max_of_le_left (le_min (by norm_num) h)
    · exact le_max_of_le_right (le_min (by norm_num) h)
  have hm1 := bowenQuad1_max_ge_half hax.1 hax.2 hay.1 hay.2 hmin
  have hm2 := bowenQuad1_max_ge_half hay.1 hay.2 hax.1 hax.2 (by rw [max_comm]; exact hmin)
  dsimp only [bowenMap, bowenRight, bowenLeft]
  split_ifs
  · exact hm1
  · rw [rotCW_max_abs]; exact hm2
  · rw [rotCW_max_abs, rotCW_max_abs, rotCW_max_abs]; exact hm2
  · rw [rotCW_max_abs, rotCW_max_abs]; exact hm1

private lemma bowen_linear_phase (a b : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1 / 2)
    (hb0 : 0 < b) (hb1 : b ≤ 2 / 5) :
    ∃ m : ℕ, 1 ≤ m ∧
      (∀ j ≤ m, bowenMap^[j] ![1 - a, 1 - b] = ![1 - a / (8 : ℝ) ^ j, 1 - (15 / 8 : ℝ) ^ j * b]) ∧
      (∀ j < m, (15 / 8 : ℝ) ^ j * b ≤ 2 / 5) ∧
      (∀ j ≤ m, (15 / 8 : ℝ) ^ j * b ≤ 3 / 4) ∧
      (2 / 5 : ℝ) < (15 / 8 : ℝ) ^ m * b := by
  have hex : ∃ m : ℕ, (2 / 5 : ℝ) < (15 / 8 : ℝ) ^ m * b := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 15 / 8)).atTop_mul_const
        hb0).eventually (Filter.eventually_ge_atTop (1 : ℝ)))
    exact ⟨N, lt_of_lt_of_le (by norm_num) (hN N le_rfl)⟩
  let m := Nat.find hex
  have hm_gt : (2 / 5 : ℝ) < (15 / 8 : ℝ) ^ m * b := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra hlt
    have h0 : m = 0 := by omega
    rw [h0, pow_zero, one_mul] at hm_gt; linarith
  have hlt_all : ∀ j < m, (15 / 8 : ℝ) ^ j * b ≤ 2 / 5 := fun j hj ↦
    le_of_not_gt (Nat.find_min hex hj)
  have hle_all : ∀ j ≤ m, (15 / 8 : ℝ) ^ j * b ≤ 3 / 4 := by
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hk := hlt_all k (by omega)
      rw [hk_eq]
      calc (15 / 8 : ℝ) ^ (k + 1) * b = (15 / 8 : ℝ) * ((15 / 8 : ℝ) ^ k * b) := by ring
        _ ≤ 3 / 4 := by linarith
    · linarith [hlt_all j hlt]
  have horb : ∀ j ≤ m,
      bowenMap^[j] ![1 - a, 1 - b] = ![1 - a / (8 : ℝ) ^ j, 1 - (15 / 8 : ℝ) ^ j * b] := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; have hj' : j ≤ m := Nat.le_of_succ_le hj
      rw [Function.iterate_succ_apply', ih hj']
      have ha_pow : 0 ≤ a / (8 : ℝ) ^ j ∧ a / (8 : ℝ) ^ j ≤ 1 / 2 :=
        ⟨div_nonneg ha0.le (by positivity),
          (div_le_iff₀ (by positivity)).mpr
            (by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8) (n := j)])⟩
      have hb_pow : 0 ≤ (15 / 8 : ℝ) ^ j * b ∧ (15 / 8 : ℝ) ^ j * b ≤ 3 / 4 :=
        ⟨mul_nonneg (by positivity) hb0.le, hle_all j hj'⟩
      rw [bowenMap_eq_of_nonneg (by linarith) (by linarith),
        bowenQuad1_linear (by rw [min_eq_right (by linarith)]; linarith)
          (by rw [min_eq_right (by linarith)]; linarith),
        min_eq_right (by linarith), min_eq_right (by linarith)]
      ext idx; fin_cases idx <;> simp [pow_succ'] <;> ring
  exact ⟨m, hm_pos, horb, hlt_all, hle_all, hm_gt⟩

private lemma bowen_q4_entry {u v : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 7 / 8)
    (hv0 : 0 < v) (hv1 : v ≤ 1 / 4) :
    ∃ a' b' : ℝ,
      bowenMap ![1 - v, -u] = rotCW ![1 - a', 1 - b'] ∧
      0 < a' ∧ a' ≤ 1 / 2 ∧ 0 < b' ∧ b' ≤ 8 * v := by
  have hneg : ¬ (0 : ℝ) ≤ -u := by linarith
  have hpos : (0 : ℝ) ≤ 1 - v := by linarith
  have hmap : bowenMap ![1 - v, -u] = rotCW (bowenQuad1 u (1 - v)) := by
    change (if (0 : ℝ) ≤ ![1 - v, -u] 0 then bowenRight ![1 - v, -u]
      else bowenLeft ![1 - v, -u]) = _
    simp only [Matrix.cons_val_zero, hpos, ↓reduceIte, bowenRight, Matrix.cons_val_one,
      hneg, abs_of_neg (by linarith : -u < 0), neg_neg, abs_of_nonneg hpos,
      min_eq_right (by linarith : u ≤ 1), min_eq_right (by linarith : 1 - v ≤ 1)]
  have hsy : min 1 (4 * (1 - v)) = 1 := min_eq_left (by linarith)
  have hsx0 : 0 ≤ min 1 (4 * u) := le_min zero_le_one (by linarith)
  have hsx1 : min 1 (4 * u) ≤ 1 := min_le_left _ _
  have hmx : max 0 (2 * (1 - v) - 1) = 1 - 2 * v := by
    rw [max_eq_right (by linarith)]; ring
  let q := bowenQuad1 u (1 - v)
  refine ⟨1 - q 0, 1 - q 1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmap]; ext j; fin_cases j <;> simp [rotCW, q]
  · dsimp only [q, bowenQuad1, Matrix.cons_val_zero]; rw [hsy]; linarith
  · dsimp only [q, bowenQuad1, Matrix.cons_val_zero]; rw [hsy]; linarith
  · dsimp only [q, bowenQuad1, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
    rw [hmx]
    have h1 : 1 - 2 * v < 1 := by linarith
    have h2 : (15 * (1 - v) - 7) / 8 < 1 := by linarith
    nlinarith
  · dsimp only [q, bowenQuad1, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
    rw [hmx]
    have h1 : 1 - 2 * v ≤ (15 * (1 - v) - 7) / 8 := by linarith
    nlinarith

private lemma bowen_quadrant_pass {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2)
    (hb0 : 0 < b) (hb1 : b ≤ 1 / 4) :
    ∃ (m t : ℕ) (a' b' : ℝ),
      1 ≤ m ∧ (2 / 5 : ℝ) < (15 / 8 : ℝ) ^ m * b ∧ (t = 2 ∨ t = 3) ∧
      0 < a' ∧ a' ≤ 1 / 2 ∧ 0 < b' ∧ b' ≤ 2 * a / (8 : ℝ) ^ m ∧
      (∀ j < m, 1 / 2 ≤ bowenMap^[j] ![1 - a, 1 - b] 0 ∧
        1 / 2 ≤ bowenMap^[j] ![1 - a, 1 - b] 1) ∧
      bowenMap^[m + t] ![1 - a, 1 - b] = rotCW ![1 - a', 1 - b'] := by
  obtain ⟨m, hm_pos, horb, hlt_all, hle_all, hm_gt⟩ :=
    bowen_linear_phase a b ha0 ha1 hb0 (by linarith)
  have hm_coord : ∀ j < m, 1 / 2 ≤ bowenMap^[j] ![1 - a, 1 - b] 0 ∧
      1 / 2 ≤ bowenMap^[j] ![1 - a, 1 - b] 1 := by
    intro j hj
    rw [horb j hj.le]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (1 : ℝ) ≤ (8 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hdiv : a / (8 : ℝ) ^ j ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    exact ⟨by linarith, by linarith [hlt_all j hj]⟩
  let am := a / (8 : ℝ) ^ m
  let bm := (15 / 8 : ℝ) ^ m * b
  have ham0 : 0 < am := div_pos ha0 (by positivity)
  have ham1 : am ≤ 1 / 16 := by
    have h8 : (8 : ℝ) ≤ (8 : ℝ) ^ m := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hm_pos
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hbm_hi : bm ≤ 3 / 4 := hle_all m le_rfl
  have hstep1 : bowenMap^[m + 1] ![1 - a, 1 - b] =
      ![1 - am / 8, (15 * (1 - bm) - 7) / 8] := by
    rw [Function.iterate_succ_apply', horb m le_rfl,
      bowenMap_eq_of_nonneg (by linarith) (by linarith),
      bowenQuad1_linear (by rw [min_eq_right (by linarith)]; linarith)
        (by rw [min_eq_right (by linarith)]; linarith),
      min_eq_right (by linarith), min_eq_right (by linarith)]
    ext idx; fin_cases idx <;>
      (dsimp only [am, bm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring)
  let y1 := (15 * (1 - bm) - 7) / 8
  by_cases hy1_neg : y1 < 0
  · obtain ⟨a', b', hq_eq, ha'0, ha'1, hb'0, hb'1⟩ :=
      bowen_q4_entry (u := -y1) (v := am / 8) (by dsimp [y1] at hy1_neg ⊢; linarith)
        (by dsimp [y1] at hy1_neg ⊢; linarith) (by linarith) (by linarith)
    refine ⟨m, 2, a', b', hm_pos, hm_gt, Or.inl rfl, ha'0, ha'1, hb'0, ?_, hm_coord, ?_⟩
    · have hle1 : b' ≤ am := by linarith
      have ham_le : am ≤ 2 * a / (8 : ℝ) ^ m := by
        dsimp [am]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      exact hle1.trans ham_le
    · rw [show m + 2 = (m + 1) + 1 by omega, Function.iterate_succ_apply', hstep1]
      simpa [y1] using hq_eq
  · push Not at hy1_neg
    have hy1_4 : 4 * y1 ≤ 1 := by dsimp [y1]; linarith
    have hstep2 : bowenMap^[m + 2] ![1 - a, 1 - b] =
        ![(1 - 4 * y1) * (1 - am / 4) + 4 * y1 * (1 - am / 64), (15 * y1 - 7) / 8] := by
      rw [show m + 2 = (m + 1) + 1 by omega, Function.iterate_succ_apply', hstep1,
        bowenMap_eq_of_nonneg (by linarith) hy1_neg,
        min_eq_right (by linarith), min_eq_right (by linarith)]
      have hsx : min 1 (4 * (1 - am / 8)) = 1 := min_eq_left (by linarith)
      have hsy : min 1 (4 * y1) = 4 * y1 := min_eq_right hy1_4
      have hmx : max 0 (2 * (1 - am / 8) - 1) = 1 - am / 4 := by
        rw [max_eq_right (by linarith)]; ring
      ext idx; fin_cases idx
      · dsimp only [bowenQuad1, Matrix.cons_val_zero]; rw [hsx, hsy, hmx]; ring
      · dsimp only [bowenQuad1, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
        rw [hsx, hsy, hmx]; ring
    let x2 := (1 - 4 * y1) * (1 - am / 4) + 4 * y1 * (1 - am / 64)
    let y2 := (15 * y1 - 7) / 8
    have hx2_lo : 1 - am / 4 ≤ x2 := by dsimp [x2]; nlinarith
    have hx2_lt : x2 < 1 := by dsimp [x2]; nlinarith
    have hy2_lo : -(7 / 8 : ℝ) ≤ y2 := by dsimp [y2]; linarith
    have hy2_hi : y2 ≤ -(13 / 32 : ℝ) := by dsimp [y2]; linarith
    obtain ⟨a', b', hq_eq, ha'0, ha'1, hb'0, hb'1⟩ :=
      bowen_q4_entry (u := -y2) (v := 1 - x2) (by linarith) (by linarith)
        (by linarith) (by linarith)
    refine ⟨m, 3, a', b', hm_pos, hm_gt, Or.inr rfl, ha'0, ha'1, hb'0, ?_, hm_coord, ?_⟩
    · have hle2 : b' ≤ 2 * am := by linarith
      have h2am : 2 * am = 2 * a / (8 : ℝ) ^ m := by dsimp [am]; ring
      exact hle2.trans (le_of_eq h2am)
    · rw [show m + 3 = (m + 2) + 1 by omega, Function.iterate_succ_apply', hstep2]
      convert hq_eq using 2; ext j; fin_cases j <;> simp [x2, y2]

private lemma bowen_dwell_growth_zero {m : ℕ} (hm : 6 ≤ m) {b' : ℝ}
    (hb' : b' ≤ 1 / (2 * (8 : ℝ) ^ m)) :
    (15 / 8 : ℝ) ^ (3 * m + 1) * b' ≤ 2 / 5 := by
  have h1 : (15 / 8 : ℝ) ^ (3 * m + 1) = (15 / 8 : ℝ) * ((15 / 8 : ℝ) ^ 3) ^ m := by
    rw [pow_succ, ← pow_mul]; ring
  have h4 : (3375 / 4096 : ℝ) ^ m ≤ (3375 / 4096 : ℝ) ^ 6 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hm
  have h5 : (15 / 8 : ℝ) ^ (3 * m + 1) * b' ≤ (15 / 16 : ℝ) * (3375 / 4096 : ℝ) ^ 6 := by
    have hrew : ((15 / 8 : ℝ) ^ 3) ^ m / (8 : ℝ) ^ m = (3375 / 4096 : ℝ) ^ m := by
      rw [← div_pow]; norm_num
    calc (15 / 8 : ℝ) ^ (3 * m + 1) * b'
        ≤ (15 / 8 : ℝ) * ((15 / 8 : ℝ) ^ 3) ^ m * (1 / (2 * (8 : ℝ) ^ m)) := by
          rw [h1]; exact mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = (15 / 16 : ℝ) * (((15 / 8 : ℝ) ^ 3) ^ m / (8 : ℝ) ^ m) := by ring
      _ = (15 / 16 : ℝ) * (3375 / 4096 : ℝ) ^ m := by rw [hrew]
      _ ≤ (15 / 16 : ℝ) * (3375 / 4096 : ℝ) ^ 6 := by nlinarith
  linarith [show (15 / 16 : ℝ) * (3375 / 4096 : ℝ) ^ 6 ≤ 2 / 5 by norm_num]

private lemma bowen_dwell_growth {m : ℕ} (hm : 8 ≤ m) {b' : ℝ}
    (hb' : b' ≤ 1 / (8 : ℝ) ^ m) :
    (15 / 8 : ℝ) ^ (3 * m + 1) * b' ≤ 2 / 5 := by
  have h1 : (15 / 8 : ℝ) ^ (3 * m + 1) = (15 / 8 : ℝ) * ((15 / 8 : ℝ) ^ 3) ^ m := by
    rw [pow_succ, ← pow_mul]; ring
  have h4 : (3375 / 4096 : ℝ) ^ m ≤ (3375 / 4096 : ℝ) ^ 8 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hm
  have h5 : (15 / 8 : ℝ) ^ (3 * m + 1) * b' ≤ (15 / 8 : ℝ) * (3375 / 4096 : ℝ) ^ 8 := by
    have hrew : ((15 / 8 : ℝ) ^ 3) ^ m / (8 : ℝ) ^ m = (3375 / 4096 : ℝ) ^ m := by
      rw [← div_pow]; norm_num
    calc (15 / 8 : ℝ) ^ (3 * m + 1) * b'
        ≤ (15 / 8 : ℝ) * ((15 / 8 : ℝ) ^ 3) ^ m * (1 / (8 : ℝ) ^ m) := by
          rw [h1]; exact mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = (15 / 8 : ℝ) * (((15 / 8 : ℝ) ^ 3) ^ m / (8 : ℝ) ^ m) := by ring
      _ = (15 / 8 : ℝ) * (3375 / 4096 : ℝ) ^ m := by rw [hrew]
      _ ≤ (15 / 8 : ℝ) * (3375 / 4096 : ℝ) ^ 8 := by nlinarith
  linarith [show (15 / 8 : ℝ) * (3375 / 4096 : ℝ) ^ 8 ≤ 2 / 5 by norm_num]

private lemma rotCW_iterate_apply (q : ℕ) (p : Fin 2 → ℝ) :
    (rotCW^[q] p) 0 =
      (if q % 4 = 0 then p 0 else if q % 4 = 1 then p 1
       else if q % 4 = 2 then -p 0 else -p 1) ∧
    (rotCW^[q] p) 1 =
      (if q % 4 = 0 then p 1 else if q % 4 = 1 then -p 0
       else if q % 4 = 2 then -p 1 else p 0) := by
  induction q with
  | zero => simp
  | succ q ih =>
    simp only [Function.iterate_succ_apply', rotCW, Matrix.cons_val_zero, Matrix.cons_val_one,
      ih.1, ih.2]
    have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · have h1' : (q + 1) % 4 = 1 := by omega
      simp [h0, h1']
    · have h2' : (q + 1) % 4 = 2 := by omega
      simp [h1, h2']
    · have h3' : (q + 1) % 4 = 3 := by omega
      simp [h2, h3']
    · have h0' : (q + 1) % 4 = 0 := by omega
      simp [h3, h0']

private lemma bowen_step_pass (q N : ℕ) (a b : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1 / 2)
    (hb0 : 0 < b) (hb1 : b ≤ 1 / 4)
    (hN_eq : bowenMap^[N] ![3 / 4, 63 / 64] = rotCW^[q] ![1 - a, 1 - b]) :
    ∃ (m t : ℕ) (a' b' : ℝ), 1 ≤ m ∧ (2 / 5 : ℝ) < (15 / 8 : ℝ) ^ m * b ∧ (t = 2 ∨ t = 3) ∧
      0 < a' ∧ a' ≤ 1 / 2 ∧ 0 < b' ∧ b' ≤ 2 * a / (8 : ℝ) ^ m ∧
      (∀ j < m, (q % 4 = 0 ∨ q % 4 = 1 → 1 / 2 ≤ (bowenMap^[N + j] ![3 / 4, 63 / 64]) 0) ∧
        (q % 4 = 2 ∨ q % 4 = 3 → (bowenMap^[N + j] ![3 / 4, 63 / 64]) 0 ≤ -(1 / 2))) ∧
      bowenMap^[N + m + t] ![3 / 4, 63 / 64] = rotCW^[q + 1] ![1 - a', 1 - b'] := by
  obtain ⟨m, t, a', b', hm1, hm_gt, ht, ha'0, ha'1, hb'0, hb'1, hm_coord, hnext⟩ :=
    bowen_quadrant_pass ha0 ha1 hb0 hb1
  refine ⟨m, t, a', b', hm1, hm_gt, ht, ha'0, ha'1, hb'0, hb'1, fun j hj ↦ ?_, ?_⟩
  · have hNj : bowenMap^[N + j] ![3 / 4, 63 / 64] =
        rotCW^[q] (bowenMap^[j] ![1 - a, 1 - b]) := by
      rw [Nat.add_comm N j, Function.iterate_add_apply, hN_eq, bowenMap_iterate_rotCW]
    rw [hNj, (rotCW_iterate_apply q _).1]; obtain ⟨hc0, hc1⟩ := hm_coord j hj
    have hmod : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · simp only [h0, ↓reduceIte, zero_ne_one, or_false, OfNat.zero_ne_ofNat, or_self]
      exact ⟨fun _ ↦ by linarith, fun h ↦ absurd h (by simp)⟩
    · simp only [h1, one_ne_zero, false_or, ↓reduceIte, OfNat.one_ne_ofNat, or_self]
      exact ⟨fun _ ↦ by linarith, fun h ↦ absurd h (by simp)⟩
    · simp only [h2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, or_self, ↓reduceIte, true_or]
      exact ⟨fun h ↦ absurd h (by simp), fun _ ↦ by linarith⟩
    · simp only [h3, Nat.reduceEqDiff, or_self, ↓reduceIte, or_true]
      exact ⟨fun h ↦ absurd h (by simp), fun _ ↦ by linarith⟩
  · rw [show N + m + t = (m + t) + N by omega, Function.iterate_add_apply, hN_eq,
      bowenMap_iterate_rotCW, hnext, Function.iterate_succ_apply]

private lemma bowen_pass_sequence :
    ∃ (N m t : ℕ → ℕ),
      N 0 = 0 ∧
      (∀ q, N (q + 1) = N q + m q + t q) ∧
      (∀ q, N q ≤ m q) ∧
      (∀ q, 6 ≤ m q) ∧
      (∀ q, 3 * m q + 1 ≤ m (q + 1)) ∧
      (∀ q, t q = 2 ∨ t q = 3) ∧
      (∀ q, ∀ j < m q,
        (q % 4 = 0 ∨ q % 4 = 1 → 1 / 2 ≤ (bowenMap^[N q + j] ![3 / 4, 63 / 64]) 0) ∧
        (q % 4 = 2 ∨ q % 4 = 3 → (bowenMap^[N q + j] ![3 / 4, 63 / 64]) 0 ≤ -(1 / 2))) := by
  let P (q : ℕ) (s : ℕ × ℕ × ℕ × ℝ × ℝ) : Prop :=
    let (Nq, mq, tq, aq, bq) := s
    Nq ≤ mq ∧ 6 ≤ mq ∧ (1 ≤ q → 8 ≤ mq) ∧ (tq = 2 ∨ tq = 3) ∧
    0 < aq ∧ aq ≤ 1 / 2 ∧ 0 < bq ∧ bq ≤ 1 / 4 ∧
    bowenMap^[Nq] ![3 / 4, 63 / 64] = rotCW^[q] ![1 - aq, 1 - bq] ∧
    (∀ j < mq,
      (q % 4 = 0 ∨ q % 4 = 1 → 1 / 2 ≤ (bowenMap^[Nq + j] ![3 / 4, 63 / 64]) 0) ∧
      (q % 4 = 2 ∨ q % 4 = 3 → (bowenMap^[Nq + j] ![3 / 4, 63 / 64]) 0 ≤ -(1 / 2))) ∧
    ∃ (a' b' : ℝ), 0 < a' ∧ a' ≤ 1 / 2 ∧ 0 < b' ∧
      (q = 0 → b' ≤ 1 / (2 * (8 : ℝ) ^ mq)) ∧ (1 ≤ q → b' ≤ 1 / (8 : ℝ) ^ mq) ∧
      bowenMap^[Nq + mq + tq] ![3 / 4, 63 / 64] = rotCW^[q + 1] ![1 - a', 1 - b']
  have h0 : ∃ s, P 0 s ∧ s.1 = 0 := by
    have hx0_rot : bowenMap^[0] ![3 / 4, 63 / 64] =
        rotCW^[0] ![1 - (1 / 4 : ℝ), 1 - (1 / 64 : ℝ)] := by
      ext j; fin_cases j <;> simp <;> norm_num
    obtain ⟨m0, t0, a', b', _, hm0_gt, ht0, ha'0, ha'1, hb'0, hb'1, hsign0, hnext0⟩ :=
      bowen_step_pass 0 0 (1 / 4) (1 / 64) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hx0_rot
    have hm6 : 6 ≤ m0 := by
      by_contra hlt
      have hp5 : (15 / 8 : ℝ) ^ m0 ≤ (15 / 8 : ℝ) ^ 5 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hb'_le : b' ≤ 1 / (2 * (8 : ℝ) ^ m0) := by
      have hdiv : 2 * (1 / 4 : ℝ) / (8 : ℝ) ^ m0 ≤ 1 / (2 * (8 : ℝ) ^ m0) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 8) m0]
      linarith
    exact ⟨(0, m0, t0, 1 / 4, 1 / 64), ⟨Nat.zero_le m0, hm6, fun h ↦ absurd h (by omega),
      ht0, by norm_num, by norm_num, by norm_num, by norm_num, hx0_rot, hsign0, a', b',
      ha'0, ha'1, hb'0, fun _ ↦ hb'_le, fun h ↦ absurd h (by omega), hnext0⟩, rfl⟩
  have hsucc : ∀ q s, P q s → ∃ s', P (q + 1) s' ∧
      s'.1 = s.1 + s.2.1 + s.2.2.1 ∧ 3 * s.2.1 + 1 ≤ s'.2.1 := by
    rintro q ⟨Nq, mq, tq, aq, bq⟩
      ⟨hNm, hm6, hm8, ht, ha0, ha1, hb0, _, _, _, a', b', ha'0, ha'1, hb'0, hb'_z, hb'_p, hnext⟩
    have hb'_all : b' ≤ 1 / (8 : ℝ) ^ mq := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · have hle := hb'_z rfl
        have hdiv : 1 / (2 * (8 : ℝ) ^ mq) ≤ 1 / (8 : ℝ) ^ mq := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [pow_pos (by norm_num : (0 : ℝ) < 8) mq]
        linarith
      · exact hb'_p hq
    have hb'1_q : b' ≤ 1 / 4 := by
      have h8 : (8 : ℝ) ≤ (8 : ℝ) ^ mq := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) (by omega : 1 ≤ mq)
      have hdiv : 1 / (8 : ℝ) ^ mq ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    obtain ⟨m', t', a'', b'', _, hm'_gt, ht', ha''0, ha''1, hb''0, hb''1, hsign', hnext'⟩ :=
      bowen_step_pass (q + 1) (Nq + mq + tq) a' b' ha'0 ha'1 hb'0 hb'1_q hnext
    have hm'_ge : 3 * mq + 1 ≤ m' := by
      by_contra hlt
      have hp : (15 / 8 : ℝ) ^ m' ≤ (15 / 8 : ℝ) ^ (3 * mq + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hgrow : (15 / 8 : ℝ) ^ (3 * mq + 1) * b' ≤ 2 / 5 := by
        rcases Nat.eq_zero_or_pos q with rfl | hq
        · exact bowen_dwell_growth_zero hm6 (hb'_z rfl)
        · exact bowen_dwell_growth (hm8 hq) (hb'_p hq)
      have hbound : (15 / 8 : ℝ) ^ m' * b' ≤ 2 / 5 := by nlinarith
      linarith
    have hb''_le : b'' ≤ 1 / (8 : ℝ) ^ m' := by
      have hdiv : 2 * a' / (8 : ℝ) ^ m' ≤ 1 / (8 : ℝ) ^ m' :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hNm' : Nq + mq + tq ≤ m' := by rcases ht with rfl | rfl <;> omega
    exact ⟨(Nq + mq + tq, m', t', a', b'), ⟨hNm', by omega, fun _ ↦ by omega, ht', ha'0, ha'1,
      hb'0, hb'1_q, hnext, hsign', a'', b'', ha''0, ha''1, hb''0, fun h ↦ absurd h (by omega),
      fun _ ↦ hb''_le, hnext'⟩, rfl, hm'_ge⟩
  choose s0 hs0 hs0_fst using h0
  choose sNext hsNext_P hsNext_fst hsNext_m using hsucc
  let seq : ∀ q, { s // P q s } :=
    Nat.rec ⟨s0, hs0⟩ fun q sq ↦ ⟨sNext q sq.1 sq.2, hsNext_P q sq.1 sq.2⟩
  exact ⟨fun q ↦ (seq q).1.1, fun q ↦ (seq q).1.2.1, fun q ↦ (seq q).1.2.2.1, hs0_fst,
    fun q ↦ hsNext_fst q (seq q).1 (seq q).2, fun q ↦ (seq q).2.1,
    fun q ↦ (seq q).2.2.1, fun q ↦ hsNext_m q (seq q).1 (seq q).2,
    fun q ↦ (seq q).2.2.2.2.1, fun q ↦ (seq q).2.2.2.2.2.2.2.2.2.2.1⟩

private lemma bowen_cesaro_no_limit {fa : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ}
    (hfa_stage : ∀ k : ℕ, 1 ≤ fa (bowenMap^[k] ![3 / 4, 63 / 64]) 0 ∧
      fa (bowenMap^[k] ![3 / 4, 63 / 64]) 0 ≤ 3 ∧
      fa (bowenMap^[k] ![3 / 4, 63 / 64]) 0 = 2 + (bowenMap^[k] ![3 / 4, 63 / 64]) 0) :
    ∀ α : ℝ, ¬ HasLongRunAvg fa (fun k ↦ bowenMap^[k] ![3 / 4, 63 / 64]) (fun _ ↦ 0) α := by
  obtain ⟨N, m, t, _, hN_succ, hNm, hm6, hm_growth, ht12, hsign⟩ := bowen_pass_sequence
  let xR : ℕ → Fin 2 → ℝ := fun k ↦ bowenMap^[k] ![3 / 4, 63 / 64]
  let uR : ℕ → Fin 1 → ℝ := fun _ ↦ 0
  have hsum_split : ∀ q : ℕ,
      ∑ j ∈ Finset.range (N (q + 1) + m (q + 1)), fa (xR j) 0 =
        (∑ j ∈ Finset.range (N q), fa (xR j) 0) +
        (∑ j ∈ Finset.range (m q), fa (xR (N q + j)) 0) +
        (∑ j ∈ Finset.range (t q), fa (xR (N q + m q + j)) 0) +
        (∑ j ∈ Finset.range (m (q + 1)), fa (xR (N (q + 1) + j)) 0) := by
    intro q
    rw [show N (q + 1) + m (q + 1) = ((N q + m q) + t q) + m (q + 1) by rw [hN_succ],
      Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
    simp only [hN_succ]
  intro α hα
  have hhi : ∀ k : ℕ, ∃ K ≥ k, 21 / 10 ≤ finiteAvg fa xR uR K := by
    intro k; let q := 4 * k; let K := N (q + 1) + m (q + 1)
    have hK_ge : k ≤ K := by
      have hm_le : q + 1 ≤ m (q + 1) := by
        induction (q + 1) with | zero => omega | succ n ihn => have := hm_growth n; omega
      dsimp [K, q] at *; omega
    have hK_pos : 0 < K := by have := hm6 (q + 1); dsimp [K]; omega
    refine ⟨K, hK_ge, ?_⟩; rw [finiteAvg_def]; dsimp only [uR, xR]
    have s1 : (N q : ℝ) ≤ ∑ j ∈ Finset.range (N q), fa (bowenMap^[j] ![3 / 4, 63 / 64]) 0 := by
      simpa using Finset.sum_le_sum (s := Finset.range (N q)) fun j _ ↦ (hfa_stage j).1
    have s3 : (t q : ℝ) ≤
        ∑ j ∈ Finset.range (t q), fa (bowenMap^[N q + m q + j] ![3 / 4, 63 / 64]) 0 := by
      simpa using Finset.sum_le_sum (s := Finset.range (t q)) fun j _ ↦ (hfa_stage _).1
    have s2 : (5 / 2 : ℝ) * m q ≤
        ∑ j ∈ Finset.range (m q), fa (bowenMap^[N q + j] ![3 / 4, 63 / 64]) 0 := by
      have hterm : ∀ j ∈ Finset.range (m q),
          (5 / 2 : ℝ) ≤ fa (bowenMap^[N q + j] ![3 / 4, 63 / 64]) 0 := by
        intro j hj; rw [(hfa_stage _).2.2]
        linarith [(hsign q j (Finset.mem_range.mp hj)).1 (Or.inl (by dsimp [q]; omega))]
      simpa [mul_comm] using Finset.sum_le_sum hterm
    have s4 : (5 / 2 : ℝ) * m (q + 1) ≤
        ∑ j ∈ Finset.range (m (q + 1)), fa (bowenMap^[N (q + 1) + j] ![3 / 4, 63 / 64]) 0 := by
      have hterm : ∀ j ∈ Finset.range (m (q + 1)),
          (5 / 2 : ℝ) ≤ fa (bowenMap^[N (q + 1) + j] ![3 / 4, 63 / 64]) 0 := by
        intro j hj; rw [(hfa_stage _).2.2]
        linarith [(hsign (q + 1) j (Finset.mem_range.mp hj)).1 (Or.inr (by dsimp [q]; omega))]
      simpa [mul_comm] using Finset.sum_le_sum hterm
    have hK_cast : (K : ℝ) = N q + m q + t q + m (q + 1) := by
      dsimp [K]; rw [hN_succ]; push_cast; ring
    have hNm_r : (N q : ℝ) ≤ m q := Nat.cast_le.mpr (hNm q)
    have hm6_r : (6 : ℝ) ≤ m q := Nat.cast_le.mpr (hm6 q)
    have hmg_r : (3 : ℝ) * m q + 1 ≤ m (q + 1) := by exact_mod_cast hm_growth q
    have ht3_r : (t q : ℝ) ≤ 3 := by
      rcases ht12 q with h | h <;> simp [h]; norm_num
    have hsum := hsum_split q; dsimp only [xR] at hsum
    rw [mul_comm]
    exact (le_mul_inv_iff₀ (Nat.cast_pos.mpr hK_pos)).mpr (by linarith)
  have hlo : ∀ k : ℕ, ∃ K ≥ k, finiteAvg fa xR uR K ≤ 19 / 10 := by
    intro k; let q := 4 * k + 2; let K := N (q + 1) + m (q + 1)
    have hK_ge : k ≤ K := by
      have hm_le : q + 1 ≤ m (q + 1) := by
        induction (q + 1) with | zero => omega | succ n ihn => have := hm_growth n; omega
      dsimp [K, q] at *; omega
    have hK_pos : 0 < K := by have := hm6 (q + 1); dsimp [K]; omega
    refine ⟨K, hK_ge, ?_⟩; rw [finiteAvg_def]; dsimp only [uR, xR]
    have s1 : ∑ j ∈ Finset.range (N q), fa (bowenMap^[j] ![3 / 4, 63 / 64]) 0 ≤ 3 * (N q : ℝ) := by
      simpa [mul_comm] using Finset.sum_le_sum (s := Finset.range (N q)) fun j _ ↦ (hfa_stage j).2.1
    have s3 : ∑ j ∈ Finset.range (t q), fa (bowenMap^[N q + m q + j] ![3 / 4, 63 / 64]) 0 ≤
        3 * (t q : ℝ) := by
      simpa [mul_comm] using Finset.sum_le_sum (s := Finset.range (t q)) fun j _ ↦ (hfa_stage _).2.1
    have s2 : ∑ j ∈ Finset.range (m q), fa (bowenMap^[N q + j] ![3 / 4, 63 / 64]) 0 ≤
        (3 / 2 : ℝ) * m q := by
      have hterm : ∀ j ∈ Finset.range (m q),
          fa (bowenMap^[N q + j] ![3 / 4, 63 / 64]) 0 ≤ (3 / 2 : ℝ) := by
        intro j hj; rw [(hfa_stage _).2.2]
        linarith [(hsign q j (Finset.mem_range.mp hj)).2 (Or.inl (by dsimp [q]; omega))]
      simpa [mul_comm] using Finset.sum_le_sum hterm
    have s4 : ∑ j ∈ Finset.range (m (q + 1)), fa (bowenMap^[N (q + 1) + j] ![3 / 4, 63 / 64]) 0 ≤
        (3 / 2 : ℝ) * m (q + 1) := by
      have hterm : ∀ j ∈ Finset.range (m (q + 1)),
          fa (bowenMap^[N (q + 1) + j] ![3 / 4, 63 / 64]) 0 ≤ (3 / 2 : ℝ) := by
        intro j hj; rw [(hfa_stage _).2.2]
        linarith [(hsign (q + 1) j (Finset.mem_range.mp hj)).2 (Or.inr (by dsimp [q]; omega))]
      simpa [mul_comm] using Finset.sum_le_sum hterm
    have hK_cast : (K : ℝ) = N q + m q + t q + m (q + 1) := by
      dsimp [K]; rw [hN_succ]; push_cast; ring
    have hNm_r : (N q : ℝ) ≤ m q := Nat.cast_le.mpr (hNm q)
    have hm6_r : (6 : ℝ) ≤ m q := Nat.cast_le.mpr (hm6 q)
    have hmg_r : (3 : ℝ) * m q + 1 ≤ m (q + 1) := by exact_mod_cast hm_growth q
    have ht3_r : (t q : ℝ) ≤ 3 := by
      rcases ht12 q with h | h <;> simp [h]; norm_num
    have hsum := hsum_split q; dsimp only [xR] at hsum
    rw [mul_comm]
    exact (mul_inv_le_iff₀ (Nat.cast_pos.mpr hK_pos)).mpr (by linarith)
  have hα_ge : 21 / 10 ≤ α :=
    ge_of_tendsto_of_frequently (hasLongRunAvg_iff.mp hα) (Filter.frequently_atTop.mpr hhi)
  have hα_le : α ≤ 19 / 10 :=
    le_of_tendsto_of_frequently (hasLongRunAvg_iff.mp hα) (Filter.frequently_atTop.mpr hlo)
  linarith

/-- Counterexample showing that setpoint realization of a relaxed-optimal trajectory requires its
Cesàro stage averages of `fa` to converge: there exists a continuous, globally bounded 2D control
system satisfying `IsContBoundedProblem`, `HasUniqueOptimalTraj`, `IsStationaryOptimalPolicy`,
and `HasEquilibriumConvergence` on the nontrivial ball
`feasibleInitSet fd g fa 0 = { p | max |p 0| |p 1| ≤ 1 / 4 }`, together with an initial state
`x₀ ∈ relaxedFeasibleInitSet fd g` whose unique relaxed-optimal trajectory `(xRStar, uRStar)` at
`lam = 0` has divergent Cesàro stage averages of `fa`
(`∀ α : ℝ, ¬ HasLongRunAvg fa xRStar uRStar α`), so no target `α` makes `(xRStar, uRStar)`
feasible or optimal for the average-constrained problem. -/
private def bowenWeight (p : Fin 2 → ℝ) : ℝ :=
  min 1 (max 0 (4 * max |p 0| |p 1| - 1))

private noncomputable def bowenCounterFd (p : Fin 2 → ℝ) (_ : Fin 1 → ℝ) : Fin 2 → ℝ :=
  (1 - bowenWeight p) • ((1 / 2 : ℝ) • p) + bowenWeight p • bowenMap p

private noncomputable def bowenCounterG (p : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 3 → ℝ :=
  ![unitClamp |u 0|,
    unitClamp (max (|p 0| - 1) (|p 1| - 1)),
    unitClamp (min (max |p 0| |p 1| - 1 / 4) (1 / 2 - max |p 0| |p 1|))]

private def bowenCounterFa (p : Fin 2 → ℝ) (_ : Fin 1 → ℝ) : ℝ :=
  bowenWeight p * (2 + unitClamp (p 0))

private def bowenCounterFc (_ : Fin 2 → ℝ) (u : Fin 1 → ℝ) : ℝ :=
  (unitClamp (u 0)) ^ 2

private def bowenZeroPolicy (_ : Fin 2 → ℝ) : Fin 1 → ℝ := 0

theorem exists_counterexample_theorem7_relaxedOptimal_diverge :
    ∃ (fc fa : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (fd : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ))
      (g : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 3 → ℝ))
      (μStar : (Fin 2 → ℝ) → (Fin 1 → ℝ))
      (x₀ : Fin 2 → ℝ) (xRStar : ℕ → Fin 2 → ℝ) (uRStar : ℕ → Fin 1 → ℝ),
      IsContBoundedProblem fc fd g fa ∧
      HasUniqueOptimalTraj fc fd g fa 0 ∧
      IsStationaryOptimalPolicy fc fd g fa 0 μStar ∧
      HasEquilibriumConvergence fc fd g fa 0 0 0 ∧
      feasibleInitSet fd g fa 0 = { p : Fin 2 → ℝ | max |p 0| |p 1| ≤ 1 / 4 } ∧
      x₀ ∈ relaxedFeasibleInitSet fd g ∧
      HasUniqueRelaxedOptimalTraj fc fd g fa 0 x₀ ∧
      IsRelaxedOptimalTrajFrom fc fd g fa 0 x₀ xRStar uRStar 0 ∧
      (∀ α : ℝ, ¬ HasLongRunAvg fa xRStar uRStar α) ∧
      (∀ (α : ℝ) (xStar : ℕ → Fin 2 → ℝ) (uStar : ℕ → Fin 1 → ℝ) (JStar : ℝ),
        IsOptimalTrajFrom fc fd g fa α x₀ xStar uStar JStar → xRStar ≠ xStar) := by
  let x₀ : Fin 2 → ℝ := ![3 / 4, 63 / 64]
  let xRStar : ℕ → Fin 2 → ℝ := fun k ↦ bowenMap^[k] x₀
  let uRStar : ℕ → Fin 1 → ℝ := fun _ ↦ 0
  have hw_cont : Continuous bowenWeight :=
    continuous_const.min (continuous_const.max
      ((continuous_const.mul ((continuous_apply 0).abs.max (continuous_apply 1).abs)).sub
        continuous_const))
  have hw_bounds : ∀ p, 0 ≤ bowenWeight p ∧ bowenWeight p ≤ 1 := fun p ↦
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hw_small : ∀ p, max |p 0| |p 1| ≤ 1 / 4 → bowenWeight p = 0 := fun p hp ↦ by
    simp [bowenWeight, max_eq_left (show 4 * max |p 0| |p 1| - 1 ≤ 0 by linarith)]
  have hw_large : ∀ p, 1 / 2 ≤ max |p 0| |p 1| → bowenWeight p = 1 := fun p hp ↦ by
    have h1 : 1 ≤ 4 * max |p 0| |p 1| - 1 := by linarith
    simp [bowenWeight, max_eq_right (le_trans zero_le_one h1), min_eq_left h1]
  have hcb : IsContBoundedProblem bowenCounterFc bowenCounterFd bowenCounterG bowenCounterFa := by
    refine isContBoundedProblem_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · refine isContBoundedFun2_iff.mpr
        ⟨(continuous_unitClamp.comp ((continuous_apply 0).comp continuous_snd)).pow 2,
          ⟨1, fun _ u ↦ ?_⟩⟩
      change |unitClamp (u 0) ^ 2| ≤ 1; rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_unitClamp_le_one (u 0))
    · refine isContBoundedFun2_iff.mpr ⟨?_, ⟨2, fun p _ ↦ ?_⟩⟩
      · change Continuous fun q : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
          (1 - bowenWeight q.1) • ((1 / 2 : ℝ) • q.1) + bowenWeight q.1 • bowenMap q.1
        have hhalf : Continuous fun q : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ (1 / 2 : ℝ) • q.1 :=
          (continuous_const : Continuous fun _ : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ (1 / 2 : ℝ)).smul
            continuous_fst
        exact ((continuous_const.sub (hw_cont.comp continuous_fst)).smul hhalf).add
          ((hw_cont.comp continuous_fst).smul (continuous_bowenMap.comp continuous_fst))
      · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ ?_
        obtain ⟨hw0, hw1⟩ := hw_bounds p; have hb := bowenMap_bounds p
        by_cases h1 : max |p 0| |p 1| ≤ 1
        · have hpj : |p j| ≤ 1 := by
            fin_cases j
            · exact le_trans (le_max_left _ _) h1
            · exact le_trans (le_max_right _ _) h1
          have hpc : |(1 / 2 : ℝ) * p j| ≤ 1 := by
            rw [abs_mul, abs_of_pos (by positivity)]; linarith
          have hbj : |bowenMap p j| ≤ 1 := by fin_cases j <;> simp [hb.1, hb.2]
          simp only [bowenCounterFd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
          have habs : |(1 - bowenWeight p) * ((1 / 2) * p j) + bowenWeight p * bowenMap p j| ≤
              (1 - bowenWeight p) * |(1 / 2) * p j| + bowenWeight p * |bowenMap p j| :=
            (abs_add_le _ _).trans_eq
              (by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hw1),
                abs_of_nonneg hw0])
          nlinarith
        · push Not at h1
          simp only [bowenCounterFd, hw_large p (by linarith), sub_self, zero_smul, zero_add,
            one_smul, Real.norm_eq_abs]
          fin_cases j
          · change |bowenMap p 0| ≤ 2; linarith [hb.1]
          · change |bowenMap p 1| ≤ 2; linarith [hb.2]
    · refine isContBoundedFun2_iff.mpr ⟨continuous_pi fun j ↦ ?_,
        ⟨1, fun _ _ ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
          fin_cases j <;> simp [bowenCounterG, Real.norm_eq_abs, abs_unitClamp_le_one]⟩⟩
      fin_cases j
      · exact continuous_unitClamp.comp ((continuous_apply 0).comp continuous_snd).abs
      · exact continuous_unitClamp.comp
          ((((continuous_apply 0).comp continuous_fst).abs.sub continuous_const).max
            (((continuous_apply 1).comp continuous_fst).abs.sub continuous_const))
      · have hr : Continuous fun q : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ max |q.1 0| |q.1 1| :=
          ((continuous_apply 0).comp continuous_fst).abs.max
            ((continuous_apply 1).comp continuous_fst).abs
        exact continuous_unitClamp.comp ((hr.sub continuous_const).min (continuous_const.sub hr))
    · refine isContBoundedFun2_iff.mpr
        ⟨(hw_cont.comp continuous_fst).mul
          (continuous_const.add
            (continuous_unitClamp.comp ((continuous_apply 0).comp continuous_fst))),
          ⟨3, fun p _ ↦ ?_⟩⟩
      obtain ⟨hw0, hw1⟩ := hw_bounds p
      have hc := abs_le.mp (abs_unitClamp_le_one (p 0))
      change |bowenWeight p * (2 + unitClamp (p 0))| ≤ 3
      rw [abs_mul, abs_of_nonneg hw0]
      have : |2 + unitClamp (p 0)| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith
  have hg_iff : ∀ p u, bowenCounterG p u ≤ 0 ↔
      u = 0 ∧ (max |p 0| |p 1| ≤ 1 / 4 ∨ (1 / 2 ≤ max |p 0| |p 1| ∧ max |p 0| |p 1| ≤ 1)) := by
    intro p u; constructor
    · intro hle
      have h0 : |u 0| ≤ 0 := unitClamp_nonpos_iff.mp (by simpa [bowenCounterG] using hle 0)
      have h1 : max (|p 0| - 1) (|p 1| - 1) ≤ 0 :=
        unitClamp_nonpos_iff.mp (by simpa [bowenCounterG] using hle 1)
      have h2 : min (max |p 0| |p 1| - 1 / 4) (1 / 2 - max |p 0| |p 1|) ≤ 0 :=
        unitClamp_nonpos_iff.mp (by simpa [bowenCounterG] using hle 2)
      obtain ⟨ha, hb⟩ := max_le_iff.mp h1
      have hbox : max |p 0| |p 1| ≤ 1 := max_le (by linarith) (by linarith)
      refine ⟨funext fun j ↦ by fin_cases j; exact abs_nonpos_iff.mp h0, ?_⟩
      rcases min_le_iff.mp h2 with ha' | hb'
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, hbox⟩
    · rintro ⟨rfl, hdom⟩ j; fin_cases j
      · simp [bowenCounterG, unitClamp]
      · have hbox : max |p 0| |p 1| ≤ 1 := by rcases hdom with h | ⟨_, h⟩ <;> linarith
        change unitClamp (max (|p 0| - 1) (|p 1| - 1)) ≤ 0
        rw [unitClamp_nonpos_iff]
        exact max_le (by linarith [le_max_left |p 0| |p 1|])
          (by linarith [le_max_right |p 0| |p 1|])
      · change unitClamp (min (max |p 0| |p 1| - 1 / 4) (1 / 2 - max |p 0| |p 1|)) ≤ 0
        rw [unitClamp_nonpos_iff, min_le_iff]
        rcases hdom with h | ⟨h, _⟩
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
  have hB_iter : ∀ {p : Fin 2 → ℝ}, max |p 0| |p 1| ≤ 1 / 4 → ∀ k : ℕ,
      closedLoopState bowenCounterFd bowenZeroPolicy p k = ((1 / 2 : ℝ) ^ k) • p ∧
      max |(closedLoopState bowenCounterFd bowenZeroPolicy p k) 0|
        |(closedLoopState bowenCounterFd bowenZeroPolicy p k) 1| ≤ 1 / 4 ∧
      bowenCounterFa (closedLoopState bowenCounterFd bowenZeroPolicy p k) 0 = 0 := by
    intro p hp k; induction k with
    | zero =>
      exact ⟨by simp [closedLoopState_zero], hp,
        by dsimp [bowenCounterFa]; rw [hw_small p hp, zero_mul]⟩
    | succ k ih =>
      obtain ⟨hxeq, hmax, _⟩ := ih
      have hw0 : bowenWeight (closedLoopState bowenCounterFd bowenZeroPolicy p k) = 0 :=
        hw_small _ hmax
      have hstep : closedLoopState bowenCounterFd bowenZeroPolicy p (k + 1) =
          (1 / 2 : ℝ) • closedLoopState bowenCounterFd bowenZeroPolicy p k := by
        rw [closedLoopState_succ]; dsimp [bowenZeroPolicy, bowenCounterFd]; rw [hw0]; simp
      have hmax' : max |(closedLoopState bowenCounterFd bowenZeroPolicy p (k + 1)) 0|
          |(closedLoopState bowenCounterFd bowenZeroPolicy p (k + 1)) 1| ≤ 1 / 4 := by
        rw [hstep]; simp only [Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
        have hl0 : |(closedLoopState bowenCounterFd bowenZeroPolicy p k) 0| ≤ 1 / 4 :=
          le_trans (le_max_left _ _) hmax
        have hl1 : |(closedLoopState bowenCounterFd bowenZeroPolicy p k) 1| ≤ 1 / 4 :=
          le_trans (le_max_right _ _) hmax
        exact max_le (by linarith) (by linarith)
      have hfa' :
          bowenCounterFa (closedLoopState bowenCounterFd bowenZeroPolicy p (k + 1)) 0 = 0 := by
        rw [bowenCounterFa, hw_small _ hmax', zero_mul]
      exact ⟨by rw [hstep, hxeq, smul_smul, pow_succ'], hmax', hfa'⟩
  have hA_iter : ∀ {p : Fin 2 → ℝ}, 1 / 2 ≤ max |p 0| |p 1| → max |p 0| |p 1| ≤ 1 → ∀ k : ℕ,
      closedLoopState bowenCounterFd bowenZeroPolicy p k = bowenMap^[k] p ∧
      1 / 2 ≤ max |(closedLoopState bowenCounterFd bowenZeroPolicy p k) 0|
        |(closedLoopState bowenCounterFd bowenZeroPolicy p k) 1| ∧
      max |(closedLoopState bowenCounterFd bowenZeroPolicy p k) 0|
        |(closedLoopState bowenCounterFd bowenZeroPolicy p k) 1| ≤ 1 ∧
      bowenCounterFa (closedLoopState bowenCounterFd bowenZeroPolicy p k) 0 =
        2 + (closedLoopState bowenCounterFd bowenZeroPolicy p k) 0 := by
    intro p hlo hhi k
    have hfa_of : ∀ q : Fin 2 → ℝ, 1 / 2 ≤ max |q 0| |q 1| → max |q 0| |q 1| ≤ 1 →
        bowenCounterFa q 0 = 2 + q 0 := fun q hq0 hq1 ↦ by
      have hq0_abs : |q 0| ≤ 1 := le_trans (le_max_left _ _) hq1
      simp [bowenCounterFa, hw_large q hq0, unitClamp_eq_of_abs_le_one hq0_abs]
    induction k with
    | zero => exact ⟨rfl, hlo, hhi, hfa_of p hlo hhi⟩
    | succ k ih =>
      obtain ⟨hxeq, hlo', hhi', _⟩ := ih
      have hw1 : bowenWeight (closedLoopState bowenCounterFd bowenZeroPolicy p k) = 1 :=
        hw_large _ hlo'
      have hstep : closedLoopState bowenCounterFd bowenZeroPolicy p (k + 1) =
          bowenMap (closedLoopState bowenCounterFd bowenZeroPolicy p k) := by
        rw [closedLoopState_succ]; dsimp [bowenZeroPolicy, bowenCounterFd]; rw [hw1]; simp
      have hb := bowenMap_bounds (closedLoopState bowenCounterFd bowenZeroPolicy p k)
      have hlo'' : 1 / 2 ≤ max |(closedLoopState bowenCounterFd bowenZeroPolicy p (k + 1)) 0|
          |(closedLoopState bowenCounterFd bowenZeroPolicy p (k + 1)) 1| := by
        rw [hstep]; exact bowenMap_max_ge_half hlo'
      have hhi'' : max |(closedLoopState bowenCounterFd bowenZeroPolicy p (k + 1)) 0|
          |(closedLoopState bowenCounterFd bowenZeroPolicy p (k + 1)) 1| ≤ 1 := by
        rw [hstep]; exact max_le hb.1 hb.2
      exact ⟨by rw [hstep, hxeq, Function.iterate_succ_apply'], hlo'', hhi'', hfa_of _ hlo'' hhi''⟩
  have huniq_traj : ∀ p x u, IsRelaxedFeasibleTrajFrom bowenCounterFd bowenCounterG p x u →
      x = closedLoopState bowenCounterFd bowenZeroPolicy p ∧ u = fun _ ↦ 0 := by
    intro p x u ⟨hx0, hS⟩
    obtain ⟨hg_all, hdyn⟩ := mem_trajSetS_iff.mp hS
    rw [isDynamicsTrajectory_iff] at hdyn
    dsimp only at hg_all hdyn
    have hu : u = fun _ ↦ 0 := funext fun k ↦ ((hg_iff _ _).mp (hg_all k)).1
    refine ⟨funext fun k ↦ ?_, hu⟩
    induction k with
    | zero => exact hx0
    | succ k ih =>
      rw [hdyn k, closedLoopState_succ, ih, congr_fun hu k]; rfl
  have hF_set : feasibleInitSet bowenCounterFd bowenCounterG bowenCounterFa 0 =
      { p : Fin 2 → ℝ | max |p 0| |p 1| ≤ 1 / 4 } := by
    ext p; change p ∈ feasibleInitSet bowenCounterFd bowenCounterG bowenCounterFa 0 ↔
      max |p 0| |p 1| ≤ 1 / 4
    rw [mem_feasibleInitSet_iff]
    refine ⟨fun ⟨x, u, hx0, hS, havg⟩ ↦ ?_,
      fun hp ↦ ⟨closedLoopState bowenCounterFd bowenZeroPolicy p, fun _ ↦ 0, rfl,
        mem_trajSetS_iff.mpr ⟨fun k ↦ (hg_iff _ _).mpr ⟨rfl, Or.inl (hB_iter hp k).2.1⟩,
          isDynamicsTrajectory_closedLoopState bowenCounterFd bowenZeroPolicy p⟩,
        mem_avgConstraintSet_iff.mpr (hasLongRunAvg_of_tendsto_stage
          (tendsto_const_nhds.congr fun k ↦ ((hB_iter hp k).2.2).symm))⟩⟩
    obtain ⟨hx_eq, hu_eq⟩ := huniq_traj p x u ⟨hx0, hS⟩
    rw [hx_eq, hu_eq] at hS havg
    rcases ((hg_iff _ _).mp ((mem_trajSetS_iff.mp hS).1 0)).2 with hB | ⟨hlo, hhi⟩
    · exact hB
    · dsimp only at hlo hhi
      rw [closedLoopState_zero] at hlo hhi
      exfalso; rw [mem_avgConstraintSet_iff] at havg; dsimp only at havg
      have hle : (1 : ℝ) ≤ 0 := tendsto_le_of_eventuallyLE tendsto_const_nhds
        (hasLongRunAvg_iff.mp havg) (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ by
          rw [finiteAvg_def]
          have hsum : (N : ℝ) ≤ ∑ k ∈ Finset.range N,
              bowenCounterFa (closedLoopState bowenCounterFd bowenZeroPolicy p k) 0 := by
            have hterm : ∀ k ∈ Finset.range N,
                (1 : ℝ) ≤ bowenCounterFa (closedLoopState bowenCounterFd bowenZeroPolicy p k) 0 :=
              fun k _ ↦ by
                have hAk := hA_iter hlo hhi k
                rw [hAk.2.2.2]
                have habs : |(closedLoopState bowenCounterFd bowenZeroPolicy p k) 0| ≤ 1 :=
                  le_trans (le_max_left _ _) hAk.2.2.1
                linarith [(abs_le.mp habs).1]
            simpa using Finset.sum_le_sum hterm
          have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
          rw [mul_comm]
          exact (le_mul_inv_iff₀ (a := (1 : ℝ)) (c := (N : ℝ)) hNpos).mpr (by linarith)⟩)
      linarith
  have hB_opt : ∀ p ∈ feasibleInitSet bowenCounterFd bowenCounterG bowenCounterFa 0,
      IsOptimalTrajFrom bowenCounterFc bowenCounterFd bowenCounterG bowenCounterFa 0 p
        (closedLoopState bowenCounterFd bowenZeroPolicy p)
        (fun k ↦ bowenZeroPolicy (closedLoopState bowenCounterFd bowenZeroPolicy p k)) 0 := by
    intro p hp; have hpB : max |p 0| |p 1| ≤ 1 / 4 := by rwa [hF_set] at hp
    have hfc0 : HasLongRunAvg bowenCounterFc (closedLoopState bowenCounterFd bowenZeroPolicy p)
        (fun _ ↦ 0) 0 :=
      hasLongRunAvg_of_tendsto_stage (tendsto_const_nhds.congr fun _ ↦ by
        simp [bowenCounterFc, unitClamp])
    refine ⟨⟨rfl, mem_trajSetS_iff.mpr ⟨fun k ↦ (hg_iff _ _).mpr ⟨rfl, Or.inl (hB_iter hpB k).2.1⟩,
        isDynamicsTrajectory_closedLoopState bowenCounterFd bowenZeroPolicy p⟩,
      mem_avgConstraintSet_iff.mpr (hasLongRunAvg_of_tendsto_stage
        (tendsto_const_nhds.congr fun k ↦ ((hB_iter hpB k).2.2).symm))⟩,
      hfc0, fun x' u' c' hfeas' hc' ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := huniq_traj p x' u' hfeas'.isRelaxedFeasibleTrajFrom
    exact (hc'.unique hfc0).ge
  have heq : HasEquilibriumConvergence bowenCounterFc bowenCounterFd bowenCounterG
      bowenCounterFa 0 0 0 := by
    refine hasEquilibriumConvergence_iff.mpr ⟨closedLoopState bowenCounterFd bowenZeroPolicy,
      fun _ _ ↦ 0, fun _ ↦ 0, ⟨0, by rw [hF_set]; norm_num⟩,
      fun p hp ↦ ⟨hB_opt p hp, ?_, tendsto_const_nhds⟩, ?_⟩
    · have hpB : max |p 0| |p 1| ≤ 1 / 4 := by rwa [hF_set] at hp
      rw [tendsto_pi_nhds]; intro j
      have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * p j) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).mul_const (p j)
      exact h0.congr fun k ↦ by rw [(hB_iter hpB k).1]; simp
    · rw [isLyapunovStableOn_iff_supNorm]; refine fun ε hε ↦ ⟨ε, hε, fun p hp hpδ k ↦ ?_⟩
      have hpB : max |p 0| |p 1| ≤ 1 / 4 := by rwa [hF_set] at hp
      rw [(hB_iter hpB k).1, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (by positivity) k)]
      calc (1 / 2 : ℝ) ^ k * ‖p‖ ≤ 1 * ‖p‖ :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (norm_nonneg p)
        _ < ε := by simpa using hpδ
  have hx₀_lo : 1 / 2 ≤ max |x₀ 0| |x₀ 1| := by norm_num [x₀]
  have hx₀_hi : max |x₀ 0| |x₀ 1| ≤ 1 := by norm_num [x₀]
  have hxR_eq : xRStar = closedLoopState bowenCounterFd bowenZeroPolicy x₀ :=
    funext fun k ↦ ((hA_iter hx₀_lo hx₀_hi k).1).symm
  have hRopt0 : IsRelaxedOptimalTrajFrom bowenCounterFc bowenCounterFd bowenCounterG
      bowenCounterFa 0 x₀ xRStar uRStar 0 := by
    have h0 : HasLongRunAvg (relaxedStageCost bowenCounterFc bowenCounterFa 0)
        (closedLoopState bowenCounterFd bowenZeroPolicy x₀) (fun _ ↦ 0) 0 :=
      hasLongRunAvg_of_tendsto_stage (tendsto_const_nhds.congr fun _ ↦ by
        rw [relaxedStageCost_apply]; simp [bowenCounterFc, unitClamp])
    rw [hxR_eq]; refine ⟨⟨rfl, mem_trajSetS_iff.mpr ⟨fun k ↦ (hg_iff _ _).mpr ⟨rfl,
      Or.inr ⟨(hA_iter hx₀_lo hx₀_hi k).2.1, (hA_iter hx₀_lo hx₀_hi k).2.2.1⟩⟩,
      isDynamicsTrajectory_closedLoopState bowenCounterFd bowenZeroPolicy x₀⟩⟩,
      h0, fun x' u' c' hfeas' hc' ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := huniq_traj x₀ x' u' hfeas'; exact (hc'.unique h0).ge
  have hfa_stage : ∀ k : ℕ, 1 ≤ bowenCounterFa (bowenMap^[k] ![3 / 4, 63 / 64]) 0 ∧
      bowenCounterFa (bowenMap^[k] ![3 / 4, 63 / 64]) 0 ≤ 3 ∧
      bowenCounterFa (bowenMap^[k] ![3 / 4, 63 / 64]) 0 =
        2 + (bowenMap^[k] ![3 / 4, 63 / 64]) 0 := by
    intro k; have hA := hA_iter hx₀_lo hx₀_hi k
    have habs : |(closedLoopState bowenCounterFd bowenZeroPolicy x₀ k) 0| ≤ 1 :=
      le_trans (le_max_left _ _) hA.2.2.1
    rw [hA.1] at habs
    have hst := hA.2.2.2; rw [hA.1] at hst
    exact ⟨by rw [hst]; linarith [(abs_le.mp habs).1],
      by rw [hst]; linarith [(abs_le.mp habs).2], hst⟩
  have hno_avg : ∀ α : ℝ, ¬ HasLongRunAvg bowenCounterFa xRStar uRStar α :=
    bowen_cesaro_no_limit hfa_stage
  exact ⟨bowenCounterFc, bowenCounterFa, bowenCounterFd, bowenCounterG, bowenZeroPolicy,
    x₀, xRStar, uRStar, hcb,
    hasUniqueOptimalTraj_iff.mpr fun p hp ↦ ⟨closedLoopState bowenCounterFd bowenZeroPolicy p,
      fun _ ↦ 0, 0, hB_opt p hp,
      fun x' u' _ h' ↦ huniq_traj p x' u' h'.1.isRelaxedFeasibleTrajFrom⟩,
    isStationaryOptimalPolicy_iff.mpr fun p hp ↦ ⟨0, hB_opt p hp⟩,
    heq, hF_set,
    mem_relaxedFeasibleInitSet_iff.mpr ⟨xRStar, uRStar, hRopt0.1⟩,
    hasUniqueRelaxedOptimalTraj_iff.mpr ⟨xRStar, uRStar, 0, hRopt0, fun x' u' _ h' ↦ by
      obtain ⟨rfl, rfl⟩ := huniq_traj x₀ x' u' h'.1; exact ⟨hxR_eq.symm, rfl⟩⟩,
    hRopt0, hno_avg, fun α xStar uStar JStar hopt hxeq ↦ by
      obtain ⟨_, hu_eq⟩ := huniq_traj x₀ xStar uStar hopt.1.isRelaxedFeasibleTrajFrom
      have havg_eq : HasLongRunAvg bowenCounterFa xRStar uRStar α := by
        simpa [hxeq, hu_eq, uRStar] using mem_avgConstraintSet_iff.mp hopt.1.2.2
      exact hno_avg α havg_eq⟩

end RelaxedCesaroCounterexample

end Papers.arxiv_2104_11093
