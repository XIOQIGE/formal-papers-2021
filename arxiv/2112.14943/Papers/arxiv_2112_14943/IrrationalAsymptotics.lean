module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilong Yan, Yuejian Peng, "Non-jumping
   Turán densities of hypergraphs", arXiv:2112.14943, https://arxiv.org/abs/2112.14943, DOI:
   https://doi.org/10.1016/j.disc.2022.113195. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Irrational Density Sequence, Simplex Polynomials, and Host Asymptotics (`arXiv:2112.14943v1`)

Algebraic, number-theoretic, and asymptotic foundations for Section 4 of Zilong Yan and Yuejian
Peng, *"Non-jumping Turán densities of hypergraphs"* (`arXiv:2112.14943v1`,
`main.tex`), covering the irrational density sequence `α_k`, its
limiting cubic polynomial `f_k(a)` and critical weight `a_k^* ∈ (0, 1)`, the `3`-variable reduced
subgraph polynomial bound `≤ α_k / 6`, and integer-part rounding asymptotics for the `(2k + 1)`-part
host `3`-uniform hypergraph, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_14943.yanPengAlpha`, `yanPengAlpha_def`, `yanPengAlpha_pos`,
  `yanPengAlpha_lt_one`, `irrational_yanPengAlpha`, `tendsto_yanPengAlpha_atTop`,
  `infinite_image_mul_yanPengAlpha`.
- `Papers.arxiv_2112_14943.yanPengSec4F`, `yanPengSec4F_def`, `yanPengSec4Crit`,
  `yanPengSec4Crit_def`, `yanPengSec4Crit_mem_Ioo`, `yanPengSec4F_crit_eq`,
  `yanPengSec4F_le_yanPengAlpha_div_six`, `yanPengSec4BoundPoly`, `yanPengSec4BoundPoly_def`,
  `yanPengSec4BoundPoly_le_yanPengAlpha_div_six`.
- `Papers.arxiv_2112_14943.yanPengPartSmall`, `yanPengPartSmall_def`, `yanPengPartLarge`,
  `yanPengPartLarge_def`, `two_mul_yanPengPartSmall_le`,
  `two_mul_yanPengPartSmall_add_yanPengPartLarge`, `tendsto_yanPengPartLarge_atTop`,
  `exists_yanPengSec4_host_edge_bound`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2112.14943v1`):

-  and  (Section 4, lines 136–138, 363–410): `yanPengAlpha`,
  `yanPengAlpha_pos`, `yanPengAlpha_lt_one`, `irrational_yanPengAlpha`,
  `tendsto_yanPengAlpha_atTop`, `infinite_image_mul_yanPengAlpha`, `yanPengSec4F`,
  `yanPengSec4Crit`, `yanPengSec4Crit_mem_Ioo`, `yanPengSec4F_crit_eq`,
  `yanPengSec4F_le_yanPengAlpha_div_six`, `yanPengPartSmall`, `yanPengPartLarge`,
  `two_mul_yanPengPartSmall_le`, `two_mul_yanPengPartSmall_add_yanPengPartLarge`,
  `tendsto_yanPengPartLarge_atTop`, `exists_yanPengSec4_host_edge_bound`.
-  (Section 4.1, lines 449–488): `yanPengSec4BoundPoly`,
  `yanPengSec4BoundPoly_le_yanPengAlpha_div_six`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14943

/-! ### 1. Irrational sequence `α_k` and limiting cubic `f_k(a)` -/

/-- Irrational density sequence `α_k` yielding non-jumping `3`-uniform hypergraph densities. -/
noncomputable def yanPengAlpha (k : ℕ) : ℝ :=
  ((2 : ℝ) * k - 6 * (k : ℝ) ^ 3 + 4 * (k : ℝ) ^ 4 - (k : ℝ) * Real.sqrt (4 * (k : ℝ) - 1) +
    4 * (k : ℝ) ^ 2 * Real.sqrt (4 * (k : ℝ) - 1)) / (2 * (k : ℝ) ^ 2 + 1) ^ 2

theorem yanPengAlpha_def (k : ℕ) :
    yanPengAlpha k = ((2 : ℝ) * k - 6 * (k : ℝ) ^ 3 + 4 * (k : ℝ) ^ 4 -
      (k : ℝ) * Real.sqrt (4 * (k : ℝ) - 1) +
      4 * (k : ℝ) ^ 2 * Real.sqrt (4 * (k : ℝ) - 1)) / (2 * (k : ℝ) ^ 2 + 1) ^ 2 := by rfl

/-- Limiting one-variable cubic `f_k(a)` governing the Lagrangian of `B(2k, n)` as `n → ∞`. -/
noncomputable def yanPengSec4F (k : ℕ) (a : ℝ) : ℝ :=
  (a / (2 * (k : ℝ))) ^ 3 * ((2 * k).choose 3 : ℝ) +
    (a / (2 * (k : ℝ))) ^ 2 * ((2 * k).choose 2 : ℝ) * (1 - a) + a * (1 - a) ^ 2 / 2

theorem yanPengSec4F_def (k : ℕ) (a : ℝ) :
    yanPengSec4F k a = (a / (2 * (k : ℝ))) ^ 3 * ((2 * k).choose 3 : ℝ) +
      (a / (2 * (k : ℝ))) ^ 2 * ((2 * k).choose 2 : ℝ) * (1 - a) + a * (1 - a) ^ 2 / 2 := by rfl

/-- Critical weight `a_k^* ∈ (0, 1)` maximizing `yanPengSec4F k` on `[0, 1]`. -/
noncomputable def yanPengSec4Crit (k : ℕ) : ℝ :=
  (2 * (k : ℝ) ^ 2 + (k : ℝ) - (k : ℝ) * Real.sqrt (4 * (k : ℝ) - 1)) / (2 * (k : ℝ) ^ 2 + 1)

theorem yanPengSec4Crit_def (k : ℕ) :
    yanPengSec4Crit k = (2 * (k : ℝ) ^ 2 + (k : ℝ) - (k : ℝ) * Real.sqrt (4 * (k : ℝ) - 1)) /
      (2 * (k : ℝ) ^ 2 + 1) := by rfl

private lemma cast_choose_two_eq (n : ℕ) :
    ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih]; push_cast; ring

private lemma cast_choose_three_eq (n : ℕ) :
    ((n.choose 3 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, ih, cast_choose_two_eq n]; push_cast; ring

private lemma yanPengSec4F_eq_div {k : ℕ} (hk : 1 ≤ k) (a : ℝ) :
    yanPengSec4F k a = ((2 * (k : ℝ) ^ 2 + 1) * a ^ 3 -
      3 * (k : ℝ) * (2 * (k : ℝ) + 1) * a ^ 2 + 6 * (k : ℝ) ^ 2 * a) / (12 * (k : ℝ) ^ 2) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [yanPengSec4F_def, cast_choose_three_eq (2 * k), cast_choose_two_eq (2 * k)]
  push_cast; field_simp [hk0]; ring

/-- For every `k ≥ 1`, the critical weight `yanPengSec4Crit k` lies strictly in `(0, 1)`. -/
theorem yanPengSec4Crit_mem_Ioo {k : ℕ} (hk : 1 ≤ k) :
    yanPengSec4Crit k ∈ Set.Ioo 0 1 := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  set s := Real.sqrt (4 * (k : ℝ) - 1)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 4 * (k : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hden : 0 < 2 * (k : ℝ) ^ 2 + 1 := by positivity
  have hs_lt : s < 2 * (k : ℝ) + 1 := by
    nlinarith [hs_nonneg, hs_sq, sq_nonneg (s - (2 * (k : ℝ) + 1))]
  have hdiff : ((k : ℝ) * s) ^ 2 - ((k : ℝ) - 1) ^ 2 =
      (2 * (k : ℝ) - 1) * (2 * (k : ℝ) ^ 2 + 1) := by linear_combination (k : ℝ) ^ 2 * hs_sq
  have hks_gt : (k : ℝ) - 1 < (k : ℝ) * s := by
    have hks_nonneg : 0 ≤ (k : ℝ) * s := by positivity
    nlinarith [sq_nonneg ((k : ℝ) * s - ((k : ℝ) - 1))]
  rw [Set.mem_Ioo, yanPengSec4Crit_def]
  exact ⟨div_pos (by nlinarith) hden, (div_lt_one hden).mpr (by linarith)⟩

private lemma yanPengAlpha_div_six_sub_sec4F_eq {k : ℕ} (hk : 1 ≤ k) (a : ℝ) :
    yanPengAlpha k / 6 - yanPengSec4F k a = (a - yanPengSec4Crit k) ^ 2 *
      (((2 * (k : ℝ) ^ 2 + 1) * (1 - a) +
        ((k : ℝ) - 1 + 2 * (k : ℝ) * Real.sqrt (4 * (k : ℝ) - 1))) / (12 * (k : ℝ) ^ 2)) := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk0 : 12 * (k : ℝ) ^ 2 ≠ 0 := by positivity
  have hden : 2 * (k : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  rw [yanPengAlpha_def, yanPengSec4F_eq_div hk, yanPengSec4Crit_def]
  set s := Real.sqrt (4 * (k : ℝ) - 1)
  have hs_sq : s ^ 2 = 4 * (k : ℝ) - 1 := Real.sq_sqrt (by linarith)
  set numA := 2 * (k : ℝ) ^ 2 + (k : ℝ) - (k : ℝ) * s
  set denA := 2 * (k : ℝ) ^ 2 + 1
  set numAlpha := (2 : ℝ) * k - 6 * (k : ℝ) ^ 3 + 4 * (k : ℝ) ^ 4 - (k : ℝ) * s +
    4 * (k : ℝ) ^ 2 * s
  set numCub := denA * a ^ 3 - 3 * (k : ℝ) * (2 * (k : ℝ) + 1) * a ^ 2 + 6 * (k : ℝ) ^ 2 * a
  have hlhs : numAlpha / denA ^ 2 / 6 - numCub / (12 * (k : ℝ) ^ 2) =
      (2 * (k : ℝ) ^ 2 * numAlpha - denA ^ 2 * numCub) / (12 * (k : ℝ) ^ 2 * denA ^ 2) := by
    rw [div_div, div_sub_div _ _ (mul_ne_zero (pow_ne_zero 2 hden) (by norm_num)) hk0,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hden) (by norm_num)) hk0)
        (mul_ne_zero hk0 (pow_ne_zero 2 hden))]; ring
  have hrhs : (a - numA / denA) ^ 2 *
      ((denA * (1 - a) + ((k : ℝ) - 1 + 2 * (k : ℝ) * s)) / (12 * (k : ℝ) ^ 2)) =
      ((a * denA - numA) ^ 2 * (denA * (1 - a) + ((k : ℝ) - 1 + 2 * (k : ℝ) * s))) /
        (12 * (k : ℝ) ^ 2 * denA ^ 2) := by
    rw [sub_div' hden, div_pow, div_mul_div_comm, mul_comm (denA ^ 2)]
  rw [hlhs, hrhs]; congr 1; dsimp only [numA, denA, numAlpha, numCub]
  linear_combination ((k : ℝ) ^ 2 * (6 * (k : ℝ) ^ 2 + 3 * (k : ℝ) - 2 * (k : ℝ) * s -
    3 * (2 * (k : ℝ) ^ 2 + 1) * a)) * hs_sq

/-- Evaluation of `yanPengSec4F k` at `yanPengSec4Crit k` equals `yanPengAlpha k / 6`. -/
theorem yanPengSec4F_crit_eq {k : ℕ} (hk : 1 ≤ k) :
    yanPengSec4F k (yanPengSec4Crit k) = yanPengAlpha k / 6 := by
  have h := yanPengAlpha_div_six_sub_sec4F_eq hk (yanPengSec4Crit k)
  rw [sub_self, sq, zero_mul, zero_mul] at h; linarith

/-- For every `k ≥ 1` and `a ∈ [0, 1]`, `yanPengSec4F k a ≤ yanPengAlpha k / 6`. -/
theorem yanPengSec4F_le_yanPengAlpha_div_six {k : ℕ} {a : ℝ} (hk : 1 ≤ k)
    (ha : a ∈ Set.Icc 0 1) : yanPengSec4F k a ≤ yanPengAlpha k / 6 := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hdiff : 0 ≤ yanPengAlpha k / 6 - yanPengSec4F k a := by
    rw [yanPengAlpha_div_six_sub_sec4F_eq hk a]
    exact mul_nonneg (sq_nonneg _) (div_nonneg
      (add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ha.2))
        (add_nonneg (by linarith) (by positivity))) (by positivity))
  linarith

/-- Strict positivity of `yanPengAlpha k` for all `k ≥ 1`. -/
theorem yanPengAlpha_pos {k : ℕ} (hk : 1 ≤ k) : 0 < yanPengAlpha k := by
  have hcrit := yanPengSec4Crit_mem_Ioo hk
  have ha_pos : 0 < yanPengSec4Crit k := hcrit.1
  have ha_lt : 0 < 1 - yanPengSec4Crit k := sub_pos.mpr hcrit.2
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hF_pos : 0 < yanPengSec4F k (yanPengSec4Crit k) := by
    rw [yanPengSec4F_def]
    have h1 : 0 ≤ (yanPengSec4Crit k / (2 * (k : ℝ))) ^ 3 * ((2 * k).choose 3 : ℝ) := by positivity
    have h2 : 0 ≤ (yanPengSec4Crit k / (2 * (k : ℝ))) ^ 2 * ((2 * k).choose 2 : ℝ) *
        (1 - yanPengSec4Crit k) := by positivity
    have h3 : 0 < yanPengSec4Crit k * (1 - yanPengSec4Crit k) ^ 2 / 2 := by positivity
    linarith
  linarith [yanPengSec4F_crit_eq hk]

/-- Strict upper bound `yanPengAlpha k < 1` for all `k ≥ 1`. -/
theorem yanPengAlpha_lt_one {k : ℕ} (hk : 1 ≤ k) : yanPengAlpha k < 1 := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  set a := yanPengSec4Crit k
  have ha := yanPengSec4Crit_mem_Ioo hk
  have ha0 : 0 < a := ha.1; have ha1 : 0 < 1 - a := sub_pos.mpr ha.2
  have hid : 1 / 6 - yanPengSec4F k a =
      (1 - a) ^ 3 / 6 + a ^ 2 * (3 * (k : ℝ) - a) / (12 * (k : ℝ) ^ 2) := by
    rw [yanPengSec4F_eq_div hk]; field_simp [hk0]; ring
  have hpos : 0 < 1 / 6 - yanPengSec4F k a := by
    rw [hid]; have h3ka : 0 < 3 * (k : ℝ) - a := by linarith
    positivity
  linarith [yanPengSec4F_crit_eq hk]

/-- Irrationality of `yanPengAlpha k` for every `k ≥ 1`. -/
theorem irrational_yanPengAlpha {k : ℕ} (hk : 1 ≤ k) : Irrational (yanPengAlpha k) := by
  have hnsq : ¬IsSquare (4 * k - 1) := by
    rintro ⟨m, hm⟩; rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
    · have hmod : (4 * k - 1) % 4 = (2 * q * (2 * q)) % 4 := congr_arg (· % 4) hm
      rw [show 2 * q * (2 * q) = 4 * (q * q) by ring] at hmod; omega
    · have hmod : (4 * k - 1) % 4 = ((2 * q + 1) * (2 * q + 1)) % 4 := congr_arg (· % 4) hm
      rw [show (2 * q + 1) * (2 * q + 1) = 4 * (q * q + q) + 1 by ring] at hmod; omega
  let q₁ : ℚ := (2 * (k : ℚ) - 6 * (k : ℚ) ^ 3 + 4 * (k : ℚ) ^ 4) / (2 * (k : ℚ) ^ 2 + 1) ^ 2
  let q₂ : ℚ := (4 * (k : ℚ) ^ 2 - (k : ℚ)) / (2 * (k : ℚ) ^ 2 + 1) ^ 2
  have hq₂ : q₂ ≠ 0 := by
    have hk_rat : (1 : ℚ) ≤ (k : ℚ) := Nat.one_le_cast.mpr hk
    exact ne_of_gt (div_pos (by nlinarith) (by positivity))
  have hirr : Irrational ((q₁ : ℝ) + (q₂ : ℝ) * Real.sqrt ((4 * k - 1 : ℕ) : ℝ)) :=
    ((irrational_sqrt_natCast_iff.mpr hnsq).ratCast_mul hq₂).ratCast_add q₁
  have hsub_cast : ((4 * k - 1 : ℕ) : ℝ) = 4 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have heq : yanPengAlpha k = (q₁ : ℝ) + (q₂ : ℝ) * Real.sqrt ((4 * k - 1 : ℕ) : ℝ) := by
    rw [yanPengAlpha_def, hsub_cast]; dsimp only [q₁, q₂]; push_cast; ring
  rwa [heq]

/-- As `k → ∞`, the irrational non-jump sequence `yanPengAlpha k` converges to `1`. -/
theorem tendsto_yanPengAlpha_atTop : Filter.Tendsto yanPengAlpha Filter.atTop (nhds 1) := by
  have h3_div : Filter.Tendsto (fun k : ℕ ↦ (3 : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1_sub : Filter.Tendsto (fun k : ℕ ↦ 1 - yanPengAlpha k) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3_div ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      exact sub_nonneg.mpr (yanPengAlpha_lt_one hk).le
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hden_pos : (0 : ℝ) < (2 * (k : ℝ) ^ 2 + 1) ^ 2 := by positivity
      have hsqrt_nonneg : 0 ≤ (4 * (k : ℝ) ^ 2 - (k : ℝ)) * Real.sqrt (4 * (k : ℝ) - 1) :=
        mul_nonneg (by nlinarith) (Real.sqrt_nonneg _)
      rw [yanPengAlpha_def, one_sub_div hden_pos.ne', div_le_div_iff₀ hden_pos hk_pos]
      nlinarith [sq_nonneg ((k : ℝ) - 1), hsqrt_nonneg]
  simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1_sub

/-- For any nonzero scaling factor `c ≠ 0`, the scaled family `{c * yanPengAlpha k | k ≥ 2}` is
infinite. -/
theorem infinite_image_mul_yanPengAlpha {c : ℝ} (hc : c ≠ 0) :
    Set.Infinite ((fun k : ℕ ↦ c * yanPengAlpha k) '' Set.Ici 2) := by
  have hinf_base : (yanPengAlpha '' Set.Ici 2).Infinite := by
    intro hfin
    have hmem : ∀ᶠ k in Filter.atTop, yanPengAlpha k ∈ yanPengAlpha '' Set.Ici 2 := by
      filter_upwards [Filter.eventually_ge_atTop 2] with k hk; exact ⟨k, hk, rfl⟩
    rcases hfin.isClosed.mem_of_tendsto tendsto_yanPengAlpha_atTop hmem with ⟨k, hk, hk_eq⟩
    have hk2 : 2 ≤ k := Set.mem_Ici.mp hk
    exact (yanPengAlpha_lt_one (by omega : 1 ≤ k)).ne hk_eq
  rw [← Set.image_image (fun x : ℝ ↦ c * x) yanPengAlpha (Set.Ici 2)]
  exact hinf_base.image (mul_right_injective₀ hc).injOn

/-! ### 2. Section 4.1 three-simplex reduced polynomial bound -/

/-- Three-variable cubic polynomial bounding the reduced `(2k + 1)`-partite subgraph Lagrangian on
the `3`-simplex. -/
noncomputable def yanPengSec4BoundPoly (k : ℕ) (w₁ a b : ℝ) : ℝ :=
  (w₁ / (2 * (k : ℝ))) ^ 3 * ((2 * k).choose 3 : ℝ) +
    (w₁ / (2 * (k : ℝ))) ^ 2 * ((2 * k).choose 2 : ℝ) * (1 - w₁) +
    w₁ * (a ^ 2 / 4 + a * b + b ^ 2 / 2) + a ^ 2 * b / 4

theorem yanPengSec4BoundPoly_def (k : ℕ) (w₁ a b : ℝ) :
    yanPengSec4BoundPoly k w₁ a b = (w₁ / (2 * (k : ℝ))) ^ 3 * ((2 * k).choose 3 : ℝ) +
      (w₁ / (2 * (k : ℝ))) ^ 2 * ((2 * k).choose 2 : ℝ) * (1 - w₁) +
      w₁ * (a ^ 2 / 4 + a * b + b ^ 2 / 2) + a ^ 2 * b / 4 := by rfl

/-- For every `k ≥ 2` and nonnegative weights `w₁, a, b` with `w₁ + a + b = 1`,
`yanPengSec4BoundPoly k w₁ a b ≤ yanPengAlpha k / 6`. -/
theorem yanPengSec4BoundPoly_le_yanPengAlpha_div_six {k : ℕ} {w₁ a b : ℝ}
    (hk : 2 ≤ k) (hw₁ : 0 ≤ w₁) (ha : 0 ≤ a) (hb : 0 ≤ b) (hsum : w₁ + a + b = 1) :
    yanPengSec4BoundPoly k w₁ a b ≤ yanPengAlpha k / 6 := by
  have hk1 : 1 ≤ k := by omega
  have hw₁_le_one : w₁ ≤ 1 := by linarith
  have hsplit : yanPengSec4BoundPoly k w₁ a b = yanPengSec4F k w₁ + a ^ 2 * (b - w₁) / 4 := by
    rw [yanPengSec4BoundPoly_def, yanPengSec4F_def, show 1 - w₁ = a + b by linarith]; ring
  by_cases hbw : b ≤ w₁
  · have hextra : a ^ 2 * (b - w₁) / 4 ≤ 0 := by nlinarith [sq_nonneg a]
    linarith [yanPengSec4F_le_yanPengAlpha_div_six hk1 ⟨hw₁, hw₁_le_one⟩]
  push Not at hbw; set c := 1 - 2 * w₁
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have ha_bound : a ^ 2 * (b - w₁) / 4 ≤ c ^ 3 / 27 := by
    rw [show b - w₁ = c - a by dsimp only [c]; linarith]
    have hid : c ^ 3 / 27 - a ^ 2 * (c - a) / 4 = (a - 2 * c / 3) ^ 2 * (a + c / 3) / 4 := by ring
    have hpos : 0 ≤ (a - 2 * c / 3) ^ 2 * (a + c / 3) / 4 := by positivity
    linarith
  have hg_bound : yanPengSec4F k w₁ + c ^ 3 / 27 ≤ yanPengSec4F k (1 / 2) := by
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    set u := 1 / 2 - w₁
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hid : yanPengSec4F k (1 / 2) - (yanPengSec4F k w₁ + c ^ 3 / 27) =
        u * (2 * ((k : ℝ) - 1) ^ 2 - 1) / (16 * (k : ℝ) ^ 2) +
          u ^ 2 * (5 / 27 + (3 * (k : ℝ) - 1) / (12 * (k : ℝ) ^ 2)) +
          u ^ 2 * (1 / 2 - u) * ((14 * (k : ℝ) ^ 2 - 9) / (108 * (k : ℝ) ^ 2)) := by
      rw [yanPengSec4F_eq_div hk1 (1 / 2), yanPengSec4F_eq_div hk1 w₁,
        show w₁ = 1 / 2 - u by dsimp only [u]; ring, show c = 2 * u by dsimp only [c, u]; ring]
      field_simp [hk0]; ring
    have h1 : 0 ≤ u * (2 * ((k : ℝ) - 1) ^ 2 - 1) / (16 * (k : ℝ) ^ 2) :=
      div_nonneg (mul_nonneg hu0 (by nlinarith)) (by positivity)
    have h2 : 0 ≤ u ^ 2 * (5 / 27 + (3 * (k : ℝ) - 1) / (12 * (k : ℝ) ^ 2)) :=
      mul_nonneg (sq_nonneg u)
        (add_nonneg (by norm_num) (div_nonneg (by linarith) (by positivity)))
    have h3 : 0 ≤ u ^ 2 * (1 / 2 - u) * ((14 * (k : ℝ) ^ 2 - 9) / (108 * (k : ℝ) ^ 2)) :=
      mul_nonneg (mul_nonneg (sq_nonneg u) (by dsimp only [u]; linarith))
        (div_nonneg (by nlinarith) (by positivity))
    linarith
  linarith [yanPengSec4F_le_yanPengAlpha_div_six hk1 (a := 1 / 2) ⟨by norm_num, by norm_num⟩]

/-! ### 3. Host vertex-part integer rounding and edge asymptotics -/

/-- Integer-part vertex count of each of the `2k` small parts in the host `3`-graph construction
on `t` vertices. -/
noncomputable def yanPengPartSmall (k t : ℕ) : ℕ :=
  ⌊(yanPengSec4Crit k / (2 * (k : ℝ))) * (t : ℝ)⌋₊

theorem yanPengPartSmall_def (k t : ℕ) :
    yanPengPartSmall k t = ⌊(yanPengSec4Crit k / (2 * (k : ℝ))) * (t : ℝ)⌋₊ := by rfl

/-- Remaining vertex count in the `(2k + 1)`-st part of the host `3`-graph construction on `t`
vertices. -/
noncomputable def yanPengPartLarge (k t : ℕ) : ℕ :=
  t - 2 * k * yanPengPartSmall k t

theorem yanPengPartLarge_def (k t : ℕ) :
    yanPengPartLarge k t = t - 2 * k * yanPengPartSmall k t := by rfl

private lemma two_mul_partSmall_cast_le {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    2 * (k : ℝ) * (yanPengPartSmall k t : ℝ) ≤ yanPengSec4Crit k * (t : ℝ) := by
  have hcrit := yanPengSec4Crit_mem_Ioo hk
  have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have hfloor : (yanPengPartSmall k t : ℝ) ≤ (yanPengSec4Crit k / (2 * (k : ℝ))) * (t : ℝ) := by
    rw [yanPengPartSmall_def]
    exact Nat.floor_le (mul_nonneg (div_nonneg hcrit.1.le hk_pos.le) (Nat.cast_nonneg t))
  have hmul := mul_le_mul_of_nonneg_left hfloor hk_pos.le
  rwa [← mul_assoc, mul_div_cancel₀ _ hk_pos.ne'] at hmul

/-- For every `k ≥ 1` and `t : ℕ`, the `2k` small parts use at most `t` vertices in total. -/
theorem two_mul_yanPengPartSmall_le {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    2 * k * yanPengPartSmall k t ≤ t := by
  have hcrit := yanPengSec4Crit_mem_Ioo hk
  have hmul : ((2 * k * yanPengPartSmall k t : ℕ) : ℝ) ≤ (t : ℝ) := by
    push_cast; linarith [two_mul_partSmall_cast_le hk t,
      mul_le_mul_of_nonneg_right hcrit.2.le (Nat.cast_nonneg t)]
  exact Nat.cast_le.mp hmul

/-- Exact vertex partition identity `2 * k * yanPengPartSmall k t + yanPengPartLarge k t = t` for
`k ≥ 1`. -/
theorem two_mul_yanPengPartSmall_add_yanPengPartLarge {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    2 * k * yanPengPartSmall k t + yanPengPartLarge k t = t := by
  rw [yanPengPartLarge_def]; exact Nat.add_sub_of_le (two_mul_yanPengPartSmall_le hk t)

/-- As `t → ∞`, the `(2k + 1)`-st part size `yanPengPartLarge k t` diverges to `+∞`. -/
theorem tendsto_yanPengPartLarge_atTop {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (yanPengPartLarge k) Filter.atTop Filter.atTop := by
  have hgap : 0 < 1 - yanPengSec4Crit k := sub_pos.mpr (yanPengSec4Crit_mem_Ioo hk).2
  rw [Filter.tendsto_atTop_atTop]; intro b
  refine ⟨⌈(b : ℝ) / (1 - yanPengSec4Crit k)⌉₊, fun t ht ↦ ?_⟩
  have hpart : ((2 * k * yanPengPartSmall k t : ℕ) : ℝ) + (yanPengPartLarge k t : ℝ) = (t : ℝ) :=
    by exact_mod_cast two_mul_yanPengPartSmall_add_yanPengPartLarge hk t
  push_cast at hpart
  have hlarge : (1 - yanPengSec4Crit k) * (t : ℝ) ≤ (yanPengPartLarge k t : ℝ) := by
    linarith [two_mul_partSmall_cast_le hk t]
  have ht_real : (b : ℝ) / (1 - yanPengSec4Crit k) ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ht)
  have hb_le : (b : ℝ) ≤ (1 - yanPengSec4Crit k) * (t : ℝ) := by
    have := mul_le_mul_of_nonneg_left ht_real hgap.le
    rwa [mul_div_cancel₀ _ hgap.ne'] at this
  exact Nat.cast_le.mp (hb_le.trans hlarge)

private lemma yanPengSec4_linear_coeff_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < (k : ℝ) * (1 - yanPengSec4Crit k) - yanPengSec4Crit k / 2 := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hden : 0 < 2 * (k : ℝ) ^ 2 + 1 := by positivity
  have hnum_eq : 2 * (2 * (k : ℝ) ^ 2 + 1) *
      ((k : ℝ) * (1 - yanPengSec4Crit k) - yanPengSec4Crit k / 2) =
      (2 * (k : ℝ) ^ 2 + (k : ℝ)) * Real.sqrt (4 * (k : ℝ) - 1) -
        (4 * (k : ℝ) ^ 2 - (k : ℝ)) := by
    rw [yanPengSec4Crit_def]; set s := Real.sqrt (4 * (k : ℝ) - 1); field_simp [hden.ne']; ring
  set s := Real.sqrt (4 * (k : ℝ) - 1)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 4 * (k : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hsq_diff : ((2 * (k : ℝ) ^ 2 + (k : ℝ)) * s) ^ 2 - (4 * (k : ℝ) ^ 2 - (k : ℝ)) ^ 2 =
      (k : ℝ) ^ 2 * (4 * (k : ℝ) - 1) * (4 * (k : ℝ) ^ 2 + 2) := by
    linear_combination (2 * (k : ℝ) ^ 2 + (k : ℝ)) ^ 2 * hs_sq
  have hsq_pos : 0 < ((2 * (k : ℝ) ^ 2 + (k : ℝ)) * s) ^ 2 - (4 * (k : ℝ) ^ 2 - (k : ℝ)) ^ 2 := by
    rw [hsq_diff]; exact mul_pos (mul_pos (sq_pos_of_pos (by positivity)) (by linarith))
      (by positivity)
  have hlhs_nonneg : 0 ≤ (2 * (k : ℝ) ^ 2 + (k : ℝ)) * s := by positivity
  have hnum_pos : 0 < (2 * (k : ℝ) ^ 2 + (k : ℝ)) * s - (4 * (k : ℝ) ^ 2 - (k : ℝ)) := by
    nlinarith [sq_nonneg ((2 * (k : ℝ) ^ 2 + (k : ℝ)) * s - (4 * (k : ℝ) ^ 2 - (k : ℝ)))]
  nlinarith

private lemma yanPengSec4_host_edge_decomp {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    let a_t : ℝ := 2 * (k : ℝ) * (yanPengPartSmall k t : ℝ) / (t : ℝ)
    ((((2 * k).choose 3 * (yanPengPartSmall k t) ^ 3 +
      (2 * k).choose 2 * (yanPengPartSmall k t) ^ 2 * (yanPengPartLarge k t) +
      2 * k * (yanPengPartSmall k t) * (yanPengPartLarge k t).choose 2 : ℕ) : ℝ) +
      (k : ℝ) * (yanPengPartLarge k t : ℝ) ^ 2) / (t : ℝ) ^ 3 =
      yanPengSec4F k a_t + ((1 - a_t) * ((k : ℝ) * (1 - a_t) - a_t / 2)) / (t : ℝ) := by
  intro a_t
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set m₁ := yanPengPartSmall k t; set m₂ := yanPengPartLarge k t
  have hm_sum : 2 * (k : ℝ) * (m₁ : ℝ) + (m₂ : ℝ) = (t : ℝ) := by
    exact_mod_cast two_mul_yanPengPartSmall_add_yanPengPartLarge hk t
  have hm₁_eq : (m₁ : ℝ) = (a_t / (2 * (k : ℝ))) * (t : ℝ) := by
    dsimp only [a_t, m₁]; field_simp [hk0, ht0]
  have hm₂_eq : (m₂ : ℝ) = (1 - a_t) * (t : ℝ) := by
    have : 2 * (k : ℝ) * (m₁ : ℝ) = a_t * (t : ℝ) := by dsimp only [a_t, m₁]; field_simp [ht0]
    linarith
  push_cast; rw [cast_choose_two_eq m₂, yanPengSec4F_def, hm₁_eq, hm₂_eq]
  field_simp [hk0, ht0]; ring

private lemma yanPengSec4F_rounding_err_le {k : ℕ} {a_t : ℝ} (hk : 1 ≤ k) (ha0 : 0 ≤ a_t) :
    yanPengAlpha k / 6 - yanPengSec4F k a_t ≤ (a_t - yanPengSec4Crit k) ^ 2 := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  rw [yanPengAlpha_div_six_sub_sec4F_eq hk a_t]
  have hs_le : Real.sqrt (4 * (k : ℝ) - 1) ≤ 2 * (k : ℝ) := by
    have hsq : Real.sqrt (4 * (k : ℝ) - 1) ^ 2 = 4 * (k : ℝ) - 1 := Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (4 * (k : ℝ) - 1),
      sq_nonneg (2 * (k : ℝ) - Real.sqrt (4 * (k : ℝ) - 1))]
  have hcoeff : ((2 * (k : ℝ) ^ 2 + 1) * (1 - a_t) +
      ((k : ℝ) - 1 + 2 * (k : ℝ) * Real.sqrt (4 * (k : ℝ) - 1))) / (12 * (k : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [show (0 : ℝ) ≤ 2 * (k : ℝ) ^ 2 + 1 by positivity]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hcoeff (sq_nonneg (a_t - yanPengSec4Crit k))

/-- For every `k ≥ 2`, there exist `c₁ > 0` and `T₀ : ℕ` such that for all `t ≥ T₀`, the scaled
host `3`-graph edge count exceeds `yanPengAlpha k / 6 + c₁ / t`. -/
theorem exists_yanPengSec4_host_edge_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ c₁ > 0, ∃ T₀ : ℕ, ∀ t ≥ T₀,
      yanPengAlpha k / 6 + c₁ / (t : ℝ) ≤
        ((((2 * k).choose 3 * (yanPengPartSmall k t) ^ 3 +
          (2 * k).choose 2 * (yanPengPartSmall k t) ^ 2 * (yanPengPartLarge k t) +
          2 * k * (yanPengPartSmall k t) * (yanPengPartLarge k t).choose 2 : ℕ) : ℝ) +
          (k : ℝ) * (yanPengPartLarge k t : ℝ) ^ 2) / (t : ℝ) ^ 3 := by
  have hk1 : 1 ≤ k := by omega
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have haStar := yanPengSec4Crit_mem_Ioo hk1
  have haStar1 : 0 < 1 - yanPengSec4Crit k := sub_pos.mpr haStar.2
  have hcFactor := yanPengSec4_linear_coeff_pos hk
  let cStar := (1 - yanPengSec4Crit k) *
    ((k : ℝ) * (1 - yanPengSec4Crit k) - yanPengSec4Crit k / 2)
  have hcStar_pos : 0 < cStar := mul_pos haStar1 hcFactor
  refine ⟨cStar / 2, half_pos hcStar_pos, max 1 ⌈8 * (k : ℝ) ^ 2 / cStar⌉₊, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_large : 8 * (k : ℝ) ^ 2 / cStar ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans ht))
  rw [yanPengSec4_host_edge_decomp hk1 ht1]
  let a_t : ℝ := 2 * (k : ℝ) * (yanPengPartSmall k t : ℝ) / (t : ℝ)
  change yanPengAlpha k / 6 + cStar / 2 / (t : ℝ) ≤
    yanPengSec4F k a_t + ((1 - a_t) * ((k : ℝ) * (1 - a_t) - a_t / 2)) / (t : ℝ)
  have ha_t_nonneg : 0 ≤ a_t := by positivity
  have ha_t_le_star : a_t ≤ yanPengSec4Crit k :=
    (div_le_iff₀ ht_pos).mpr (two_mul_partSmall_cast_le hk1 t)
  have hlt_floor : (yanPengSec4Crit k / (2 * (k : ℝ))) * (t : ℝ) - 1 <
      (yanPengPartSmall k t : ℝ) := by
    rw [yanPengPartSmall_def]
    linarith [Nat.lt_floor_add_one ((yanPengSec4Crit k / (2 * k)) * t)]
  have hstar_sub_le : yanPengSec4Crit k - a_t ≤ 2 * (k : ℝ) / (t : ℝ) := by
    dsimp only [a_t]; rw [le_div_iff₀ ht_pos, sub_mul, div_mul_cancel₀ _ ht_pos.ne']
    have hmul := mul_lt_mul_of_pos_left hlt_floor (by positivity : (0 : ℝ) < 2 * (k : ℝ))
    rw [mul_sub, mul_one, ← mul_assoc, mul_div_cancel₀ _ (by positivity)] at hmul; linarith
  have hsq_err : (a_t - yanPengSec4Crit k) ^ 2 ≤ 4 * (k : ℝ) ^ 2 / (t : ℝ) ^ 2 := by
    rw [show (a_t - yanPengSec4Crit k) ^ 2 = (yanPengSec4Crit k - a_t) * (yanPengSec4Crit k - a_t)
      by ring, show 4 * (k : ℝ) ^ 2 / (t : ℝ) ^ 2 = (2 * k / t) * (2 * k / t) by ring]
    exact mul_le_mul hstar_sub_le hstar_sub_le (sub_nonneg.mpr ha_t_le_star) (by positivity)
  have hF_err : yanPengAlpha k / 6 - yanPengSec4F k a_t ≤ 4 * (k : ℝ) ^ 2 / (t : ℝ) ^ 2 :=
    (yanPengSec4F_rounding_err_le hk1 ha_t_nonneg).trans hsq_err
  have hc_mono : cStar ≤ (1 - a_t) * ((k : ℝ) * (1 - a_t) - a_t / 2) := by
    dsimp only [cStar]
    exact mul_le_mul (by linarith) (by nlinarith) hcFactor.le (by linarith [haStar1])
  have herr_small : 4 * (k : ℝ) ^ 2 / (t : ℝ) ^ 2 ≤ (cStar / 2) / (t : ℝ) := by
    have := mul_le_mul_of_nonneg_left ht_large hcStar_pos.le
    rw [mul_div_cancel₀ _ hcStar_pos.ne'] at this
    rw [div_le_div_iff₀ (sq_pos_of_pos ht_pos) ht_pos]; nlinarith
  have hc_div : cStar / (t : ℝ) ≤ ((1 - a_t) * ((k : ℝ) * (1 - a_t) - a_t / 2)) / (t : ℝ) :=
    div_le_div_of_nonneg_right hc_mono ht_pos.le
  have hc_split : cStar / (t : ℝ) = (cStar / 2) / (t : ℝ) + (cStar / 2) / (t : ℝ) := by ring
  linarith

end Papers.arxiv_2112_14943
