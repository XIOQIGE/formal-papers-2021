module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto Espuny Díaz, "Hamiltonicity of graphs perturbed by a random geometric graph",
arXiv:2102.02321, https://arxiv.org/abs/2102.02321. Original paper copyright (c) 2021-2022
Alberto Espuny Díaz, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2102_02321.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Asymptotic Optimality, Isolated Vertex Lower Bound, and Open Conjecture

Lower-bound construction and concentration estimates for isolated vertices in random geometric
graphs on $[0, 1]^d$, together with the unbalanced complete bipartite witness showing asymptotic
optimality of the linear-radius threshold for Hamiltonicity of perturbed graphs, and the open
conjecture for sublinear minimum degree parameters $\alpha(n) \to 0$.

## Main declarations

- **Isolated vertex count and Lipschitz concentration**: `isolatedCount`, `isolatedCount_def`,
  `isIsolated_rggGraph_iff`, `measurable_isolatedCount`, `isolatedLipConst`,
  `isolatedLipConst_def`, `isolatedLipConst_pos`, `isCoordLipschitz_isolatedCount`.
- **Single-vertex isolation lower bound and Azuma tail**: `measureReal_isIsolated_rggGraph_ge`,
  `integral_isolatedCount_eq`, `le_integral_isolatedCount`, `measureReal_isolatedCount_le_exp`,
  `measureReal_isolatedCount_le_of_counterexample`, `lemma_counterexample`.
- **Unbalanced complete bipartite witness and asymptotic optimality**:
  `unbalancedCompleteBipartite`, `unbalancedCompleteBipartite_def`,
  `unbalancedCompleteBipartite_adj`, `instDecidableRelUnbalancedCompleteBipartiteAdj`,
  `le_degree_unbalancedCompleteBipartite`, `le_minDegree_unbalancedCompleteBipartite`,
  `not_isHamiltonian_of_isolated_in_partB`, `not_isHamiltonian_of_induce_isIsolated`,
  `not_isHamiltonian_of_two_mul_lt_isolatedCount`, `measurableSet_rggGraph_pred`,
  `unbalancedCompleteBipartite_nonHamiltonian_aas`, `exists_nonHamiltonian_aas_of_small_radius`.
- **Open conjecture**: `SparsePerturbationConjecture`, `sparsePerturbationConjecture_iff`.

## Source correspondence

- `main.tex` (`arXiv:2102.02321`):
  - ``: `unbalancedCompleteBipartite`, `not_isHamiltonian_of_isolated_in_partB`,
    `exists_nonHamiltonian_aas_of_small_radius`, and `SparsePerturbationConjecture`.
  - ``: `isolatedCount`, `isCoordLipschitz_isolatedCount`,
    `measureReal_isolatedCount_le_of_counterexample`, and `lemma_counterexample`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_02321

open MeasureTheory ProbabilityTheory Set Finset
open SimpleGraph (Walk)
open scoped ENNReal NNReal unitInterval ProbabilityTheory Topology

/-! ### 1. Isolated Vertex Count, Measurability, and Coordinatewise Lipschitz Bound -/

section IsolatedCount

/-- The real-valued number of isolated vertices in `rggGraph d n r X`. -/
def isolatedCount (d n : ℕ) (r : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun i : Fin n ↦ (rggGraph d n r X).IsIsolated i)).card : ℝ)

/-- Definitional unfolding of `isolatedCount` for any decidability instance on
`fun i ↦ (rggGraph d n r X).IsIsolated i`. -/
theorem isolatedCount_def (d n : ℕ) (r : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    [DecidablePred fun i : Fin n ↦ (rggGraph d n r X).IsIsolated i] :
    isolatedCount d n r X =
      ((Finset.univ.filter (fun i : Fin n ↦ (rggGraph d n r X).IsIsolated i)).card : ℝ) := by
  rw [isolatedCount]
  exact Nat.cast_inj.mpr (congrArg Finset.card (by ext i; simp))

/-- Vertex `i` is isolated in `rggGraph d n r X` iff every other vertex `j ≠ i` lies at Euclidean
distance strictly greater than `r` from `X i`. -/
@[simp, grind =]
theorem isIsolated_rggGraph_iff {d n : ℕ} {r : ℝ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {i : Fin n} :
    (rggGraph d n r X).IsIsolated i ↔ ∀ j : Fin n, j ≠ i → r < Dist.dist (X i) (X j) := by
  simp only [_root_.SimpleGraph.IsIsolated, rggGraph_adj, not_and, not_le]
  exact ⟨fun h j hji ↦ h j hji.symm, fun h j hij ↦ h j hij.symm⟩

private lemma measurableSet_isIsolated_rggGraph (d n : ℕ) (r : ℝ) (i : Fin n) :
    MeasurableSet {X : Fin n → EuclideanSpace ℝ (Fin d) | (rggGraph d n r X).IsIsolated i} := by
  have heq : {X : Fin n → EuclideanSpace ℝ (Fin d) | (rggGraph d n r X).IsIsolated i} =
      ⋂ j : {j : Fin n // j ≠ i},
        (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ Dist.dist (X i) (X j.1)) ⁻¹' Set.Ioi r := by
    ext X; simp [isIsolated_rggGraph_iff]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_Ioi.preimage
      (Continuous.dist (continuous_apply i) (continuous_apply j.1)).measurable

/-- `isolatedCount d n r` is Borel measurable on `Fin n → EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_isolatedCount (d n : ℕ) (r : ℝ) :
    Measurable (isolatedCount d n r) := by
  classical
  have hsum : isolatedCount d n r = fun X ↦ ∑ i : Fin n,
      if (rggGraph d n r X).IsIsolated i then (1 : ℝ) else 0 := by
    funext X
    rw [isolatedCount_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hsum]
  exact Finset.measurable_sum _ fun i _ ↦
    Measurable.ite (measurableSet_isIsolated_rggGraph d n r i) measurable_const measurable_const

/-- Dimension-dependent coordinatewise Lipschitz constant for `isolatedCount d n r`. -/
def isolatedLipConst (d : ℕ) : ℝ :=
  ((2 * (Nat.ceil (Real.sqrt d) + 1) + 1 : ℕ) : ℝ) ^ d + 1

/-- Definitional unfolding of `isolatedLipConst`. -/
theorem isolatedLipConst_def (d : ℕ) :
    isolatedLipConst d = ((2 * (Nat.ceil (Real.sqrt d) + 1) + 1 : ℕ) : ℝ) ^ d + 1 := by
  rfl

/-- `isolatedLipConst d` is strictly positive for every dimension `d`. -/
theorem isolatedLipConst_pos (d : ℕ) : 0 < isolatedLipConst d := by
  rw [isolatedLipConst_def]
  positivity

private lemma coord_abs_sub_le_of_mem_closedBall {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {c p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ Metric.closedBall c r) (a : Fin d) :
    |p a - c a| ≤ r := by
  rw [Metric.mem_closedBall, EuclideanSpace.dist_eq] at hp
  have hsingle : Dist.dist (p a) (c a) ^ 2 ≤ ∑ b : Fin d, Dist.dist (p b) (c b) ^ 2 :=
    Finset.single_le_sum (fun b _ ↦ sq_nonneg (Dist.dist (p b) (c b))) (Finset.mem_univ a)
  have hsum_le : ∑ b : Fin d, Dist.dist (p b) (c b) ^ 2 ≤ r ^ 2 := by
    have hp' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hp 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun b _ ↦ sq_nonneg _)] at hp'
  rw [← Real.dist_eq]
  exact (abs_le_of_sq_le_sq' (by simpa only [sq_abs] using hsingle.trans hsum_le) hr).2

private lemma dist_lt_of_same_box {d M : ℕ} (hM : Real.sqrt d < (M : ℝ)) {r : ℝ} (hr : 0 < r)
    (c : EuclideanSpace ℝ (Fin d)) {p₁ p₂ : EuclideanSpace ℝ (Fin d)}
    (hp₁ : p₁ ∈ Metric.closedBall c r) (hp₂ : p₂ ∈ Metric.closedBall c r)
    (hbox : (fun a : Fin d ↦ Nat.floor ((p₁ a - c a + r) / (r / (M : ℝ)))) =
      (fun a : Fin d ↦ Nat.floor ((p₂ a - c a + r) / (r / (M : ℝ))))) :
    Dist.dist p₁ p₂ < r := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := (Real.sqrt_nonneg d).trans_lt hM
  have hδ_pos : 0 < r / (M : ℝ) := div_pos hr hM_pos
  have hd_lt : (d : ℝ) < (M : ℝ) ^ 2 := by
    rw [← Real.sq_sqrt (Nat.cast_nonneg d)]
    exact pow_lt_pow_left₀ hM (Real.sqrt_nonneg d) (by norm_num)
  have hcoord_dist : ∀ a : Fin d, Dist.dist (p₁ a) (p₂ a) ≤ r / (M : ℝ) := by
    intro a
    have h1_nn : 0 ≤ (p₁ a - c a + r) / (r / (M : ℝ)) := by
      have habs := (abs_le.mp (coord_abs_sub_le_of_mem_closedBall hr.le hp₁ a)).1
      exact div_nonneg (by linarith) hδ_pos.le
    have h2_nn : 0 ≤ (p₂ a - c a + r) / (r / (M : ℝ)) := by
      have habs := (abs_le.mp (coord_abs_sub_le_of_mem_closedBall hr.le hp₂ a)).1
      exact div_nonneg (by linarith) hδ_pos.le
    have hfl_eq := congrFun hbox a
    set k : ℕ := Nat.floor ((p₁ a - c a + r) / (r / (M : ℝ)))
    have hk1_lo : (k : ℝ) ≤ (p₁ a - c a + r) / (r / (M : ℝ)) := Nat.floor_le h1_nn
    have hk1_hi : (p₁ a - c a + r) / (r / (M : ℝ)) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk2_lo : (k : ℝ) ≤ (p₂ a - c a + r) / (r / (M : ℝ)) := hfl_eq ▸ Nat.floor_le h2_nn
    have hk2_hi : (p₂ a - c a + r) / (r / (M : ℝ)) < (k : ℝ) + 1 :=
      hfl_eq ▸ Nat.lt_floor_add_one _
    have hdiv_abs : |p₁ a - p₂ a| / (r / (M : ℝ)) ≤ 1 := by
      have hdiff : (p₁ a - c a + r) / (r / (M : ℝ)) - (p₂ a - c a + r) / (r / (M : ℝ)) =
          (p₁ a - p₂ a) / (r / (M : ℝ)) := by ring
      rw [← abs_of_pos hδ_pos, ← abs_div, ← hdiff, abs_le]
      constructor <;> linarith
    rw [Real.dist_eq]
    exact (div_le_one hδ_pos).mp hdiv_abs
  have hsum_lt : ∑ a : Fin d, Dist.dist (p₁ a) (p₂ a) ^ 2 < r ^ 2 := by
    calc
      ∑ a : Fin d, Dist.dist (p₁ a) (p₂ a) ^ 2
        ≤ ∑ _a : Fin d, (r / (M : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun a _ ↦ pow_le_pow_left₀ dist_nonneg (hcoord_dist a) 2
      _ = (d : ℝ) * (r / (M : ℝ)) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ < (M : ℝ) ^ 2 * (r / (M : ℝ)) ^ 2 :=
          mul_lt_mul_of_pos_right hd_lt (sq_pos_of_pos hδ_pos)
      _ = r ^ 2 := by field_simp [hM_pos.ne']
  rw [EuclideanSpace.dist_eq]
  exact Real.sqrt_lt' hr |>.mpr hsum_lt

private lemma card_sdiff_isoOff_le {d n : ℕ} {r : ℝ} (hr : 0 < r) (i : Fin n)
    (x y : Fin n → EuclideanSpace ℝ (Fin d)) (hxy : ∀ j : Fin n, j ≠ i → x j = y j)
    [DecidablePred fun j : Fin n ↦ (rggGraph d n r y).IsIsolated j]
    [DecidablePred fun j : Fin n ↦ (rggGraph d n r x).IsIsolated j] :
    ((Finset.univ.filter (fun j : Fin n ↦ (rggGraph d n r y).IsIsolated j) |>.erase i) \
      (Finset.univ.filter (fun j : Fin n ↦ (rggGraph d n r x).IsIsolated j) |>.erase i)).card ≤
      (2 * (Nat.ceil (Real.sqrt d) + 1) + 1) ^ d := by
  let M : ℕ := Nat.ceil (Real.sqrt d) + 1
  let S : Finset (Fin n) :=
    (Finset.univ.filter (fun j : Fin n ↦ (rggGraph d n r y).IsIsolated j)).erase i \
      (Finset.univ.filter (fun j : Fin n ↦ (rggGraph d n r x).IsIsolated j)).erase i
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hδ_pos : 0 < r / (M : ℝ) := div_pos hr hM_pos
  have hM_gt : Real.sqrt d < (M : ℝ) := by
    have hceil : Real.sqrt d ≤ (Nat.ceil (Real.sqrt d) : ℝ) := Nat.le_ceil (Real.sqrt d)
    have hM_eq : (M : ℝ) = (Nat.ceil (Real.sqrt d) : ℝ) + 1 := by push_cast [M]; rfl
    linarith
  have hball : ∀ j ∈ S, x j ∈ Metric.closedBall (x i) r := by
    intro j hj
    simp only [S, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and, not_and] at hj
    rcases hj with ⟨⟨hji, hyj⟩, hnot⟩
    have hnot_x : ¬ (rggGraph d n r x).IsIsolated j := fun hx ↦ hnot hji hx
    rw [isIsolated_rggGraph_iff] at hyj hnot_x
    push Not at hnot_x
    obtain ⟨k, hkj, hdist⟩ := hnot_x
    by_cases hki : k = i
    · subst hki; rwa [Metric.mem_closedBall]
    · have hy_dist : Dist.dist (y j) (y k) ≤ r := by rwa [← hxy j hji, ← hxy k hki]
      exact absurd (hyj k hkj) (not_lt.mpr hy_dist)
  let boxFn : EuclideanSpace ℝ (Fin d) → (Fin d → Fin (2 * M + 1)) := fun p a ↦
    let k : ℕ := Nat.floor ((p a - x i a + r) / (r / (M : ℝ)))
    if hk : k < 2 * M + 1 then ⟨k, hk⟩ else ⟨0, Nat.succ_pos _⟩
  have hfloor_lt : ∀ p ∈ Metric.closedBall (x i) r, ∀ a : Fin d,
      Nat.floor ((p a - x i a + r) / (r / (M : ℝ))) < 2 * M + 1 := by
    intro p hp a
    have habs := (abs_le.mp (coord_abs_sub_le_of_mem_closedBall hr.le hp a)).2
    have hle_2M : (p a - x i a + r) / (r / (M : ℝ)) ≤ (2 * M : ℕ) := by
      calc
        (p a - x i a + r) / (r / (M : ℝ)) ≤ (2 * r) / (r / (M : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) hδ_pos.le
        _ = ((2 * M : ℕ) : ℝ) := by push_cast; field_simp [hr.ne', hM_pos.ne']
    exact (Nat.floor_le_of_le hle_2M).trans_lt (Nat.lt_succ_self _)
  have hinj : Set.InjOn (fun j ↦ boxFn (x j)) (S : Set (Fin n)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    by_contra hne
    have hbx₁ := hball j₁ hj₁
    have hbx₂ := hball j₂ hj₂
    have hfloor_eq : (fun a : Fin d ↦
        Nat.floor ((x j₁ a - x i a + r) / (r / (M : ℝ)))) =
        (fun a : Fin d ↦ Nat.floor ((x j₂ a - x i a + r) / (r / (M : ℝ)))) := by
      funext a
      have ha := congrArg Fin.val (congrFun heq a)
      have hk1 := hfloor_lt (x j₁) hbx₁ a
      have hk2 := hfloor_lt (x j₂) hbx₂ a
      simp only [boxFn, hk1, hk2, ↓reduceDIte] at ha
      exact ha
    have hlt_r : Dist.dist (x j₁) (x j₂) < r :=
      dist_lt_of_same_box hM_gt hr (x i) hbx₁ hbx₂ hfloor_eq
    have hj₁_mem : j₁ ∈ S := hj₁
    have hj₂_mem : j₂ ∈ S := hj₂
    simp only [S, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and] at hj₁_mem hj₂_mem
    have hy_iso := (isIsolated_rggGraph_iff.mp hj₁_mem.1.2) j₂ (Ne.symm hne)
    rw [← hxy j₁ hj₁_mem.1.1, ← hxy j₂ hj₂_mem.1.1] at hy_iso
    linarith
  calc
    S.card = (S.image (fun j ↦ boxFn (x j))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin d → Fin (2 * M + 1))).card := Finset.card_le_univ _
    _ = (2 * M + 1) ^ d := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- `isolatedCount d n r` is coordinatewise `isolatedLipConst d`-Lipschitz whenever `0 < r`. -/
theorem isCoordLipschitz_isolatedCount (d n : ℕ) {r : ℝ} (hr : 0 < r) :
    IsCoordLipschitz (isolatedLipConst d) (isolatedCount d n r) := by
  classical
  rw [isCoordLipschitz_iff]
  intro x y ⟨i, hxy⟩
  let Ix : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ (rggGraph d n r x).IsIsolated j)
  let Iy : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ (rggGraph d n r y).IsIsolated j)
  let Ox : Finset (Fin n) := Ix.erase i
  let Oy : Finset (Fin n) := Iy.erase i
  have hOyOx : ((Oy \ Ox).card : ℝ) ≤
      ((2 * (Nat.ceil (Real.sqrt d) + 1) + 1 : ℕ) : ℝ) ^ d := by
    exact_mod_cast card_sdiff_isoOff_le hr i x y hxy
  have hOxOy : ((Ox \ Oy).card : ℝ) ≤
      ((2 * (Nat.ceil (Real.sqrt d) + 1) + 1 : ℕ) : ℝ) ^ d := by
    exact_mod_cast card_sdiff_isoOff_le hr i y x (fun j hj ↦ (hxy j hj).symm)
  have hOx_eq : (Ox.card : ℝ) = ((Ox ∩ Oy).card : ℝ) + ((Ox \ Oy).card : ℝ) := by
    exact_mod_cast (Finset.card_inter_add_card_sdiff Ox Oy).symm
  have hOy_eq : (Oy.card : ℝ) = ((Ox ∩ Oy).card : ℝ) + ((Oy \ Ox).card : ℝ) := by
    exact_mod_cast (by rw [Finset.inter_comm Ox Oy, Finset.card_inter_add_card_sdiff Oy Ox])
  have hIx_eq : (Ix.card : ℝ) = (Ox.card : ℝ) + if i ∈ Ix then 1 else 0 := by
    by_cases hi : i ∈ Ix
    · simp only [Ox, hi, ↓reduceIte]; exact_mod_cast (Finset.card_erase_add_one hi).symm
    · simp only [Ox, hi, ↓reduceIte, Finset.erase_eq_of_notMem hi, add_zero]
  have hIy_eq : (Iy.card : ℝ) = (Oy.card : ℝ) + if i ∈ Iy then 1 else 0 := by
    by_cases hi : i ∈ Iy
    · simp only [Oy, hi, ↓reduceIte]; exact_mod_cast (Finset.card_erase_add_one hi).symm
    · simp only [Oy, hi, ↓reduceIte, Finset.erase_eq_of_notMem hi, add_zero]
  rw [isolatedCount_def, isolatedCount_def]
  change |(Ix.card : ℝ) - (Iy.card : ℝ)| ≤ isolatedLipConst d
  rw [isolatedLipConst_def, hIx_eq, hIy_eq, hOx_eq, hOy_eq]
  have hsplit : (((Ox ∩ Oy).card : ℝ) + ((Ox \ Oy).card : ℝ) + if i ∈ Ix then 1 else 0) -
      (((Ox ∩ Oy).card : ℝ) + ((Oy \ Ox).card : ℝ) + if i ∈ Iy then 1 else 0) =
      (((Ox \ Oy).card : ℝ) - ((Oy \ Ox).card : ℝ)) +
        ((if i ∈ Ix then (1 : ℝ) else 0) - (if i ∈ Iy then (1 : ℝ) else 0)) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Ox \ Oy).card,
      Nat.cast_nonneg (α := ℝ) (Oy \ Ox).card]
  · split_ifs <;> norm_num

end IsolatedCount

/-! ### 2. Single-Vertex Isolation Probability, Expectation, and Counterexample Tail -/

section Counterexample

/-- Single-vertex isolation probability lower bound in `rggGraph d n r X`: whenever `0 ≤ r` and
`unitBallVolume d * r ^ d ≤ 1`, the probability that vertex `i` is isolated is at least
`(1 - unitBallVolume d * r ^ d) ^ (n - 1)`. -/
theorem measureReal_isIsolated_rggGraph_ge {d n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hball : unitBallVolume d * r ^ d ≤ 1) (i : Fin n) :
    (1 - unitBallVolume d * r ^ d) ^ (n - 1) ≤
      (rggSampleMeasure d n).real {X | (rggGraph d n r X).IsIsolated i} := by
  have hset : {X : Fin n → EuclideanSpace ℝ (Fin d) | (rggGraph d n r X).IsIsolated i} =
      {X | X i ∈ Set.univ ∧ (_root_.SimpleGraph.geometricGraph X r).degree i = 0} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, _root_.SimpleGraph.degree_eq_zero,
      rggGraph_def]
  rw [hset, rggSampleMeasure_def,
    measureReal_mem_and_degree_uniformSample (uniformCubeMeasure d) i r MeasurableSet.univ
      (fun k ↦ k = 0),
    setIntegral_univ, Fintype.card_fin]
  have hbin_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      (Bin(n - 1, closedBallProb (uniformCubeMeasure d) r x)).real {k | k = 0} =
        (1 - (uniformCubeMeasure d).real (Metric.closedBall x r)) ^ (n - 1) := fun x ↦ by
    rw [show ({k : ℕ | k = 0} : Set ℕ) = {0} from rfl, binomial_real_zero, coe_closedBallProb]
  simp_rw [hbin_eq]
  have hint_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 - (uniformCubeMeasure d).real (Metric.closedBall x r)) ^ (n - 1))
      (uniformCubeMeasure d) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x ↦ ?_)
    · have hm := measurable_coe_closedBallProb (uniformCubeMeasure d) r
      simp only [coe_closedBallProb] at hm
      exact ((measurable_const.sub hm).pow_const (n - 1)).aestronglyMeasurable
    · have h0 : 0 ≤ (uniformCubeMeasure d).real (Metric.closedBall x r) := measureReal_nonneg
      have h1 : (uniformCubeMeasure d).real (Metric.closedBall x r) ≤ 1 := measureReal_le_one
      rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
      exact pow_le_one₀ (by linarith) (by linarith)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      (1 - unitBallVolume d * r ^ d) ^ (n - 1) ≤
        (1 - (uniformCubeMeasure d).real (Metric.closedBall x r)) ^ (n - 1) := fun x ↦ by
    have hcb := uniformCubeMeasure_real_closedBall_le d x hr
    exact pow_le_pow_left₀ (by linarith) (by linarith) (n - 1)
  have hint_const : ∫ _x : EuclideanSpace ℝ (Fin d),
      (1 - unitBallVolume d * r ^ d) ^ (n - 1) ∂uniformCubeMeasure d =
      (1 - unitBallVolume d * r ^ d) ^ (n - 1) := by simp
  rw [← hint_const]
  exact integral_mono (integrable_const _) hint_rhs hpt

/-- Exact expectation of `isolatedCount d n r` as the sum of vertex isolation probabilities. -/
theorem integral_isolatedCount_eq (d n : ℕ) (r : ℝ) :
    ∫ X, isolatedCount d n r X ∂rggSampleMeasure d n =
      ∑ i : Fin n, (rggSampleMeasure d n).real {X | (rggGraph d n r X).IsIsolated i} := by
  classical
  have hsum : (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ isolatedCount d n r X) =
      fun X ↦ ∑ i : Fin n,
        ({Y : Fin n → EuclideanSpace ℝ (Fin d) | (rggGraph d n r Y).IsIsolated i}).indicator
          (fun _ ↦ (1 : ℝ)) X := by
    funext X
    rw [isolatedCount_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (rggGraph d n r X).IsIsolated i
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hi, ↓reduceIte, Nat.cast_one]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hi, ↓reduceIte, Nat.cast_zero]
  rw [hsum, integral_finsetSum Finset.univ fun i _ ↦
    (integrable_const (1 : ℝ)).indicator (measurableSet_isIsolated_rggGraph d n r i)]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_indicator_one (measurableSet_isIsolated_rggGraph d n r i)

/-- Lower bound on `E[isolatedCount d n r]` when `0 ≤ r` and `unitBallVolume d * r ^ d ≤ 1`. -/
theorem le_integral_isolatedCount {d n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hball : unitBallVolume d * r ^ d ≤ 1) :
    (n : ℝ) * (1 - unitBallVolume d * r ^ d) ^ (n - 1) ≤
      ∫ X, isolatedCount d n r X ∂rggSampleMeasure d n := by
  rw [integral_isolatedCount_eq]
  calc
    (n : ℝ) * (1 - unitBallVolume d * r ^ d) ^ (n - 1)
      = ∑ _i : Fin n, (1 - unitBallVolume d * r ^ d) ^ (n - 1) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i : Fin n, (rggSampleMeasure d n).real {X | (rggGraph d n r X).IsIsolated i} :=
        Finset.sum_le_sum fun i _ ↦ measureReal_isIsolated_rggGraph_ge hr hball i

private lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have hexp_pos : 0 < Real.exp (2 * u) := Real.exp_pos _
  have h1 : 1 ≤ (2 * u + 1) * (1 - u) := by
    nlinarith [mul_nonneg hu0 (by linarith : 0 ≤ 1 - 2 * u)]
  have h2 : (2 * u + 1) * (1 - u) ≤ Real.exp (2 * u) * (1 - u) :=
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * u)) (by linarith)
  have hinv := mul_le_mul_of_nonneg_left (h1.trans h2) (inv_pos.mpr hexp_pos).le
  rw [mul_one, ← mul_assoc, inv_mul_cancel₀ hexp_pos.ne', one_mul] at hinv
  rwa [show -2 * u = -(2 * u) by ring, Real.exp_neg]

private lemma exp_neg_two_mul_le_one_sub_pow {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) (n : ℕ) :
    Real.exp (-2 * u * (n : ℝ)) ≤ (1 - u) ^ (n - 1) := by
  have hpow : (Real.exp (-2 * u)) ^ (n - 1) ≤ (1 - u) ^ (n - 1) :=
    pow_le_pow_left₀ (Real.exp_nonneg _) (exp_neg_two_mul_le_one_sub hu0 hu1) (n - 1)
  refine le_trans ?_ hpow
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hn_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  nlinarith

/-- General finite-sample Azuma lower-tail bound for `isolatedCount d n r`: whenever `0 < r` and
`unitBallVolume d * r ^ d ≤ 1 / 2`, the probability that `isolatedCount d n r X ≤ m` is at most
`exp (-t ^ 2 / (2 * (isolatedLipConst d) ^ 2 * n))` for any `t ≥ 0` and
`m ≤ n * exp (-2 * unitBallVolume d * r ^ d * n) - t`. -/
theorem measureReal_isolatedCount_le_exp {d n : ℕ} {r m t : ℝ} (hr : 0 < r)
    (hball : unitBallVolume d * r ^ d ≤ 1 / 2) (ht : 0 ≤ t)
    (hm : m ≤ (n : ℝ) * Real.exp (-2 * unitBallVolume d * r ^ d * (n : ℝ)) - t) :
    (rggSampleMeasure d n).real {X | isolatedCount d n r X ≤ m} ≤
      Real.exp (-(t ^ 2) / (2 * isolatedLipConst d ^ 2 * (n : ℝ))) := by
  have hu0 : 0 ≤ unitBallVolume d * r ^ d :=
    mul_nonneg (unitBallVolume_pos d).le (pow_nonneg hr.le d)
  have hexp_pow : Real.exp (-2 * (unitBallVolume d * r ^ d) * (n : ℝ)) ≤
      (1 - unitBallVolume d * r ^ d) ^ (n - 1) :=
    exp_neg_two_mul_le_one_sub_pow hu0 hball n
  have hE : (n : ℝ) * Real.exp (-2 * unitBallVolume d * r ^ d * (n : ℝ)) ≤
      ∫ X, isolatedCount d n r X ∂rggSampleMeasure d n := by
    calc
      (n : ℝ) * Real.exp (-2 * unitBallVolume d * r ^ d * (n : ℝ))
        = (n : ℝ) * Real.exp (-2 * (unitBallVolume d * r ^ d) * (n : ℝ)) := by ring_nf
      _ ≤ (n : ℝ) * (1 - unitBallVolume d * r ^ d) ^ (n - 1) :=
          mul_le_mul_of_nonneg_left hexp_pow (Nat.cast_nonneg n)
      _ ≤ ∫ X, isolatedCount d n r X ∂rggSampleMeasure d n :=
          le_integral_isolatedCount hr.le (hball.trans (by norm_num))
  have hsub : {X : Fin n → EuclideanSpace ℝ (Fin d) | isolatedCount d n r X ≤ m} ⊆
      {X | isolatedCount d n r X ≤
        (∫ Y, isolatedCount d n r Y ∂rggSampleMeasure d n) - t} := fun X hX ↦ by
    simp only [Set.mem_ofPred_eq] at hX ⊢; linarith
  refine (measureReal_mono hsub).trans ?_
  rw [rggSampleMeasure_def]
  exact azuma_lower_tail_uniformSample (uniformCubeMeasure d) (measurable_isolatedCount d n r)
    (isolatedLipConst_pos d) (isCoordLipschitz_isolatedCount d n hr) ht

private lemma measureReal_isolatedCount_le_of_log_radius {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {p m t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hlog_le : -Real.log p ≤ (n : ℝ)) (ht : 0 ≤ t)
    (hm : m ≤ (n : ℝ) * p - t) :
    let r : ℝ := (-Real.log p / (2 * unitBallVolume d * (n : ℝ))) ^ ((1 : ℝ) / d)
    (rggSampleMeasure d n).real {X | isolatedCount d n r X ≤ m} ≤
      Real.exp (-(t ^ 2) / (2 * isolatedLipConst d ^ 2 * (n : ℝ))) := by
  intro r
  have hVd : 0 < unitBallVolume d := unitBallVolume_pos d
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hneg_log_pos : 0 < -Real.log p := neg_pos.mpr (Real.log_neg hp0 hp1)
  have harg_pos : 0 < -Real.log p / (2 * unitBallVolume d * (n : ℝ)) := by positivity
  have hr_pos : 0 < r := Real.rpow_pos_of_pos harg_pos _
  have hr_pow : r ^ d = -Real.log p / (2 * unitBallVolume d * (n : ℝ)) := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul harg_pos.le]
    simp [hd_pos.ne']
  have hball_eq : unitBallVolume d * r ^ d = -Real.log p / (2 * (n : ℝ)) := by
    rw [hr_pow]; field_simp [hVd.ne']
  have hball_le : unitBallVolume d * r ^ d ≤ 1 / 2 := by
    rw [hball_eq, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hexp_eq : Real.exp (-2 * unitBallVolume d * r ^ d * (n : ℝ)) = p := by
    have hmul : -2 * unitBallVolume d * r ^ d * (n : ℝ) = Real.log p := by
      rw [show -2 * unitBallVolume d * r ^ d * (n : ℝ) =
          -2 * (unitBallVolume d * r ^ d) * (n : ℝ) by ring, hball_eq]
      field_simp [hn_pos.ne']
    rw [hmul, Real.exp_log hp0]
  exact measureReal_isolatedCount_le_exp hr_pos hball_le ht (hexp_eq ▸ hm)

/-- Finite-sample concentration bound for the counterexample radius: for `1 ≤ d`, `1 ≤ n`,
`0 < α < 1 / 2`, and `-log (3 * α / 2) ≤ n`, the probability that
`G^d(n, (-log (3 * α / 2) / (2 * V_d * n))^(1/d))` has at most `4 * α * n / 3` isolated vertices
is at most `exp (-α ^ 2 * n / (72 * (isolatedLipConst d) ^ 2))`. -/
theorem measureReal_isolatedCount_le_of_counterexample {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hlog_le : -Real.log (3 * α / 2) ≤ (n : ℝ)) :
    let r : ℝ := (-Real.log (3 * α / 2) / (2 * unitBallVolume d * (n : ℝ))) ^ ((1 : ℝ) / d)
    (rggSampleMeasure d n).real {X | isolatedCount d n r X ≤ 4 * α * (n : ℝ) / 3} ≤
      Real.exp (-(α ^ 2 * (n : ℝ)) / (72 * isolatedLipConst d ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine (measureReal_isolatedCount_le_of_log_radius hd hn (by linarith) (by linarith) hlog_le
    (show (0 : ℝ) ≤ α * (n : ℝ) / 6 by positivity) (by linarith)).trans_eq ?_
  congr 1
  field_simp [hn_pos.ne', (isolatedLipConst_pos d).ne']
  ring

/-- For `d ≥ 1` and `α(n) ∈ (0, 1/2)` satisfying `α(n) = ω(n^{-1/2})`, asymptotically almost
surely `G^d(n, (-log (3 * α(n) / 2) / (2 * V_d * n))^(1/d))` contains at least `4 * α(n) * n / 3`
isolated vertices. -/
theorem lemma_counterexample {d : ℕ} (hd : 1 ≤ d) {α : ℕ → ℝ}
    (hα_mem : ∀ᶠ n in Filter.atTop, 0 < α n ∧ α n < 1 / 2)
    (hα_omega : Filter.Tendsto (fun n : ℕ ↦ α n * Real.sqrt n) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ ↦
      let r : ℝ := (-Real.log (3 * α n / 2) / (2 * unitBallVolume d * (n : ℝ))) ^ ((1 : ℝ) / d)
      (rggSampleMeasure d n).real {X | 4 * α n * (n : ℝ) / 3 ≤ isolatedCount d n r X})
      Filter.atTop (𝓝 1) := by
  have hden_pos : 0 < 72 * isolatedLipConst d ^ 2 := by
    have := isolatedLipConst_pos d
    positivity
  have hsq_atTop : Filter.Tendsto (fun n : ℕ ↦ (α n * Real.sqrt n) ^ 2)
      Filter.atTop Filter.atTop := hα_omega.atTop_pow₀ (by norm_num)
  have harg_atTop : Filter.Tendsto
      (fun n : ℕ ↦ α n ^ 2 * (n : ℝ) / (72 * isolatedLipConst d ^ 2))
      Filter.atTop Filter.atTop := by
    refine (hsq_atTop.atTop_div_const hden_pos).congr' ?_
    filter_upwards with n
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hexp_zero : Filter.Tendsto
      (fun n : ℕ ↦ Real.exp (-(α n ^ 2 * (n : ℝ)) / (72 * isolatedLipConst d ^ 2)))
      Filter.atTop (𝓝 0) := by
    have hbot : Filter.Tendsto
        (fun n : ℕ ↦ -(α n ^ 2 * (n : ℝ) / (72 * isolatedLipConst d ^ 2)))
        Filter.atTop Filter.atBot := Filter.tendsto_neg_atTop_atBot.comp harg_atTop
    exact (Real.tendsto_exp_atBot.comp hbot).congr fun n ↦ congrArg Real.exp (by ring)
  have hlow : Filter.Tendsto
      (fun n : ℕ ↦ 1 - Real.exp (-(α n ^ 2 * (n : ℝ)) / (72 * isolatedLipConst d ^ 2)))
      Filter.atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hexp_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hα_mem, hα_omega.eventually_ge_atTop 1, Filter.eventually_ge_atTop 1]
      with n ⟨hα0, hα1⟩ hω hn1
    let r : ℝ := (-Real.log (3 * α n / 2) / (2 * unitBallVolume d * (n : ℝ))) ^ ((1 : ℝ) / d)
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
    have hsqrt_le : Real.sqrt n ≤ (n : ℝ) + 1 := by
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact (Real.sqrt_le_sqrt (by nlinarith : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2)).trans_eq
        (Real.sqrt_sq (by linarith))
    have hexp_le_inv : Real.exp (-(n : ℝ)) ≤ (Real.sqrt n)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hsqrt_pos (hsqrt_le.trans (by linarith [Real.add_one_le_exp (n : ℝ)]))
    have hinv_le_alpha : (Real.sqrt n)⁻¹ ≤ α n := by
      rw [inv_le_iff_one_le_mul₀' hsqrt_pos]; linarith
    have hexp_le_3a : Real.exp (-(n : ℝ)) ≤ 3 * α n / 2 := by linarith
    have hlog_le : -Real.log (3 * α n / 2) ≤ (n : ℝ) := by
      have hlog := Real.log_le_log (Real.exp_pos _) hexp_le_3a
      rw [Real.log_exp] at hlog
      linarith
    have htail := measureReal_isolatedCount_le_of_counterexample hd hn1 hα0 hα1 hlog_le
    dsimp only at htail
    have hbad_meas : MeasurableSet
        {X : Fin n → EuclideanSpace ℝ (Fin d) | isolatedCount d n r X < 4 * α n * (n : ℝ) / 3} :=
      measurableSet_lt (measurable_isolatedCount d n r) measurable_const
    have hcompl := probReal_compl_eq_one_sub (μ := rggSampleMeasure d n) hbad_meas
    have hcompl_eq : ({X : Fin n → EuclideanSpace ℝ (Fin d) |
        isolatedCount d n r X < 4 * α n * (n : ℝ) / 3})ᶜ =
        {X | 4 * α n * (n : ℝ) / 3 ≤ isolatedCount d n r X} := by
      ext X; simp [not_lt]
    have hlt_le : (rggSampleMeasure d n).real
        {X | isolatedCount d n r X < 4 * α n * (n : ℝ) / 3} ≤
        (rggSampleMeasure d n).real
          {X | isolatedCount d n r X ≤ 4 * α n * (n : ℝ) / 3} :=
      measureReal_mono fun X (hX : isolatedCount d n r X < _) ↦ hX.le
    rw [hcompl_eq] at hcompl
    linarith
  · exact Filter.Eventually.of_forall fun _ ↦ measureReal_le_one

end Counterexample

/-! ### 3. Unbalanced Complete Bipartite Graph and Asymptotic Optimality -/

section AsymptoticOptimality

/-- The unbalanced complete bipartite graph on `Fin n` with parts `A = {u | u.val < a}` and
`B = {u | a ≤ u.val}`. -/
def unbalancedCompleteBipartite (n a : ℕ) : _root_.SimpleGraph (Fin n) where
  Adj u v := (u.val < a ∧ a ≤ v.val) ∨ (v.val < a ∧ a ≤ u.val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- Definitional unfolding of `unbalancedCompleteBipartite`. -/
theorem unbalancedCompleteBipartite_def (n a : ℕ) :
    unbalancedCompleteBipartite n a =
      { Adj := fun u v ↦ (u.val < a ∧ a ≤ v.val) ∨ (v.val < a ∧ a ≤ u.val)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩ } := by rfl

/-- Adjacency characterization for `unbalancedCompleteBipartite`. -/
@[simp, grind =]
theorem unbalancedCompleteBipartite_adj (n a : ℕ) (u v : Fin n) :
    (unbalancedCompleteBipartite n a).Adj u v ↔
      (u.val < a ∧ a ≤ v.val) ∨ (v.val < a ∧ a ≤ u.val) := by rfl

/-- Decidable adjacency instance for `unbalancedCompleteBipartite`. -/
scoped instance instDecidableRelUnbalancedCompleteBipartiteAdj (n a : ℕ) :
    DecidableRel (unbalancedCompleteBipartite n a).Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.val < a ∧ a ≤ v.val) ∨ (v.val < a ∧ a ≤ u.val)))

private lemma card_filter_val_lt_le {n a : ℕ} (S : Finset (Fin n))
    (hS : ∀ v ∈ S, v.val < a) : S.card ≤ a := by
  calc
    S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
    _ ≤ (Finset.range a).card := Finset.card_le_card fun k hk ↦ by
        rw [Finset.mem_image] at hk
        rcases hk with ⟨v, hv, rfl⟩
        exact Finset.mem_range.mpr (hS v hv)
    _ = a := Finset.card_range a

/-- In `unbalancedCompleteBipartite n a`, if `2 * a ≤ n`, then every vertex has degree at least
`a`. -/
theorem le_degree_unbalancedCompleteBipartite {n a : ℕ} (ha : 2 * a ≤ n) (v : Fin n) :
    a ≤ (unbalancedCompleteBipartite n a).degree v := by
  rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
  let A : Finset (Fin n) := Finset.univ.filter (fun u : Fin n ↦ u.val < a)
  have hA_card : A.card = a := by
    have hinj : Set.InjOn Fin.val (A : Set (Fin n)) := Fin.val_injective.injOn
    have himg : A.image Fin.val = Finset.range a := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range, A]
      exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ hu, fun hk ↦ ⟨⟨k, by omega⟩, hk, rfl⟩⟩
    rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]
  by_cases hv : v.val < a
  · let B : Finset (Fin n) := Finset.univ.filter (fun u : Fin n ↦ a ≤ u.val)
    have hB_eq : B = (unbalancedCompleteBipartite n a).neighborFinset v := by
      ext u
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and,
        _root_.SimpleGraph.mem_neighborFinset, unbalancedCompleteBipartite_adj]
      constructor
      · intro hu; left; exact ⟨hv, hu⟩
      · rintro (⟨_, h2⟩ | ⟨_, h2⟩)
        · exact h2
        · omega
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun u _ h1 h2 ↦ by omega
    have hunion : A ∪ B = Finset.univ := by
      ext u
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (Nat.lt_or_ge u.val a)
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hA_card] at hsum
    rw [← hB_eq]
    omega
  · have hA_eq : A = (unbalancedCompleteBipartite n a).neighborFinset v := by
      ext u
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and,
        _root_.SimpleGraph.mem_neighborFinset, unbalancedCompleteBipartite_adj]
      constructor
      · intro hu; right; exact ⟨hu, by omega⟩
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · omega
        · exact h1
    rw [← hA_eq, hA_card]

/-- In `unbalancedCompleteBipartite n a`, if `1 ≤ n` and `2 * a ≤ n`, then the minimum degree is at
least `a`. -/
theorem le_minDegree_unbalancedCompleteBipartite {n a : ℕ} [NeZero n] (ha : 2 * a ≤ n) :
    a ≤ (unbalancedCompleteBipartite n a).minDegree :=
  _root_.SimpleGraph.le_minDegree_of_forall_le_degree _ a
    (le_degree_unbalancedCompleteBipartite ha)

/-- **Deterministic non-Hamiltonicity obstruction**: if `n ≠ 1` and `isoB` is a set of more than
`a` vertices in part `B = {v | a ≤ v.val}` that are mutually non-adjacent in `G` to all of `B`, then
`(unbalancedCompleteBipartite n a ⊔ G)` is not Hamiltonian. -/
theorem not_isHamiltonian_of_isolated_in_partB {n a : ℕ} (hn : n ≠ 1)
    (G : _root_.SimpleGraph (Fin n)) (isoB : Finset (Fin n))
    (hI_part : ∀ v ∈ isoB, a ≤ v.val)
    (hI_iso : ∀ v ∈ isoB, ∀ w : Fin n, a ≤ w.val → ¬ G.Adj v w)
    (hI_card : a < isoB.card) :
    ¬ (unbalancedCompleteBipartite n a ⊔ G).IsHamiltonian := by
  intro hHam
  obtain ⟨v₀, p, hp⟩ := hHam (by simpa only [Fintype.card_fin] using hn)
  have hp_drop := hp.isHamiltonian_dropLast
  let e : Fin p.dropLast.support.length ≃ Fin n := hp_drop.getVertEquiv
  have hp_len_pos : 0 < p.length := lt_trans (by decide) hp.isCycle.three_le_length
  have hL_eq_p : p.dropLast.support.length = p.length := by
    rw [Walk.length_support, Walk.length_dropLast, Nat.sub_add_cancel hp_len_pos]
  let nextIdx : Fin p.dropLast.support.length → Fin p.dropLast.support.length :=
    fun k ↦ ⟨(k.val + 1) % p.dropLast.support.length, Nat.mod_lt _ k.pos⟩
  have hnext_inj : Function.Injective nextIdx := by
    intro k₁ k₂ hk
    have hval := congrArg Fin.val hk
    dsimp only [nextIdx] at hval
    have hk₁ := k₁.isLt
    have hk₂ := k₂.isLt
    by_cases h1 : k₁.val + 1 < p.dropLast.support.length <;>
      by_cases h2 : k₂.val + 1 < p.dropLast.support.length
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
      exact Fin.ext (by omega)
    · have h2m : k₂.val + 1 = p.dropLast.support.length := by omega
      rw [h2m, Nat.mod_self, Nat.mod_eq_of_lt h1] at hval
      omega
    · have h1m : k₁.val + 1 = p.dropLast.support.length := by omega
      rw [h1m, Nat.mod_self, Nat.mod_eq_of_lt h2] at hval
      omega
    · exact Fin.ext (by omega)
  let succVert : Fin n → Fin n := fun v ↦ e (nextIdx (e.symm v))
  have hsucc_inj : Function.Injective succVert :=
    e.injective.comp (hnext_inj.comp e.symm.injective)
  have hsucc_adj : ∀ v : Fin n, (unbalancedCompleteBipartite n a ⊔ G).Adj v (succVert v) := by
    intro v
    set k : Fin p.dropLast.support.length := e.symm v
    have hv_eq : v = e k := (e.apply_symm_apply v).symm
    have hek : e k = p.getVert k.val := by
      change p.dropLast.getVert k.val = p.getVert k.val
      exact Walk.getVert_dropLast (k.isLt.trans_eq hL_eq_p)
    have hadj_walk := p.adj_getVert_succ (k.isLt.trans_eq hL_eq_p)
    have henext : e (nextIdx k) = p.getVert (k.val + 1) := by
      change p.dropLast.getVert ((k.val + 1) % p.dropLast.support.length) = p.getVert (k.val + 1)
      by_cases hlt : k.val + 1 < p.dropLast.support.length
      · rw [Nat.mod_eq_of_lt hlt]
        exact Walk.getVert_dropLast (hlt.trans_eq hL_eq_p)
      · have hwrap : k.val + 1 = p.dropLast.support.length := by have := k.isLt; omega
        rw [hwrap, Nat.mod_self, hL_eq_p]
        rw [Walk.getVert_dropLast hp_len_pos, Walk.getVert_zero, Walk.getVert_length]
    dsimp only [succVert]
    change (unbalancedCompleteBipartite n a ⊔ G).Adj v (e (nextIdx k))
    rw [hv_eq, hek, henext]
    exact hadj_walk
  let A : Finset (Fin n) := Finset.univ.filter (fun w : Fin n ↦ w.val < a)
  have himg_sub : isoB.image succVert ⊆ A := by
    intro w hw
    rw [Finset.mem_image] at hw
    rcases hw with ⟨v, hv, rfl⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hge
    push Not at hge
    have hadj := hsucc_adj v
    rw [_root_.SimpleGraph.sup_adj, unbalancedCompleteBipartite_adj] at hadj
    rcases hadj with (⟨h1, _⟩ | ⟨h1, _⟩) | hG
    · have := hI_part v hv; omega
    · omega
    · exact hI_iso v hv (succVert v) hge hG
  have hA_le : A.card ≤ a :=
    card_filter_val_lt_le A fun w hw ↦ by simp only [A, Finset.mem_filter] at hw; exact hw.2
  have hI_le_a : isoB.card ≤ a := by
    calc
      isoB.card = (isoB.image succVert).card := (Finset.card_image_of_injOn hsucc_inj.injOn).symm
      _ ≤ A.card := Finset.card_le_card himg_sub
      _ ≤ a := hA_le
  omega

/-- Induced-subgraph form of the non-Hamiltonicity obstruction: if `n ≠ 1` and the induced
subgraph `G[{w | a ≤ w.val}]` has strictly more than `a` isolated vertices, then
`(unbalancedCompleteBipartite n a ⊔ G)` is not Hamiltonian. -/
theorem not_isHamiltonian_of_induce_isIsolated {n a : ℕ} (hn : n ≠ 1)
    (G : _root_.SimpleGraph (Fin n))
    (hcard : a < {v : {w : Fin n // a ≤ w.val} |
      (G.induce {w : Fin n | a ≤ w.val}).IsIsolated v}.ncard) :
    ¬ (unbalancedCompleteBipartite n a ⊔ G).IsHamiltonian := by
  classical
  let Biso : Finset {w : Fin n // a ≤ w.val} :=
    Finset.univ.filter (fun v : {w : Fin n // a ≤ w.val} ↦
      (G.induce {w : Fin n | a ≤ w.val}).IsIsolated v)
  let isoB : Finset (Fin n) := Biso.image Subtype.val
  have hBiso_eq : (Biso : Set {w : Fin n // a ≤ w.val}) =
      {v : {w : Fin n // a ≤ w.val} | (G.induce {w : Fin n | a ≤ w.val}).IsIsolated v} := by
    ext v; simp [Biso]
  have hI_card : a < isoB.card := by
    dsimp only [isoB]
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    simpa [← Set.ncard_coe_finset, hBiso_eq] using hcard
  refine not_isHamiltonian_of_isolated_in_partB hn G isoB ?_ ?_ hI_card
  · intro v hv
    rw [Finset.mem_image] at hv
    rcases hv with ⟨v', _, rfl⟩
    exact v'.2
  · intro v hv w hw hadj
    rw [Finset.mem_image] at hv
    rcases hv with ⟨v', hv', rfl⟩
    simp only [Biso, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
    exact hv' ⟨w, hw⟩ hadj

/-- If `n ≠ 1` and `rggGraph d n r X` has strictly more than `2 * a` isolated vertices, then
`unbalancedCompleteBipartite n a ⊔ rggGraph d n r X` is not Hamiltonian. -/
theorem not_isHamiltonian_of_two_mul_lt_isolatedCount {d n a : ℕ} (hn : n ≠ 1) (r : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (hiso : (2 * a : ℝ) < isolatedCount d n r X) :
    ¬ (unbalancedCompleteBipartite n a ⊔ rggGraph d n r X).IsHamiltonian := by
  classical
  let Ifull : Finset (Fin n) :=
    Finset.univ.filter (fun v : Fin n ↦ (rggGraph d n r X).IsIsolated v)
  let IA : Finset (Fin n) := Ifull.filter (fun v : Fin n ↦ v.val < a)
  let IB : Finset (Fin n) := Ifull.filter (fun v : Fin n ↦ a ≤ v.val)
  have hdisj : Disjoint IA IB := Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by omega
  have hunion : IA ∪ IB = Ifull := by
    ext v
    simp only [IA, IB, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun h ↦ (Nat.lt_or_ge v.val a).elim (fun hv ↦ Or.inl ⟨h, hv⟩) (fun hv ↦ Or.inr ⟨h, hv⟩)⟩
  have hsum : Ifull.card = IA.card + IB.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hIA_le : IA.card ≤ a :=
    card_filter_val_lt_le IA fun v hv ↦ by simp only [IA, Finset.mem_filter] at hv; exact hv.2
  have hiso_nat : 2 * a < Ifull.card := by
    rw [isolatedCount_def] at hiso
    exact_mod_cast hiso
  refine not_isHamiltonian_of_isolated_in_partB hn (rggGraph d n r X) IB ?_ ?_ (by omega)
  · intro v hv
    simp only [IB, Finset.mem_filter] at hv
    exact hv.2
  · intro v hv w _ hadj
    simp only [IB, Ifull, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hv.1 w hadj

/-- Every graph predicate on `rggGraph d n r X` defines a Borel measurable event in
`Fin n → EuclideanSpace ℝ (Fin d)`. -/
theorem measurableSet_rggGraph_pred (d n : ℕ) (r : ℝ)
    (P : _root_.SimpleGraph (Fin n) → Prop) :
    MeasurableSet {X : Fin n → EuclideanSpace ℝ (Fin d) | P (rggGraph d n r X)} := by
  classical
  have hgraph_meas : ∀ G : _root_.SimpleGraph (Fin n),
      MeasurableSet {X : Fin n → EuclideanSpace ℝ (Fin d) | rggGraph d n r X = G} := by
    intro G
    have heq : {X : Fin n → EuclideanSpace ℝ (Fin d) | rggGraph d n r X = G} =
        ⋂ (u : Fin n) (v : Fin n),
          if u = v then Set.univ
          else if G.Adj u v then
            (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ Dist.dist (X u) (X v)) ⁻¹' Set.Iic r
          else
            (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ Dist.dist (X u) (X v)) ⁻¹' Set.Ioi r := by
      ext X
      simp only [Set.mem_ofPred_eq, _root_.SimpleGraph.ext_iff, funext_iff, eq_iff_iff,
        Set.mem_iInter, rggGraph_adj]
      constructor
      · intro h u v
        by_cases huv : u = v
        · simp [huv]
        · by_cases hadj : G.Adj u v
          · simp only [huv, ↓reduceIte, hadj, Set.mem_preimage, Set.mem_Iic]
            exact ((h u v).mpr hadj).2
          · simp only [huv, ↓reduceIte, hadj, Set.mem_preimage, Set.mem_Ioi]
            by_contra hle
            push Not at hle
            exact hadj ((h u v).mp ⟨huv, hle⟩)
      · intro h u v
        have huv_h := h u v
        by_cases huv : u = v
        · subst huv; simp
        · by_cases hadj : G.Adj u v
          · simp only [huv, ↓reduceIte, hadj, Set.mem_preimage, Set.mem_Iic] at huv_h
            exact ⟨fun _ ↦ hadj, fun _ ↦ ⟨huv, huv_h⟩⟩
          · simp only [huv, ↓reduceIte, hadj, Set.mem_preimage, Set.mem_Ioi] at huv_h
            exact ⟨fun h1 ↦ absurd h1.2 (not_le.mpr huv_h), fun h1 ↦ absurd h1 hadj⟩
    rw [heq]
    refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_Iic.preimage
        (Continuous.dist (continuous_apply u) (continuous_apply v)).measurable
    · exact measurableSet_Ioi.preimage
        (Continuous.dist (continuous_apply u) (continuous_apply v)).measurable
  have hsub : {X : Fin n → EuclideanSpace ℝ (Fin d) | P (rggGraph d n r X)} =
      ⋃ G : {G : _root_.SimpleGraph (Fin n) // P G},
        {X : Fin n → EuclideanSpace ℝ (Fin d) | rggGraph d n r X = G.1} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
    exact ⟨fun hP ↦ ⟨rggGraph d n r X, hP, rfl⟩, fun ⟨G, hG, hEq⟩ ↦ hEq ▸ hG⟩
  rw [hsub]
  exact MeasurableSet.iUnion fun G ↦ hgraph_meas G.1

/-- Explicit witness version of asymptotic optimality: for every `d ≥ 1` and `α ∈ (0, 1 / 2)`,
there exists `c > 0` such that the unbalanced complete bipartite graph
`unbalancedCompleteBipartite n ⌈α * n⌉₊` eventually has minimum degree at least `α * n`, while its
union with `G^d(n, (c / n)^{1/d})` is asymptotically almost surely not Hamiltonian. -/
theorem unbalancedCompleteBipartite_nonHamiltonian_aas {d : ℕ} (hd : 1 ≤ d)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∃ c > 0,
      (∀ᶠ n : ℕ in Filter.atTop,
        ∀ v : Fin n, α * (n : ℝ) ≤ ((unbalancedCompleteBipartite n ⌈α * (n : ℝ)⌉₊).degree v : ℝ)) ∧
      Filter.Tendsto (fun n : ℕ ↦
        let r : ℝ := (c / (n : ℝ)) ^ ((1 : ℝ) / d)
        (rggSampleMeasure d n).real
          {X | ¬ (unbalancedCompleteBipartite n ⌈α * (n : ℝ)⌉₊ ⊔ rggGraph d n r X).IsHamiltonian})
        Filter.atTop (𝓝 1) := by
  let ε : ℝ := (1 - 2 * α) / 4
  have hε0 : 0 < ε := by dsimp [ε]; linarith
  have h1mε_pos : 0 < 1 - ε := by dsimp [ε]; linarith
  have h1mε_lt1 : 1 - ε < 1 := by dsimp [ε]; linarith
  let c : ℝ := -Real.log (1 - ε) / (2 * unitBallVolume d)
  have hVd : 0 < unitBallVolume d := unitBallVolume_pos d
  have hneg_log_pos : 0 < -Real.log (1 - ε) := neg_pos.mpr (Real.log_neg h1mε_pos h1mε_lt1)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc_pos, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge (2 / (1 - 2 * α))
    filter_upwards [Filter.eventually_ge_atTop N] with n hn v
    have h2_le : 2 ≤ (n : ℝ) * (1 - 2 * α) :=
      (div_le_iff₀ (by linarith)).mp (hN.trans (by exact_mod_cast hn))
    have hceil_lt := Nat.ceil_lt_add_one (mul_nonneg hα0.le (Nat.cast_nonneg n))
    have h2a_le : 2 * ⌈α * (n : ℝ)⌉₊ ≤ n := Nat.lt_succ_iff.mp (by
      exact_mod_cast (by push_cast; linarith : ((2 * ⌈α * (n : ℝ)⌉₊ : ℕ) : ℝ) < (n : ℝ) + 1))
    exact (Nat.le_ceil _).trans (by
      exact_mod_cast le_degree_unbalancedCompleteBipartite h2a_le v)
  · have hrate_pos : 0 < ε ^ 2 / (2 * isolatedLipConst d ^ 2) := by
      have := isolatedLipConst_pos d; positivity
    have hexp_zero : Filter.Tendsto
        (fun n : ℕ ↦ Real.exp (-(ε ^ 2 * (n : ℝ)) / (2 * isolatedLipConst d ^ 2)))
        Filter.atTop (𝓝 0) := by
      have hbot := Filter.tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hrate_pos)
      exact (Real.tendsto_exp_atBot.comp hbot).congr fun n ↦
        congrArg Real.exp (by dsimp only [Function.comp_apply]; ring)
    have hlow : Filter.Tendsto
        (fun n : ℕ ↦ 1 - Real.exp (-(ε ^ 2 * (n : ℝ)) / (2 * isolatedLipConst d ^ 2)))
        Filter.atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hexp_zero
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge (-Real.log (1 - ε))
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge (3 / (1 / 2 - α))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (max (max N₁ N₂) 2)] with n hn
      have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ 2).trans hn)
      have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ 2).trans hn)
      have hn_ge2 : 2 ≤ n := (le_max_right _ 2).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_ne1 : n ≠ 1 := by omega
      let r : ℝ := (c / (n : ℝ)) ^ ((1 : ℝ) / d)
      have hr_eq : r =
          (-Real.log (1 - ε) / (2 * unitBallVolume d * (n : ℝ))) ^ ((1 : ℝ) / d) := by
        dsimp only [r, c]; rw [div_div]
      have hlog_le : -Real.log (1 - ε) ≤ (n : ℝ) := hN₁.trans (by exact_mod_cast hn1)
      have htail := measureReal_isolatedCount_le_of_log_radius hd (by omega) h1mε_pos h1mε_lt1
        hlog_le (mul_nonneg hε0.le hn_pos.le) (by linarith : (1 - 2 * ε) * (n : ℝ) ≤ _)
      dsimp only at htail
      rw [← hr_eq] at htail
      have htail_eq :
          Real.exp (-((ε * (n : ℝ)) ^ 2) / (2 * isolatedLipConst d ^ 2 * (n : ℝ))) =
            Real.exp (-(ε ^ 2 * (n : ℝ)) / (2 * isolatedLipConst d ^ 2)) := by
        congr 1; field_simp [hn_pos.ne', (isolatedLipConst_pos d).ne']
      rw [htail_eq] at htail
      have h3_le : 3 ≤ (n : ℝ) * (1 / 2 - α) :=
        (div_le_iff₀ (by linarith)).mp (hN₂.trans (by exact_mod_cast hn2))
      have hceil_lt : (⌈α * (n : ℝ)⌉₊ : ℝ) < α * (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hα0.le hn_pos.le)
      have h2a_lt : (2 * ⌈α * (n : ℝ)⌉₊ : ℝ) < (1 - 2 * ε) * (n : ℝ) := by
        have h1m2e : 1 - 2 * ε = 1 / 2 + α := by dsimp [ε]; ring
        rw [h1m2e]; linarith
      have hgood_sub : {X : Fin n → EuclideanSpace ℝ (Fin d) |
          (1 - 2 * ε) * (n : ℝ) < isolatedCount d n r X} ⊆
          {X | ¬ (unbalancedCompleteBipartite n ⌈α * (n : ℝ)⌉₊ ⊔ rggGraph d n r X).IsHamiltonian} :=
        fun X hX ↦ not_isHamiltonian_of_two_mul_lt_isolatedCount hn_ne1 r X (h2a_lt.trans hX)
      have hbad_meas : MeasurableSet
          {X : Fin n → EuclideanSpace ℝ (Fin d) |
            isolatedCount d n r X ≤ (1 - 2 * ε) * (n : ℝ)} :=
        measurableSet_le (measurable_isolatedCount d n r) measurable_const
      have hcompl := probReal_compl_eq_one_sub (μ := rggSampleMeasure d n) hbad_meas
      have hcompl_eq : ({X : Fin n → EuclideanSpace ℝ (Fin d) |
          isolatedCount d n r X ≤ (1 - 2 * ε) * (n : ℝ)})ᶜ =
          {X | (1 - 2 * ε) * (n : ℝ) < isolatedCount d n r X} := by
        ext X; simp [not_le]
      rw [hcompl_eq] at hcompl
      exact (by linarith : 1 - Real.exp (-(ε ^ 2 * (n : ℝ)) / (2 * isolatedLipConst d ^ 2)) ≤
        (rggSampleMeasure d n).real {X | (1 - 2 * ε) * (n : ℝ) < isolatedCount d n r X}).trans
        (measureReal_mono hgood_sub)
    · exact Filter.Eventually.of_forall fun _ ↦ measureReal_le_one

/-- **Asymptotic optimality of the linear-radius Hamiltonicity threshold**: for every integer
`d ≥ 1` and every constant `α ∈ (0, 1 / 2)`, there exist `c₀ > 0` and a sequence of
`n`-vertex graphs `H n` eventually having minimum degree at least `α * n` such that for every
`0 ≤ c ≤ c₀`, `H n ∪ G^d(n, (c / n)^{1/d})` is asymptotically almost surely not Hamiltonian. -/
theorem exists_nonHamiltonian_aas_of_small_radius {d : ℕ} (hd : 1 ≤ d)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∃ c₀ > 0, ∃ H : ∀ n : ℕ, _root_.SimpleGraph (Fin n),
      (∀ᶠ n : ℕ in Filter.atTop,
        ∀ v : Fin n, α * (n : ℝ) ≤ (((H n).neighborSet v).ncard : ℝ)) ∧
      ∀ c : ℝ, 0 ≤ c → c ≤ c₀ →
        Filter.Tendsto (fun n : ℕ ↦
          let r : ℝ := (c / (n : ℝ)) ^ ((1 : ℝ) / d)
          (rggSampleMeasure d n).real {X | ¬ ((H n) ⊔ rggGraph d n r X).IsHamiltonian})
          Filter.atTop (𝓝 1) := by
  obtain ⟨c₀, hc₀, hdeg, htend⟩ := unbalancedCompleteBipartite_nonHamiltonian_aas hd hα0 hα1
  refine ⟨c₀, hc₀, fun n ↦ unbalancedCompleteBipartite n ⌈α * (n : ℝ)⌉₊, ?_, ?_⟩
  · filter_upwards [hdeg] with n hn v
    simpa only [_root_.SimpleGraph.ncard_neighborSet] using hn v
  · intro c hc0 hcc₀
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend tendsto_const_nhds ?_
      (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)
    filter_upwards [Filter.eventually_ge_atTop 1] with n _
    refine measureReal_mono fun X hnot hHam ↦ hnot (hHam.mono ?_)
    refine sup_le le_sup_left (le_sup_of_le_right (rggGraph_mono X ?_))
    exact Real.rpow_le_rpow (div_nonneg hc0 (Nat.cast_nonneg n))
      (div_le_div_of_nonneg_right hcc₀ (Nat.cast_nonneg n)) (by positivity)

end AsymptoticOptimality

/-! ### 4. Open Conjecture for Sublinear Minimum Degree -/

section OpenConjecture

/-- Open conjecture on Hamiltonicity of graphs perturbed by a random geometric graph with
sublinear minimum-degree parameter `α(n) ∈ (0, 1 / 2)`: for every dimension `d ≥ 1`, there exists
`C > 0` such that for any `α(n) ∈ (0, 1 / 2)` and any sequence of `n`-vertex graphs `H n` with
minimum degree eventually at least `α(n) * n`, asymptotically almost surely
`H n ∪ G^d(n, (-C * log (α(n)) / n)^{1/d})` is Hamiltonian. -/
def SparsePerturbationConjecture : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, 0 < C ∧
    ∀ α : ℕ → ℝ, (∀ᶠ n in Filter.atTop, 0 < α n ∧ α n < 1 / 2) →
      ∀ H : ∀ n : ℕ, _root_.SimpleGraph (Fin n),
        (∀ᶠ n in Filter.atTop,
          ∀ v : Fin n, α n * (n : ℝ) ≤ (((H n).neighborSet v).ncard : ℝ)) →
        Filter.Tendsto (fun n : ℕ ↦
          let r : ℝ := (-C * Real.log (α n) / (n : ℝ)) ^ ((1 : ℝ) / d)
          (rggSampleMeasure d n).real {X | ((H n) ⊔ rggGraph d n r X).IsHamiltonian})
          Filter.atTop (𝓝 1)

/-- Unfolding equivalence for `SparsePerturbationConjecture`. -/
@[simp, grind =]
theorem sparsePerturbationConjecture_iff :
    SparsePerturbationConjecture ↔
      ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, 0 < C ∧
        ∀ α : ℕ → ℝ, (∀ᶠ n in Filter.atTop, 0 < α n ∧ α n < 1 / 2) →
          ∀ H : ∀ n : ℕ, _root_.SimpleGraph (Fin n),
            (∀ᶠ n in Filter.atTop,
              ∀ v : Fin n, α n * (n : ℝ) ≤ (((H n).neighborSet v).ncard : ℝ)) →
            Filter.Tendsto (fun n : ℕ ↦
              let r : ℝ := (-C * Real.log (α n) / (n : ℝ)) ^ ((1 : ℝ) / d)
              (rggSampleMeasure d n).real {X | ((H n) ⊔ rggGraph d n r X).IsHamiltonian})
              Filter.atTop (𝓝 1) := by
  rfl

end OpenConjecture

end Papers.arxiv_2102_02321
