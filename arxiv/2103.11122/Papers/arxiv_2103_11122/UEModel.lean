module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Yang, Shi Jin, Chao-Kai Wen, Jiajia
   Guo, Michail Matthaiou, Bo Gao, "Model-based Learning Network for 3-D Localization in mmWave
   Communications", arXiv:2103.11122 (v1), https://arxiv.org/abs/2103.11122. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.KMeans
public import Papers.arxiv_2103_11122.ChannelModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Measurement Selection and One-Stage Pseudo-Linear UE Localization Model

Formalization of Section III-A (Algorithm 1(a), measurement selection) and Section IV-A
(one-stage pseudo-linear UE localization model and WLS estimator) from
`paper.tex` (`arXiv:2103.11122v1`).

## Main declarations

* `roughUePos`, `roughUePos_eq_add_clockBias`, `norm_roughUePos_sub`:
  rough UE position estimate (`a1`) and clock-bias error on per-path tuple `PathMeas`.
* `ueRange_lt_scattererRange_of_not_nonneg_smul`, `los_delay_lt_nlos_delay`,
  `minDelayPathIdx`: strict LOS/NLOS delay separation for non-collinear scatterers.
* `losClassAssign`, `isClusterPartition_losClassAssign`, `partitionWCSS_losLloydStep_le`,
  `selectedLosIdx`, `remainingScattererPaths`, `disjoint_selectedLos_remaining`:
  2-class K-means LOS/NLOS clustering, Lloyd descent optimality, distance ranking, and
  disjoint measurement partitioning (`𝕄_a` vs `𝕄_{r,n}`).
* `ue_pseudolinear_tdoa_aux`, `hasDerivAt_ue_pseudolinear_tdoa_aux`,
  `ue_pseudolinear_fdoa_aux`, `ue_pseudolinear_tdoa`, `ue_pseudolinear_fdoa`,
  `ue_aoa_orth`: pseudo-linear TDOA/FDOA/AOA equations `(8)`, `(11)`, `(12)`, `(16)`, `(17)`.
* `ueMeasVec`, `ueTrueMeasVec`, `ueRhsVec`, `ueDesignMat`, `ueExactLinearSystem`,
  `ueErrorVec`, `ueWlsStep`, `ueWlsStep_exact`: canonical `(4N - 2)`-row matrix system `(191)`,
  error vector `(20)`, and exact noiseless WLS recovery `(21)`.

## Source correspondence

From `paper.tex` (`arXiv:2103.11122v1`):

* Section III-A (`\label{da}`, `paper.tex:350-373`) and Algorithm 1(a) (`paper.tex:709-721`).
* Section IV-A (`\label{ps}`, `paper.tex:405-540`) and Algorithm 1(b) (`paper.tex:723-733`).
-/

public section

open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2103_11122

/-! ### 1. Rough UE Position and Minimum-Delay LOS Selection (`paper.tex:350-366`) -/

/-- Rough UE position estimate `\hat{u}_n = b_n + v_c τ a(φ, θ)` from a single path
(`paper.tex:361`, eq. `a1`). -/
noncomputable def roughUePos (b : EuclideanSpace ℝ (Fin 3)) (v_c : ℝ) (m : PathMeas) :
    EuclideanSpace ℝ (Fin 3) :=
  b + (v_c * m.τ) • unitDir m.φ m.θ

lemma roughUePos_def (b : EuclideanSpace ℝ (Fin 3)) (v_c : ℝ) (m : PathMeas) :
    roughUePos b v_c m = b + (v_c * m.τ) • unitDir m.φ m.θ := by rfl

/-- Exact decomposition of `roughUePos` into true position `u` plus clock-bias offset
`(v_c * ω) • unitDir m.φ m.θ` (`paper.tex:361, 272`). -/
theorem roughUePos_eq_add_clockBias {u b : EuclideanSpace ℝ (Fin 3)} {v_c ω : ℝ}
    {m : PathMeas} (hτ : v_c * (m.τ - ω) = ‖u - b‖)
    (hdir : u - b = ‖u - b‖ • unitDir m.φ m.θ) :
    roughUePos b v_c m = u + (v_c * ω) • unitDir m.φ m.θ := by
  have hv : v_c * m.τ = ‖u - b‖ + v_c * ω := by linarith
  rw [roughUePos_def, hv, add_smul, ← hdir]; abel

/-- Norm of the rough UE position error equals `|v_c * ω|`. -/
theorem norm_roughUePos_sub {u b : EuclideanSpace ℝ (Fin 3)} {v_c ω : ℝ} {m : PathMeas}
    (hτ : v_c * (m.τ - ω) = ‖u - b‖) (hdir : u - b = ‖u - b‖ • unitDir m.φ m.θ) :
    ‖roughUePos b v_c m - u‖ = |v_c * ω| := by
  rw [roughUePos_eq_add_clockBias hτ hdir, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, norm_unitDir, mul_one]

/-- With zero clock bias (`ω = 0`), `roughUePos` recovers `u` exactly. -/
theorem roughUePos_eq_of_clockBias_zero {u b : EuclideanSpace ℝ (Fin 3)} {v_c : ℝ}
    {m : PathMeas} (hτ : v_c * m.τ = ‖u - b‖)
    (hdir : u - b = ‖u - b‖ • unitDir m.φ m.θ) :
    roughUePos b v_c m = u := by
  have hτ0 : v_c * (m.τ - 0) = ‖u - b‖ := by simpa using hτ
  simpa using roughUePos_eq_add_clockBias hτ0 hdir

/-- Strict triangle inequality: whenever `s ≠ b` and `s` does not lie on the closed ray
from `b` through `u` (`¬ ∃ t ≥ 0, u - s = t • (s - b)`), the LOS range is strictly shorter
than the single-bounce scatterer path length. -/
theorem ueRange_lt_scattererRange_of_not_nonneg_smul
    {u s b : EuclideanSpace ℝ (Fin 3)} (hsb : s ≠ b)
    (hnc : ¬ ∃ t : ℝ, 0 ≤ t ∧ u - s = t • (s - b)) :
    ueRange u b < scattererRange u s b := by
  let x : EuclideanSpace ℝ (Fin 3) := u - s
  let y : EuclideanSpace ℝ (Fin 3) := s - b
  have hy_ne : y ≠ 0 := sub_ne_zero.mpr hsb
  have hx_ne : x ≠ 0 := fun hx0 => hnc ⟨0, le_rfl, by simpa [x] using hx0⟩
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hcs_sq : 0 ≤ ‖‖y‖ • x - ‖x‖ • y‖ ^ 2 := sq_nonneg _
  have hcs_id : ‖‖y‖ • x - ‖x‖ • y‖ ^ 2 = 2 * ‖x‖ * ‖y‖ * (‖x‖ * ‖y‖ - ⟪x, y⟫) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm y x, conj_trivial]; ring
  have hcs_le : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := by nlinarith [mul_pos hx_pos hy_pos]
  have hcs_lt : ⟪x, y⟫ < ‖x‖ * ‖y‖ := by
    refine lt_of_le_of_ne hcs_le fun heq => ?_
    have hnorm0 : ‖‖y‖ • x - ‖x‖ • y‖ = 0 := sq_eq_zero_iff.mp (by rw [hcs_id, heq]; ring)
    have hvec : ‖y‖ • x = ‖x‖ • y := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hsol : x = (‖x‖ / ‖y‖) • y := calc
      x = ‖y‖⁻¹ • (‖y‖ • x) := by rw [← mul_smul, inv_mul_cancel₀ hy_pos.ne', one_smul]
      _ = (‖x‖ / ‖y‖) • y := by rw [hvec, ← mul_smul, div_eq_inv_mul, mul_comm]
    exact hnc ⟨‖x‖ / ‖y‖, div_nonneg hx_pos.le hy_pos.le, hsol⟩
  have h1 : ‖u - b‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := by
    have hadd : u - b = x + y := by simp [x, y]
    rw [hadd, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm y x]; ring
  rw [ueRange_def, scattererRange_def]
  nlinarith [norm_nonneg (u - b), norm_nonneg x, norm_nonneg y]

/-- Minimum-delay separation (Algorithm 1(a) step 1, `paper.tex:357, 713`): for `v_c > 0`
and any non-collinear single-bounce scatterer `s`, the LOS delay `τ₀` is strictly smaller
than the NLOS scatterer delay `τ_l`. -/
theorem los_delay_lt_nlos_delay {u s b : EuclideanSpace ℝ (Fin 3)} {v_c τ₀ τ_l ω : ℝ}
    (hvc : 0 < v_c) (hsb : s ≠ b) (hnc : ¬ ∃ t : ℝ, 0 ≤ t ∧ u - s = t • (s - b))
    (hτ₀ : v_c * (τ₀ - ω) = ueRange u b) (hτ_l : v_c * (τ_l - ω) = scattererRange u s b) :
    τ₀ < τ_l := by
  have hlt := ueRange_lt_scattererRange_of_not_nonneg_smul hsb hnc
  rw [← hτ₀, ← hτ_l] at hlt; nlinarith

/-- Minimum-delay path index `m_n^*` selected at an RRH with `M > 0` paths
(`paper.tex:357, 713`). -/
noncomputable def minDelayPathIdx {M : ℕ} (hM : 0 < M) (paths : Fin M → PathMeas) : Fin M :=
  Classical.choose ((Finset.univ : Finset (Fin M)).exists_min_image
    (fun m => (paths m).τ) ⟨⟨0, hM⟩, Finset.mem_univ _⟩)

/-- The chosen path `minDelayPathIdx hM paths` achieves the minimum delay among all paths. -/
theorem minDelayPathIdx_le {M : ℕ} (hM : 0 < M) (paths : Fin M → PathMeas) (m : Fin M) :
    (paths (minDelayPathIdx hM paths)).τ ≤ (paths m).τ :=
  (Classical.choose_spec ((Finset.univ : Finset (Fin M)).exists_min_image
    (fun k => (paths k).τ) ⟨⟨0, hM⟩, Finset.mem_univ _⟩)).2 m (Finset.mem_univ m)

/-- If `m₀` has strictly smaller delay than every other path, `minDelayPathIdx` selects `m₀`. -/
theorem minDelayPathIdx_eq_of_lt {M : ℕ} (hM : 0 < M) (paths : Fin M → PathMeas)
    {m₀ : Fin M} (hlt : ∀ m : Fin M, m ≠ m₀ → (paths m₀).τ < (paths m).τ) :
    minDelayPathIdx hM paths = m₀ := by
  by_contra hne; exact absurd (minDelayPathIdx_le hM paths m₀) (not_le_of_gt (hlt _ hne))

/-! ### 2. K-Means 2-Class Clustering and Disjoint Partition (`paper.tex:367-370, 714-720`) -/

/-- Two-class Voronoi assignment classifying RRH `n` into LOS (`true`) when
`‖uHat n - cLOS‖ ≤ ‖uHat n - cNLOS‖`, and NLOS (`false`) otherwise (`paper.tex:367, 714`). -/
noncomputable def losClassAssign {N : ℕ} (uHat : Fin N → EuclideanSpace ℝ (Fin 3))
    (cLOS cNLOS : EuclideanSpace ℝ (Fin 3)) (n : Fin N) : Bool :=
  @decide (‖uHat n - cLOS‖ ≤ ‖uHat n - cNLOS‖) (Classical.propDecidable _)

lemma losClassAssign_def {N : ℕ} (uHat : Fin N → EuclideanSpace ℝ (Fin 3))
    (cLOS cNLOS : EuclideanSpace ℝ (Fin 3)) :
    losClassAssign uHat cLOS cNLOS =
      fun n => @decide (‖uHat n - cLOS‖ ≤ ‖uHat n - cNLOS‖) (Classical.propDecidable _) := by
  rfl

@[simp] lemma losClassAssign_eq_true_iff {N : ℕ} (uHat : Fin N → EuclideanSpace ℝ (Fin 3))
    (cLOS cNLOS : EuclideanSpace ℝ (Fin 3)) (n : Fin N) :
    losClassAssign uHat cLOS cNLOS n = true ↔ ‖uHat n - cLOS‖ ≤ ‖uHat n - cNLOS‖ := by
  classical
  simp [losClassAssign]

@[simp] lemma losClassAssign_eq_false_iff {N : ℕ} (uHat : Fin N → EuclideanSpace ℝ (Fin 3))
    (cLOS cNLOS : EuclideanSpace ℝ (Fin 3)) (n : Fin N) :
    losClassAssign uHat cLOS cNLOS n = false ↔ ‖uHat n - cNLOS‖ < ‖uHat n - cLOS‖ := by
  classical
  simp [losClassAssign]

/-- The Voronoi clusters induced by `losClassAssign` form a 2-class `IsClusterPartition`
of `Finset.univ : Finset (Fin N)` over `{true, false}`. -/
theorem isClusterPartition_losClassAssign {N : ℕ}
    (uHat : Fin N → EuclideanSpace ℝ (Fin 3)) (cLOS cNLOS : EuclideanSpace ℝ (Fin 3)) :
    ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin N))
      ({true, false} : Finset Bool)
      (ProbabilityTheory.voronoiCluster Finset.univ (losClassAssign uHat cLOS cNLOS)) :=
  ProbabilityTheory.isClusterPartition_voronoiCluster fun n _ => by
    cases losClassAssign uHat cLOS cNLOS n <;> simp

private lemma losVoronoi_le {N : ℕ} (uHat : Fin N → EuclideanSpace ℝ (Fin 3))
    (cLOS cNLOS : EuclideanSpace ℝ (Fin 3)) (n : Fin N) (b : Bool) :
    ‖uHat n - cond (losClassAssign uHat cLOS cNLOS n) cLOS cNLOS‖ ≤
      ‖uHat n - cond b cLOS cNLOS‖ := by
  cases h : losClassAssign uHat cLOS cNLOS n <;> cases b <;>
    simp_all [losClassAssign_eq_false_iff, losClassAssign_eq_true_iff, le_of_lt]

/-- Lloyd one-step WCSS descent for the 2-class LOS/NLOS K-means clustering in Algorithm 1(a)
(`paper.tex:367, 714`): reassigning each rough estimate `uHat n` to its closer center among
`cLOS, cNLOS` and updating the two centers to cluster centroids cannot increase WCSS. -/
theorem partitionWCSS_losLloydStep_le {N : ℕ} {K : Bool → Finset (Fin N)}
    (hK : ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin N))
      ({true, false} : Finset Bool) K)
    (uHat : Fin N → EuclideanSpace ℝ (Fin 3)) (cLOS cNLOS : EuclideanSpace ℝ (Fin 3)) :
    ProbabilityTheory.partitionWCSS ({true, false} : Finset Bool)
      (ProbabilityTheory.voronoiCluster Finset.univ (losClassAssign uHat cLOS cNLOS)) uHat
      (fun b => (ProbabilityTheory.voronoiCluster Finset.univ
        (losClassAssign uHat cLOS cNLOS) b).centroid ℝ uHat) ≤
    ProbabilityTheory.partitionWCSS ({true, false} : Finset Bool) K uHat
      (fun b => cond b cLOS cNLOS) :=
  ProbabilityTheory.partitionWCSS_lloydStep_le hK
    (fun n _ => by cases losClassAssign uHat cLOS cNLOS n <;> simp)
    uHat (fun b => cond b cLOS cNLOS) (fun n _ b _ => losVoronoi_le uHat cLOS cNLOS n b)

/-- Distance `d_n = ‖c_LOS - \hat{u}_n‖` from the LOS cluster center (`paper.tex:716`). -/
noncomputable def losClusterDist (cLOS uHat : EuclideanSpace ℝ (Fin 3)) : ℝ := ‖cLOS - uHat‖

lemma losClusterDist_def (cLOS uHat : EuclideanSpace ℝ (Fin 3)) :
    losClusterDist cLOS uHat = ‖cLOS - uHat‖ := by rfl

lemma losClusterDist_nonneg (cLOS uHat : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ losClusterDist cLOS uHat := norm_nonneg _

lemma losClusterDist_symm (cLOS uHat : EuclideanSpace ℝ (Fin 3)) :
    losClusterDist cLOS uHat = ‖uHat - cLOS‖ := norm_sub_rev cLOS uHat

private noncomputable def sortedLosList {N : ℕ} (d : Fin N → ℝ) : List (Fin N) :=
  (List.finRange N).mergeSort (fun i j => @decide (d i ≤ d j) (Classical.propDecidable _))

private lemma sortedLosList_perm {N : ℕ} (d : Fin N → ℝ) :
    (sortedLosList d).Perm (List.finRange N) := List.mergeSort_perm _ _

private lemma sortedLosList_pairwise {N : ℕ} (d : Fin N → ℝ) :
    (sortedLosList d).Pairwise (fun i j => d i ≤ d j) := by
  classical
  have h := List.pairwise_mergeSort
    (le := fun i j => @decide (d i ≤ d j) (Classical.propDecidable _))
    (fun _ _ _ => by simp only [decide_eq_true_eq]; exact le_trans)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (d a) (d b))
    (List.finRange N)
  rw [sortedLosList]; simpa only [decide_eq_true_eq] using h

/-- Selected `N_a` RRH indices obtained by sorting `d_n` ascending and taking the first `N_a`
entries (`paper.tex:717-719`). -/
noncomputable def selectedLosIdx {N : ℕ} (d : Fin N → ℝ) (N_a : ℕ) : Finset (Fin N) :=
  ((sortedLosList d).take N_a).toFinset

lemma selectedLosIdx_def {N : ℕ} (d : Fin N → ℝ) (N_a : ℕ) :
    selectedLosIdx d N_a = (((List.finRange N).mergeSort
      (fun i j => @decide (d i ≤ d j) (Classical.propDecidable _))).take N_a).toFinset := by
  rfl

/-- Cardinality of `selectedLosIdx d N_a` equals `min N_a N`. -/
theorem card_selectedLosIdx {N : ℕ} (d : Fin N → ℝ) (N_a : ℕ) :
    (selectedLosIdx d N_a).card = min N_a N := by
  have hperm := sortedLosList_perm d
  have hnodup : ((sortedLosList d).take N_a).Nodup :=
    (hperm.nodup_iff.mpr (List.nodup_finRange N)).take
  rw [selectedLosIdx, List.toFinset_card_of_nodup hnodup, List.length_take, hperm.length_eq,
    List.length_finRange]

/-- When `N_a ≤ N`, `selectedLosIdx d N_a` contains exactly `N_a` RRH indices. -/
theorem card_selectedLosIdx_of_le {N N_a : ℕ} (d : Fin N → ℝ) (h : N_a ≤ N) :
    (selectedLosIdx d N_a).card = N_a := by rw [card_selectedLosIdx, min_eq_left h]

/-- Order-threshold property: every selected RRH index `i ∈ selectedLosIdx d N_a` satisfies
`d i ≤ d j` for every unselected RRH index `j ∉ selectedLosIdx d N_a`. -/
theorem selectedLosIdx_antitone_boundary {N : ℕ} (d : Fin N → ℝ) (N_a : ℕ)
    {i j : Fin N} (hi : i ∈ selectedLosIdx d N_a) (hj : j ∉ selectedLosIdx d N_a) :
    d i ≤ d j := by
  have hpair := sortedLosList_pairwise d
  rw [← List.take_append_drop N_a (sortedLosList d), List.pairwise_append] at hpair
  have hj_mem : j ∈ sortedLosList d := (sortedLosList_perm d).mem_iff.mpr (List.mem_finRange j)
  rw [← List.take_append_drop N_a (sortedLosList d), List.mem_append] at hj_mem
  exact hpair.2.2 i (List.mem_toFinset.mp hi) j
    (hj_mem.resolve_left fun h => hj (List.mem_toFinset.mpr h))

/-- All measurements `𝕄_n` at RRH `n`, embedded into `Σ k : Fin N, Fin (M k)`. -/
def rrhMeasSet {N : ℕ} (M : Fin N → ℕ) (n : Fin N) : Finset (Σ k : Fin N, Fin (M k)) :=
  Finset.univ.map ⟨fun m => ⟨n, m⟩, fun _ _ h => by cases h; rfl⟩

/-- Selected LOS measurement set `𝕄_a = {(n, m_n^*) | n ∈ S_a}` (`paper.tex:369, 719`). -/
def selectedLosPaths {N : ℕ} (M : Fin N → ℕ) (S_a : Finset (Fin N))
    (mStar : (n : Fin N) → Fin (M n)) : Finset (Σ k : Fin N, Fin (M k)) :=
  S_a.map ⟨fun n => ⟨n, mStar n⟩, fun _ _ h => by cases h; rfl⟩

/-- Remaining scatterer measurement set `𝕄_{r,n}` at RRH `n` (`paper.tex:370, 720`). -/
def remainingScattererPaths {N : ℕ} (M : Fin N → ℕ) (S_a : Finset (Fin N))
    (mStar : (n : Fin N) → Fin (M n)) (n : Fin N) : Finset (Σ k : Fin N, Fin (M k)) :=
  (Finset.univ.filter fun m : Fin (M n) => ¬ (n ∈ S_a ∧ m = mStar n)).map
    ⟨fun m => ⟨n, m⟩, fun _ _ h => by cases h; rfl⟩

lemma mem_rrhMeasSet_iff {N : ℕ} (M : Fin N → ℕ) (n : Fin N) (p : Σ k : Fin N, Fin (M k)) :
    p ∈ rrhMeasSet M n ↔ p.1 = n := by
  rcases p with ⟨k, m⟩; simp only [rrhMeasSet, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hm'⟩ => by cases hm'; rfl, fun h => by subst h; exact ⟨m, rfl⟩⟩

lemma mem_selectedLosPaths_iff {N : ℕ} (M : Fin N → ℕ) (S_a : Finset (Fin N))
    (mStar : (n : Fin N) → Fin (M n)) (p : Σ k : Fin N, Fin (M k)) :
    p ∈ selectedLosPaths M S_a mStar ↔ p.1 ∈ S_a ∧ p.2 = mStar p.1 := by
  rcases p with ⟨k, m⟩; simp only [selectedLosPaths, Finset.mem_map]
  exact ⟨fun ⟨_, hn, hnm⟩ => by cases hnm; exact ⟨hn, rfl⟩,
    fun ⟨hk, hm⟩ => by subst hm; exact ⟨k, hk, rfl⟩⟩

lemma mem_remainingScattererPaths_iff {N : ℕ} (M : Fin N → ℕ) (S_a : Finset (Fin N))
    (mStar : (n : Fin N) → Fin (M n)) (n : Fin N) (p : Σ k : Fin N, Fin (M k)) :
    p ∈ remainingScattererPaths M S_a mStar n ↔
      p.1 = n ∧ p ∉ selectedLosPaths M S_a mStar := by
  rcases p with ⟨k, m⟩; rw [mem_selectedLosPaths_iff]
  simp only [remainingScattererPaths, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact ⟨fun ⟨_, hm', hmm'⟩ => by cases hmm'; exact ⟨rfl, hm'⟩,
    fun ⟨hk, hnot⟩ => by subst hk; exact ⟨m, hnot, rfl⟩⟩

/-- Disjointness of `𝕄_{r,n}` and `𝕄_a` (`𝕄_{r,n} ∩ 𝕄_a = ∅`, `paper.tex:370`). -/
theorem disjoint_selectedLos_remaining {N : ℕ} (M : Fin N → ℕ) (S_a : Finset (Fin N))
    (mStar : (n : Fin N) → Fin (M n)) (n : Fin N) :
    Disjoint (remainingScattererPaths M S_a mStar n) (selectedLosPaths M S_a mStar) := by
  rw [Finset.disjoint_left]; intro p hp
  exact ((mem_remainingScattererPaths_iff M S_a mStar n p).mp hp).2

/-- Every measurement of RRH `n` lies in either `𝕄_a` or `𝕄_{r,n}` (`paper.tex:369-370`). -/
theorem mem_selectedLos_or_remaining_of_mem_rrh {N : ℕ} (M : Fin N → ℕ)
    (S_a : Finset (Fin N)) (mStar : (n : Fin N) → Fin (M n)) (n : Fin N)
    {p : Σ k : Fin N, Fin (M k)} (hp : p ∈ rrhMeasSet M n) :
    p ∈ selectedLosPaths M S_a mStar ∨ p ∈ remainingScattererPaths M S_a mStar n := by
  by_cases h : p ∈ selectedLosPaths M S_a mStar
  · exact Or.inl h
  · exact Or.inr ((mem_remainingScattererPaths_iff M S_a mStar n p).mpr
      ⟨(mem_rrhMeasSet_iff M n p).mp hp, h⟩)

/-- Exact cardinality `|𝕄_a| = |S_a|` (`= N_a` when `S_a = selectedLosIdx d N_a`). -/
theorem card_selectedLosPaths {N : ℕ} (M : Fin N → ℕ) (S_a : Finset (Fin N))
    (mStar : (n : Fin N) → Fin (M n)) :
    (selectedLosPaths M S_a mStar).card = S_a.card := Finset.card_map _

/-- Exact cardinality of `𝕄_{r,n}` at RRH `n`. -/
theorem card_remainingScattererPaths {N : ℕ} (M : Fin N → ℕ) (S_a : Finset (Fin N))
    (mStar : (n : Fin N) → Fin (M n)) (n : Fin N) :
    (remainingScattererPaths M S_a mStar n).card = if n ∈ S_a then M n - 1 else M n := by
  rw [remainingScattererPaths, Finset.card_map]
  by_cases hn : n ∈ S_a
  · rw [ite_eq_left_iff.mpr (fun h => absurd hn h)]
    have hfilt : (Finset.univ.filter fun m : Fin (M n) => ¬ (n ∈ S_a ∧ m = mStar n)) =
        Finset.univ.erase (mStar n) := by ext m; simp [hn]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hn)]
    have hfilt : (Finset.univ.filter fun m : Fin (M n) => ¬ (n ∈ S_a ∧ m = mStar n)) =
        Finset.univ := by ext m; simp [hn]
    rw [hfilt, Finset.card_fin]

/-! ### 3. Section IV-A Pseudo-Linear TDOA/FDOA/AOA Equations (`paper.tex:434-484`) -/

/-- Pseudo-linear TDOA auxiliary identity (eq. `(8)`, `paper.tex:439`):
`r_{n1}^2 + 2 r_{n1} r_1 = ⟪b_n, b_n⟫ - ⟪b_1, b_1⟫ - 2 ⟪b_n - b_1, u⟫`. -/
theorem ue_pseudolinear_tdoa_aux (u bₙ b₁ : EuclideanSpace ℝ (Fin 3)) :
    ueTdoa u bₙ b₁ ^ 2 + 2 * ueTdoa u bₙ b₁ * ueRange u b₁ =
      ⟪bₙ, bₙ⟫ - ⟪b₁, b₁⟫ - 2 * ⟪bₙ - b₁, u⟫ := by
  have hdiff : ueTdoa u bₙ b₁ ^ 2 + 2 * ueTdoa u bₙ b₁ * ueRange u b₁ =
      ueRange u bₙ ^ 2 - ueRange u b₁ ^ 2 := by rw [ueTdoa_def]; ring
  rw [hdiff, ueRange_def, ueRange_def, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_left]
  simp only [real_inner_comm u]; ring

/-- Time-derivative verification of eq. `(8)` (`paper.tex:443`): differentiating both sides of
`ue_pseudolinear_tdoa_aux` along a differentiable trajectory `u` with `u t₀ ≠ bₙ` and
`u t₀ ≠ b₁` yields the LHS and RHS derivatives of eq. `(12)`. -/
theorem hasDerivAt_ue_pseudolinear_tdoa_aux {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    {uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}
    (hu : HasDerivAt u uDot t₀) (hn : u t₀ ≠ bₙ) (h1 : u t₀ ≠ b₁) :
    HasDerivAt
        (fun t => ueTdoa (u t) bₙ b₁ ^ 2 + 2 * ueTdoa (u t) bₙ b₁ * ueRange (u t) b₁)
        (2 * (ueFdoa (u t₀) uDot bₙ b₁ * ueTdoa (u t₀) bₙ b₁ +
          ueFdoa (u t₀) uDot bₙ b₁ * ueRange (u t₀) b₁ +
          ueTdoa (u t₀) bₙ b₁ * ueRangeRate (u t₀) uDot b₁)) t₀ ∧
      HasDerivAt (fun t => ⟪bₙ, bₙ⟫ - ⟪b₁, b₁⟫ - 2 * ⟪bₙ - b₁, u t⟫)
        (2 * ⟪b₁ - bₙ, uDot⟫) t₀ := by
  have hrₙ := hasDerivAt_ueRange (b := bₙ) hu hn
  have hr₁ := hasDerivAt_ueRange (b := b₁) hu h1
  have hrₙ₁ : HasDerivAt (fun t => ueTdoa (u t) bₙ b₁) (ueFdoa (u t₀) uDot bₙ b₁) t₀ := by
    convert hrₙ.sub hr₁ using 1
    · funext t; exact ueTdoa_def (u t) bₙ b₁
    · exact ueFdoa_def (u t₀) uDot bₙ b₁
  refine ⟨?_, ?_⟩
  · refine ((hrₙ₁.pow 2).add ((hrₙ₁.const_mul 2).mul hr₁)).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]; ring
  · have hinn : HasDerivAt (fun t => ⟪bₙ - b₁, u t⟫) ⟪bₙ - b₁, uDot⟫ t₀ := by
      simpa only [Function.comp_def, innerSL_apply_apply] using
        (innerSL ℝ (bₙ - b₁)).hasFDerivAt.comp_hasDerivAt t₀ hu
    refine ((hasDerivAt_const t₀ (⟪bₙ, bₙ⟫ - ⟪b₁, b₁⟫)).sub (hinn.const_mul 2)).congr_deriv ?_
    rw [inner_sub_left, inner_sub_left]; ring

/-- Pseudo-linear FDOA auxiliary identity (eq. `(12)`, `paper.tex:446`), derived by
differentiating eq. `(8)` (`hasDerivAt_ue_pseudolinear_tdoa_aux`):
`rDot_{n1} r_{n1} + rDot_{n1} r_1 + r_{n1} rDot_1 = ⟪b_1 - b_n, uDot⟫`. -/
theorem ue_pseudolinear_fdoa_aux (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3))
    (hn : u ≠ bₙ) (h1 : u ≠ b₁) :
    ueFdoa u uDot bₙ b₁ * ueTdoa u bₙ b₁ + ueFdoa u uDot bₙ b₁ * ueRange u b₁ +
      ueTdoa u bₙ b₁ * ueRangeRate u uDot b₁ = ⟪b₁ - bₙ, uDot⟫ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => u + t • uDot
  have hγ : HasDerivAt γ uDot 0 := by
    have hadd := ((hasDerivAt_id (0 : ℝ)).smul_const uDot).const_add u
    rwa [one_smul] at hadd
  have hγ0 : γ 0 = u := by simp [γ]
  obtain ⟨hlhs, hrhs⟩ := hasDerivAt_ue_pseudolinear_tdoa_aux (bₙ := bₙ) (b₁ := b₁) hγ
    (by simpa [hγ0] using hn) (by simpa [hγ0] using h1)
  have heq_fn : (fun t => ueTdoa (γ t) bₙ b₁ ^ 2 + 2 * ueTdoa (γ t) bₙ b₁ * ueRange (γ t) b₁) =
      fun t => ⟪bₙ, bₙ⟫ - ⟪b₁, b₁⟫ - 2 * ⟪bₙ - b₁, γ t⟫ :=
    funext fun t => ue_pseudolinear_tdoa_aux (γ t) bₙ b₁
  rw [heq_fn] at hlhs; have huniq := hlhs.unique hrhs; rw [hγ0] at huniq; linarith

private lemma range_eq_inner_diff {u b₁ : EuclideanSpace ℝ (Fin 3)} {φ₁ θ₁ : ℝ}
    (hdir₁ : u - b₁ = ueRange u b₁ • unitDir φ₁ θ₁) :
    ueRange u b₁ = ⟪unitDir φ₁ θ₁, u⟫ - ⟪unitDir φ₁ θ₁, b₁⟫ := by
  rw [← inner_sub_right, hdir₁, inner_smul_right, inner_unitDir_self, mul_one]

/-- Eliminating `r_1` via `u - b_1 = r_1 • a_1` yields the pseudo-linear TDOA equation
(eq. `(11)`, `paper.tex:466`). -/
theorem ue_pseudolinear_tdoa (u bₙ b₁ : EuclideanSpace ℝ (Fin 3)) (φ₁ θ₁ : ℝ)
    (hdir₁ : u - b₁ = ueRange u b₁ • unitDir φ₁ θ₁) :
    ueTdoa u bₙ b₁ ^ 2 - 2 * ueTdoa u bₙ b₁ * ⟪unitDir φ₁ θ₁, b₁⟫ - ⟪bₙ, bₙ⟫ + ⟪b₁, b₁⟫ =
      2 * ⟪(b₁ - bₙ) - ueTdoa u bₙ b₁ • unitDir φ₁ θ₁, u⟫ := by
  have h8 := ue_pseudolinear_tdoa_aux u bₙ b₁
  rw [range_eq_inner_diff hdir₁] at h8
  simp only [inner_sub_left, inner_smul_left, conj_trivial] at h8 ⊢; linarith

/-- Kinematic decomposition of `uDot` in the spherical frame `{a₁, c₁, d₁}` (`paper.tex:470`)
obtained by differentiating `u t - b = r t • unitDir (φ t) (θ t)`. -/
theorem ue_kinematic_velocity_decomp {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    {r φ θ : ℝ → ℝ} {uDot b : EuclideanSpace ℝ (Fin 3)} {rDot φDot θDot t₀ : ℝ}
    (hu : HasDerivAt u uDot t₀) (hr : HasDerivAt r rDot t₀)
    (hφ : HasDerivAt φ φDot t₀) (hθ : HasDerivAt θ θDot t₀)
    (hrel : ∀ t, u t - b = r t • unitDir (φ t) (θ t)) :
    uDot = rDot • unitDir (φ t₀) (θ t₀) +
      r t₀ • ((φDot * Real.cos (θ t₀)) • azOrthVec (φ t₀) +
        θDot • elOrthVec (φ t₀) (θ t₀)) := by
  have hcomp : HasDerivAt u
      (rDot • unitDir (φ t₀) (θ t₀) +
        r t₀ • ((φDot * Real.cos (θ t₀)) • azOrthVec (φ t₀) +
          θDot • elOrthVec (φ t₀) (θ t₀))) t₀ := by
    convert (hr.smul (hasDerivAt_unitDir hφ hθ)).const_add b using 1
    · funext t; simpa [add_sub_cancel] using congrArg (b + ·) (hrel t)
    · rw [add_comm]
  exact hu.unique hcomp

/-- Eliminating `r_1` and `rDot_1` via `u - b_1 = r_1 • a_1` yields the pseudo-linear FDOA
equation (eq. `(16)`, `paper.tex:474`). -/
theorem ue_pseudolinear_fdoa (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3)) (φ₁ θ₁ : ℝ)
    (hn : u ≠ bₙ) (h1 : u ≠ b₁) (hdir₁ : u - b₁ = ueRange u b₁ • unitDir φ₁ θ₁) :
    ueFdoa u uDot bₙ b₁ * ueTdoa u bₙ b₁ - ueFdoa u uDot bₙ b₁ * ⟪unitDir φ₁ θ₁, b₁⟫ =
      -(ueFdoa u uDot bₙ b₁) * ⟪unitDir φ₁ θ₁, u⟫ +
        ⟪(b₁ - bₙ) - ueTdoa u bₙ b₁ • unitDir φ₁ θ₁, uDot⟫ := by
  have hrDot₁ : ueRangeRate u uDot b₁ = ⟪unitDir φ₁ θ₁, uDot⟫ := by
    rw [ueRangeRate_def, hdir₁, inner_smul_right, real_inner_comm uDot,
      mul_div_cancel_left₀ _ (ueRange_pos h1).ne']
  have h12 := ue_pseudolinear_fdoa_aux u uDot bₙ b₁ hn h1
  rw [range_eq_inner_diff hdir₁, hrDot₁] at h12
  simp only [inner_sub_left, inner_smul_left, conj_trivial] at h12 ⊢; linarith

/-- Explicit derivation of eq. `(16)` (`paper.tex:474`) directly from the kinematic velocity
decomposition `uDot = rDot₁ • a₁ + r₁ • ((φDot₁ cos θ₁) • c₁ + θDot₁ • d₁)` (`paper.tex:470`)
and orthogonality `⟪a₁, aDot₁⟫ = 0`. -/
theorem ue_pseudolinear_fdoa_of_kinematic (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3))
    (φ₁ θ₁ φDot₁ θDot₁ : ℝ) (hn : u ≠ bₙ) (h1 : u ≠ b₁)
    (hdir₁ : u - b₁ = ueRange u b₁ • unitDir φ₁ θ₁)
    (hvel : uDot = ueRangeRate u uDot b₁ • unitDir φ₁ θ₁ +
      ueRange u b₁ • ((φDot₁ * Real.cos θ₁) • azOrthVec φ₁ + θDot₁ • elOrthVec φ₁ θ₁)) :
    ueFdoa u uDot bₙ b₁ * ueTdoa u bₙ b₁ - ueFdoa u uDot bₙ b₁ * ⟪unitDir φ₁ θ₁, b₁⟫ =
      -(ueFdoa u uDot bₙ b₁) * ⟪unitDir φ₁ θ₁, u⟫ +
        ⟪(b₁ - bₙ) - ueTdoa u bₙ b₁ • unitDir φ₁ θ₁, uDot⟫ := by
  have hdot : ⟪unitDir φ₁ θ₁, uDot⟫ = ueRangeRate u uDot b₁ := by
    conv_lhs => rw [hvel]
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_add_right, inner_smul_right,
      inner_smul_right, inner_unitDir_self, inner_unitDir_azOrthVec, inner_unitDir_elOrthVec]
    ring
  have h12 := ue_pseudolinear_fdoa_aux u uDot bₙ b₁ hn h1
  rw [range_eq_inner_diff hdir₁, ← hdot] at h12
  simp only [inner_sub_left, inner_smul_left, conj_trivial] at h12 ⊢; linarith

/-- AOA orthogonality equations (eq. `(17)`, `paper.tex:481`):
`⟪c_n, b_n⟫ = ⟪c_n, u⟫` and `⟪d_n, b_n⟫ = ⟪d_n, u⟫`. -/
theorem ue_aoa_orth {u bₙ : EuclideanSpace ℝ (Fin 3)} {rₙ φₙ θₙ : ℝ}
    (hdir : u - bₙ = rₙ • unitDir φₙ θₙ) :
    ⟪azOrthVec φₙ, bₙ⟫ = ⟪azOrthVec φₙ, u⟫ ∧ ⟪elOrthVec φₙ θₙ, bₙ⟫ = ⟪elOrthVec φₙ θₙ, u⟫ := by
  have hc : ⟪azOrthVec φₙ, u - bₙ⟫ = 0 := by
    rw [hdir, inner_smul_right, inner_azOrthVec_unitDir, mul_zero]
  have hd : ⟪elOrthVec φₙ θₙ, u - bₙ⟫ = 0 := by
    rw [hdir, inner_smul_right, inner_elOrthVec_unitDir, mul_zero]
  rw [inner_sub_right, sub_eq_zero] at hc hd; exact ⟨hc.symm, hd.symm⟩

/-! ### 4. Measurement Packager, Design Matrix `G`, and WLS Recovery (`paper.tex:409-538`) -/

/-- Pack two 3-D vectors `p, v` into a 6-D row vector `[p₀, p₁, p₂, v₀, v₁, v₂]`. -/
def stateRow6 (p v : EuclideanSpace ℝ (Fin 3)) : Fin 6 → ℝ := ![p 0, p 1, p 2, v 0, v 1, v 2]

lemma stateRow6_def (p v : EuclideanSpace ℝ (Fin 3)) :
    stateRow6 p v = ![p 0, p 1, p 2, v 0, v 1, v 2] := by rfl

lemma stateRow6_dotProduct (p v : EuclideanSpace ℝ (Fin 3)) (x : Fin 6 → ℝ) :
    stateRow6 p v ⬝ᵥ x = ⟪p, statePos x⟫ + ⟪v, stateVel x⟫ :=
  dotProduct_stateVec6 p v x

@[simp] lemma stateRow6_dotProduct_stateVec6 (p v u uDot : EuclideanSpace ℝ (Fin 3)) :
    stateRow6 p v ⬝ᵥ stateVec6 u uDot = ⟪p, u⟫ + ⟪v, uDot⟫ := by
  rw [stateRow6_dotProduct, statePos_stateVec6, stateVel_stateVec6]

/-- Pack TDOA (`rDiff`), FDOA (`rDotDiff`), azimuth (`φ`), and elevation (`θ`) values into
the `(4N - 2)`-dimensional measurement vector `m` (`paper.tex:409, 413`). -/
def ueMeasVec {N : ℕ} (rDiff rDotDiff φ θ : Fin N → ℝ) : UEMeasIdx N → ℝ
  | Sum.inl (i, k) => if k = 0 then rDiff i.1 else rDotDiff i.1
  | Sum.inr (j, k) => if k = 0 then φ j else θ j

lemma ueMeasVec_def {N : ℕ} (rDiff rDotDiff φ θ : Fin N → ℝ) :
    ueMeasVec rDiff rDotDiff φ θ = fun idx => match idx with
      | Sum.inl (i, k) => if k = 0 then rDiff i.1 else rDotDiff i.1
      | Sum.inr (j, k) => if k = 0 then φ j else θ j := by rfl

@[simp] lemma ueMeasVec_inl_zero {N : ℕ} (rDiff rDotDiff φ θ : Fin N → ℝ)
    (i : {i : Fin N // i.val ≠ 0}) :
    ueMeasVec rDiff rDotDiff φ θ (Sum.inl (i, 0)) = rDiff i.1 := by rfl

@[simp] lemma ueMeasVec_inl_one {N : ℕ} (rDiff rDotDiff φ θ : Fin N → ℝ)
    (i : {i : Fin N // i.val ≠ 0}) :
    ueMeasVec rDiff rDotDiff φ θ (Sum.inl (i, 1)) = rDotDiff i.1 := by rfl

@[simp] lemma ueMeasVec_inr_zero {N : ℕ} (rDiff rDotDiff φ θ : Fin N → ℝ) (j : Fin N) :
    ueMeasVec rDiff rDotDiff φ θ (Sum.inr (j, 0)) = φ j := by rfl

@[simp] lemma ueMeasVec_inr_one {N : ℕ} (rDiff rDotDiff φ θ : Fin N → ℝ) (j : Fin N) :
    ueMeasVec rDiff rDotDiff φ θ (Sum.inr (j, 1)) = θ j := by rfl

/-- Noise-free measurement vector `m⁰` constructed from true UE state `(u, uDot)`, RRH
positions `b`, and LOS angles `(φ, θ)` (`paper.tex:409`). -/
noncomputable def ueTrueMeasVec {N : ℕ} (_hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (u uDot : EuclideanSpace ℝ (Fin 3)) (φ θ : Fin N → ℝ) : UEMeasIdx N → ℝ :=
  ueMeasVec (fun i => ueTdoa u (b i) (b ⟨0, _hN⟩))
    (fun i => ueFdoa u uDot (b i) (b ⟨0, _hN⟩)) φ θ

lemma ueTrueMeasVec_def {N : ℕ} (hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (u uDot : EuclideanSpace ℝ (Fin 3)) (φ θ : Fin N → ℝ) :
    ueTrueMeasVec hN b u uDot φ θ = ueMeasVec (fun i => ueTdoa u (b i) (b ⟨0, hN⟩))
      (fun i => ueFdoa u uDot (b i) (b ⟨0, hN⟩)) φ θ := by rfl

@[simp] lemma ueTrueMeasVec_inl_zero {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (i : {i : Fin N // i.val ≠ 0}) :
    ueTrueMeasVec hN b u uDot φ θ (Sum.inl (i, 0)) = ueTdoa u (b i.1) (b ⟨0, hN⟩) := by rfl

@[simp] lemma ueTrueMeasVec_inl_one {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (i : {i : Fin N // i.val ≠ 0}) :
    ueTrueMeasVec hN b u uDot φ θ (Sum.inl (i, 1)) =
      ueFdoa u uDot (b i.1) (b ⟨0, hN⟩) := by rfl

@[simp] lemma ueTrueMeasVec_inr_zero {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (j : Fin N) :
    ueTrueMeasVec hN b u uDot φ θ (Sum.inr (j, 0)) = φ j := by rfl

@[simp] lemma ueTrueMeasVec_inr_one {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (j : Fin N) :
    ueTrueMeasVec hN b u uDot φ θ (Sum.inr (j, 1)) = θ j := by rfl

/-- Right-hand-side vector `h` / `\tilde{h}` of the one-stage pseudo-linear UE localization
system (`paper.tex:495, 500-506`). -/
noncomputable def ueRhsVec {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (m : UEMeasIdx N → ℝ) : UEMeasIdx N → ℝ
  | Sum.inl (i, k) =>
      let b₁ := b ⟨0, hN⟩
      let a₁ := unitDir (m (Sum.inr (⟨0, hN⟩, 0))) (m (Sum.inr (⟨0, hN⟩, 1)))
      let rₙ₁ := m (Sum.inl (i, 0))
      if k = 0 then rₙ₁ ^ 2 - 2 * rₙ₁ * ⟪a₁, b₁⟫ - ⟪b i.1, b i.1⟫ + ⟪b₁, b₁⟫
      else m (Sum.inl (i, 1)) * rₙ₁ - m (Sum.inl (i, 1)) * ⟪a₁, b₁⟫
  | Sum.inr (j, k) =>
      if k = 0 then ⟪azOrthVec (m (Sum.inr (j, 0))), b j⟫
      else ⟪elOrthVec (m (Sum.inr (j, 0))) (m (Sum.inr (j, 1))), b j⟫

lemma ueRhsVec_def {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (m : UEMeasIdx N → ℝ) :
    ueRhsVec hN b m = fun idx => match idx with
      | Sum.inl (i, k) =>
          let b₁ := b ⟨0, hN⟩
          let a₁ := unitDir (m (Sum.inr (⟨0, hN⟩, 0))) (m (Sum.inr (⟨0, hN⟩, 1)))
          let rₙ₁ := m (Sum.inl (i, 0))
          if k = 0 then rₙ₁ ^ 2 - 2 * rₙ₁ * ⟪a₁, b₁⟫ - ⟪b i.1, b i.1⟫ + ⟪b₁, b₁⟫
          else m (Sum.inl (i, 1)) * rₙ₁ - m (Sum.inl (i, 1)) * ⟪a₁, b₁⟫
      | Sum.inr (j, k) =>
          if k = 0 then ⟪azOrthVec (m (Sum.inr (j, 0))), b j⟫
          else ⟪elOrthVec (m (Sum.inr (j, 0))) (m (Sum.inr (j, 1))), b j⟫ := by rfl

@[simp] lemma ueRhsVec_inl_zero {N : ℕ} (hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (m : UEMeasIdx N → ℝ) (i : {i : Fin N // i.val ≠ 0}) :
    ueRhsVec hN b m (Sum.inl (i, 0)) =
      m (Sum.inl (i, 0)) ^ 2 - 2 * m (Sum.inl (i, 0)) *
          ⟪unitDir (m (Sum.inr (⟨0, hN⟩, 0))) (m (Sum.inr (⟨0, hN⟩, 1))), b ⟨0, hN⟩⟫ -
        ⟪b i.1, b i.1⟫ + ⟪b ⟨0, hN⟩, b ⟨0, hN⟩⟫ := by rfl

@[simp] lemma ueRhsVec_inl_one {N : ℕ} (hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (m : UEMeasIdx N → ℝ) (i : {i : Fin N // i.val ≠ 0}) :
    ueRhsVec hN b m (Sum.inl (i, 1)) = m (Sum.inl (i, 1)) * m (Sum.inl (i, 0)) -
      m (Sum.inl (i, 1)) *
        ⟪unitDir (m (Sum.inr (⟨0, hN⟩, 0))) (m (Sum.inr (⟨0, hN⟩, 1))), b ⟨0, hN⟩⟫ := by rfl

@[simp] lemma ueRhsVec_inr_zero {N : ℕ} (hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (m : UEMeasIdx N → ℝ) (j : Fin N) :
    ueRhsVec hN b m (Sum.inr (j, 0)) = ⟪azOrthVec (m (Sum.inr (j, 0))), b j⟫ := by rfl

@[simp] lemma ueRhsVec_inr_one {N : ℕ} (hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (m : UEMeasIdx N → ℝ) (j : Fin N) :
    ueRhsVec hN b m (Sum.inr (j, 1)) =
      ⟪elOrthVec (m (Sum.inr (j, 0))) (m (Sum.inr (j, 1))), b j⟫ := by rfl

/-- Design matrix `G` / `\tilde{G}` of size `(4N - 2) × 6` in the one-stage pseudo-linear UE
localization system (`paper.tex:495, 511-517`). -/
noncomputable def ueDesignMat {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (m : UEMeasIdx N → ℝ) :
    Matrix (UEMeasIdx N) (Fin 6) ℝ :=
  Matrix.of fun idx => match idx with
    | Sum.inl (i, k) =>
        let b₁ := b ⟨0, hN⟩
        let a₁ := unitDir (m (Sum.inr (⟨0, hN⟩, 0))) (m (Sum.inr (⟨0, hN⟩, 1)))
        let w := (b₁ - b i.1) - m (Sum.inl (i, 0)) • a₁
        if k = 0 then stateRow6 ((2 : ℝ) • w) 0
        else stateRow6 ((-m (Sum.inl (i, 1))) • a₁) w
    | Sum.inr (j, k) =>
        if k = 0 then stateRow6 (azOrthVec (m (Sum.inr (j, 0)))) 0
        else stateRow6 (elOrthVec (m (Sum.inr (j, 0))) (m (Sum.inr (j, 1)))) 0

lemma ueDesignMat_def {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (m : UEMeasIdx N → ℝ) :
    ueDesignMat hN b m = Matrix.of fun idx => match idx with
      | Sum.inl (i, k) =>
          let b₁ := b ⟨0, hN⟩
          let a₁ := unitDir (m (Sum.inr (⟨0, hN⟩, 0))) (m (Sum.inr (⟨0, hN⟩, 1)))
          let w := (b₁ - b i.1) - m (Sum.inl (i, 0)) • a₁
          if k = 0 then stateRow6 ((2 : ℝ) • w) 0
          else stateRow6 ((-m (Sum.inl (i, 1))) • a₁) w
      | Sum.inr (j, k) =>
          if k = 0 then stateRow6 (azOrthVec (m (Sum.inr (j, 0)))) 0
          else stateRow6 (elOrthVec (m (Sum.inr (j, 0))) (m (Sum.inr (j, 1)))) 0 := by rfl

@[simp] lemma ueDesignMat_inl_zero {N : ℕ} (hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (m : UEMeasIdx N → ℝ) (i : {i : Fin N // i.val ≠ 0}) :
    ueDesignMat hN b m (Sum.inl (i, 0)) = stateRow6 ((2 : ℝ) • ((b ⟨0, hN⟩ - b i.1) -
      m (Sum.inl (i, 0)) •
        unitDir (m (Sum.inr (⟨0, hN⟩, 0))) (m (Sum.inr (⟨0, hN⟩, 1))))) 0 := by rfl

@[simp] lemma ueDesignMat_inl_one {N : ℕ} (hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (m : UEMeasIdx N → ℝ) (i : {i : Fin N // i.val ≠ 0}) :
    ueDesignMat hN b m (Sum.inl (i, 1)) =
      stateRow6 ((-m (Sum.inl (i, 1))) •
          unitDir (m (Sum.inr (⟨0, hN⟩, 0))) (m (Sum.inr (⟨0, hN⟩, 1))))
        ((b ⟨0, hN⟩ - b i.1) - m (Sum.inl (i, 0)) •
          unitDir (m (Sum.inr (⟨0, hN⟩, 0))) (m (Sum.inr (⟨0, hN⟩, 1)))) := by rfl

@[simp] lemma ueDesignMat_inr_zero {N : ℕ} (hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (m : UEMeasIdx N → ℝ) (j : Fin N) :
    ueDesignMat hN b m (Sum.inr (j, 0)) = stateRow6 (azOrthVec (m (Sum.inr (j, 0)))) 0 := by rfl

@[simp] lemma ueDesignMat_inr_one {N : ℕ} (hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (m : UEMeasIdx N → ℝ) (j : Fin N) :
    ueDesignMat hN b m (Sum.inr (j, 1)) =
      stateRow6 (elOrthVec (m (Sum.inr (j, 0))) (m (Sum.inr (j, 1)))) 0 := by rfl

lemma ueDesignMat_mulVec_inl_zero {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (m : UEMeasIdx N → ℝ) (x : Fin 6 → ℝ)
    (i : {i : Fin N // i.val ≠ 0}) :
    (ueDesignMat hN b m *ᵥ x) (Sum.inl (i, 0)) =
      2 * ⟪(b ⟨0, hN⟩ - b i.1) - m (Sum.inl (i, 0)) •
        unitDir (m (Sum.inr (⟨0, hN⟩, 0))) (m (Sum.inr (⟨0, hN⟩, 1))), statePos x⟫ := by
  rw [Matrix.mulVec, ueDesignMat_inl_zero, stateRow6_dotProduct, inner_zero_left, add_zero,
    inner_smul_left]; rfl

lemma ueDesignMat_mulVec_inl_one {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (m : UEMeasIdx N → ℝ) (x : Fin 6 → ℝ)
    (i : {i : Fin N // i.val ≠ 0}) :
    (ueDesignMat hN b m *ᵥ x) (Sum.inl (i, 1)) =
      -(m (Sum.inl (i, 1))) *
          ⟪unitDir (m (Sum.inr (⟨0, hN⟩, 0))) (m (Sum.inr (⟨0, hN⟩, 1))), statePos x⟫ +
        ⟪(b ⟨0, hN⟩ - b i.1) - m (Sum.inl (i, 0)) •
          unitDir (m (Sum.inr (⟨0, hN⟩, 0))) (m (Sum.inr (⟨0, hN⟩, 1))), stateVel x⟫ := by
  rw [Matrix.mulVec, ueDesignMat_inl_one, stateRow6_dotProduct, inner_smul_left]; rfl

lemma ueDesignMat_mulVec_inr_zero {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (m : UEMeasIdx N → ℝ) (x : Fin 6 → ℝ) (j : Fin N) :
    (ueDesignMat hN b m *ᵥ x) (Sum.inr (j, 0)) =
      ⟪azOrthVec (m (Sum.inr (j, 0))), statePos x⟫ := by
  rw [Matrix.mulVec, ueDesignMat_inr_zero, stateRow6_dotProduct, inner_zero_left, add_zero]

lemma ueDesignMat_mulVec_inr_one {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (m : UEMeasIdx N → ℝ) (x : Fin 6 → ℝ) (j : Fin N) :
    (ueDesignMat hN b m *ᵥ x) (Sum.inr (j, 1)) =
      ⟪elOrthVec (m (Sum.inr (j, 0))) (m (Sum.inr (j, 1))), statePos x⟫ := by
  rw [Matrix.mulVec, ueDesignMat_inr_one, stateRow6_dotProduct, inner_zero_left, add_zero]

/-- Exact noise-free matrix equation `h = G x⁰` (eq. `(191)`, `paper.tex:488`). -/
theorem ueExactLinearSystem {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (hne : ∀ j : Fin N, u ≠ b j)
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j)) :
    ueRhsVec hN b (ueTrueMeasVec hN b u uDot φ θ) =
      ueDesignMat hN b (ueTrueMeasVec hN b u uDot φ θ) *ᵥ stateVec6 u uDot := by
  ext idx
  rcases idx with ⟨i, k⟩ | ⟨j, k⟩
  · fin_cases k <;> dsimp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
    · rw [ueDesignMat_mulVec_inl_zero, statePos_stateVec6]
      simp only [ueRhsVec_inl_zero, ueTrueMeasVec_inl_zero, ueTrueMeasVec_inr_zero,
        ueTrueMeasVec_inr_one]
      exact ue_pseudolinear_tdoa u (b i.1) (b ⟨0, hN⟩) (φ ⟨0, hN⟩) (θ ⟨0, hN⟩) (hdir ⟨0, hN⟩)
    · rw [ueDesignMat_mulVec_inl_one, statePos_stateVec6, stateVel_stateVec6]
      simp only [ueRhsVec_inl_one, ueTrueMeasVec_inl_zero, ueTrueMeasVec_inl_one,
        ueTrueMeasVec_inr_zero, ueTrueMeasVec_inr_one]
      exact ue_pseudolinear_fdoa u uDot (b i.1) (b ⟨0, hN⟩) (φ ⟨0, hN⟩) (θ ⟨0, hN⟩)
        (hne i.1) (hne ⟨0, hN⟩) (hdir ⟨0, hN⟩)
  · fin_cases k <;> dsimp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
    · rw [ueDesignMat_mulVec_inr_zero, statePos_stateVec6]
      simp only [ueRhsVec_inr_zero, ueTrueMeasVec_inr_zero]; exact (ue_aoa_orth (hdir j)).1
    · rw [ueDesignMat_mulVec_inr_one, statePos_stateVec6]
      simp only [ueRhsVec_inr_one, ueTrueMeasVec_inr_zero, ueTrueMeasVec_inr_one]
      exact (ue_aoa_orth (hdir j)).2

/-- Equation error vector `e = \tilde{h} - \tilde{G} x` (`paper.tex:529`, eq. `20`). -/
noncomputable def ueErrorVec {N : ℕ} (hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (m : UEMeasIdx N → ℝ) (x : Fin 6 → ℝ) : UEMeasIdx N → ℝ :=
  ueRhsVec hN b m - ueDesignMat hN b m *ᵥ x

lemma ueErrorVec_def {N : ℕ} (hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (m : UEMeasIdx N → ℝ) (x : Fin 6 → ℝ) :
    ueErrorVec hN b m x = ueRhsVec hN b m - ueDesignMat hN b m *ᵥ x := by rfl

@[simp] lemma ueErrorVec_apply {N : ℕ} (hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (m : UEMeasIdx N → ℝ) (x : Fin 6 → ℝ) (idx : UEMeasIdx N) :
    ueErrorVec hN b m x idx = ueRhsVec hN b m idx - (ueDesignMat hN b m *ᵥ x) idx := by rfl

/-- At the noise-free measurements `m⁰` and true state `x⁰ = stateVec6 u uDot`, the equation
error `e⁰` vanishes identically (`paper.tex:488, 529`). -/
theorem ueErrorVec_exact_eq_zero {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (hne : ∀ j : Fin N, u ≠ b j)
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j)) :
    ueErrorVec hN b (ueTrueMeasVec hN b u uDot φ θ) (stateVec6 u uDot) = 0 := by
  rw [ueErrorVec_def, ueExactLinearSystem hN b u uDot φ θ hne hdir, sub_self]

/-- Closed-form one-stage WLS estimator `x = (\tilde{G}^T W \tilde{G})^{-1} \tilde{G}^T W
\tilde{h}` (`paper.tex:537`, eq. `21`). -/
noncomputable def ueWlsStep {N : ℕ} (hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (W : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ) (m : UEMeasIdx N → ℝ) : Fin 6 → ℝ :=
  wlsEstimate W (ueDesignMat hN b m) (ueRhsVec hN b m)

lemma ueWlsStep_def {N : ℕ} (hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (W : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ) (m : UEMeasIdx N → ℝ) :
    ueWlsStep hN b W m = wlsEstimate W (ueDesignMat hN b m) (ueRhsVec hN b m) := by rfl

/-- Equivalence between `ueWlsStep` and `ProbabilityTheory.glsEstimator` when `W` is
invertible. -/
theorem ueWlsStep_eq_glsEstimator {N : ℕ} (hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    {W : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ} (hW : IsUnit W) (m : UEMeasIdx N → ℝ) :
    ueWlsStep hN b W m =
      ProbabilityTheory.glsEstimator W⁻¹ (ueDesignMat hN b m) (ueRhsVec hN b m) :=
  wlsEstimate_eq_glsEstimator hW (ueDesignMat hN b m) (ueRhsVec hN b m)

/-- Exact noiseless WLS recovery (`paper.tex:488, 537`): at noise-free measurements `m⁰`,
whenever `G^T W G` is invertible, `ueWlsStep` recovers `stateVec6 u uDot` exactly. -/
theorem ueWlsStep_exact {N : ℕ} (hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (u uDot : EuclideanSpace ℝ (Fin 3)) (φ θ : Fin N → ℝ)
    (W : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ) (hne : ∀ j : Fin N, u ≠ b j)
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j))
    (hGWG : IsUnit ((ueDesignMat hN b (ueTrueMeasVec hN b u uDot φ θ))ᵀ * W *
      ueDesignMat hN b (ueTrueMeasVec hN b u uDot φ θ))) :
    ueWlsStep hN b W (ueTrueMeasVec hN b u uDot φ θ) = stateVec6 u uDot := by
  rw [ueWlsStep_def, ueExactLinearSystem hN b u uDot φ θ hne hdir]
  exact wlsEstimate_mulVec_exact hGWG (stateVec6 u uDot)

end Papers.arxiv_2103_11122
