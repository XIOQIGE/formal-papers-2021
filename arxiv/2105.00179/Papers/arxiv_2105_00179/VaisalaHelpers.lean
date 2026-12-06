module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Soon-Mo Jung, "Hyers-Ulam stability of isometries on bounded domains",
arXiv:2105.00179 (v1), https://arxiv.org/abs/2105.00179.
Original paper copyright (c) 2021 Soon-Mo Jung, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or copyright holder is implied.
See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Topology.MetricSpace.QuasiIsometry
import Papers.arxiv_2105_00179.Defs
import Papers.arxiv_2105_00179.QRAndBenchmark

/-!
# Maximal Sequences and QR Forward-Substitution Helpers

This module defines prefix affine spans, step distances, and maximal sequences in subsets of
`EuclideanSpace ℝ (Fin n)`, proves existence of maximal sequences on nonempty compact sets, and
provides coordinate-span, orthogonal QR upper-triangularization, and forward-substitution error
bounds used in Väisälä's stability theorem.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2105_00179

/-! ### 1. Prefix affine spans, step distances, and maximal sequences -/

section MaximalSequence

/-- The affine subspace of `EuclideanSpace ℝ (Fin n)` spanned by the prefix
`{u j | (j : ℕ) ≤ (k : ℕ)}` of a finite sequence `u : Fin (m + 1) → EuclideanSpace ℝ (Fin n)`. -/
noncomputable def prefixAffineSpan {n : ℕ} (m : ℕ)
    (u : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) (k : Fin m) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
  affineSpan ℝ ((fun j : Fin (m + 1) ↦ u j) '' {j | (j : ℕ) ≤ (k : ℕ)})

/-- Definitional unfolding of `prefixAffineSpan`. -/
theorem prefixAffineSpan_def {n : ℕ} (m : ℕ) (u : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (k : Fin m) :
    prefixAffineSpan m u k =
      affineSpan ℝ ((fun j : Fin (m + 1) ↦ u j) '' {j | (j : ℕ) ≤ (k : ℕ)}) := by
  rw [prefixAffineSpan]

/-- Every term `u j` with `(j : ℕ) ≤ (k : ℕ)` belongs to `prefixAffineSpan m u k`. -/
theorem mem_prefixAffineSpan_of_le {n m : ℕ} (u : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    {j : Fin (m + 1)} {k : Fin m} (hjk : (j : ℕ) ≤ (k : ℕ)) :
    u j ∈ prefixAffineSpan m u k :=
  mem_affineSpan ℝ ⟨j, hjk, rfl⟩

/-- The initial term `u 0` always belongs to `prefixAffineSpan m u k`. -/
@[simp]
theorem apply_zero_mem_prefixAffineSpan {n m : ℕ} (u : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (k : Fin m) : u 0 ∈ prefixAffineSpan m u k :=
  mem_prefixAffineSpan_of_le u (Nat.zero_le _)

/-- The carrier of `prefixAffineSpan m u k` is always nonempty because it contains `u 0`. -/
theorem prefixAffineSpan_nonempty {n m : ℕ} (u : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (k : Fin m) : (prefixAffineSpan m u k : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
  ⟨u 0, apply_zero_mem_prefixAffineSpan u k⟩

/-- `prefixAffineSpan m u k` is monotone in the prefix index `k`. -/
theorem prefixAffineSpan_mono {n m : ℕ} (u : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    {k₁ k₂ : Fin m} (hk : k₁ ≤ k₂) :
    prefixAffineSpan m u k₁ ≤ prefixAffineSpan m u k₂ := by
  refine affineSpan_mono ℝ (Set.image_mono fun j hj ↦ ?_)
  exact Nat.le_trans hj (Fin.le_iff_val_le_val.mp hk)

/-- At index `(k : ℕ) = 0`, `prefixAffineSpan m u k` is the singleton affine subspace `{u 0}`. -/
theorem prefixAffineSpan_eq_singleton_of_val_eq_zero {n m : ℕ}
    (u : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) {k : Fin m} (hk : (k : ℕ) = 0) :
    prefixAffineSpan m u k = {u 0} := by
  have hset : ((fun j : Fin (m + 1) ↦ u j) '' {j | (j : ℕ) ≤ (k : ℕ)}) = {u 0} := by
    ext x
    simp only [Set.mem_image, Set.mem_singleton_iff, hk, Nat.le_zero]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact congrArg u (Fin.ext hj)
    · rintro rfl
      exact ⟨0, rfl, rfl⟩
  rw [prefixAffineSpan_def, hset, AffineSubspace.affineSpan_singleton]

/-- The step distance `h_k = d(u_{k+1}, A_k)` of a finite sequence
`u : Fin (m + 1) → EuclideanSpace ℝ (Fin n)` from `u k.succ` to `prefixAffineSpan m u k`. -/
noncomputable def maximalSeqStepDist {n : ℕ} (m : ℕ)
    (u : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) (k : Fin m) : ℝ :=
  Metric.infDist (u k.succ) (prefixAffineSpan m u k)

/-- Definitional unfolding of `maximalSeqStepDist`. -/
theorem maximalSeqStepDist_def {n : ℕ} (m : ℕ) (u : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (k : Fin m) :
    maximalSeqStepDist m u k = Metric.infDist (u k.succ) (prefixAffineSpan m u k) := by
  rw [maximalSeqStepDist]

/-- Every step distance `maximalSeqStepDist m u k` is nonnegative. -/
theorem maximalSeqStepDist_nonneg {n m : ℕ} (u : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (k : Fin m) : 0 ≤ maximalSeqStepDist m u k :=
  Metric.infDist_nonneg

/-- Every step distance is bounded above by `‖u k.succ - u 0‖`. -/
theorem maximalSeqStepDist_le_norm_sub {n m : ℕ} (u : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (k : Fin m) : maximalSeqStepDist m u k ≤ ‖u k.succ - u 0‖ := by
  rw [maximalSeqStepDist_def, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (apply_zero_mem_prefixAffineSpan u k)

/-- At index `(k : ℕ) = 0`, `maximalSeqStepDist m u k` equals `‖u k.succ - u 0‖`. -/
theorem maximalSeqStepDist_eq_norm_of_val_eq_zero {n m : ℕ}
    (u : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) {k : Fin m} (hk : (k : ℕ) = 0) :
    maximalSeqStepDist m u k = ‖u k.succ - u 0‖ := by
  rw [maximalSeqStepDist_def, prefixAffineSpan_eq_singleton_of_val_eq_zero u hk,
    AffineSubspace.coe_singleton, Metric.infDist_singleton, dist_eq_norm]

/-- Every step distance of a constant sequence vanishes. -/
@[simp, grind =]
theorem maximalSeqStepDist_const {n m : ℕ} (c : EuclideanSpace ℝ (Fin n)) (k : Fin m) :
    maximalSeqStepDist m (Function.const (Fin (m + 1)) c) k = 0 := by
  refine Metric.infDist_zero_of_mem ?_
  simpa using apply_zero_mem_prefixAffineSpan (Function.const (Fin (m + 1)) c) k

/-- A finite sequence `u : Fin (m + 1) → EuclideanSpace ℝ (Fin n)` is a *maximal sequence in `D`*
if all its terms lie in `D` and each `u k.succ` maximizes the distance to `prefixAffineSpan m u k`
over `D`. -/
def IsMaximalSequenceIn {n : ℕ} (m : ℕ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (u : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i : Fin (m + 1), u i ∈ D) ∧
    ∀ k : Fin m, ∀ x ∈ D, Metric.infDist x (prefixAffineSpan m u k) ≤ maximalSeqStepDist m u k

/-- Definitional unfolding of `IsMaximalSequenceIn`. -/
theorem isMaximalSequenceIn_def {n : ℕ} (m : ℕ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (u : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) :
    IsMaximalSequenceIn m D u ↔
      (∀ i : Fin (m + 1), u i ∈ D) ∧
        ∀ k : Fin m, ∀ x ∈ D,
          Metric.infDist x (prefixAffineSpan m u k) ≤ maximalSeqStepDist m u k :=
  Iff.rfl

/-- Logical equivalence unfolding `IsMaximalSequenceIn`. -/
@[simp, grind =]
theorem isMaximalSequenceIn_iff {n m : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {u : Fin (m + 1) → EuclideanSpace ℝ (Fin n)} :
    IsMaximalSequenceIn m D u ↔
      (∀ i : Fin (m + 1), u i ∈ D) ∧
        ∀ k : Fin m, ∀ x ∈ D,
          Metric.infDist x (prefixAffineSpan m u k) ≤ maximalSeqStepDist m u k :=
  Iff.rfl

/-- Every point of a maximal sequence in `D` belongs to `D`. -/
theorem IsMaximalSequenceIn.mem {n m : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {u : Fin (m + 1) → EuclideanSpace ℝ (Fin n)} (hu : IsMaximalSequenceIn m D u)
    (i : Fin (m + 1)) : u i ∈ D :=
  hu.1 i

/-- Maximality bound `d(x, A_k) ≤ h_k` for points `x ∈ D`. -/
theorem IsMaximalSequenceIn.infDist_le {n m : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {u : Fin (m + 1) → EuclideanSpace ℝ (Fin n)} (hu : IsMaximalSequenceIn m D u)
    (k : Fin m) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    Metric.infDist x (prefixAffineSpan m u k) ≤ maximalSeqStepDist m u k :=
  hu.2 k x hx

/-- For a maximal sequence in `D`, the step distances `maximalSeqStepDist m u` decrease as `k`
increases. -/
theorem IsMaximalSequenceIn.maximalSeqStepDist_le_of_le {n m : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {u : Fin (m + 1) → EuclideanSpace ℝ (Fin n)}
    (hu : IsMaximalSequenceIn m D u) {k₁ k₂ : Fin m} (hk : k₁ ≤ k₂) :
    maximalSeqStepDist m u k₂ ≤ maximalSeqStepDist m u k₁ :=
  calc maximalSeqStepDist m u k₂
      = Metric.infDist (u k₂.succ) (prefixAffineSpan m u k₂) := rfl
    _ ≤ Metric.infDist (u k₂.succ) (prefixAffineSpan m u k₁) :=
        Metric.infDist_le_infDist_of_subset
          (prefixAffineSpan_mono u hk) (prefixAffineSpan_nonempty u k₁)
    _ ≤ maximalSeqStepDist m u k₁ := hu.infDist_le k₁ (hu.mem k₂.succ)

/-- The step-distance map `maximalSeqStepDist m u` of a maximal sequence is antitone. -/
theorem IsMaximalSequenceIn.antitone_maximalSeqStepDist {n m : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {u : Fin (m + 1) → EuclideanSpace ℝ (Fin n)}
    (hu : IsMaximalSequenceIn m D u) : Antitone (maximalSeqStepDist m u) :=
  fun _ _ hk ↦ hu.maximalSeqStepDist_le_of_le hk

/-- Every nonempty compact subset `D ⊆ EuclideanSpace ℝ (Fin n)` admits a maximal sequence of any
length `m`. -/
theorem exists_isMaximalSequenceIn_of_isCompact {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsCompact D) (hne : D.Nonempty) (m : ℕ) :
    ∃ u : Fin (m + 1) → EuclideanSpace ℝ (Fin n), IsMaximalSequenceIn m D u := by
  induction m with
  | zero =>
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨fun _ ↦ x₀, fun _ ↦ hx₀, fun k ↦ Fin.elim0 k⟩
  | succ m ih =>
    obtain ⟨u, hu⟩ := ih
    let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) := affineSpan ℝ (Set.range u)
    obtain ⟨x_max, hx_mem, hx_max⟩ :=
      hD.exists_isMaxOn hne (Metric.continuous_infDist_pt (A : Set _)).continuousOn
    let u' : Fin (m + 2) → EuclideanSpace ℝ (Fin n) := Fin.snoc u x_max
    have hspan_cast : ∀ k : Fin m,
        prefixAffineSpan (m + 1) u' k.castSucc = prefixAffineSpan m u k := by
      intro k
      simp only [prefixAffineSpan_def, Fin.val_castSucc]
      congr 1; ext y; constructor
      · rintro ⟨j, hj, rfl⟩
        have hj_lt : (j : ℕ) < m + 1 := Nat.lt_of_le_of_lt hj (Nat.lt_succ_of_lt k.isLt)
        exact ⟨j.castLT hj_lt, hj, by simp [u', Fin.snoc, hj_lt]⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j.castSucc, by simpa [Fin.val_castSucc] using hj, by simp [u']⟩
    have hspan_last : prefixAffineSpan (m + 1) u' (Fin.last m) = A := by
      simp only [prefixAffineSpan_def, Fin.val_last, A]
      congr 1; ext y; constructor
      · rintro ⟨j, hj, rfl⟩
        have hj_lt : (j : ℕ) < m + 1 := Nat.lt_succ_iff.mpr hj
        exact ⟨j.castLT hj_lt, by simp [u', Fin.snoc, hj_lt]⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j.castSucc, Nat.le_of_lt_succ j.isLt, by simp [u']⟩
    refine ⟨u', fun i ↦ Fin.lastCases (by simpa [u'] using hx_mem)
      (fun j ↦ by simpa [u'] using hu.mem j) i, fun k x hx ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · rw [maximalSeqStepDist_def, hspan_last,
        show u' (Fin.last m).succ = x_max by
          rw [show (Fin.last m).succ = Fin.last (m + 1) from Fin.ext (by simp)]
          exact Fin.snoc_last _ _]
      exact hx_max hx
    · rw [maximalSeqStepDist_def, hspan_cast j,
        show u' j.castSucc.succ = u j.succ by
          rw [show j.castSucc.succ = j.succ.castSucc from Fin.ext (by simp [Fin.val_castSucc])]
          exact Fin.snoc_castSucc _ _ _]
      exact hu.infDist_le j hx

end MaximalSequence

/-! ### 2. Coordinate spans, QR triangularization, and forward-substitution helpers -/

section Helpers

/-- Each Euclidean coordinate `|z.ofLp i|` is bounded above by `‖z‖`. -/
theorem abs_ofLp_le_norm {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |z.ofLp i| ≤ ‖z‖ := by
  have hsq : |z.ofLp i| ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [sq_abs, EuclideanSpace.norm_sq_eq,
      show (z.ofLp i) ^ 2 = ‖z.ofLp i‖ ^ 2 by simp [Real.norm_eq_abs, sq_abs]]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖z.ofLp j‖) (Finset.mem_univ i)
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq

/-- If every coordinate `|z.ofLp i|` is at most `L ≥ 0`, then `‖z‖ ≤ (n + 1) * L`. -/
theorem norm_le_of_forall_abs_ofLp_le {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) {L : ℝ}
    (hL : 0 ≤ L) (hz : ∀ i : Fin n, |z.ofLp i| ≤ L) :
    ‖z‖ ≤ ((n : ℝ) + 1) * L := by
  have hsq : ‖z‖ ^ 2 ≤ (((n : ℝ) + 1) * L) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖z.ofLp i‖ ^ 2
        ≤ ∑ _i : Fin n, L ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; exact sq_le_sq₀ (abs_nonneg _) hL |>.mpr (hz i)
      _ = (n : ℝ) * L ^ 2 := by simp
      _ ≤ (((n : ℝ) + 1) * L) ^ 2 := by
          have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith [sq_nonneg L]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma inner_toEuclideanLin_of_mem_orthogonalGroup {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin P x, Matrix.toEuclideanLin P y⟫ = ⟪x, y⟫ := by
  have h1 := norm_sub_sq_real (Matrix.toEuclideanLin P x) (Matrix.toEuclideanLin P y)
  rw [← map_sub, norm_toEuclideanLin_of_mem_orthogonalGroup hP,
    norm_toEuclideanLin_of_mem_orthogonalGroup hP,
    norm_toEuclideanLin_of_mem_orthogonalGroup hP] at h1
  have h2 := norm_sub_sq_real x y
  linarith

private lemma prefixAffineSpan_coe_eq_add_span {n m : ℕ}
    (u : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) (k : Fin m) :
    (prefixAffineSpan m u k : Set (EuclideanSpace ℝ (Fin n))) =
      (fun w ↦ w + u 0) ''
        (Submodule.span ℝ
          ((fun j : Fin m ↦ u j.succ - u 0) '' {j | (j : ℕ) < (k : ℕ)}) :
            Set (EuclideanSpace ℝ (Fin n))) := by
  have hu0_S : u 0 ∈ (fun j : Fin (m + 1) ↦ u j) '' {j | (j : ℕ) ≤ (k : ℕ)} :=
    ⟨0, Nat.zero_le _, rfl⟩
  have hdir : (prefixAffineSpan m u k).direction =
      Submodule.span ℝ ((fun j : Fin m ↦ u j.succ - u 0) '' {j | (j : ℕ) < (k : ℕ)}) := by
    rw [prefixAffineSpan_def, direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hu0_S]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      rcases j.eq_zero_or_eq_succ with rfl | ⟨i, rfl⟩
      · simp
      · exact Submodule.subset_span ⟨i, Nat.lt_of_succ_le hj, rfl⟩
    · rintro _ ⟨i, hi, rfl⟩
      exact Submodule.subset_span ⟨u i.succ, ⟨i.succ, Nat.succ_le_of_lt hi, rfl⟩, rfl⟩
  ext z; constructor
  · intro hz
    have hmem : z - u 0 ∈ (prefixAffineSpan m u k).direction :=
      (AffineSubspace.vsub_right_mem_direction_iff_mem
        (apply_zero_mem_prefixAffineSpan u k) z).mpr hz
    rw [hdir] at hmem
    exact ⟨z - u 0, hmem, sub_add_cancel z (u 0)⟩
  · rintro ⟨w, hw, rfl⟩
    change w + u 0 ∈ prefixAffineSpan m u k
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem
      (apply_zero_mem_prefixAffineSpan u k) (w + u 0), hdir]
    simpa [vsub_eq_sub] using hw

/-- Translating by `-u 0` expresses `Metric.infDist x (prefixAffineSpan m u k)` as the distance
from `x - u 0` to the linear span of `{u (j + 1) - u 0 | j < k}`. -/
theorem infDist_prefixAffineSpan_eq {n m : ℕ}
    (u : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) (k : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist x (prefixAffineSpan m u k) =
      Metric.infDist (x - u 0)
        (Submodule.span ℝ
          ((fun j : Fin m ↦ u j.succ - u 0) '' {j | (j : ℕ) < (k : ℕ)}) :
            Set (EuclideanSpace ℝ (Fin n))) := by
  rw [prefixAffineSpan_coe_eq_add_span u k]
  conv_lhs => rw [show x = (fun w ↦ w + u 0) (x - u 0) from (sub_add_cancel x (u 0)).symm]
  exact Metric.infDist_image (Isometry.of_dist_eq fun a b ↦ by simp [dist_eq_norm])

/-- The linear span of the first `r` standard basis vectors in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordSpan (n r : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ ((fun j : Fin n ↦ EuclideanSpace.single j (1 : ℝ)) '' {j | (j : ℕ) < r})

/-- A vector `y` lies in `coordSpan n r` iff all coordinates at indices `i ≥ r` vanish. -/
theorem mem_coordSpan_iff {n r : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ coordSpan n r ↔ ∀ i : Fin n, r ≤ (i : ℕ) → y.ofLp i = 0 := by
  rw [coordSpan]
  constructor
  · intro hy
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      { carrier := {z | ∀ i : Fin n, r ≤ (i : ℕ) → z.ofLp i = 0}
        add_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi]
        zero_mem' := fun _ _ ↦ rfl
        smul_mem' := fun c _ ha i hi ↦ by simp [ha i hi] }
    have hle :
        Submodule.span ℝ
          ((fun j : Fin n ↦ EuclideanSpace.single j (1 : ℝ)) '' {j | (j : ℕ) < r}) ≤ W := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩ i hi
      have hj_lt : (j : ℕ) < r := hj
      have hij : i ≠ j := fun h ↦ by subst h; omega
      simp [hij]
    exact hle hy
  · intro hy
    classical
    let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < r
    have hsum_eq : ∑ j ∈ s, (y.ofLp j) • EuclideanSpace.single j (1 : ℝ) = y := by
      ext i
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      have hterm : ∀ j : Fin n,
          ((y.ofLp j) • EuclideanSpace.single j (1 : ℝ)).ofLp i =
            if j = i then y.ofLp j else 0 := fun _ ↦ by simp [eq_comm]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      split_ifs with his
      · rfl
      · have hnot : ¬ (i : ℕ) < r := by simpa [s] using his
        exact (hy i (Nat.le_of_not_lt hnot)).symm
    rw [← hsum_eq]
    refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩

private lemma infDist_coordSpan_eq {n : ℕ} (k : Fin n) (w : EuclideanSpace ℝ (Fin n))
    (hw_upper : ∀ i : Fin n, (k : ℕ) < (i : ℕ) → w.ofLp i = 0)
    (hw_diag : 0 ≤ w.ofLp k) :
    Metric.infDist w (coordSpan n (k : ℕ) : Set (EuclideanSpace ℝ (Fin n))) = w.ofLp k := by
  refine le_antisymm ?_ ?_
  · let y : EuclideanSpace ℝ (Fin n) := w - (w.ofLp k) • EuclideanSpace.single k (1 : ℝ)
    have hy : y ∈ coordSpan n (k : ℕ) := by
      rw [mem_coordSpan_iff]
      intro i hi
      rcases eq_or_lt_of_le hi with hik | hik
      · have hik' : i = k := Fin.ext hik.symm
        subst hik'
        simp [y]
      · have hik_ne : i ≠ k := fun h ↦ by subst h; omega
        simp [y, hw_upper i hik, hik_ne]
    calc Metric.infDist w (coordSpan n (k : ℕ) : Set _)
        ≤ dist w y := Metric.infDist_le_dist_of_mem hy
      _ = ‖(w.ofLp k) • EuclideanSpace.single k (1 : ℝ)‖ := by
          rw [dist_eq_norm]
          simp [y]
      _ = w.ofLp k := by simp [norm_smul, abs_of_nonneg hw_diag]
  · refine (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).mpr fun y hy ↦ ?_
    have hyk : y.ofLp k = 0 := mem_coordSpan_iff.mp hy k le_rfl
    calc w.ofLp k ≤ |w.ofLp k| := le_abs_self _
      _ = |(w - y).ofLp k| := by simp [hyk]
      _ ≤ ‖w - y‖ := abs_ofLp_le_norm (w - y) k
      _ = dist w y := (dist_eq_norm w y).symm

/-- Real QR orthogonalization of the first `m` increments `u (k + 1) - u 0` having strictly
positive step distances, placing them in upper-triangular form with diagonal entries equal to
`maximalSeqStepDist n u k`. -/
theorem exists_domain_qr_basis {n m : ℕ} (hm_le : m ≤ n)
    (u : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
    (hpos : ∀ k : Fin n, (k : ℕ) < m → 0 < maximalSeqStepDist n u k) :
    ∃ Q_dom ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      ∀ k : Fin n, (k : ℕ) < m →
        (∀ i : Fin n, (k : ℕ) < (i : ℕ) →
          (Matrix.toEuclideanLin Q_domᵀ (u k.succ - u 0)).ofLp i = 0) ∧
        (Matrix.toEuclideanLin Q_domᵀ (u k.succ - u 0)).ofLp k = maximalSeqStepDist n u k := by
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦ u k.succ - u 0
  let A_dom : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i k ↦ if (k : ℕ) < m then (v k).ofLp i else 0
  obtain ⟨Q_dom, hQ_dom, R_dom, hR_tri, hR_diag, hA_dom⟩ :=
    exists_orthogonal_mul_upperTriangular A_dom
  have hQtA : Q_domᵀ * A_dom = R_dom := by
    rw [hA_dom, ← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ_dom, Matrix.one_mul]
  let v' : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦ Matrix.toEuclideanLin Q_domᵀ (v k)
  have hv'_entry : ∀ k : Fin n, (k : ℕ) < m → ∀ i : Fin n, (v' k).ofLp i = R_dom i k := by
    intro k hk i
    rw [← hQtA]
    simp [v', A_dom, hk, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hv'_upper : ∀ k : Fin n, (k : ℕ) < m → ∀ i : Fin n, (k : ℕ) < (i : ℕ) →
      (v' k).ofLp i = 0 := fun k hk i hki ↦ by
    rw [hv'_entry k hk i]
    exact hR_tri hki
  have hv'_diag_nonneg : ∀ k : Fin n, (k : ℕ) < m → 0 ≤ (v' k).ofLp k := fun k hk ↦ by
    rw [hv'_entry k hk k]
    exact hR_diag k
  have hspan_and_diag : ∀ r : ℕ, r ≤ m →
      Submodule.span ℝ (v' '' {j : Fin n | (j : ℕ) < r}) = coordSpan n r ∧
      ∀ k : Fin n, (k : ℕ) < r → (v' k).ofLp k = maximalSeqStepDist n u k := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨?_, fun k hk ↦ by omega⟩
      simp [coordSpan]
    | succ r ih =>
      intro hr
      obtain ⟨hspan_r, hdiag_r⟩ := ih (Nat.le_of_succ_le hr)
      let k : Fin n := ⟨r, Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (le_trans hr hm_le)⟩
      have hk_lt_m : (k : ℕ) < m := hr
      have hiso : Isometry (Matrix.toEuclideanLin Q_domᵀ) :=
        isometry_toEuclideanLin_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hQ_dom)
      have himg_span :
          (Matrix.toEuclideanLin Q_domᵀ) ''
            (Submodule.span ℝ (v '' {j : Fin n | (j : ℕ) < r}) :
              Set (EuclideanSpace ℝ (Fin n))) =
            (Submodule.span ℝ (v' '' {j : Fin n | (j : ℕ) < r}) :
              Set (EuclideanSpace ℝ (Fin n))) := by
        rw [← Submodule.map_coe, LinearMap.map_span, Set.image_image]
      have hk_diag : (v' k).ofLp k = maximalSeqStepDist n u k := by
        rw [maximalSeqStepDist_def, infDist_prefixAffineSpan_eq]
        change (v' k).ofLp k =
          Metric.infDist (v k) (Submodule.span ℝ (v '' {j : Fin n | (j : ℕ) < r}) : Set _)
        rw [← Metric.infDist_image hiso, himg_span, hspan_r]
        exact (infDist_coordSpan_eq k (v' k) (hv'_upper k hk_lt_m)
          (hv'_diag_nonneg k hk_lt_m)).symm
      have hk_pos : 0 < (v' k).ofLp k := hk_diag.symm ▸ hpos k hk_lt_m
      refine ⟨le_antisymm ?_ ?_, fun j hj ↦ ?_⟩
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, hj, rfl⟩
        exact mem_coordSpan_iff.mpr fun i hi ↦
          hv'_upper j (lt_of_lt_of_le hj hr) i (lt_of_lt_of_le hj hi)
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, hj, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
        · have hj_mem : EuclideanSpace.single j (1 : ℝ) ∈ coordSpan n r :=
            Submodule.subset_span ⟨j, hj_lt, rfl⟩
          rw [← hspan_r] at hj_mem
          exact Submodule.span_mono (Set.image_mono fun t ht ↦ Nat.lt_succ_of_lt ht) hj_mem
        · obtain rfl : j = k := Fin.ext hj_eq
          let y : EuclideanSpace ℝ (Fin n) :=
            v' k - ((v' k).ofLp k) • EuclideanSpace.single k (1 : ℝ)
          have hy_coord : y ∈ coordSpan n r := mem_coordSpan_iff.mpr fun i hi ↦ by
            rcases eq_or_lt_of_le hi with hik | hik
            · obtain rfl : i = k := Fin.ext hik.symm; simp [y]
            · simp [y, hv'_upper k hk_lt_m i hik, show i ≠ k from fun h ↦ by subst h; omega]
          have hy_next : y ∈ Submodule.span ℝ (v' '' {t : Fin n | (t : ℕ) < r + 1}) :=
            Submodule.span_mono (Set.image_mono fun t ht ↦ Nat.lt_succ_of_lt ht)
              (hspan_r ▸ hy_coord)
          have hvk_next : v' k ∈ Submodule.span ℝ (v' '' {t : Fin n | (t : ℕ) < r + 1}) :=
            Submodule.subset_span ⟨k, Nat.lt_succ_self r, rfl⟩
          have hsmul_mem : ((v' k).ofLp k) • EuclideanSpace.single k (1 : ℝ) ∈
              Submodule.span ℝ (v' '' {t : Fin n | (t : ℕ) < r + 1}) := by
            rw [← show v' k - y = ((v' k).ofLp k) • EuclideanSpace.single k (1 : ℝ) by simp [y]]
            exact Submodule.sub_mem _ hvk_next hy_next
          simpa [inv_smul_smul₀ hk_pos.ne'] using
            Submodule.smul_mem _ ((v' k).ofLp k)⁻¹ hsmul_mem
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
        · exact hdiag_r j hj_lt
        · obtain rfl : j = k := Fin.ext hj_eq
          exact hk_diag
  refine ⟨Q_dom, hQ_dom, fun k hk ↦ ⟨hv'_upper k hk, (hspan_and_diag m le_rfl).2 k hk⟩⟩

/-- Real QR orthogonalization placing the first `m` image increments `w k` into upper-triangular
form with nonnegative diagonal entries. -/
theorem exists_codomain_qr {n m : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin n)) :
    ∃ Q_cod ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      ∀ k : Fin n, (k : ℕ) < m →
        (∀ i : Fin n, (k : ℕ) < (i : ℕ) → (Matrix.toEuclideanLin Q_codᵀ (w k)).ofLp i = 0) ∧
        0 ≤ (Matrix.toEuclideanLin Q_codᵀ (w k)).ofLp k := by
  let A_cod : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i k ↦ if (k : ℕ) < m then (w k).ofLp i else 0
  obtain ⟨Q_cod, hQ_cod, R_cod, hR_tri, hR_diag, hA_cod⟩ :=
    exists_orthogonal_mul_upperTriangular A_cod
  have hQtA : Q_codᵀ * A_cod = R_cod := by
    rw [hA_cod, ← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ_cod, Matrix.one_mul]
  refine ⟨Q_cod, hQ_cod, fun k hk ↦ ?_⟩
  have hentry : ∀ i : Fin n, (Matrix.toEuclideanLin Q_codᵀ (w k)).ofLp i = R_cod i k := by
    intro i
    rw [← hQtA]
    simp [A_cod, hk, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  exact ⟨fun i hki ↦ by rw [hentry i]; exact hR_tri hki, by rw [hentry k]; exact hR_diag k⟩

private lemma norm_sq_diff_le_of_abs_norm_diff {a b R ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbR : b ≤ R) (hεR : ε ≤ R) (hdiff : |a - b| ≤ ε) :
    |a ^ 2 - b ^ 2| ≤ 3 * R * ε := by
  have hab_le : a ≤ b + ε := by linarith [(abs_sub_le_iff.mp hdiff).1]
  have hsum : a + b ≤ 3 * R := by linarith
  have hsum_nonneg : 0 ≤ a + b := by linarith
  have hfac : |a ^ 2 - b ^ 2| = (a + b) * |a - b| := by
    rw [show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul, abs_of_nonneg hsum_nonneg]
  rw [hfac]
  calc (a + b) * |a - b| ≤ (3 * R) * ε :=
      mul_le_mul hsum hdiff (abs_nonneg _) (by linarith)
    _ = 3 * R * ε := by ring

private lemma inner_diff_le_of_isRoughIsometricEmbedding {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {u₀ : EuclideanSpace ℝ (Fin n)} (hu₀ : u₀ ∈ D)
    {R ε : ℝ} (hεR : ε ≤ R) (hR_bound : ∀ z ∈ D, ‖z - u₀‖ ≤ R)
    {f : D → EuclideanSpace ℝ (Fin n)} (hf : Metric.IsRoughIsometricEmbedding ε f) (x y : D) :
    |⟪f x - f ⟨u₀, hu₀⟩, f y - f ⟨u₀, hu₀⟩⟫ - ⟪x.1 - u₀, y.1 - u₀⟫| ≤ 6 * R * ε := by
  let p₀ : D := ⟨u₀, hu₀⟩
  have hR_nonneg : 0 ≤ R := (norm_nonneg _).trans (hR_bound u₀ hu₀)
  have hx_dist : |‖f x - f p₀‖ - ‖x.1 - u₀‖| ≤ ε :=
    (isRoughIsometricEmbedding_subtype_iff.mp hf).2 x p₀
  have hy_dist : |‖f y - f p₀‖ - ‖y.1 - u₀‖| ≤ ε :=
    (isRoughIsometricEmbedding_subtype_iff.mp hf).2 y p₀
  have hxy_dist : |‖(f x - f p₀) - (f y - f p₀)‖ - ‖(x.1 - u₀) - (y.1 - u₀)‖| ≤ ε := by
    simpa [sub_sub_sub_cancel_right] using (isRoughIsometricEmbedding_subtype_iff.mp hf).2 x y
  have hx_sq : |‖f x - f p₀‖ ^ 2 - ‖x.1 - u₀‖ ^ 2| ≤ 3 * R * ε :=
    norm_sq_diff_le_of_abs_norm_diff (norm_nonneg _) (norm_nonneg _) (hR_bound x.1 x.2)
      hεR hx_dist
  have hy_sq : |‖f y - f p₀‖ ^ 2 - ‖y.1 - u₀‖ ^ 2| ≤ 3 * R * ε :=
    norm_sq_diff_le_of_abs_norm_diff (norm_nonneg _) (norm_nonneg _) (hR_bound y.1 y.2)
      hεR hy_dist
  have hxy_bound : ‖(x.1 - u₀) - (y.1 - u₀)‖ ≤ 2 * R :=
    (norm_sub_le _ _).trans (by linarith [hR_bound x.1 x.2, hR_bound y.1 y.2])
  have hxy_sq : |‖(f x - f p₀) - (f y - f p₀)‖ ^ 2 - ‖(x.1 - u₀) - (y.1 - u₀)‖ ^ 2| ≤
      6 * R * ε := by
    have h := norm_sq_diff_le_of_abs_norm_diff (R := 2 * R) (norm_nonneg _) (norm_nonneg _)
      hxy_bound (by linarith) hxy_dist
    linarith
  have hpol1 := norm_sub_sq_real (f x - f p₀) (f y - f p₀)
  have hpol2 := norm_sub_sq_real (x.1 - u₀) (y.1 - u₀)
  have h2inner :
      2 * (⟪f x - f p₀, f y - f p₀⟫ - ⟪x.1 - u₀, y.1 - u₀⟫) =
        (‖f x - f p₀‖ ^ 2 - ‖x.1 - u₀‖ ^ 2) + (‖f y - f p₀‖ ^ 2 - ‖y.1 - u₀‖ ^ 2) -
          (‖(f x - f p₀) - (f y - f p₀)‖ ^ 2 - ‖(x.1 - u₀) - (y.1 - u₀)‖ ^ 2) := by
    linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [(abs_le.mp hx_sq).1, (abs_le.mp hy_sq).1, (abs_le.mp hxy_sq).2]
  · linarith [(abs_le.mp hx_sq).2, (abs_le.mp hy_sq).2, (abs_le.mp hxy_sq).1]

/-- Inner-product stability estimate in rotated coordinates for a
`Metric.IsRoughIsometricEmbedding ε` on a bounded domain `D`. -/
theorem rotated_inner_diff_le {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {u₀ : EuclideanSpace ℝ (Fin n)} (hu₀ : u₀ ∈ D) {R C ε : ℝ}
    (hR : 0 ≤ R) (hεR : ε ≤ R)
    (hR_bound : ∀ z ∈ D, ‖z - u₀‖ ≤ R)
    {Q_dom Q_cod : Matrix (Fin n) (Fin n) ℝ}
    (hQ_dom : Q_dom ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hQ_cod : Q_cod ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {f : D → EuclideanSpace ℝ (Fin n)} (hf : Metric.IsRoughIsometricEmbedding ε f) (x y : D)
    (hy_diff : ‖Matrix.toEuclideanLin Q_codᵀ (f y - f ⟨u₀, hu₀⟩) -
      Matrix.toEuclideanLin Q_domᵀ (y.1 - u₀)‖ ≤ C * ε) :
    |⟪Matrix.toEuclideanLin Q_codᵀ (f x - f ⟨u₀, hu₀⟩) -
        Matrix.toEuclideanLin Q_domᵀ (x.1 - u₀),
      Matrix.toEuclideanLin Q_domᵀ (y.1 - u₀)⟫| ≤ (6 * R + 2 * R * C) * ε := by
  let p₀ : D := ⟨u₀, hu₀⟩
  let gx' := Matrix.toEuclideanLin Q_codᵀ (f x - f p₀)
  let x' := Matrix.toEuclideanLin Q_domᵀ (x.1 - u₀)
  let gy' := Matrix.toEuclideanLin Q_codᵀ (f y - f p₀)
  let y' := Matrix.toEuclideanLin Q_domᵀ (y.1 - u₀)
  have hgx'_norm : ‖gx'‖ ≤ 2 * R := by
    rw [norm_toEuclideanLin_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hQ_cod)]
    have hd := (isRoughIsometricEmbedding_subtype_iff.mp hf).2 x p₀
    have hxR := hR_bound x.1 x.2
    linarith [(abs_sub_le_iff.mp hd).1]
  have hpol : |⟪gx', gy'⟫ - ⟪x', y'⟫| ≤ 6 * R * ε := by
    rw [inner_toEuclideanLin_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hQ_cod),
      inner_toEuclideanLin_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hQ_dom)]
    exact inner_diff_le_of_isRoughIsometricEmbedding hu₀ hεR hR_bound hf x y
  have hcs : |⟪gx', y' - gy'⟫| ≤ 2 * R * C * ε := by
    calc |⟪gx', y' - gy'⟫|
        ≤ ‖gx'‖ * ‖y' - gy'‖ := abs_real_inner_le_norm _ _
      _ = ‖gx'‖ * ‖gy' - y'‖ := by rw [norm_sub_rev]
      _ ≤ (2 * R) * (C * ε) :=
          mul_le_mul hgx'_norm hy_diff (norm_nonneg _) (by positivity)
      _ = 2 * R * C * ε := by ring
  have hsplit : ⟪gx' - x', y'⟫ = (⟪gx', gy'⟫ - ⟪x', y'⟫) + ⟪gx', y' - gy'⟫ := by
    rw [inner_sub_left, inner_sub_right]
    ring
  change |⟪gx' - x', y'⟫| ≤ (6 * R + 2 * R * C) * ε
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

/-- Forward-substitution coordinate bound: if `v'` is upper-triangular with strictly positive
diagonal entries on the first `m` columns, then small inner products `|⟪δ, v' j⟫| ≤ M * ε` for
`j < r` imply `|δ.ofLp j| ≤ B * ε` for `j < r`. -/
theorem exists_coord_bound_of_inner_bound {n m : ℕ} (hm_le : m ≤ n) {R : ℝ} (hR : 0 < R)
    (v' : Fin n → EuclideanSpace ℝ (Fin n))
    (hv'_upper : ∀ j : Fin n, (j : ℕ) < m → ∀ i : Fin n, (j : ℕ) < (i : ℕ) → (v' j).ofLp i = 0)
    (hv'_diag : ∀ j : Fin n, (j : ℕ) < m → 0 < (v' j).ofLp j)
    (hv'_norm : ∀ j : Fin n, (j : ℕ) < m → ‖v' j‖ ≤ R)
    (r : ℕ) (hr : r ≤ m) {M : ℝ} (hM : 0 < M) :
    ∃ B > 0, ∀ (δ : EuclideanSpace ℝ (Fin n)) (ε : ℝ), 0 ≤ ε →
      (∀ j : Fin n, (j : ℕ) < r → |⟪δ, v' j⟫| ≤ M * ε) →
      ∀ j : Fin n, (j : ℕ) < r → |δ.ofLp j| ≤ B * ε := by
  induction r with
  | zero =>
    exact ⟨1, zero_lt_one, fun _ _ _ _ j hj ↦ by omega⟩
  | succ r ih =>
    obtain ⟨B₀, hB₀_pos, hB₀⟩ := ih (Nat.le_of_succ_le hr)
    let k : Fin n := ⟨r, Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (le_trans hr hm_le)⟩
    have hk_lt_m : (k : ℕ) < m := hr
    have hk_pos : 0 < (v' k).ofLp k := hv'_diag k hk_lt_m
    let B₁ : ℝ := (M + (n : ℝ) * R * B₀) / (v' k).ofLp k
    have hB₁_pos : 0 < B₁ := by positivity
    refine ⟨max B₀ B₁, lt_of_lt_of_le hB₀_pos (le_max_left _ _),
      fun δ ε hε hinner j hj ↦ ?_⟩
    have hprev : ∀ i : Fin n, (i : ℕ) < r → |δ.ofLp i| ≤ B₀ * ε :=
      hB₀ δ ε hε (fun i hi ↦ hinner i (Nat.lt_succ_of_lt hi))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
    · exact (hprev j hj_lt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε)
    · have hjk : j = k := Fin.ext hj_eq
      subst hjk
      classical
      let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < r
      have hinner_eq : ⟪δ, v' k⟫ =
          δ.ofLp k * (v' k).ofLp k + ∑ i ∈ s, δ.ofLp i * (v' k).ofLp i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        have hsplit : ∑ i : Fin n, (v' k).ofLp i * δ.ofLp i =
            (v' k).ofLp k * δ.ofLp k + ∑ i ∈ s, (v' k).ofLp i * δ.ofLp i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          congr 1
          refine (Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hnot ↦ ?_)).symm
          · have hi_lt : (i : ℕ) < r := (Finset.mem_filter.mp hi).2
            exact Finset.mem_erase.mpr ⟨fun h ↦ by subst h; omega, Finset.mem_univ i⟩
          · have hik : i ≠ k := (Finset.mem_erase.mp hi).1
            have hnot_lt : r ≤ (i : ℕ) := by
              have h := mt (fun hlt : (i : ℕ) < r ↦
                Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩) hnot
              omega
            have hlt : (k : ℕ) < (i : ℕ) := lt_of_le_of_ne hnot_lt fun h ↦ hik (Fin.ext h.symm)
            simp [hv'_upper k hk_lt_m i hlt]
        rw [hsplit]
        ac_rfl
      have hsum_bound : |∑ i ∈ s, δ.ofLp i * (v' k).ofLp i| ≤ (n : ℝ) * R * B₀ * ε := by
        have hterm_le : ∀ i ∈ s, |δ.ofLp i * (v' k).ofLp i| ≤ R * B₀ * ε := fun i hi ↦ by
          rw [abs_mul]
          have hv_i : |(v' k).ofLp i| ≤ R :=
            (abs_ofLp_le_norm (v' k) i).trans (hv'_norm k hk_lt_m)
          calc |δ.ofLp i| * |(v' k).ofLp i|
              ≤ (B₀ * ε) * R :=
                mul_le_mul (hprev i (Finset.mem_filter.mp hi).2) hv_i (abs_nonneg _) (by positivity)
            _ = R * B₀ * ε := by ring
        have hcard : (s.card : ℝ) ≤ n := by
          exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin n))
        calc |∑ i ∈ s, δ.ofLp i * (v' k).ofLp i|
            ≤ ∑ i ∈ s, |δ.ofLp i * (v' k).ofLp i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ s, (R * B₀ * ε) := Finset.sum_le_sum hterm_le
          _ = (s.card : ℝ) * (R * B₀ * ε) := by simp
          _ ≤ (n : ℝ) * (R * B₀ * ε) := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (n : ℝ) * R * B₀ * ε := by ring
      have hprod_bound : (v' k).ofLp k * |δ.ofLp k| ≤ (M + (n : ℝ) * R * B₀) * ε := by
        have habs_prod : |δ.ofLp k * (v' k).ofLp k| ≤
            |⟪δ, v' k⟫| + |∑ i ∈ s, δ.ofLp i * (v' k).ofLp i| := by
          rw [show δ.ofLp k * (v' k).ofLp k =
            ⟪δ, v' k⟫ - ∑ i ∈ s, δ.ofLp i * (v' k).ofLp i by linarith]
          exact abs_sub _ _
        rw [abs_mul, abs_of_pos hk_pos, mul_comm] at habs_prod
        have hk_in := hinner k (Nat.lt_succ_self r)
        linarith
      have hk_bound : |δ.ofLp k| ≤ B₁ * ε := by
        rw [show B₁ * ε = ((M + (n : ℝ) * R * B₀) * ε) / (v' k).ofLp k by dsimp [B₁]; ring]
        exact (le_div_iff₀ hk_pos).mpr (by linarith)
      exact hk_bound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)

private lemma norm_sq_eq_diag_add_sum_prefix {n : ℕ} (k : Fin n) (z : EuclideanSpace ℝ (Fin n))
    (hz : ∀ i : Fin n, (k : ℕ) < (i : ℕ) → z.ofLp i = 0) :
    ‖z‖ ^ 2 = (z.ofLp k) ^ 2 +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (k : ℕ)), (z.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  congr 1
  refine (Finset.sum_subset (fun i hi ↦ Finset.mem_erase.mpr
    ⟨fun h ↦ by have := (Finset.mem_filter.mp hi).2; subst h; omega, Finset.mem_univ i⟩)
    (fun i hi hnot ↦ ?_)).symm
  have hik : i ≠ k := (Finset.mem_erase.mp hi).1
  have hnot_lt : ¬ (i : ℕ) < (k : ℕ) :=
    mt (fun hlt ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩) hnot
  have hlt : (k : ℕ) < (i : ℕ) := lt_of_le_of_ne (Nat.le_of_not_lt hnot_lt)
    fun h ↦ hik (Fin.ext h.symm)
  simp [hz i hlt]

private lemma diag_coord_diff_le_of_upper {n : ℕ} (k : Fin n)
    (w v : EuclideanSpace ℝ (Fin n)) {R B ε : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hw_upper : ∀ i : Fin n, (k : ℕ) < (i : ℕ) → w.ofLp i = 0)
    (hv_upper : ∀ i : Fin n, (k : ℕ) < (i : ℕ) → v.ofLp i = 0)
    (hw_nonneg : 0 ≤ w.ofLp k) (hv_pos : 0 < v.ofLp k)
    (hw_norm : ‖w‖ ≤ 2 * R) (hv_norm : ‖v‖ ≤ R)
    (htot_sq : |‖w‖ ^ 2 - ‖v‖ ^ 2| ≤ 3 * R * ε)
    (hoff : ∀ i : Fin n, (i : ℕ) < (k : ℕ) → |(w - v).ofLp i| ≤ B * ε) :
    |(w - v).ofLp k| ≤ ((3 * R + 3 * (n : ℝ) * R * B) / v.ofLp k) * ε := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < (k : ℕ)
  have hw_sq : ‖w‖ ^ 2 = (w.ofLp k) ^ 2 + ∑ i ∈ s, (w.ofLp i) ^ 2 := by
    simpa [s] using norm_sq_eq_diag_add_sum_prefix k w hw_upper
  have hv_sq : ‖v‖ ^ 2 = (v.ofLp k) ^ 2 + ∑ i ∈ s, (v.ofLp i) ^ 2 := by
    simpa [s] using norm_sq_eq_diag_add_sum_prefix k v hv_upper
  have hsum_sq : |∑ i ∈ s, (w.ofLp i ^ 2 - v.ofLp i ^ 2)| ≤ 3 * (n : ℝ) * R * B * ε := by
    have hterm_le : ∀ i ∈ s, |w.ofLp i ^ 2 - v.ofLp i ^ 2| ≤ 3 * R * B * ε := fun i hi ↦ by
      have hwi : |w.ofLp i| ≤ 2 * R := (abs_ofLp_le_norm w i).trans hw_norm
      have hvi : |v.ofLp i| ≤ R := (abs_ofLp_le_norm v i).trans hv_norm
      have hsum_i : |w.ofLp i + v.ofLp i| ≤ 3 * R := (abs_add_le _ _).trans (by linarith)
      have hdiff_i : |w.ofLp i - v.ofLp i| ≤ B * ε := hoff i (Finset.mem_filter.mp hi).2
      rw [show w.ofLp i ^ 2 - v.ofLp i ^ 2 =
        (w.ofLp i + v.ofLp i) * (w.ofLp i - v.ofLp i) by ring, abs_mul]
      calc |w.ofLp i + v.ofLp i| * |w.ofLp i - v.ofLp i|
          ≤ (3 * R) * (B * ε) := mul_le_mul hsum_i hdiff_i (abs_nonneg _) (by positivity)
        _ = 3 * R * B * ε := by ring
    have hcard : (s.card : ℝ) ≤ n := by
      exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin n))
    calc |∑ i ∈ s, (w.ofLp i ^ 2 - v.ofLp i ^ 2)|
        ≤ ∑ i ∈ s, |w.ofLp i ^ 2 - v.ofLp i ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ s, (3 * R * B * ε) := Finset.sum_le_sum hterm_le
      _ = (s.card : ℝ) * (3 * R * B * ε) := by simp
      _ ≤ (n : ℝ) * (3 * R * B * ε) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 3 * (n : ℝ) * R * B * ε := by ring
  have hdiag_sq_bound :
      |w.ofLp k ^ 2 - v.ofLp k ^ 2| ≤ (3 * R + 3 * (n : ℝ) * R * B) * ε := by
    rw [show w.ofLp k ^ 2 - v.ofLp k ^ 2 =
      (‖w‖ ^ 2 - ‖v‖ ^ 2) - ∑ i ∈ s, (w.ofLp i ^ 2 - v.ofLp i ^ 2) by
        rw [Finset.sum_sub_distrib]; linarith]
    exact (abs_sub _ _).trans (by linarith)
  have hsum_diag_nonneg : 0 ≤ w.ofLp k + v.ofLp k := by linarith
  have hprod_le : v.ofLp k * |(w - v).ofLp k| ≤ (3 * R + 3 * (n : ℝ) * R * B) * ε := by
    calc v.ofLp k * |(w - v).ofLp k|
        ≤ (w.ofLp k + v.ofLp k) * |w.ofLp k - v.ofLp k| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ = |w.ofLp k ^ 2 - v.ofLp k ^ 2| := by
          rw [show w.ofLp k ^ 2 - v.ofLp k ^ 2 =
            (w.ofLp k + v.ofLp k) * (w.ofLp k - v.ofLp k) by ring,
            abs_mul, abs_of_nonneg hsum_diag_nonneg]
      _ ≤ (3 * R + 3 * (n : ℝ) * R * B) * ε := hdiag_sq_bound
  rw [show ((3 * R + 3 * (n : ℝ) * R * B) / v.ofLp k) * ε =
    ((3 * R + 3 * (n : ℝ) * R * B) * ε) / v.ofLp k by ring]
  exact (le_div_iff₀ hv_pos).mpr (by linarith)

/-- Inductive vertex alignment bound: for any `Metric.IsRoughIsometricEmbedding ε` `f` and
upper-triangular codomain orientation `Q_cod`, the rotated image increments
`Q_codᵀ (f (u (j + 1)) - f (u 0))` remain within `C * ε` of `Q_domᵀ (u (j + 1) - u 0)` for
`j < r`. -/
theorem exists_vertex_diff_bound {n m : ℕ} (hm_le : m ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))} {u : Fin (n + 1) → EuclideanSpace ℝ (Fin n)}
    (hu : IsMaximalSequenceIn n D u) {R : ℝ} (hR : 0 < R)
    (hR_bound : ∀ z ∈ D, ‖z - u 0‖ ≤ R)
    {Q_dom : Matrix (Fin n) (Fin n) ℝ} (hQ_dom : Q_dom ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hv'_upper : ∀ j : Fin n, (j : ℕ) < m →
      ∀ i : Fin n, (j : ℕ) < (i : ℕ) →
        (Matrix.toEuclideanLin Q_domᵀ (u j.succ - u 0)).ofLp i = 0)
    (hv'_diag : ∀ j : Fin n, (j : ℕ) < m →
      0 < (Matrix.toEuclideanLin Q_domᵀ (u j.succ - u 0)).ofLp j)
    (r : ℕ) (hr : r ≤ m) :
    ∃ C > 0, ∀ (ε : ℝ), 0 ≤ ε → ε ≤ R →
      ∀ (f : D → EuclideanSpace ℝ (Fin n)), Metric.IsRoughIsometricEmbedding ε f →
      ∀ (Q_cod : Matrix (Fin n) (Fin n) ℝ), Q_cod ∈ Matrix.orthogonalGroup (Fin n) ℝ →
        (∀ j : Fin n, (j : ℕ) < m →
          (∀ i : Fin n, (j : ℕ) < (i : ℕ) →
            (Matrix.toEuclideanLin Q_codᵀ
              (f ⟨u j.succ, hu.mem j.succ⟩ - f ⟨u 0, hu.mem 0⟩)).ofLp i = 0) ∧
          0 ≤ (Matrix.toEuclideanLin Q_codᵀ
            (f ⟨u j.succ, hu.mem j.succ⟩ - f ⟨u 0, hu.mem 0⟩)).ofLp j) →
        ∀ j : Fin n, (j : ℕ) < r →
          ‖Matrix.toEuclideanLin Q_codᵀ (f ⟨u j.succ, hu.mem j.succ⟩ - f ⟨u 0, hu.mem 0⟩) -
            Matrix.toEuclideanLin Q_domᵀ (u j.succ - u 0)‖ ≤ C * ε := by
  let v' : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ Matrix.toEuclideanLin Q_domᵀ (u j.succ - u 0)
  have hv'_norm : ∀ j : Fin n, (j : ℕ) < m → ‖v' j‖ ≤ R := fun j _ ↦ by
    rw [norm_toEuclideanLin_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hQ_dom)]
    exact hR_bound (u j.succ) (hu.mem j.succ)
  induction r with
  | zero =>
    exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ j hj ↦ by omega⟩
  | succ r ih =>
    obtain ⟨C₀, hC₀_pos, hC₀⟩ := ih (Nat.le_of_succ_le hr)
    let M : ℝ := 6 * R + 2 * R * C₀
    have hM_pos : 0 < M := by positivity
    obtain ⟨B, hB_pos, hB⟩ :=
      exists_coord_bound_of_inner_bound hm_le hR v' hv'_upper hv'_diag hv'_norm
        r (Nat.le_of_succ_le hr) hM_pos
    let k : Fin n := ⟨r, Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (le_trans hr hm_le)⟩
    have hk_lt_m : (k : ℕ) < m := hr
    have hk_pos : 0 < (v' k).ofLp k := hv'_diag k hk_lt_m
    let B_diag : ℝ := (3 * R + 3 * (n : ℝ) * R * B) / (v' k).ofLp k
    have hB_diag_pos : 0 < B_diag := by positivity
    let B_coord : ℝ := max B B_diag
    let C₁ : ℝ := ((n : ℝ) + 1) * B_coord
    refine ⟨max C₀ C₁, lt_of_lt_of_le hC₀_pos (le_max_left _ _),
      fun ε hε hεR f hf Q_cod hQ_cod hw'_prop j hj ↦ ?_⟩
    let p₀ : D := ⟨u 0, hu.mem 0⟩
    let w' : Fin n → EuclideanSpace ℝ (Fin n) :=
      fun t ↦ Matrix.toEuclideanLin Q_codᵀ (f ⟨u t.succ, hu.mem t.succ⟩ - f p₀)
    have hprev : ∀ i : Fin n, (i : ℕ) < r → ‖w' i - v' i‖ ≤ C₀ * ε :=
      hC₀ ε hε hεR f hf Q_cod hQ_cod hw'_prop
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
    · exact (hprev j hj_lt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε)
    · have hjk : j = k := Fin.ext hj_eq
      subst hjk
      have hwk_norm : ‖w' k‖ ≤ 2 * R := by
        rw [norm_toEuclideanLin_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hQ_cod)]
        have hd := (isRoughIsometricEmbedding_subtype_iff.mp hf).2 ⟨u k.succ, hu.mem k.succ⟩ p₀
        have hkR := hR_bound (u k.succ) (hu.mem k.succ)
        linarith [(abs_sub_le_iff.mp hd).1]
      have hinner_k : ∀ i : Fin n, (i : ℕ) < r → |⟪w' k - v' k, v' i⟫| ≤ M * ε := fun i hi ↦
        rotated_inner_diff_le (hu.mem 0) hR.le hεR hR_bound hQ_dom hQ_cod hf
          ⟨u k.succ, hu.mem k.succ⟩ ⟨u i.succ, hu.mem i.succ⟩ (hprev i hi)
      have hoff_coord : ∀ i : Fin n, (i : ℕ) < r → |(w' k - v' k).ofLp i| ≤ B * ε :=
        hB (w' k - v' k) ε hε hinner_k
      have htot_sq : |‖w' k‖ ^ 2 - ‖v' k‖ ^ 2| ≤ 3 * R * ε := by
        rw [norm_toEuclideanLin_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hQ_cod),
          norm_toEuclideanLin_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hQ_dom)]
        exact norm_sq_diff_le_of_abs_norm_diff (norm_nonneg _) (norm_nonneg _)
          (hR_bound (u k.succ) (hu.mem k.succ)) hεR
          ((isRoughIsometricEmbedding_subtype_iff.mp hf).2 ⟨u k.succ, hu.mem k.succ⟩ p₀)
      have hdiag_coord : |(w' k - v' k).ofLp k| ≤ B_diag * ε :=
        diag_coord_diff_le_of_upper k (w' k) (v' k) hR.le hB_pos.le hε
          (hw'_prop k hk_lt_m).1 (hv'_upper k hk_lt_m) (hw'_prop k hk_lt_m).2 hk_pos
          hwk_norm (hv'_norm k hk_lt_m) htot_sq hoff_coord
      have hall_coord : ∀ i : Fin n, |(w' k - v' k).ofLp i| ≤ B_coord * ε := fun i ↦ by
        rcases lt_trichotomy (i : ℕ) r with hi_lt | hi_eq | hi_gt
        · exact (hoff_coord i hi_lt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε)
        · obtain rfl : i = k := Fin.ext hi_eq
          exact hdiag_coord.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)
        · have hwi0 : (w' k).ofLp i = 0 := (hw'_prop k hk_lt_m).1 i hi_gt
          have hvi0 : (v' k).ofLp i = 0 := hv'_upper k hk_lt_m i hi_gt
          simpa [hwi0, hvi0] using mul_nonneg (by positivity : 0 ≤ B_coord) hε
      have hnorm_k : ‖w' k - v' k‖ ≤ C₁ * ε :=
        (norm_le_of_forall_abs_ofLp_le (w' k - v' k) (by positivity) hall_coord).trans_eq
          (by dsimp [C₁]; ring)
      exact hnorm_k.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)

/-- Degenerate-dimension dichotomy: when `1 ≤ m < n` and all step distances from `m` onward
vanish under Väisälä's growth bounds, every point `x ∈ D` is either `u 0` or `u j.succ` for
some `j < m`. -/
theorem mem_singleton_or_prefix_of_lt {n m : ℕ} (hn : 1 ≤ n) (hm_one : 1 ≤ m)
    (hm_lt : m < n) {D : Set (EuclideanSpace ℝ (Fin n))}
    {u : Fin (n + 1) → EuclideanSpace ℝ (Fin n)} {K : ℝ}
    (hzero : ∀ k : Fin n, m ≤ (k : ℕ) → maximalSeqStepDist n u k = 0)
    (hi : ∀ k : Fin n, 1 ≤ (k : ℕ) → ‖u k.succ - u 0‖ ≤ K * maximalSeqStepDist n u k)
    (hii : D \ (Set.range fun k : Fin n ↦ u k.succ) ⊆
      Metric.closedBall (u 0)
        (K * maximalSeqStepDist n u ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    x = u 0 ∨ ∃ j : Fin n, (j : ℕ) < m ∧ x = u j.succ := by
  by_cases hmem : x ∈ Set.range fun k : Fin n ↦ u k.succ
  · rcases hmem with ⟨k, rfl⟩
    rcases lt_or_ge (k : ℕ) m with hk_lt | hk_ge
    · exact Or.inr ⟨k, hk_lt, rfl⟩
    · have hk_norm : ‖u k.succ - u 0‖ ≤ 0 := by
        simpa [hzero k hk_ge] using hi k (le_trans hm_one hk_ge)
      exact Or.inl (sub_eq_zero.mp (norm_le_zero_iff.mp hk_norm))
  · have hx_ball := hii ⟨hx, hmem⟩
    rw [hzero ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (by simp; omega), mul_zero,
      Metric.mem_closedBall, dist_le_zero] at hx_ball
    exact Or.inl hx_ball

/-- For a maximal sequence with positive initial step distance `h_0 > 0`, there is a cutoff
`1 ≤ m ≤ n` such that `h_k > 0` for `k < m` and `h_k = 0` for `k ≥ m`. -/
theorem exists_stepDist_pos_prefix {n : ℕ} (hn : 1 ≤ n)
    {D : Set (EuclideanSpace ℝ (Fin n))} {u : Fin (n + 1) → EuclideanSpace ℝ (Fin n)}
    (hu : IsMaximalSequenceIn n D u) (h0_pos : 0 < maximalSeqStepDist n u ⟨0, hn⟩) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
      (∀ k : Fin n, (k : ℕ) < m → 0 < maximalSeqStepDist n u k) ∧
      (∀ k : Fin n, m ≤ (k : ℕ) → maximalSeqStepDist n u k = 0) := by
  classical
  by_cases hall : ∀ k : Fin n, 0 < maximalSeqStepDist n u k
  · exact ⟨n, hn, le_rfl, fun k _ ↦ hall k, fun k hk ↦ by omega⟩
  · push Not at hall
    have hex_zero : ∃ r : ℕ, ∃ hr : r < n, maximalSeqStepDist n u ⟨r, hr⟩ = 0 :=
      let ⟨k, hk⟩ := hall; ⟨k.1, k.2, le_antisymm hk (maximalSeqStepDist_nonneg u k)⟩
    let m := Nat.find hex_zero
    obtain ⟨hm_lt, hm_zero⟩ := Nat.find_spec hex_zero
    have hm_ne_zero : m ≠ 0 := fun hm0 ↦ h0_pos.ne' <| by
      rwa [show (⟨0, hn⟩ : Fin n) = ⟨m, hm_lt⟩ from Fin.ext hm0.symm]
    refine ⟨m, Nat.one_le_iff_ne_zero.mpr hm_ne_zero, le_of_lt hm_lt,
      fun k hk ↦ lt_of_le_of_ne (maximalSeqStepDist_nonneg u k)
        (fun h ↦ Nat.find_min hex_zero hk ⟨k.2, h.symm⟩),
      fun k hk ↦ le_antisymm
        ((hu.maximalSeqStepDist_le_of_le (k₁ := ⟨m, hm_lt⟩) (k₂ := k) hk).trans_eq hm_zero)
        (maximalSeqStepDist_nonneg u k)⟩

end Helpers

end Papers.arxiv_2105_00179
