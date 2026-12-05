module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Matthew Copeland, Siu Wun Cheung,
   Kevin Huynh, Youngsoo Choi, "Reduced order models for Lagrangian hydrodynamics",
   arXiv:2104.11404, https://arxiv.org/abs/2104.11404, DOI:
   https://doi.org/10.1016/j.cma.2021.114259. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2104_11404.PodAndDeim
public import Papers.arxiv_2104_11404.ReducedOrderModel

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Time-Windowing Approach for Lagrangian Hydrodynamics ROMs

Formalization of Section 4 (time-windowing approach) and the multi-window error stacking setup
from Section 5 of Copeland, Cheung, Huynh, and Choi, *Reduced order models for Lagrangian
hydrodynamics* (`arXiv:2104.11404`), under standard Lean axioms.

Covers window partitions and uniform grids (`IsWindowPartition`, `uniformWindowGrid`), windowed
ROM/HR/SNS systems and multi-window error stacking (`windowError_stack_bound`), Euclidean and
mass-weighted window initial conditions with projection optimality (`windowInitWeighted`),
sample-count windowing and finite termination (`sampleWindowEndpoint`,
`exists_sampleWindowPartition`), per-window POD/SNS subspaces (`windowedSnapshotMatrix`,
`windowed_pod_sns_iff`), offset choices including parametric IDW interpolation (`idwInterpolate`),
and a concrete non-vacuity witness (`timeWindowing_nonvacuity_witness`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2104_11404

/-! ### 1. Time Window Partitions and Physical Time Windowing -/

section WindowPartitions
variable {N_w : ℕ} {tf : ℝ} {T : Fin (N_w + 1) → ℝ}

/-- Closed temporal interval `[T w, T (w + 1)]` for window index `w`. -/
def timeWindow (T : Fin (N_w + 1) → ℝ) (w : Fin N_w) : Set ℝ := Set.Icc (T w.castSucc) (T w.succ)
/-- Definitional unfolding of `timeWindow`. -/
theorem timeWindow_def (T : Fin (N_w + 1) → ℝ) (w : Fin N_w) :
    timeWindow T w = Set.Icc (T w.castSucc) (T w.succ) := by rfl
/-- Membership characterization for `timeWindow`. -/
@[simp, grind =]
theorem mem_timeWindow_iff (T : Fin (N_w + 1) → ℝ) (w : Fin N_w) (t : ℝ) :
    t ∈ timeWindow T w ↔ T w.castSucc ≤ t ∧ t ≤ T w.succ := by rfl

/-- Strictly increasing partition of `[0, tf]` into `N_w` windows (`T 0 = 0`, `T last = tf`). -/
def IsWindowPartition (tf : ℝ) (T : Fin (N_w + 1) → ℝ) : Prop :=
  T 0 = 0 ∧ T (Fin.last N_w) = tf ∧ StrictMono T
/-- Definitional unfolding of `IsWindowPartition`. -/
theorem isWindowPartition_def (tf : ℝ) (T : Fin (N_w + 1) → ℝ) :
    IsWindowPartition tf T = (T 0 = 0 ∧ T (Fin.last N_w) = tf ∧ StrictMono T) := by rfl
/-- Characterization of `IsWindowPartition`. -/
theorem isWindowPartition_iff (tf : ℝ) (T : Fin (N_w + 1) → ℝ) :
    IsWindowPartition tf T ↔ T 0 = 0 ∧ T (Fin.last N_w) = tf ∧ StrictMono T := by rfl

/-- Each window of a valid partition has strictly positive length. -/
theorem IsWindowPartition.endpoint_lt_succ (hT : IsWindowPartition tf T) (w : Fin N_w) :
    T w.castSucc < T w.succ := hT.2.2 Fin.castSucc_lt_succ
/-- Each window of a valid partition is nonempty. -/
theorem IsWindowPartition.timeWindow_nonempty (hT : IsWindowPartition tf T) (w : Fin N_w) :
    (timeWindow T w).Nonempty := Set.nonempty_Icc.mpr (hT.endpoint_lt_succ w).le
/-- A valid partition with at least one window has strictly positive final time. -/
theorem IsWindowPartition.tf_pos (hT : IsWindowPartition tf T) (hNw : 0 < N_w) : 0 < tf := by
  simpa only [hT.1, hT.2.1] using hT.2.2 (show (0 : Fin (N_w + 1)) < Fin.last N_w from hNw)

/-- The closed windows of a valid partition cover `[0, tf]` exactly. -/
theorem IsWindowPartition.iUnion_timeWindow_eq_Icc (hT : IsWindowPartition tf T) (hNw : 0 < N_w) :
    (⋃ w : Fin N_w, timeWindow T w) = Set.Icc 0 tf := by
  classical
  ext t; simp only [Set.mem_iUnion, mem_timeWindow_iff, Set.mem_Icc]
  refine ⟨fun ⟨w, hlo, hhi⟩ ↦
    ⟨(hT.1 ▸ hT.2.2.monotone (Fin.zero_le w.castSucc)).trans hlo,
      hhi.trans (hT.2.1 ▸ hT.2.2.monotone (Fin.le_last w.succ))⟩, fun ⟨ht0, httf⟩ ↦ ?_⟩
  by_cases htop : t = tf
  · refine ⟨⟨N_w - 1, by omega⟩, ?_, ?_⟩
    · simpa only [Fin.castSucc_mk, hT.2.1, htop] using
        hT.2.2.monotone (Fin.le_last (⟨N_w - 1, by omega⟩ : Fin (N_w + 1)))
    · rw [show (⟨N_w - 1, by omega⟩ : Fin N_w).succ = Fin.last N_w from
        Fin.ext (by simp [Fin.succ]; omega), hT.2.1, htop]
  · have htlt : t < tf := lt_of_le_of_ne httf htop
    let s : Finset (Fin (N_w + 1)) := Finset.univ.filter fun i ↦ T i ≤ t
    have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hT.1]⟩⟩
    let m := s.max' hs
    have hTm : T m ≤ t := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
    have hm_lt : m.1 < N_w := by
      by_contra hge
      rw [show m = Fin.last N_w from Fin.ext (by change m.1 = N_w; have := m.2; omega),
        hT.2.1] at hTm; linarith
    refine ⟨⟨m.1, hm_lt⟩, hTm, ?_⟩
    by_contra hgt; push Not at hgt
    have : m.1 + 1 ≤ m.1 := Finset.le_max' s (⟨m.1, hm_lt⟩ : Fin N_w).succ
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩)
    omega
/-- Adjacent windows intersect precisely at their shared boundary endpoint. -/
theorem IsWindowPartition.inter_timeWindow_adjacent (hT : IsWindowPartition tf T)
    {w₁ w₂ : Fin N_w} (hadj : w₁.1 + 1 = w₂.1) :
    timeWindow T w₁ ∩ timeWindow T w₂ = {T w₁.succ} := by
  have hcast : w₂.castSucc = w₁.succ := Fin.ext hadj.symm
  ext t; simp only [Set.mem_inter_iff, mem_timeWindow_iff, Set.mem_singleton_iff, hcast]
  exact ⟨fun ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ le_antisymm h1 h2, fun h ↦ by
    rw [h]; exact ⟨⟨(hT.endpoint_lt_succ w₁).le, le_rfl⟩,
      ⟨le_rfl, (hcast ▸ hT.endpoint_lt_succ w₂).le⟩⟩⟩
/-- Non-adjacent windows of a valid partition are disjoint. -/
theorem IsWindowPartition.disjoint_timeWindow_of_succ_lt (hT : IsWindowPartition tf T)
    {w₁ w₂ : Fin N_w} (hsep : w₁.1 + 1 < w₂.1) :
    Disjoint (timeWindow T w₁) (timeWindow T w₂) :=
  Set.disjoint_left.mpr fun _ ht₁ ht₂ ↦
    by linarith [ht₁.2, ht₂.1, hT.2.2 (show w₁.succ < w₂.castSucc from hsep)]

/-- Uniform partition grid `T_i = (i / N_w) * tf` on `[0, tf]`. -/
noncomputable def uniformWindowGrid (tf : ℝ) (N_w : ℕ) (i : Fin (N_w + 1)) : ℝ :=
  (i.1 : ℝ) / (N_w : ℝ) * tf
/-- Definitional unfolding of `uniformWindowGrid`. -/
theorem uniformWindowGrid_def (tf : ℝ) (N_w : ℕ) :
    uniformWindowGrid tf N_w = fun i ↦ (i.1 : ℝ) / (N_w : ℝ) * tf := by rfl
/-- Evaluation of `uniformWindowGrid` at endpoint `i`. -/
@[simp, grind =]
theorem uniformWindowGrid_apply (tf : ℝ) (N_w : ℕ) (i : Fin (N_w + 1)) :
    uniformWindowGrid tf N_w i = (i.1 : ℝ) / (N_w : ℝ) * tf := by rfl
/-- For `0 < tf` and `0 < N_w`, `uniformWindowGrid tf N_w` is a valid window partition. -/
theorem isWindowPartition_uniformWindowGrid (htf : 0 < tf) (hNw : 0 < N_w) :
    IsWindowPartition tf (uniformWindowGrid tf N_w) := by
  have hNwR : (0 : ℝ) < N_w := Nat.cast_pos.mpr hNw
  exact ⟨by simp, by simp [div_self hNwR.ne'], fun _ _ hij ↦
    mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hNwR) htf⟩
/-- Every window of `uniformWindowGrid tf N_w` has length `tf / N_w`. -/
theorem uniformWindowGrid_succ_sub (hNw : 0 < N_w) (w : Fin N_w) :
    uniformWindowGrid tf N_w w.succ - uniformWindowGrid tf N_w w.castSucc = tf / N_w := by
  have hNwR : (N_w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNw.ne'
  simp only [uniformWindowGrid_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  field_simp [hNwR]; ring
end WindowPartitions

/-! ### 2. Windowed ROM, Hyper-Reduced ROM, SNS Systems, and Multi-Window Stacking -/

section WindowedSystems
variable {N_V N_E N_w : ℕ} {n_v n_e n_x : Fin N_w → ℕ}
  (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
  (F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ)
  (T : Fin (N_w + 1) → ℝ)
  (vOS : Fin N_w → Fin N_V → ℝ) (eOS : Fin N_w → Fin N_E → ℝ) (xOS : Fin N_w → Fin N_V → ℝ)
  (Φ_v : ∀ w, Matrix (Fin N_V) (Fin (n_v w)) ℝ) (Φ_e : ∀ w, Matrix (Fin N_E) (Fin (n_e w)) ℝ)
  (Φ_x : ∀ w, Matrix (Fin N_V) (Fin (n_x w)) ℝ)
  (vHat : ∀ w, ℝ → Fin (n_v w) → ℝ) (eHat : ∀ w, ℝ → Fin (n_e w) → ℝ)
  (xHat : ∀ w, ℝ → Fin (n_x w) → ℝ)

/-- Overdetermined semidiscrete ROM system satisfied on every time window `timeWindow T w`. -/
def IsWindowedOverdeterminedROMSol : Prop :=
  ∀ w, IsOverdeterminedROMSol M_V M_E F (vOS w) (eOS w) (xOS w) (Φ_v w) (Φ_e w) (Φ_x w)
    (vHat w) (eHat w) (xHat w) (timeWindow T w)
/-- Definitional unfolding of `IsWindowedOverdeterminedROMSol`. -/
theorem isWindowedOverdeterminedROMSol_def :
    IsWindowedOverdeterminedROMSol M_V M_E F T vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat =
      ∀ w, IsOverdeterminedROMSol M_V M_E F (vOS w) (eOS w) (xOS w) (Φ_v w) (Φ_e w) (Φ_x w)
        (vHat w) (eHat w) (xHat w) (timeWindow T w) := by rfl
/-- Characterization of `IsWindowedOverdeterminedROMSol`. -/
theorem isWindowedOverdeterminedROMSol_iff :
    IsWindowedOverdeterminedROMSol M_V M_E F T vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat ↔
      ∀ w, IsOverdeterminedROMSol M_V M_E F (vOS w) (eOS w) (xOS w) (Φ_v w) (Φ_e w) (Φ_x w)
        (vHat w) (eHat w) (xHat w) (timeWindow T w) := by rfl
section WindowedHR
variable (P₁ : Fin N_w → Matrix (Fin N_V) (Fin N_V) ℝ) (P₂ : Fin N_w → Matrix (Fin N_E) (Fin N_E) ℝ)
/-- Windowed hyper-reduced semidiscrete ROM system with per-window offsets, reduced bases, and
oblique projectors `(P₁ w, P₂ w)` on each window `timeWindow T w`. -/
def IsWindowedROMHRSol : Prop :=
  ∀ w, IsSemidiscreteROMHRSol M_V M_E F (vOS w) (eOS w) (xOS w) (Φ_v w) (Φ_e w) (Φ_x w)
    (P₁ w) (P₂ w) (vHat w) (eHat w) (xHat w) (timeWindow T w)
/-- Definitional unfolding of `IsWindowedROMHRSol`. -/
theorem isWindowedROMHRSol_def :
    IsWindowedROMHRSol M_V M_E F T vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat P₁ P₂ =
      ∀ w, IsSemidiscreteROMHRSol M_V M_E F (vOS w) (eOS w) (xOS w) (Φ_v w) (Φ_e w) (Φ_x w)
        (P₁ w) (P₂ w) (vHat w) (eHat w) (xHat w) (timeWindow T w) := by rfl
/-- Characterization of `IsWindowedROMHRSol`. -/
theorem isWindowedROMHRSol_iff :
    IsWindowedROMHRSol M_V M_E F T vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat P₁ P₂ ↔
      ∀ w, IsSemidiscreteROMHRSol M_V M_E F (vOS w) (eOS w) (xOS w) (Φ_v w) (Φ_e w) (Φ_x w)
        (P₁ w) (P₂ w) (vHat w) (eHat w) (xHat w) (timeWindow T w) := by rfl
end WindowedHR
section WindowedSNS
variable {s₁ s₂ : Fin N_w → ℕ}
  (Φ_F1 : ∀ w, Matrix (Fin N_V) (Fin (n_v w)) ℝ) (Φ_Ftv : ∀ w, Matrix (Fin N_E) (Fin (n_e w)) ℝ)
  (Z₁ : ∀ w, Matrix (Fin N_V) (Fin (s₁ w)) ℝ) (Z₂ : ∀ w, Matrix (Fin N_E) (Fin (s₂ w)) ℝ)
/-- Windowed semidiscrete ROM-HR system under the per-window SNS simplification. -/
def IsWindowedROMSNSSol : Prop :=
  ∀ w, IsSemidiscreteROMSNSSol F (vOS w) (eOS w) (xOS w) (Φ_v w) (Φ_e w) (Φ_x w)
    (Φ_F1 w) (Φ_Ftv w) (Z₁ w) (Z₂ w) (vHat w) (eHat w) (xHat w) (timeWindow T w)
/-- Definitional unfolding of `IsWindowedROMSNSSol`. -/
theorem isWindowedROMSNSSol_def :
    IsWindowedROMSNSSol F T vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat Φ_F1 Φ_Ftv Z₁ Z₂ =
      ∀ w, IsSemidiscreteROMSNSSol F (vOS w) (eOS w) (xOS w) (Φ_v w) (Φ_e w) (Φ_x w)
        (Φ_F1 w) (Φ_Ftv w) (Z₁ w) (Z₂ w) (vHat w) (eHat w) (xHat w) (timeWindow T w) := by rfl
/-- Characterization of `IsWindowedROMSNSSol`. -/
theorem isWindowedROMSNSSol_iff :
    IsWindowedROMSNSSol F T vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat Φ_F1 Φ_Ftv Z₁ Z₂ ↔
      ∀ w, IsSemidiscreteROMSNSSol F (vOS w) (eOS w) (xOS w) (Φ_v w) (Φ_e w) (Φ_x w)
        (Φ_F1 w) (Φ_Ftv w) (Z₁ w) (Z₂ w) (vHat w) (eHat w) (xHat w) (timeWindow T w) := by rfl
end WindowedSNS
/-- Exact equivalence between `IsWindowedROMHRSol` and `IsWindowedROMSNSSol` under per-window SNS
subspace relations `Φ_F1 w = M_V * Φ_v w`, `Φ_Ftv w = M_E * Φ_e w` and DEIM oblique projectors. -/
theorem isWindowedROMHRSol_sns_iff {s₁ s₂ : Fin N_w → ℕ}
    {P₁ : Fin N_w → Matrix (Fin N_V) (Fin N_V) ℝ} {P₂ : Fin N_w → Matrix (Fin N_E) (Fin N_E) ℝ}
    {Φ_F1 : ∀ w, Matrix (Fin N_V) (Fin (n_v w)) ℝ} {Φ_Ftv : ∀ w, Matrix (Fin N_E) (Fin (n_e w)) ℝ}
    {Z₁ : ∀ w, Matrix (Fin N_V) (Fin (s₁ w)) ℝ} {Z₂ : ∀ w, Matrix (Fin N_E) (Fin (s₂ w)) ℝ}
    (hF1 : ∀ w, Φ_F1 w = M_V * Φ_v w) (hFtv : ∀ w, Φ_Ftv w = M_E * Φ_e w)
    (hP1 : ∀ w, P₁ w = deimObliqProj (Φ_F1 w) (Z₁ w))
    (hP2 : ∀ w, P₂ w = deimObliqProj (Φ_Ftv w) (Z₂ w)) (hMV : M_V.PosDef) (hME : M_E.PosDef)
    (hΦv : ∀ w, Function.Injective (Φ_v w).mulVec) (hΦe : ∀ w, Function.Injective (Φ_e w).mulVec) :
    IsWindowedROMHRSol M_V M_E F T vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat P₁ P₂ ↔
      IsWindowedROMSNSSol F T vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat Φ_F1 Φ_Ftv Z₁ Z₂ :=
  forall_congr' fun w ↦
    isSemidiscreteROMHRSol_sns_iff M_V M_E F (vOS w) (eOS w) (xOS w) (Φ_v w) (Φ_e w) (Φ_x w)
      (Φ_F1 w) (Φ_Ftv w) (Z₁ w) (Z₂ w) (vHat w) (eHat w) (xHat w) (timeWindow T w)
      (hF1 w) (hFtv w) (hP1 w) (hP2 w) hMV hME (hΦv w) (hΦe w)
end WindowedSystems

section MultiWindowStacking
/-- At a window boundary, the initial error of the new window is bounded by the final error of the
previous window plus the lifted state jump in `fullNorm M_V M_E`. -/
theorem windowed_error_transition_le {N_V N_E : ℕ}
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hV : M_V.PosSemidef) (hE : M_E.PosSemidef)
    (wFOM wPrev wNext : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) :
    fullNorm M_V M_E (wFOM - wNext) ≤
      fullNorm M_V M_E (wFOM - wPrev) + fullNorm M_V M_E (wPrev - wNext) := by
  rw [show wFOM - wNext = (wFOM - wPrev) + (wPrev - wNext) by abel]; exact fullNorm_add_le hV hE _ _
/-- Multi-window inductive error stacking bound across consecutive windows with amplification `A j`,
local error `B j`, and transition jump `J j`. -/
theorem windowError_stack_bound (eInit eEnd A B J : ℕ → ℝ)
    (hA : ∀ j, 0 ≤ A j) (hWin : ∀ j, eEnd j ≤ A j * eInit j + B j)
    (hStep : ∀ j, eInit (j + 1) ≤ eEnd j + J j) (k : ℕ) :
    eInit k ≤ (∏ i ∈ Finset.range k, A i) * eInit 0 +
      ∑ j ∈ Finset.range k, (∏ i ∈ Finset.Ico (j + 1) k, A i) * (B j + J j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : eInit (k + 1) ≤ A k * eInit k + (B k + J k) := by linarith [hStep k, hWin k]
    have h2 := mul_le_mul_of_nonneg_left ih (hA k)
    have hprod0 : A k * ((∏ i ∈ Finset.range k, A i) * eInit 0) =
        (∏ i ∈ Finset.range (k + 1), A i) * eInit 0 := by rw [Finset.prod_range_succ]; ring
    have hsum : A k * (∑ j ∈ Finset.range k, (∏ i ∈ Finset.Ico (j + 1) k, A i) * (B j + J j)) +
        (B k + J k) =
        ∑ j ∈ Finset.range (k + 1), (∏ i ∈ Finset.Ico (j + 1) (k + 1), A i) * (B j + J j) := by
      rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, one_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.prod_Ico_succ_top (Finset.mem_range.mp hj)]; ring
    linarith
/-- Zero-jump specialization of `windowError_stack_bound`. -/
theorem windowError_stack_bound_zero_jump (eInit eEnd A B : ℕ → ℝ)
    (hA : ∀ j, 0 ≤ A j) (hWin : ∀ j, eEnd j ≤ A j * eInit j + B j)
    (hStep : ∀ j, eInit (j + 1) ≤ eEnd j) (k : ℕ) :
    eInit k ≤ (∏ i ∈ Finset.range k, A i) * eInit 0 +
      ∑ j ∈ Finset.range k, (∏ i ∈ Finset.Ico (j + 1) k, A i) * B j := by
  simpa only [add_zero] using windowError_stack_bound eInit eEnd A B (fun _ ↦ 0) hA hWin
    (fun j ↦ by simpa only [add_zero] using hStep j) k
end MultiWindowStacking

/-! ### 3. Window Initial Conditions and Projection Optimality -/

section WindowInitialConditions
variable {N_V N_E n_v n_e n_x : ℕ}
  (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
  (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
  (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
  (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ)

/-- Euclidean-projected initial condition of a time window from a lifted previous-window state. -/
def windowInitEuclidean (wPrev : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) :
    (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ) :=
  (Φ_vᵀ *ᵥ (wPrev.1 - vOS), Φ_eᵀ *ᵥ (wPrev.2.1 - eOS), Φ_xᵀ *ᵥ (wPrev.2.2 - xOS))
/-- Definitional unfolding of `windowInitEuclidean`. -/
theorem windowInitEuclidean_def :
    windowInitEuclidean vOS eOS xOS Φ_v Φ_e Φ_x = fun wPrev ↦
      (Φ_vᵀ *ᵥ (wPrev.1 - vOS), Φ_eᵀ *ᵥ (wPrev.2.1 - eOS), Φ_xᵀ *ᵥ (wPrev.2.2 - xOS)) := by rfl
/-- Evaluation of `windowInitEuclidean`. -/
@[simp, grind =]
theorem windowInitEuclidean_apply (wPrev : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) :
    windowInitEuclidean vOS eOS xOS Φ_v Φ_e Φ_x wPrev =
      (Φ_vᵀ *ᵥ (wPrev.1 - vOS), Φ_eᵀ *ᵥ (wPrev.2.1 - eOS), Φ_xᵀ *ᵥ (wPrev.2.2 - xOS)) := by rfl

/-- Mass-weighted oblique-projected initial condition of a time window from `wPrev`. -/
noncomputable def windowInitWeighted (wPrev : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) :
    (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ) :=
  ((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (M_V *ᵥ (wPrev.1 - vOS))),
   (galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (M_E *ᵥ (wPrev.2.1 - eOS))),
   Φ_xᵀ *ᵥ (wPrev.2.2 - xOS))
/-- Definitional unfolding of `windowInitWeighted`. -/
theorem windowInitWeighted_def :
    windowInitWeighted M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x = fun wPrev ↦
      ((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (M_V *ᵥ (wPrev.1 - vOS))),
       (galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (M_E *ᵥ (wPrev.2.1 - eOS))),
       Φ_xᵀ *ᵥ (wPrev.2.2 - xOS)) := by rfl
/-- Evaluation of `windowInitWeighted`. -/
@[simp, grind =]
theorem windowInitWeighted_apply (wPrev : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) :
    windowInitWeighted M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x wPrev =
      ((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (M_V *ᵥ (wPrev.1 - vOS))),
       (galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (M_E *ᵥ (wPrev.2.1 - eOS))),
       Φ_xᵀ *ᵥ (wPrev.2.2 - xOS)) := by rfl

section LiftedInit
variable {n_v' n_e' n_x' : ℕ} (vOS' : Fin N_V → ℝ) (eOS' : Fin N_E → ℝ) (xOS' : Fin N_V → ℝ)
  (Φ_v' : Matrix (Fin N_V) (Fin n_v') ℝ) (Φ_e' : Matrix (Fin N_E) (Fin n_e') ℝ)
  (Φ_x' : Matrix (Fin N_V) (Fin n_x') ℝ)
  (wHatPrev : (Fin n_v' → ℝ) × (Fin n_e' → ℝ) × (Fin n_x' → ℝ))
private theorem mulVec_transpose_add_sub {N r r' : ℕ} (A : Matrix (Fin N) (Fin r) ℝ)
    (B : Matrix (Fin N) (Fin r') ℝ) (u₁ u₂ : Fin N → ℝ) (a : Fin r' → ℝ) :
    Aᵀ *ᵥ (u₁ + B *ᵥ a - u₂) = Aᵀ *ᵥ (u₁ - u₂) + (Aᵀ * B) *ᵥ a := by
  rw [show u₁ + B *ᵥ a - u₂ = (u₁ - u₂) + B *ᵥ a by abel, Matrix.mulVec_add, Matrix.mulVec_mulVec]
/-- Offline-precomputable expansion of `windowInitEuclidean` on a lifted previous-window state. -/
theorem windowInitEuclidean_liftedState :
    windowInitEuclidean vOS eOS xOS Φ_v Φ_e Φ_x
        (liftedState vOS' eOS' xOS' Φ_v' Φ_e' Φ_x' wHatPrev) =
      (Φ_vᵀ *ᵥ (vOS' - vOS) + (Φ_vᵀ * Φ_v') *ᵥ wHatPrev.1,
       Φ_eᵀ *ᵥ (eOS' - eOS) + (Φ_eᵀ * Φ_e') *ᵥ wHatPrev.2.1,
       Φ_xᵀ *ᵥ (xOS' - xOS) + (Φ_xᵀ * Φ_x') *ᵥ wHatPrev.2.2) := by
  simp only [windowInitEuclidean_apply, liftedState_def, liftedField_def, mulVec_transpose_add_sub]
/-- Offline-precomputable expansion of `windowInitWeighted` on a lifted previous-window state. -/
theorem windowInitWeighted_liftedState :
    windowInitWeighted M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x
        (liftedState vOS' eOS' xOS' Φ_v' Φ_e' Φ_x' wHatPrev) =
      (((galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ * M_V) *ᵥ (vOS' - vOS) +
          ((galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ * M_V * Φ_v') *ᵥ wHatPrev.1,
       ((galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ * M_E) *ᵥ (eOS' - eOS) +
          ((galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ * M_E * Φ_e') *ᵥ wHatPrev.2.1,
       Φ_xᵀ *ᵥ (xOS' - xOS) + (Φ_xᵀ * Φ_x') *ᵥ wHatPrev.2.2) := by
  have hW : ∀ {N r r' : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin N) (Fin r) ℝ)
      (B : Matrix (Fin N) (Fin r') ℝ) (u₁ u₂ : Fin N → ℝ) (a : Fin r' → ℝ),
      (galReducedMass M A)⁻¹ *ᵥ (Aᵀ *ᵥ (M *ᵥ (u₁ + B *ᵥ a - u₂))) =
        ((galReducedMass M A)⁻¹ * Aᵀ * M) *ᵥ (u₁ - u₂) +
          ((galReducedMass M A)⁻¹ * Aᵀ * M * B) *ᵥ a := fun M A B u₁ u₂ a ↦ by
    rw [show u₁ + B *ᵥ a - u₂ = (u₁ - u₂) + B *ᵥ a by abel]
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  simp only [windowInitWeighted_apply, liftedState_def, liftedField_def, hW,
    mulVec_transpose_add_sub]
end LiftedInit

/-- When `Φ_v`, `Φ_e` are mass-orthonormal, the reduced mass inverses in `windowInitWeighted`
vanish. -/
theorem windowInitWeighted_of_isQOrthonormal
    (hΦv : Matrix.IsQOrthonormal M_V Φ_v) (hΦe : Matrix.IsQOrthonormal M_E Φ_e)
    (wPrev : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) :
    windowInitWeighted M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x wPrev =
      (Φ_vᵀ *ᵥ (M_V *ᵥ (wPrev.1 - vOS)), Φ_eᵀ *ᵥ (M_E *ᵥ (wPrev.2.1 - eOS)),
       Φ_xᵀ *ᵥ (wPrev.2.2 - xOS)) := by
  simp only [windowInitWeighted_apply, galReducedMass_eq_one_of_isQOrthonormal hΦv,
    galReducedMass_eq_one_of_isQOrthonormal hΦe, inv_one, Matrix.one_mulVec]
/-- Under identity mass matrices and Euclidean-orthonormal bases, `windowInitWeighted` coincides
with `windowInitEuclidean`. -/
theorem windowInitWeighted_one_eq_euclidean
    (hΦv : Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_v)
    (hΦe : Matrix.IsQOrthonormal (1 : Matrix (Fin N_E) (Fin N_E) ℝ) Φ_e)
    (wPrev : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) :
    windowInitWeighted 1 1 vOS eOS xOS Φ_v Φ_e Φ_x wPrev =
      windowInitEuclidean vOS eOS xOS Φ_v Φ_e Φ_x wPrev := by
  rw [windowInitWeighted_of_isQOrthonormal 1 1 vOS eOS xOS Φ_v Φ_e Φ_x hΦv hΦe wPrev]
  simp only [windowInitEuclidean_apply, Matrix.one_mulVec]
/-- Lifted jump residual of `windowInitWeighted` equals the componentwise `galOrthProj` residual. -/
theorem sub_liftedState_windowInitWeighted
    (hΦx : Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_x)
    (wPrev : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) :
    wPrev - liftedState vOS eOS xOS Φ_v Φ_e Φ_x
        (windowInitWeighted M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x wPrev) =
      ((wPrev.1 - vOS) - galOrthProj M_V Φ_v *ᵥ (wPrev.1 - vOS),
       (wPrev.2.1 - eOS) - galOrthProj M_E Φ_e *ᵥ (wPrev.2.1 - eOS),
       (wPrev.2.2 - xOS) - galOrthProj 1 Φ_x *ᵥ (wPrev.2.2 - xOS)) := by
  have h1 : ∀ {N r : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin N) (Fin r) ℝ)
      (u u₀ : Fin N → ℝ), u - (u₀ + Φ *ᵥ ((galReducedMass M Φ)⁻¹ *ᵥ (Φᵀ *ᵥ (M *ᵥ (u - u₀))))) =
        (u - u₀) - galOrthProj M Φ *ᵥ (u - u₀) := fun M Φ u u₀ ↦ by
    rw [galOrthProj_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; abel
  have hx : galOrthProj (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_x *ᵥ (wPrev.2.2 - xOS) =
      Φ_x *ᵥ (Φ_xᵀ *ᵥ (wPrev.2.2 - xOS)) := by
    rw [galOrthProj_def, galReducedMass_eq_one_of_isQOrthonormal hΦx, inv_one, Matrix.mul_one,
      Matrix.mul_one, Matrix.mulVec_mulVec]
  ext i <;> simp only [Prod.fst_sub, Prod.snd_sub, liftedState_def, liftedField_def,
    windowInitWeighted_apply, h1, hx, sub_add_eq_sub_sub]

section Optimality
variable (hMV : M_V.PosDef) (hME : M_E.PosDef)
  (hΦv : Function.Injective Φ_v.mulVec) (hΦe : Function.Injective Φ_e.mulVec)
  (hΦx : Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_x)
  (wPrev : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ))
  (a : (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ))
include hMV hME hΦv hΦe hΦx

/-- Pythagorean decomposition of `fullNormSq M_V M_E` around the lifted `windowInitWeighted`. -/
theorem fullNormSq_pythagorean_windowInitWeighted :
    let wOpt := windowInitWeighted M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x wPrev
    fullNormSq M_V M_E (wPrev - liftedState vOS eOS xOS Φ_v Φ_e Φ_x a) =
      fullNormSq M_V M_E (wPrev - liftedState vOS eOS xOS Φ_v Φ_e Φ_x wOpt) +
      fullNormSq M_V M_E
        (liftedState vOS eOS xOS Φ_v Φ_e Φ_x wOpt - liftedState vOS eOS xOS Φ_v Φ_e Φ_x a) := by
  intro wOpt
  have hopt : ∀ {N r : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin N) (Fin r) ℝ)
      (u : Fin N → ℝ), galOrthProj M Φ *ᵥ u = Φ *ᵥ ((galReducedMass M Φ)⁻¹ *ᵥ (Φᵀ *ᵥ (M *ᵥ u))) :=
    fun _ _ _ ↦ by simp only [galOrthProj_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hopt_x : galOrthProj 1 Φ_x *ᵥ (wPrev.2.2 - xOS) = Φ_x *ᵥ wOpt.2.2 := by
    simp only [wOpt, windowInitWeighted_apply, galOrthProj_def,
      galReducedMass_eq_one_of_isQOrthonormal hΦx, inv_one, Matrix.mul_one, Matrix.mulVec_mulVec]
  have hsub_a : wPrev - liftedState vOS eOS xOS Φ_v Φ_e Φ_x a =
      ((wPrev.1 - vOS) - Φ_v *ᵥ a.1, (wPrev.2.1 - eOS) - Φ_e *ᵥ a.2.1,
       (wPrev.2.2 - xOS) - Φ_x *ᵥ a.2.2) := by
    ext <;> simp [liftedState_def, liftedField_def, sub_add_eq_sub_sub]
  rw [hsub_a, sub_liftedState_windowInitWeighted M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x hΦx wPrev,
    liftedState_sub, fullNormSq_eq_sum, fullNormSq_eq_sum, fullNormSq_eq_sum,
    qNormSq_pythagorean_galOrthProj hMV hΦv (wPrev.1 - vOS) a.1,
    qNormSq_pythagorean_galOrthProj hME hΦe (wPrev.2.1 - eOS) a.2.1,
    qNormSq_pythagorean_galOrthProj Matrix.PosDef.one hΦx.mulVec_injective (wPrev.2.2 - xOS) a.2.2,
    hopt M_V Φ_v (wPrev.1 - vOS), hopt M_E Φ_e (wPrev.2.1 - eOS), hopt_x]
  simp only [wOpt, windowInitWeighted_apply, Matrix.mulVec_sub]; ring
/-- Best-approximation optimality of `windowInitWeighted` in `fullNorm M_V M_E`. -/
theorem windowInitWeighted_minimizes_fullNorm :
    fullNorm M_V M_E (wPrev - liftedState vOS eOS xOS Φ_v Φ_e Φ_x
        (windowInitWeighted M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x wPrev)) ≤
      fullNorm M_V M_E (wPrev - liftedState vOS eOS xOS Φ_v Φ_e Φ_x a) := by
  rw [fullNorm_def, fullNorm_def]; refine Real.sqrt_le_sqrt ?_
  rw [fullNormSq_pythagorean_windowInitWeighted M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x
    hMV hME hΦv hΦe hΦx wPrev a]
  linarith [fullNormSq_nonneg hMV.posSemidef hME.posSemidef (liftedState vOS eOS xOS Φ_v Φ_e Φ_x
    (windowInitWeighted M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x wPrev) -
    liftedState vOS eOS xOS Φ_v Φ_e Φ_x a)]
/-- Componentwise best-approximation optimality of `windowInitWeighted` in `qNorm M_V`,
`qNorm M_E`, and `qNorm 1`. -/
theorem windowInitWeighted_minimizes_components :
    let wOpt := windowInitWeighted M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x wPrev
    Matrix.qNorm M_V (wPrev.1 - liftedField vOS Φ_v wOpt.1) ≤
      Matrix.qNorm M_V (wPrev.1 - liftedField vOS Φ_v a.1) ∧
    Matrix.qNorm M_E (wPrev.2.1 - liftedField eOS Φ_e wOpt.2.1) ≤
      Matrix.qNorm M_E (wPrev.2.1 - liftedField eOS Φ_e a.2.1) ∧
    Matrix.qNorm 1 (wPrev.2.2 - liftedField xOS Φ_x wOpt.2.2) ≤
      Matrix.qNorm 1 (wPrev.2.2 - liftedField xOS Φ_x a.2.2) := by
  dsimp only
  have hsub := sub_liftedState_windowInitWeighted M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x hΦx wPrev
  have hre : ∀ {N r : ℕ} (u u₀ : Fin N → ℝ) (Φ : Matrix (Fin N) (Fin r) ℝ) (c : Fin r → ℝ),
      u - liftedField u₀ Φ c = (u - u₀) - Φ *ᵥ c := fun _ _ _ _ ↦ by rw [liftedField_def]; abel
  have hv := congrArg Prod.fst hsub; have he := congrArg (fun p ↦ p.2.1) hsub
  have hx := congrArg (fun p ↦ p.2.2) hsub
  simp only [Prod.fst_sub, Prod.snd_sub, liftedState_def] at hv he hx
  exact ⟨by rw [hv, hre]; exact qNorm_sub_galOrthProj_le hMV hΦv _ _,
    by rw [he, hre]; exact qNorm_sub_galOrthProj_le hME hΦe _ _,
    by rw [hx, hre]; exact qNorm_sub_galOrthProj_le Matrix.PosDef.one hΦx.mulVec_injective _ _⟩
/-- Uniqueness of the `fullNorm M_V M_E`-optimal window initial condition. -/
theorem windowInitWeighted_minimizes_fullNorm_eq_iff :
    fullNorm M_V M_E (wPrev - liftedState vOS eOS xOS Φ_v Φ_e Φ_x a) =
        fullNorm M_V M_E (wPrev - liftedState vOS eOS xOS Φ_v Φ_e Φ_x
          (windowInitWeighted M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x wPrev)) ↔
      a = windowInitWeighted M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x wPrev := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  let wOpt := windowInitWeighted M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x wPrev
  have hsq : fullNormSq M_V M_E (wPrev - liftedState vOS eOS xOS Φ_v Φ_e Φ_x a) =
      fullNormSq M_V M_E (wPrev - liftedState vOS eOS xOS Φ_v Φ_e Φ_x wOpt) := by
    rw [← fullNorm_sq hMV.posSemidef hME.posSemidef, ← fullNorm_sq hMV.posSemidef hME.posSemidef,
      heq]
  rw [fullNormSq_pythagorean_windowInitWeighted M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x
    hMV hME hΦv hΦe hΦx wPrev a] at hsq
  have hdiff0 := (fullNorm_eq_zero_iff hMV hME).mp (by
    rw [fullNorm_def, show fullNormSq M_V M_E (liftedState vOS eOS xOS Φ_v Φ_e Φ_x wOpt -
      liftedState vOS eOS xOS Φ_v Φ_e Φ_x a) = 0 by linarith, Real.sqrt_zero])
  rw [liftedState_sub] at hdiff0
  have hv0 : Φ_v *ᵥ (wOpt.1 - a.1) = 0 := congrArg Prod.fst hdiff0
  have he0 : Φ_e *ᵥ (wOpt.2.1 - a.2.1) = 0 := congrArg (fun p ↦ p.2.1) hdiff0
  have hx0 : Φ_x *ᵥ (wOpt.2.2 - a.2.2) = 0 := congrArg (fun p ↦ p.2.2) hdiff0
  rw [Matrix.mulVec_sub, sub_eq_zero] at hv0 he0 hx0
  exact Prod.ext (hΦv hv0).symm (Prod.ext (hΦe he0).symm (hΦx.mulVec_injective hx0).symm)
end Optimality

/-- When all three reduced bases are Euclidean-orthonormal, `windowInitEuclidean` uniquely
minimizes the Euclidean window-boundary jump `fullNorm 1 1`. -/
theorem windowInitEuclidean_minimizes_fullNorm_one
    (hΦv : Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_v)
    (hΦe : Matrix.IsQOrthonormal (1 : Matrix (Fin N_E) (Fin N_E) ℝ) Φ_e)
    (hΦx : Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_x)
    (wPrev : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ))
    (a : (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)) :
    fullNorm 1 1 (wPrev - liftedState vOS eOS xOS Φ_v Φ_e Φ_x
        (windowInitEuclidean vOS eOS xOS Φ_v Φ_e Φ_x wPrev)) ≤
      fullNorm 1 1 (wPrev - liftedState vOS eOS xOS Φ_v Φ_e Φ_x a) ∧
    (fullNorm 1 1 (wPrev - liftedState vOS eOS xOS Φ_v Φ_e Φ_x a) =
        fullNorm 1 1 (wPrev - liftedState vOS eOS xOS Φ_v Φ_e Φ_x
          (windowInitEuclidean vOS eOS xOS Φ_v Φ_e Φ_x wPrev)) ↔
      a = windowInitEuclidean vOS eOS xOS Φ_v Φ_e Φ_x wPrev) := by
  rw [← windowInitWeighted_one_eq_euclidean vOS eOS xOS Φ_v Φ_e Φ_x hΦv hΦe wPrev]
  exact ⟨windowInitWeighted_minimizes_fullNorm 1 1 vOS eOS xOS Φ_v Φ_e Φ_x Matrix.PosDef.one
      Matrix.PosDef.one hΦv.mulVec_injective hΦe.mulVec_injective hΦx wPrev a,
    windowInitWeighted_minimizes_fullNorm_eq_iff 1 1 vOS eOS xOS Φ_v Φ_e Φ_x Matrix.PosDef.one
      Matrix.PosDef.one hΦv.mulVec_injective hΦe.mulVec_injective hΦx wPrev a⟩
/-- Exact continuity: if `wPrev` lies in the new affine trial space, `windowInitWeighted`
reproduces `wPrev` identically with zero jump. -/
theorem windowInitWeighted_exact_continuity (hMV : M_V.PosDef) (hME : M_E.PosDef)
    (hΦv : Function.Injective Φ_v.mulVec) (hΦe : Function.Injective Φ_e.mulVec)
    (hΦx : Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_x)
    {wPrev : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)}
    (hv : wPrev.1 - vOS ∈ reducedSubspace Φ_v) (he : wPrev.2.1 - eOS ∈ reducedSubspace Φ_e)
    (hx : wPrev.2.2 - xOS ∈ reducedSubspace Φ_x) :
    liftedState vOS eOS xOS Φ_v Φ_e Φ_x
        (windowInitWeighted M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x wPrev) = wPrev ∧
      fullNorm M_V M_E (wPrev - liftedState vOS eOS xOS Φ_v Φ_e Φ_x
        (windowInitWeighted M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x wPrev)) = 0 := by
  rcases (mem_reducedSubspace_iff Φ_v _).mp hv with ⟨av, hav⟩
  rcases (mem_reducedSubspace_iff Φ_e _).mp he with ⟨ae, hae⟩
  rcases (mem_reducedSubspace_iff Φ_x _).mp hx with ⟨ax, hax⟩
  have hkill : ∀ {N r : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} {Φ : Matrix (Fin N) (Fin r) ℝ}
      (hM : M.PosDef) (hΦ : Function.Injective Φ.mulVec) {u : Fin N → ℝ} {c : Fin r → ℝ},
      Φ *ᵥ c = u → u - galOrthProj M Φ *ᵥ u = 0 := by
    intro N r M Φ hM hΦ u c hc
    rw [← hc, Matrix.mulVec_mulVec, galOrthProj_mul_left hM hΦ, sub_self]
  have hzero : wPrev - liftedState vOS eOS xOS Φ_v Φ_e Φ_x
      (windowInitWeighted M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x wPrev) = 0 := by
    rw [sub_liftedState_windowInitWeighted M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x hΦx wPrev,
      hkill hMV hΦv hav, hkill hME hΦe hae, hkill Matrix.PosDef.one hΦx.mulVec_injective hax]; rfl
  exact ⟨(sub_eq_zero.mp hzero).symm, by rw [hzero, fullNorm_zero]⟩
end WindowInitialConditions

/-! ### 4. Sample-Count Time Windowing -/

section SampleCountWindowing

/-- Valid discrete FOM time grid `{t^n}_{n=0}^{N_t}` starting at `0`, ending at `tf`, and
strictly increasing up to step `N_t`. -/
def IsFOMTimeGrid (tf : ℝ) (N_t : ℕ) (tGrid : ℕ → ℝ) : Prop :=
  tGrid 0 = 0 ∧ tGrid N_t = tf ∧ ∀ i j, i < j → j ≤ N_t → tGrid i < tGrid j
/-- Definitional unfolding of `IsFOMTimeGrid`. -/
theorem isFOMTimeGrid_def (tf : ℝ) (N_t : ℕ) (tGrid : ℕ → ℝ) :
    IsFOMTimeGrid tf N_t tGrid =
      (tGrid 0 = 0 ∧ tGrid N_t = tf ∧ ∀ i j, i < j → j ≤ N_t → tGrid i < tGrid j) := by rfl
/-- Characterization of `IsFOMTimeGrid`. -/
theorem isFOMTimeGrid_iff (tf : ℝ) (N_t : ℕ) (tGrid : ℕ → ℝ) :
    IsFOMTimeGrid tf N_t tGrid ↔
      tGrid 0 = 0 ∧ tGrid N_t = tf ∧ ∀ i j, i < j → j ≤ N_t → tGrid i < tGrid j := by rfl

/-- Extended FOM time grid equal to `tGrid n` for `n ≤ N_t` and constantly `tf` for `n ≥ N_t`. -/
def extTimeGrid (tGrid : ℕ → ℝ) (tf : ℝ) (N_t : ℕ) (n : ℕ) : ℝ := if n ≤ N_t then tGrid n else tf
/-- Definitional unfolding of `extTimeGrid`. -/
theorem extTimeGrid_def (tGrid : ℕ → ℝ) (tf : ℝ) (N_t : ℕ) :
    extTimeGrid tGrid tf N_t = fun n ↦ if n ≤ N_t then tGrid n else tf := by rfl
/-- Evaluation of `extTimeGrid`. -/
@[simp, grind =]
theorem extTimeGrid_apply (tGrid : ℕ → ℝ) (tf : ℝ) (N_t n : ℕ) :
    extTimeGrid tGrid tf N_t n = if n ≤ N_t then tGrid n else tf := by rfl

/-- Latest FOM step index `j < N_t` strictly preceding `Tprev`, or `0` when no such index exists. -/
noncomputable def latestStepBefore (tGrid : ℕ → ℝ) (N_t : ℕ) (Tprev : ℝ) : ℕ := by
  classical
  exact if h : ((Finset.range N_t).filter fun j ↦ tGrid j < Tprev).Nonempty then
    ((Finset.range N_t).filter fun j ↦ tGrid j < Tprev).max' h else 0
/-- Definitional unfolding of `latestStepBefore`. -/
theorem latestStepBefore_def (tGrid : ℕ → ℝ) (N_t : ℕ) (Tprev : ℝ) :
    latestStepBefore tGrid N_t Tprev = by
      classical
      exact if h : ((Finset.range N_t).filter fun j ↦ tGrid j < Tprev).Nonempty then
        ((Finset.range N_t).filter fun j ↦ tGrid j < Tprev).max' h else 0 := by rfl

section SingleGrid
variable {tf : ℝ} {N_t : ℕ} {tGrid : ℕ → ℝ}
private theorem IsFOMTimeGrid.le_of_le (hg : IsFOMTimeGrid tf N_t tGrid) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ N_t) : tGrid i ≤ tGrid j :=
  (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hg.2.2 i j hlt hj).le
private theorem IsFOMTimeGrid.N_t_pos (hg : IsFOMTimeGrid tf N_t tGrid) (htf : 0 < tf) : 0 < N_t :=
  Nat.pos_of_ne_zero fun h0 ↦ by subst h0; linarith [hg.1, hg.2.1]

/-- `extTimeGrid` equals `tf` for all `n ≥ N_t`. -/
theorem extTimeGrid_of_ge (htf : tGrid N_t = tf) {n : ℕ} (hn : N_t ≤ n) :
    extTimeGrid tGrid tf N_t n = tf := by
  simp only [extTimeGrid_apply]; split_ifs with h <;> [rw [le_antisymm h hn, htf]; rfl]
/-- `extTimeGrid` of a valid FOM time grid is monotone on `ℕ`. -/
theorem extTimeGrid_mono (hg : IsFOMTimeGrid tf N_t tGrid) :
    Monotone (extTimeGrid tGrid tf N_t) := fun i j hij ↦ by
  simp only [extTimeGrid_apply]
  split_ifs with hi hj <;>
    first | exact hg.le_of_le hij hj | exact hg.2.1 ▸ hg.le_of_le hi le_rfl | omega | exact le_rfl
/-- `extTimeGrid` of a valid FOM time grid never exceeds `tf`. -/
theorem extTimeGrid_le_tf (hg : IsFOMTimeGrid tf N_t tGrid) (n : ℕ) :
    extTimeGrid tGrid tf N_t n ≤ tf := by
  simp only [extTimeGrid_apply]
  split_ifs with h <;> [exact hg.2.1 ▸ hg.le_of_le h le_rfl; exact le_rfl]
/-- `extTimeGrid` is strictly below `tf` iff the step index is strictly below `N_t`. -/
theorem extTimeGrid_lt_tf_iff (hg : IsFOMTimeGrid tf N_t tGrid) (n : ℕ) :
    extTimeGrid tGrid tf N_t n < tf ↔ n < N_t :=
  ⟨fun hlt ↦ by by_contra hge; linarith [extTimeGrid_of_ge hg.2.1 (Nat.le_of_not_lt hge)],
   fun hlt ↦ by
     simp only [extTimeGrid_apply, hlt.le, ↓reduceIte]; exact hg.2.1 ▸ hg.2.2 n N_t hlt le_rfl⟩

/-- When `Tprev ≤ 0`, `latestStepBefore` returns `0` for any valid FOM grid. -/
theorem latestStepBefore_of_nonpos (hg : IsFOMTimeGrid tf N_t tGrid) {Tprev : ℝ} (hT : Tprev ≤ 0) :
    latestStepBefore tGrid N_t Tprev = 0 := by
  classical
  rw [latestStepBefore_def]; split_ifs with h
  · rcases h with ⟨j, hj⟩; simp only [Finset.mem_filter, Finset.mem_range] at hj
    linarith [hj.2, hg.1 ▸ hg.le_of_le (Nat.zero_le j) hj.1.le]
  · rfl
/-- `latestStepBefore` is monotone in `Tprev`. -/
theorem latestStepBefore_mono (tGrid : ℕ → ℝ) (N_t : ℕ) :
    Monotone (latestStepBefore tGrid N_t) := by
  classical
  intro T₁ T₂ hle; rw [latestStepBefore_def, latestStepBefore_def]; split_ifs with h₁ h₂
  · exact Finset.max'_subset h₁ fun j hj ↦ by
      simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, lt_of_lt_of_le hj.2 hle⟩
  · rcases h₁ with ⟨j, hj⟩; simp only [Finset.mem_filter] at hj
    exact absurd ⟨j, Finset.mem_filter.mpr ⟨hj.1, lt_of_lt_of_le hj.2 hle⟩⟩ h₂
  · exact Nat.zero_le _
  · exact le_rfl
/-- Defining bracket for `latestStepBefore`: when `0 < Tprev ≤ tf`, `j = latestStepBefore` satisfies
`j < N_t` and `tGrid j < Tprev ≤ tGrid (j + 1)`. -/
theorem latestStepBefore_bracket (hg : IsFOMTimeGrid tf N_t tGrid) {Tprev : ℝ}
    (hpos : 0 < Tprev) (hle : Tprev ≤ tf) :
    let j := latestStepBefore tGrid N_t Tprev
    j < N_t ∧ tGrid j < Tprev ∧ Tprev ≤ tGrid (j + 1) := by
  classical
  let s := (Finset.range N_t).filter fun j ↦ tGrid j < Tprev
  have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (hg.N_t_pos (lt_of_lt_of_le hpos hle)), by simpa [hg.1]⟩⟩
  have hdef : latestStepBefore tGrid N_t Tprev = s.max' hs := by
    rw [latestStepBefore_def]; simp only [s, hs, ↓reduceDIte]
  dsimp only; rw [hdef]
  have hmem : s.max' hs < N_t ∧ tGrid (s.max' hs) < Tprev := by
    simpa only [s, Finset.mem_filter, Finset.mem_range] using Finset.max'_mem s hs
  refine ⟨hmem.1, hmem.2, ?_⟩
  by_cases htop : s.max' hs + 1 = N_t
  · rw [htop, hg.2.1]; exact hle
  · by_contra hgt; push Not at hgt
    have := Finset.le_max' s (s.max' hs + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt⟩)
    omega
private theorem le_latestStepBefore_of_lt {j : ℕ} {Tprev : ℝ} (hjN : j < N_t)
    (hjt : tGrid j < Tprev) : j ≤ latestStepBefore tGrid N_t Tprev := by
  classical
  have hj : j ∈ (Finset.range N_t).filter fun i ↦ tGrid i < Tprev :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN, hjt⟩
  have hs : ((Finset.range N_t).filter fun i ↦ tGrid i < Tprev).Nonempty := ⟨j, hj⟩
  rw [latestStepBefore_def]; simp only [hs, ↓reduceDIte]; exact Finset.le_max' _ j hj
/-- Uniqueness characterization of `latestStepBefore` from its defining bracket. -/
theorem latestStepBefore_eq_of_bracket (hg : IsFOMTimeGrid tf N_t tGrid) {j : ℕ} {Tprev : ℝ}
    (hjN : j < N_t) (hlo : tGrid j < Tprev) (hhi : Tprev ≤ tGrid (j + 1)) :
    latestStepBefore tGrid N_t Tprev = j := by
  classical
  refine le_antisymm ?_ (le_latestStepBefore_of_lt hjN hlo)
  have hs : ((Finset.range N_t).filter fun i ↦ tGrid i < Tprev).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN, hlo⟩⟩
  rw [latestStepBefore_def]; simp only [hs, ↓reduceDIte]
  refine Finset.max'_le _ hs j fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  by_contra hgt; linarith [hi.2, hhi, hg.le_of_le (show j + 1 ≤ i by omega) hi.1.le]
end SingleGrid

section SampleEndpoint
variable {nParam : ℕ} [NeZero nParam]

section Defs
variable (N_sample : ℕ) (tf : ℝ) (N_t : Fin nParam → ℕ) (tGrid : Fin nParam → ℕ → ℝ)
/-- Recursive sequence of sample-count window endpoints `T_w` across `nParam ≥ 1` training
parameters: `T_0 = 0`, `T_{w+1} = min_k extTimeGrid k (latestStepBefore k T_w + N_sample + 1)`. -/
noncomputable def sampleWindowEndpoint : ℕ → ℝ
  | 0 => 0
  | w + 1 => Finset.univ.inf' Finset.univ_nonempty fun k : Fin nParam ↦
      extTimeGrid (tGrid k) tf (N_t k)
        (latestStepBefore (tGrid k) (N_t k) (sampleWindowEndpoint w) + N_sample + 1)
/-- Initial endpoint of sample-count windowing is `0`. -/
@[simp, grind =]
theorem sampleWindowEndpoint_zero : sampleWindowEndpoint N_sample tf N_t tGrid 0 = 0 := by rfl
/-- Recursive step equation of `sampleWindowEndpoint`. -/
theorem sampleWindowEndpoint_succ (w : ℕ) :
    sampleWindowEndpoint N_sample tf N_t tGrid (w + 1) =
      Finset.univ.inf' Finset.univ_nonempty fun k : Fin nParam ↦
        extTimeGrid (tGrid k) tf (N_t k)
          (latestStepBefore (tGrid k) (N_t k) (sampleWindowEndpoint N_sample tf N_t tGrid w) +
            N_sample + 1) := by rfl
end Defs

variable {N_sample : ℕ} {tf : ℝ} {N_t : Fin nParam → ℕ} {tGrid : Fin nParam → ℕ → ℝ}

/-- Every sample-count window endpoint lies in `[0, tf]`. -/
theorem sampleWindowEndpoint_mem_Icc (htf : 0 ≤ tf)
    (hGrid : ∀ k, IsFOMTimeGrid tf (N_t k) (tGrid k)) (w : ℕ) :
    sampleWindowEndpoint N_sample tf N_t tGrid w ∈ Set.Icc 0 tf := by
  cases w with
  | zero => exact ⟨le_rfl, htf⟩
  | succ w =>
    rw [sampleWindowEndpoint_succ]
    refine ⟨Finset.le_inf' _ _ fun k _ ↦ ?_, ?_⟩
    · have h0 : extTimeGrid (tGrid k) tf (N_t k) 0 = 0 := by simp [(hGrid k).1]
      exact h0 ▸ extTimeGrid_mono (hGrid k) (Nat.zero_le _)
    · obtain ⟨k⟩ := (inferInstance : Nonempty (Fin nParam))
      exact (Finset.inf'_le _ (Finset.mem_univ k)).trans (extTimeGrid_le_tf (hGrid k) _)
/-- Every sample-count window endpoint is bounded above by `tf`. -/
theorem sampleWindowEndpoint_le_tf (htf : 0 ≤ tf)
    (hGrid : ∀ k, IsFOMTimeGrid tf (N_t k) (tGrid k)) (w : ℕ) :
    sampleWindowEndpoint N_sample tf N_t tGrid w ≤ tf :=
  (sampleWindowEndpoint_mem_Icc htf hGrid w).2

private theorem sampleWindowEndpoint_le_succ (htf : 0 ≤ tf)
    (hGrid : ∀ k, IsFOMTimeGrid tf (N_t k) (tGrid k)) (w : ℕ) :
    sampleWindowEndpoint N_sample tf N_t tGrid w ≤
      sampleWindowEndpoint N_sample tf N_t tGrid (w + 1) := by
  set T := sampleWindowEndpoint N_sample tf N_t tGrid
  have hmem : T w ∈ Set.Icc 0 tf := sampleWindowEndpoint_mem_Icc htf hGrid w
  rw [show T (w + 1) = _ from sampleWindowEndpoint_succ ..]; refine Finset.le_inf' _ _ fun k _ ↦ ?_
  rcases eq_or_lt_of_le hmem.1 with h0 | hpos
  · rw [← h0, show (0 : ℝ) = extTimeGrid (tGrid k) tf (N_t k) 0 by simp [(hGrid k).1]]
    exact extTimeGrid_mono (hGrid k) (Nat.zero_le _)
  · have hbr := latestStepBefore_bracket (hGrid k) hpos hmem.2
    have hstep1 : T w ≤ extTimeGrid (tGrid k) tf (N_t k)
        (latestStepBefore (tGrid k) (N_t k) (T w) + 1) := by
      simp only [extTimeGrid_apply, Nat.succ_le_of_lt hbr.1, ↓reduceIte]; exact hbr.2.2
    exact hstep1.trans (extTimeGrid_mono (hGrid k) (Nat.add_le_add_right (Nat.le_add_right _ _) 1))
/-- Sample-count window endpoints form a monotone sequence. -/
theorem sampleWindowEndpoint_mono (htf : 0 ≤ tf) (hGrid : ∀ k, IsFOMTimeGrid tf (N_t k) (tGrid k)) :
    Monotone (sampleWindowEndpoint N_sample tf N_t tGrid) :=
  monotone_nat_of_le_succ fun w ↦ sampleWindowEndpoint_le_succ htf hGrid w
/-- Strict progress while `T_w < tf`: for `1 ≤ N_sample`, `T_w < T_{w+1}`. -/
theorem sampleWindowEndpoint_lt_succ_of_lt_tf (hNs : 1 ≤ N_sample) (htf : 0 < tf)
    (hGrid : ∀ k, IsFOMTimeGrid tf (N_t k) (tGrid k))
    {w : ℕ} (hlt : sampleWindowEndpoint N_sample tf N_t tGrid w < tf) :
    sampleWindowEndpoint N_sample tf N_t tGrid w <
      sampleWindowEndpoint N_sample tf N_t tGrid (w + 1) := by
  set T := sampleWindowEndpoint N_sample tf N_t tGrid
  have hmem : T w ∈ Set.Icc 0 tf := sampleWindowEndpoint_mem_Icc htf.le hGrid w
  rw [show T (w + 1) = _ from sampleWindowEndpoint_succ ..]
  refine (Finset.lt_inf'_iff _).mpr fun k _ ↦ ?_
  set j := latestStepBefore (tGrid k) (N_t k) (T w)
  rcases eq_or_lt_of_le hmem.1 with h0 | hpos
  · rw [← h0]; by_cases hcap : j + N_sample + 1 ≤ N_t k
    · simp only [extTimeGrid_apply, hcap, ↓reduceIte]; rw [← (hGrid k).1]
      exact (hGrid k).2.2 0 _ (by omega) hcap
    · rw [extTimeGrid_of_ge (hGrid k).2.1 (by omega)]; exact htf
  · have hbr := latestStepBefore_bracket (hGrid k) hpos hmem.2
    by_cases hcap : j + N_sample + 1 ≤ N_t k
    · simp only [extTimeGrid_apply, hcap, ↓reduceIte]
      exact lt_of_le_of_lt hbr.2.2 ((hGrid k).2.2 (j + 1) (j + N_sample + 1) (by omega) hcap)
    · rw [extTimeGrid_of_ge (hGrid k).2.1 (by omega)]; exact hlt
/-- Once `sampleWindowEndpoint` reaches `tf`, subsequent endpoints stay fixed at `tf`. -/
theorem sampleWindowEndpoint_eq_tf_of_eq_tf (htf : 0 ≤ tf)
    (hGrid : ∀ k, IsFOMTimeGrid tf (N_t k) (tGrid k))
    {w : ℕ} (heq : sampleWindowEndpoint N_sample tf N_t tGrid w = tf) :
    sampleWindowEndpoint N_sample tf N_t tGrid (w + 1) = tf := by
  have hle := sampleWindowEndpoint_le_succ (N_sample := N_sample) htf hGrid w
  rw [heq] at hle; exact le_antisymm (sampleWindowEndpoint_le_tf htf hGrid (w + 1)) hle

private theorem sampleWindowEndpoint_sum_latestStep_ge (htf : 0 < tf)
    (hGrid : ∀ k, IsFOMTimeGrid tf (N_t k) (tGrid k)) :
    ∀ w : ℕ, sampleWindowEndpoint N_sample tf N_t tGrid w < tf →
      w * N_sample ≤ ∑ k : Fin nParam,
        latestStepBefore (tGrid k) (N_t k) (sampleWindowEndpoint N_sample tf N_t tGrid w) := by
  set T := sampleWindowEndpoint N_sample tf N_t tGrid
  intro w; induction w with
  | zero => intro _; simp
  | succ w ih =>
    intro hlt
    have hle_w : T w ≤ T (w + 1) := sampleWindowEndpoint_le_succ htf.le hGrid w
    have ih' := ih (lt_of_le_of_lt hle_w hlt)
    obtain ⟨kstar, -, hk0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun k : Fin nParam ↦
      extTimeGrid (tGrid k) tf (N_t k) (latestStepBefore (tGrid k) (N_t k) (T w) + N_sample + 1)
    set jstar := latestStepBefore (tGrid kstar) (N_t kstar) (T w)
    have hkstar : T (w + 1) = extTimeGrid (tGrid kstar) tf (N_t kstar) (jstar + N_sample + 1) :=
      (sampleWindowEndpoint_succ N_sample tf N_t tGrid w).trans hk0
    have hidx_lt : jstar + N_sample + 1 < N_t kstar :=
      (extTimeGrid_lt_tf_iff (hGrid kstar) _).mp (hkstar ▸ hlt)
    have hjump : jstar + N_sample ≤ latestStepBefore (tGrid kstar) (N_t kstar) (T (w + 1)) := by
      refine le_latestStepBefore_of_lt (by omega) ?_
      rw [hkstar]; simp only [extTimeGrid_apply, hidx_lt.le, ↓reduceIte]
      exact (hGrid kstar).2.2 (jstar + N_sample) (jstar + N_sample + 1) (by omega) hidx_lt.le
    have hsum_step : (∑ k, latestStepBefore (tGrid k) (N_t k) (T w)) + N_sample ≤
        ∑ k, latestStepBefore (tGrid k) (N_t k) (T (w + 1)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kstar),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ kstar)]
      have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ.erase kstar) ↦
        latestStepBefore_mono (tGrid k) (N_t k) hle_w
      omega
    have hmul : (w + 1) * N_sample = w * N_sample + N_sample := by ring
    omega
/-- Finite termination of sample-count time windowing with explicit step bound:
at `W = (∑ k, N_t k) / N_sample + 1`, the window endpoint has reached `tf`. -/
theorem sampleWindowEndpoint_terminates (hNs : 1 ≤ N_sample) (htf : 0 < tf)
    (hGrid : ∀ k, IsFOMTimeGrid tf (N_t k) (tGrid k)) :
    sampleWindowEndpoint N_sample tf N_t tGrid ((∑ k : Fin nParam, N_t k) / N_sample + 1) = tf := by
  set S := ∑ k : Fin nParam, N_t k; set W := S / N_sample + 1
  refine le_antisymm (sampleWindowEndpoint_le_tf htf.le hGrid W) ?_
  by_contra hlt; push Not at hlt
  have hge := sampleWindowEndpoint_sum_latestStep_ge (N_sample := N_sample) htf hGrid W hlt
  have hmem := sampleWindowEndpoint_mem_Icc (N_sample := N_sample) htf.le hGrid W
  have hle_sum : (∑ k, latestStepBefore (tGrid k) (N_t k)
      (sampleWindowEndpoint N_sample tf N_t tGrid W)) ≤ S :=
    Finset.sum_le_sum fun k _ ↦ (eq_or_lt_of_le hmem.1).elim
      (fun h0 ↦ by rw [latestStepBefore_of_nonpos (hGrid k) h0.ge]; exact Nat.zero_le _)
      fun hpos ↦ (latestStepBefore_bracket (hGrid k) hpos hmem.2).1.le
  have hmod := Nat.div_add_mod S N_sample; have hrem := Nat.mod_lt S (by omega : 0 < N_sample)
  have hW : W * N_sample = N_sample * (S / N_sample) + N_sample := by dsimp only [W]; ring
  omega
/-- Sample-count time windowing terminates at a minimal window count `N_w` (`1 ≤ N_w ≤
(∑ k, N_t k) / N_sample + 1`) yielding a valid strictly increasing `IsWindowPartition` of
`[0, tf]`. -/
theorem exists_sampleWindowPartition (hNs : 1 ≤ N_sample) (htf : 0 < tf)
    (hGrid : ∀ k, IsFOMTimeGrid tf (N_t k) (tGrid k)) :
    ∃ N_w : ℕ, 1 ≤ N_w ∧ N_w ≤ (∑ k : Fin nParam, N_t k) / N_sample + 1 ∧
      sampleWindowEndpoint N_sample tf N_t tGrid N_w = tf ∧
      (∀ w < N_w, sampleWindowEndpoint N_sample tf N_t tGrid w < tf) ∧
      IsWindowPartition tf
        (fun i : Fin (N_w + 1) ↦ sampleWindowEndpoint N_sample tf N_t tGrid i.1) := by
  classical
  set T := sampleWindowEndpoint N_sample tf N_t tGrid
  have hex : ∃ w, T w = tf := ⟨_, sampleWindowEndpoint_terminates hNs htf hGrid⟩
  let N_w := Nat.find hex; have hNw_eq : T N_w = tf := Nat.find_spec hex
  have hNw_pos : 1 ≤ N_w := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, show T 0 = 0 from sampleWindowEndpoint_zero ..] at hNw_eq; linarith
  have hlt_before : ∀ w < N_w, T w < tf := fun w hw ↦
    lt_of_le_of_ne (sampleWindowEndpoint_le_tf htf.le hGrid w) (Nat.find_min hex hw)
  have hstep : ∀ a b : ℕ, a < b → b ≤ N_w → T a < T b := fun a b hab hb ↦ by
    induction b with
    | zero => omega
    | succ b ih =>
      have hlt_b := sampleWindowEndpoint_lt_succ_of_lt_tf hNs htf hGrid (hlt_before b (by omega))
      exact (eq_or_lt_of_le (Nat.le_of_lt_succ hab)).elim (fun h ↦ h ▸ hlt_b)
        fun hlt ↦ lt_trans (ih hlt (by omega)) hlt_b
  exact ⟨N_w, hNw_pos, Nat.find_min' hex (sampleWindowEndpoint_terminates hNs htf hGrid), hNw_eq,
    hlt_before, ⟨sampleWindowEndpoint_zero .., hNw_eq, fun i j hij ↦ hstep i.1 j.1 hij (by omega)⟩⟩
end SampleEndpoint
end SampleCountWindowing

/-! ### 5. Temporally Local Solution Subspaces, Windowed POD, and SNS -/

section WindowedPodAndSns

/-- Snapshot count `N_s^w = ∑_k (r * (n_w(μ_k) - n_{w-1}(μ_k)) + 1)` collected in a time window. -/
def windowSnapshotCount {nParam : ℕ} (r : ℕ) (nPrev nCurr : Fin nParam → ℕ) : ℕ :=
  ∑ k : Fin nParam, (r * (nCurr k - nPrev k) + 1)
/-- Definitional unfolding of `windowSnapshotCount`. -/
theorem windowSnapshotCount_def {nParam : ℕ} (r : ℕ) (nPrev nCurr : Fin nParam → ℕ) :
    windowSnapshotCount r nPrev nCurr = ∑ k : Fin nParam, (r * (nCurr k - nPrev k) + 1) := by rfl
/-- Each training parameter contributes at least one snapshot, so `nParam ≤ windowSnapshotCount`. -/
theorem nParam_le_windowSnapshotCount {nParam : ℕ} (r : ℕ) (nPrev nCurr : Fin nParam → ℕ) :
    nParam ≤ windowSnapshotCount r nPrev nCurr := by
  calc nParam = ∑ _k : Fin nParam, 1 := by simp
    _ ≤ ∑ k : Fin nParam, (r * (nCurr k - nPrev k) + 1) := Finset.sum_le_sum fun _ _ ↦ by omega
/-- Closed form when every parameter takes the same step increment `m` in the window. -/
theorem windowSnapshotCount_uniform {nParam : ℕ} (r m : ℕ) {nPrev nCurr : Fin nParam → ℕ}
    (hstep : ∀ k, nCurr k - nPrev k = m) :
    windowSnapshotCount r nPrev nCurr = nParam * (r * m + 1) := by
  simp [windowSnapshotCount_def, hstep]

/-- Windowed centered snapshot matrix assembling parameter-specific offset-shifted FOM snapshots
`snaps j - uOS (paramOf j)` as columns. -/
def windowedSnapshotMatrix {N M nParam : ℕ} (uOS : Fin nParam → Fin N → ℝ)
    (paramOf : Fin M → Fin nParam) (snaps : Fin M → Fin N → ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦ snaps j i - uOS (paramOf j) i
/-- Definitional unfolding of `windowedSnapshotMatrix`. -/
theorem windowedSnapshotMatrix_def {N M nParam : ℕ} (uOS : Fin nParam → Fin N → ℝ)
    (paramOf : Fin M → Fin nParam) (snaps : Fin M → Fin N → ℝ) :
    windowedSnapshotMatrix uOS paramOf snaps =
      Matrix.of fun i j ↦ snaps j i - uOS (paramOf j) i := by rfl
/-- Entrywise evaluation of `windowedSnapshotMatrix`. -/
@[simp, grind =]
theorem windowedSnapshotMatrix_apply {N M nParam : ℕ} (uOS : Fin nParam → Fin N → ℝ)
    (paramOf : Fin M → Fin nParam) (snaps : Fin M → Fin N → ℝ) (i : Fin N) (j : Fin M) :
    windowedSnapshotMatrix uOS paramOf snaps i j = snaps j i - uOS (paramOf j) i := by rfl
/-- Parameter-independent offsets reduce `windowedSnapshotMatrix` to `centeredSnapshotMatrix`. -/
theorem windowedSnapshotMatrix_const_eq_centered {N M nParam : ℕ}
    (uOS₀ : Fin N → ℝ) (paramOf : Fin M → Fin nParam) (snaps : Fin M → Fin N → ℝ) :
    windowedSnapshotMatrix (fun _ ↦ uOS₀) paramOf snaps = centeredSnapshotMatrix uOS₀ snaps := by
  ext i j; simp [centeredSnapshotMatrix_apply]

/-- Per-window POD bases computed from windowed snapshot matrices are Euclidean-orthonormal. -/
theorem windowed_podBasis_isQOrthonormal {N N_w : ℕ} {M r : Fin N_w → ℕ}
    (hr : ∀ w, r w ≤ min N (M w)) (E : ∀ w : Fin N_w, Matrix (Fin N) (Fin (M w)) ℝ) (w : Fin N_w) :
    Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) (podBasis (hr w) (E w)) :=
  podBasis_isQOrthonormal (hr w) (E w)
/-- Per-window POD bases minimize the squared Frobenius projection error on each window's snapshot
matrix over all Euclidean-orthonormal bases of the same rank. -/
theorem windowed_podBasis_frobenius_optimal {N N_w : ℕ} {M r : Fin N_w → ℕ}
    (hr : ∀ w, r w ≤ min N (M w)) (E : ∀ w : Fin N_w, Matrix (Fin N) (Fin (M w)) ℝ) (w : Fin N_w)
    {Φ : Matrix (Fin N) (Fin (r w)) ℝ}
    (hΦ : Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) Φ) :
    frobeniusNormSq (E w - podBasis (hr w) (E w) * (podBasis (hr w) (E w))ᵀ * E w) ≤
      frobeniusNormSq (E w - Φ * Φᵀ * E w) := pod_frobenius_optimal (hr w) (E w) hΦ
/-- Combining per-window POD bases with SNS relations `Φ_F1 w = M_V * Φ_v w`,
`Φ_Ftv w = M_E * Φ_e w` gives positive-definite reduced mass matrices and exact equivalence
between the windowed hyper-reduced ROM and the windowed SNS system. -/
theorem windowed_pod_sns_iff {N_V N_E N_w : ℕ} {M_v M_e n_v n_e n_x s₁ s₂ : Fin N_w → ℕ}
    (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
    (F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ)
    (T : Fin (N_w + 1) → ℝ)
    (vOS : Fin N_w → Fin N_V → ℝ) (eOS : Fin N_w → Fin N_E → ℝ) (xOS : Fin N_w → Fin N_V → ℝ)
    (hr_v : ∀ w, n_v w ≤ min N_V (M_v w)) (hr_e : ∀ w, n_e w ≤ min N_E (M_e w))
    (E_v : ∀ w, Matrix (Fin N_V) (Fin (M_v w)) ℝ) (E_e : ∀ w, Matrix (Fin N_E) (Fin (M_e w)) ℝ)
    (Φ_x : ∀ w, Matrix (Fin N_V) (Fin (n_x w)) ℝ)
    (Z₁ : ∀ w, Matrix (Fin N_V) (Fin (s₁ w)) ℝ) (Z₂ : ∀ w, Matrix (Fin N_E) (Fin (s₂ w)) ℝ)
    (vHat : ∀ w, ℝ → Fin (n_v w) → ℝ) (eHat : ∀ w, ℝ → Fin (n_e w) → ℝ)
    (xHat : ∀ w, ℝ → Fin (n_x w) → ℝ) (hMV : M_V.PosDef) (hME : M_E.PosDef) :
    let Φ_v := fun w ↦ podBasis (hr_v w) (E_v w)
    let Φ_e := fun w ↦ podBasis (hr_e w) (E_e w)
    let Φ_F1 := fun w ↦ M_V * Φ_v w
    let Φ_Ftv := fun w ↦ M_E * Φ_e w
    (∀ w, (galReducedMass M_V (Φ_v w)).PosDef ∧ (galReducedMass M_E (Φ_e w)).PosDef) ∧
    (IsWindowedROMHRSol M_V M_E F T vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat
        (fun w ↦ deimObliqProj (Φ_F1 w) (Z₁ w)) (fun w ↦ deimObliqProj (Φ_Ftv w) (Z₂ w)) ↔
      IsWindowedROMSNSSol F T vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat Φ_F1 Φ_Ftv Z₁ Z₂) := by
  dsimp only
  have hΦv := fun w ↦ (podBasis_isQOrthonormal (hr_v w) (E_v w)).mulVec_injective
  have hΦe := fun w ↦ (podBasis_isQOrthonormal (hr_e w) (E_e w)).mulVec_injective
  exact ⟨fun w ↦ ⟨posDef_galReducedMass hMV (hΦv w), posDef_galReducedMass hME (hΦe w)⟩,
    isWindowedROMHRSol_sns_iff M_V M_E F T vOS eOS xOS _ _ Φ_x vHat eHat xHat
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hMV hME hΦv hΦe⟩
end WindowedPodAndSns

/-! ### 6. Window Offset Vector Choices and Parametric IDW Interpolation -/

section WindowOffsets
/-- Initial-state offset choice: reuse the initial condition `u₀` on every time window. -/
def initialStateOffset {N N_w : ℕ} (u₀ : Fin N → ℝ) (_w : Fin N_w) : Fin N → ℝ := u₀
/-- Definitional unfolding of `initialStateOffset`. -/
theorem initialStateOffset_def {N N_w : ℕ} (u₀ : Fin N → ℝ) :
    initialStateOffset (N_w := N_w) u₀ = fun _ ↦ u₀ := by rfl
/-- Evaluation of `initialStateOffset`. -/
@[simp, grind =]
theorem initialStateOffset_apply {N N_w : ℕ} (u₀ : Fin N → ℝ) (w : Fin N_w) :
    initialStateOffset u₀ w = u₀ := by rfl
/-- Under constant initial-state offsets, `windowInitWeighted` cancels the offsets and reduces to a
pure cross-basis linear map on the previous reduced coordinates. -/
theorem windowInitWeighted_initialStateOffset {N_V N_E N_w n_v n_e n_x n_v' n_e' n_x' : ℕ}
    (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
    (v₀ : Fin N_V → ℝ) (e₀ : Fin N_E → ℝ) (x₀ : Fin N_V → ℝ) (wPrevIdx wCurrIdx : Fin N_w)
    (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
    (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ) (Φ_v' : Matrix (Fin N_V) (Fin n_v') ℝ)
    (Φ_e' : Matrix (Fin N_E) (Fin n_e') ℝ) (Φ_x' : Matrix (Fin N_V) (Fin n_x') ℝ)
    (wHatPrev : (Fin n_v' → ℝ) × (Fin n_e' → ℝ) × (Fin n_x' → ℝ)) :
    windowInitWeighted M_V M_E (initialStateOffset v₀ wCurrIdx) (initialStateOffset e₀ wCurrIdx)
        (initialStateOffset x₀ wCurrIdx) Φ_v Φ_e Φ_x
        (liftedState (initialStateOffset v₀ wPrevIdx) (initialStateOffset e₀ wPrevIdx)
          (initialStateOffset x₀ wPrevIdx) Φ_v' Φ_e' Φ_x' wHatPrev) =
      (((galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ * M_V * Φ_v') *ᵥ wHatPrev.1,
       ((galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ * M_E * Φ_e') *ᵥ wHatPrev.2.1,
       (Φ_xᵀ * Φ_x') *ᵥ wHatPrev.2.2) := by
  rw [windowInitWeighted_liftedState]
  simp only [initialStateOffset_apply, sub_self, Matrix.mulVec_zero, zero_add]

/-- Previous-window offset choice: set the new window's offset vector to the lifted final state
of the previous window `uOSPrev + ΦPrev *ᵥ uHatPrevEnd`. -/
def prevWindowOffset {N r : ℕ} (uOSPrev : Fin N → ℝ) (ΦPrev : Matrix (Fin N) (Fin r) ℝ)
    (uHatPrevEnd : Fin r → ℝ) : Fin N → ℝ := liftedField uOSPrev ΦPrev uHatPrevEnd
/-- Definitional unfolding of `prevWindowOffset`. -/
theorem prevWindowOffset_def {N r : ℕ} (uOSPrev : Fin N → ℝ) (ΦPrev : Matrix (Fin N) (Fin r) ℝ)
    (uHatPrevEnd : Fin r → ℝ) :
    prevWindowOffset uOSPrev ΦPrev uHatPrevEnd = uOSPrev + ΦPrev *ᵥ uHatPrevEnd :=
  liftedField_def uOSPrev ΦPrev uHatPrevEnd

section PrevWindowProperties
variable {N_V N_E n_v n_e n_x n_v' n_e' n_x' : ℕ}
  (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
  (vOSPrev : Fin N_V → ℝ) (eOSPrev : Fin N_E → ℝ) (xOSPrev : Fin N_V → ℝ)
  (Φ_vPrev : Matrix (Fin N_V) (Fin n_v') ℝ) (Φ_ePrev : Matrix (Fin N_E) (Fin n_e') ℝ)
  (Φ_xPrev : Matrix (Fin N_V) (Fin n_x') ℝ)
  (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
  (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ)
  (wHatPrev : (Fin n_v' → ℝ) × (Fin n_e' → ℝ) × (Fin n_x' → ℝ))
/-- With previous-window offsets, `windowInitEuclidean` vanishes identically. -/
theorem windowInitEuclidean_prevWindowOffset :
    windowInitEuclidean (prevWindowOffset vOSPrev Φ_vPrev wHatPrev.1)
      (prevWindowOffset eOSPrev Φ_ePrev wHatPrev.2.1)
      (prevWindowOffset xOSPrev Φ_xPrev wHatPrev.2.2) Φ_v Φ_e Φ_x
      (liftedState vOSPrev eOSPrev xOSPrev Φ_vPrev Φ_ePrev Φ_xPrev wHatPrev) = 0 := by
  simp only [windowInitEuclidean_apply, liftedState_def, prevWindowOffset_def, liftedField_def,
    sub_self, Matrix.mulVec_zero]; rfl
/-- With previous-window offsets, `windowInitWeighted` vanishes identically. -/
theorem windowInitWeighted_prevWindowOffset :
    windowInitWeighted M_V M_E (prevWindowOffset vOSPrev Φ_vPrev wHatPrev.1)
      (prevWindowOffset eOSPrev Φ_ePrev wHatPrev.2.1)
      (prevWindowOffset xOSPrev Φ_xPrev wHatPrev.2.2) Φ_v Φ_e Φ_x
      (liftedState vOSPrev eOSPrev xOSPrev Φ_vPrev Φ_ePrev Φ_xPrev wHatPrev) = 0 := by
  simp only [windowInitWeighted_apply, liftedState_def, prevWindowOffset_def, liftedField_def,
    sub_self, Matrix.mulVec_zero]; rfl
/-- With previous-window offsets, both Euclidean and weighted projections reproduce the exact
lifted final state of the previous window with zero jump in `fullNorm M_V M_E`. -/
theorem fullNorm_jump_prevWindowOffset_eq_zero :
    let vOS := prevWindowOffset vOSPrev Φ_vPrev wHatPrev.1
    let eOS := prevWindowOffset eOSPrev Φ_ePrev wHatPrev.2.1
    let xOS := prevWindowOffset xOSPrev Φ_xPrev wHatPrev.2.2
    let wPrev := liftedState vOSPrev eOSPrev xOSPrev Φ_vPrev Φ_ePrev Φ_xPrev wHatPrev
    liftedState vOS eOS xOS Φ_v Φ_e Φ_x (windowInitWeighted M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x wPrev) =
      wPrev ∧
    liftedState vOS eOS xOS Φ_v Φ_e Φ_x (windowInitEuclidean vOS eOS xOS Φ_v Φ_e Φ_x wPrev) =
      wPrev ∧
    fullNorm M_V M_E (wPrev - liftedState vOS eOS xOS Φ_v Φ_e Φ_x
      (windowInitWeighted M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x wPrev)) = 0 ∧
    fullNorm M_V M_E (wPrev - liftedState vOS eOS xOS Φ_v Φ_e Φ_x
      (windowInitEuclidean vOS eOS xOS Φ_v Φ_e Φ_x wPrev)) = 0 := by
  dsimp only
  rw [windowInitWeighted_prevWindowOffset, windowInitEuclidean_prevWindowOffset, liftedState_zero,
    show (prevWindowOffset vOSPrev Φ_vPrev wHatPrev.1,
      prevWindowOffset eOSPrev Φ_ePrev wHatPrev.2.1,
      prevWindowOffset xOSPrev Φ_xPrev wHatPrev.2.2) =
      liftedState vOSPrev eOSPrev xOSPrev Φ_vPrev Φ_ePrev Φ_xPrev wHatPrev by
        simp only [liftedState_def, prevWindowOffset_def, liftedField_def],
    sub_self, fullNorm_zero]
  exact ⟨rfl, rfl, rfl, rfl⟩
end PrevWindowProperties

private theorem continuousAt_finset_sum {ι X M : Type*} [TopologicalSpace X]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → X → M} {x : X} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    rw [show (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y from
      funext fun y ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section IDWInterpolation
variable {D E : Type*}

section IDWDefs
variable [PseudoMetricSpace D] {nParam : ℕ}
/-- Inverse-distance weight `w_k(μ) = 1 / dist(μ, μ_k)^r` on a pseudometric parameter space. -/
noncomputable def idwWeight (r : ℝ) (μ μk : D) : ℝ := 1 / (dist μ μk) ^ r
/-- Definitional unfolding of `idwWeight`. -/
theorem idwWeight_def (r : ℝ) (μ μk : D) : idwWeight r μ μk = 1 / (dist μ μk) ^ r := by rfl
/-- Equivalent negative-power form `idwWeight r μ μk = dist(μ, μk) ^ (-r)`. -/
theorem idwWeight_eq_rpow_neg (r : ℝ) (μ μk : D) : idwWeight r μ μk = (dist μ μk) ^ (-r) := by
  rw [idwWeight_def, one_div, Real.rpow_neg dist_nonneg]
/-- `idwWeight` is strictly positive whenever `dist μ μk ≠ 0`. -/
theorem idwWeight_pos (r : ℝ) {μ μk : D} (h : dist μ μk ≠ 0) : 0 < idwWeight r μ μk :=
  div_pos one_pos (Real.rpow_pos_of_pos (lt_of_le_of_ne dist_nonneg h.symm) r)
/-- `idwWeight` is always nonnegative. -/
theorem idwWeight_nonneg (r : ℝ) (μ μk : D) : 0 ≤ idwWeight r μ μk :=
  div_nonneg zero_le_one (Real.rpow_nonneg dist_nonneg r)

/-- Normalized IDW weights depending solely on `(r, μs, μ)` (precomputable independently of the
interpolated vectors). -/
noncomputable def idwNormalizedWeight (r : ℝ) (μs : Fin nParam → D) (μ : D) (k : Fin nParam) :
    ℝ := by
  classical
  exact if h : ∃ j, dist μ (μs j) = 0 then if k = h.choose then 1 else 0
    else idwWeight r μ (μs k) / ∑ j : Fin nParam, idwWeight r μ (μs j)
/-- Definitional unfolding of `idwNormalizedWeight`. -/
theorem idwNormalizedWeight_def (r : ℝ) (μs : Fin nParam → D) (μ : D) (k : Fin nParam) :
    idwNormalizedWeight r μs μ k = by
      classical
      exact if h : ∃ j, dist μ (μs j) = 0 then if k = h.choose then 1 else 0
        else idwWeight r μ (μs k) / ∑ j : Fin nParam, idwWeight r μ (μs j) := by rfl

/-- Inverse distance weighting (IDW) parametric interpolant of stored offset vectors `vals`. -/
noncomputable def idwInterpolate [AddCommGroup E] [Module ℝ E] (r : ℝ) (μs : Fin nParam → D)
    (vals : Fin nParam → E) (μ : D) : E := by
  classical
  exact if h : ∃ k, dist μ (μs k) = 0 then vals h.choose
    else (∑ k : Fin nParam, idwWeight r μ (μs k))⁻¹ •
      ∑ k : Fin nParam, idwWeight r μ (μs k) • vals k
/-- Definitional unfolding of `idwInterpolate`. -/
theorem idwInterpolate_def [AddCommGroup E] [Module ℝ E] (r : ℝ) (μs : Fin nParam → D)
    (vals : Fin nParam → E) (μ : D) :
    idwInterpolate r μs vals μ = by
      classical
      exact if h : ∃ k, dist μ (μs k) = 0 then vals h.choose
        else (∑ k : Fin nParam, idwWeight r μ (μs k))⁻¹ •
          ∑ k : Fin nParam, idwWeight r μ (μs k) • vals k := by rfl

/-- The IDW weight denominator is strictly positive away from all training parameters. -/
theorem idwWeight_sum_pos [Nonempty (Fin nParam)] (r : ℝ) {μs : Fin nParam → D} {μ : D}
    (hne : ∀ k, dist μ (μs k) ≠ 0) : 0 < ∑ k : Fin nParam, idwWeight r μ (μs k) :=
  Finset.sum_pos (fun k _ ↦ idwWeight_pos r (hne k)) Finset.univ_nonempty
/-- Every normalized IDW weight is nonnegative. -/
theorem idwNormalizedWeight_nonneg (r : ℝ) (μs : Fin nParam → D) (μ : D) (k : Fin nParam) :
    0 ≤ idwNormalizedWeight r μs μ k := by
  classical
  rw [idwNormalizedWeight_def]
  split_ifs <;> first | exact zero_le_one | exact le_rfl |
    exact div_nonneg (idwWeight_nonneg r μ (μs k))
      (Finset.sum_nonneg fun j _ ↦ idwWeight_nonneg r μ (μs j))
/-- Every normalized IDW weight is strictly positive away from all training parameters. -/
theorem idwNormalizedWeight_pos [Nonempty (Fin nParam)] (r : ℝ) {μs : Fin nParam → D} {μ : D}
    (hne : ∀ k, dist μ (μs k) ≠ 0) (k : Fin nParam) : 0 < idwNormalizedWeight r μs μ k := by
  classical
  rw [idwNormalizedWeight_def]; simp only [show ¬ ∃ j, dist μ (μs j) = 0 by push Not; exact hne,
    ↓reduceDIte]
  exact div_pos (idwWeight_pos r (hne k)) (idwWeight_sum_pos r hne)
/-- Normalized IDW weights sum to `1` for every query parameter `μ`. -/
theorem sum_idwNormalizedWeight_eq_one [Nonempty (Fin nParam)]
    (r : ℝ) (μs : Fin nParam → D) (μ : D) : ∑ k : Fin nParam, idwNormalizedWeight r μs μ k = 1 := by
  classical
  simp only [idwNormalizedWeight_def]; split_ifs with h
  · simp
  · push Not at h; rw [← Finset.sum_div]; exact div_self (idwWeight_sum_pos r h).ne'

section IDWLinear
variable [AddCommGroup E] [Module ℝ E]
/-- Precomputable linear-combination representation of `idwInterpolate`: weights depend solely on
`(r, μs, μ)` and not on `vals`. -/
theorem idwInterpolate_eq_sum_normalized (r : ℝ) (μs : Fin nParam → D) (vals : Fin nParam → E)
    (μ : D) :
    idwInterpolate r μs vals μ = ∑ k : Fin nParam, idwNormalizedWeight r μs μ k • vals k := by
  classical
  rw [idwInterpolate_def]; simp only [idwNormalizedWeight_def]; split_ifs with h
  · simp
  · rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, div_eq_inv_mul]
/-- Exactness when `dist μ (μs k) = 0` and all coinciding nodes share the same stored value. -/
theorem idwInterpolate_eq_of_dist_eq_zero (r : ℝ) {μs : Fin nParam → D} {vals : Fin nParam → E}
    {μ : D} {k : Fin nParam} (hk : dist μ (μs k) = 0)
    (hcompat : ∀ j, dist μ (μs j) = 0 → vals j = vals k) : idwInterpolate r μs vals μ = vals k := by
  classical
  have hex : ∃ j, dist μ (μs j) = 0 := ⟨k, hk⟩
  rw [idwInterpolate_def]; simp only [hex, ↓reduceDIte]; exact hcompat hex.choose hex.choose_spec
/-- Convex hull membership: every IDW interpolant lies in `convexHull ℝ (Set.range vals)`. -/
theorem idwInterpolate_mem_convexHull [Nonempty (Fin nParam)] (r : ℝ) (μs : Fin nParam → D)
    (vals : Fin nParam → E) (μ : D) :
    idwInterpolate r μs vals μ ∈ convexHull ℝ (Set.range vals) := by
  rw [idwInterpolate_eq_sum_normalized]
  exact (convex_convexHull ℝ (Set.range vals)).sum_mem
    (fun k _ ↦ idwNormalizedWeight_nonneg r μs μ k) (sum_idwNormalizedWeight_eq_one r μs μ)
    (fun k _ ↦ subset_convexHull ℝ (Set.range vals) ⟨k, rfl⟩)
/-- Constant preservation: if all training offsets equal `c`, the IDW interpolant equals `c`. -/
theorem idwInterpolate_const [Nonempty (Fin nParam)] (r : ℝ) (μs : Fin nParam → D) (c : E)
    (μ : D) : idwInterpolate r μs (fun _ ↦ c) μ = c := by
  rw [idwInterpolate_eq_sum_normalized, ← Finset.sum_smul,
    sum_idwNormalizedWeight_eq_one r μs μ, one_smul]
/-- Additivity of `idwInterpolate` in the stored offset family `vals`. -/
theorem idwInterpolate_add (r : ℝ) (μs : Fin nParam → D) (vals₁ vals₂ : Fin nParam → E) (μ : D) :
    idwInterpolate r μs (vals₁ + vals₂) μ =
      idwInterpolate r μs vals₁ μ + idwInterpolate r μs vals₂ μ := by
  simp only [idwInterpolate_eq_sum_normalized, Pi.add_apply, smul_add, Finset.sum_add_distrib]
/-- Scalar homogeneity of `idwInterpolate` in the stored offset family `vals`. -/
theorem idwInterpolate_smul (r : ℝ) (μs : Fin nParam → D) (c : ℝ) (vals : Fin nParam → E) (μ : D) :
    idwInterpolate r μs (c • vals) μ = c • idwInterpolate r μs vals μ := by
  rw [idwInterpolate_eq_sum_normalized, idwInterpolate_eq_sum_normalized, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Pi.smul_apply, smul_comm]
end IDWLinear
end IDWDefs

section IDWMetric
variable [MetricSpace D] {nParam : ℕ}

/-- Reproductive exactness of IDW interpolation on a metric space with distinct training parameters:
`idwInterpolate r μs vals (μs k) = vals k`. -/
theorem idwInterpolate_reproductive [AddCommGroup E] [Module ℝ E] (r : ℝ) {μs : Fin nParam → D}
    (hinj : Function.Injective μs) (vals : Fin nParam → E) (k : Fin nParam) :
    idwInterpolate r μs vals (μs k) = vals k :=
  idwInterpolate_eq_of_dist_eq_zero r (dist_self _) fun _ hj ↦ by
    rw [hinj (dist_eq_zero.mp hj).symm]

/-- Continuity of each normalized IDW weight away from all training parameters. -/
theorem continuousAt_idwNormalizedWeight_of_forall_ne [Nonempty (Fin nParam)] (r : ℝ)
    {μs : Fin nParam → D} {μ : D} (hne : ∀ k, μ ≠ μs k) (k : Fin nParam) :
    ContinuousAt (fun x ↦ idwNormalizedWeight r μs x k) μ := by
  classical
  have hEq : (fun x ↦ idwNormalizedWeight r μs x k) =ᶠ[nhds μ]
      fun x ↦ idwWeight r x (μs k) / ∑ j : Fin nParam, idwWeight r x (μs j) := by
    filter_upwards [(isOpen_iInter_of_finite fun _ ↦ isOpen_ne).mem_nhds
      (Set.mem_iInter.mpr hne)] with x hx
    rw [idwNormalizedWeight_def]; simp only [show ¬ ∃ j, dist x (μs j) = 0 by
      push Not; exact fun j ↦ dist_ne_zero.mpr (Set.mem_iInter.mp hx j), ↓reduceDIte]
  have hcont_w : ∀ j : Fin nParam, ContinuousAt (fun x ↦ idwWeight r x (μs j)) μ := fun j ↦
    continuousAt_const.div ((continuous_id.dist continuous_const).continuousAt.rpow_const
      (Or.inl (dist_ne_zero.mpr (hne j)))) (Real.rpow_pos_of_pos (dist_pos.mpr (hne j)) r).ne'
  exact ((hcont_w k).div (continuousAt_finset_sum Finset.univ fun j _ ↦ hcont_w j)
    (idwWeight_sum_pos r fun j ↦ dist_ne_zero.mpr (hne j)).ne').congr hEq.symm

/-- Continuity of each normalized IDW weight at `μs k₀` when training parameters are distinct and
`0 < r`. -/
theorem continuousAt_idwNormalizedWeight_at_node {r : ℝ} (hr : 0 < r) {μs : Fin nParam → D}
    (hinj : Function.Injective μs) (k₀ k : Fin nParam) :
    ContinuousAt (fun x ↦ idwNormalizedWeight r μs x k) (μs k₀) := by
  classical
  let q : Fin nParam → D → ℝ := fun j x ↦ (dist x (μs k₀) / dist x (μs j)) ^ r
  let g : D → ℝ := fun x ↦
    (if k = k₀ then (1 : ℝ) else q k x) / (1 + ∑ j ∈ Finset.univ.erase k₀, q j x)
  have hq0 : ∀ j, q j (μs k₀) = 0 := fun _ ↦ by
    dsimp only [q]; rw [dist_self, zero_div, Real.zero_rpow hr.ne']
  have hsum0 : ∑ j ∈ Finset.univ.erase k₀, q j (μs k₀) = 0 := Finset.sum_eq_zero fun j _ ↦ hq0 j
  have hEq : (fun x ↦ idwNormalizedWeight r μs x k) =ᶠ[nhds (μs k₀)] g := by
    filter_upwards [(isOpen_biInter_finset fun _ _ ↦ isOpen_ne).mem_nhds
      (Set.mem_iInter₂.mpr fun _ hj hEq ↦ (Finset.mem_erase.mp hj).1 (hinj hEq.symm))] with x hx
    by_cases hx0 : x = μs k₀
    · subst hx0; have hex : ∃ j, dist (μs k₀) (μs j) = 0 := ⟨k₀, dist_self _⟩
      have hch : hex.choose = k₀ := hinj (dist_eq_zero.mp hex.choose_spec).symm
      rw [idwNormalizedWeight_def]; simp only [hex, ↓reduceDIte, hch]
      dsimp only [g]; rw [hsum0, add_zero, div_one]; split_ifs <;> [rfl; exact (hq0 k).symm]
    · have hnot : ¬ ∃ j, dist x (μs j) = 0 := by
        push Not; intro j; refine dist_ne_zero.mpr (if hj : j = k₀ then hj ▸ hx0 else
          Set.mem_iInter₂.mp hx j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
      rw [idwNormalizedWeight_def]; simp only [hnot, ↓reduceDIte]; dsimp only [g]
      have hd0 : 0 < (dist x (μs k₀)) ^ r := Real.rpow_pos_of_pos (dist_pos.mpr hx0) r
      have hmul : ∀ j, (dist x (μs k₀)) ^ r * idwWeight r x (μs j) = q j x := fun j ↦ by
        dsimp only [q]; rw [idwWeight_def, Real.div_rpow dist_nonneg dist_nonneg, mul_one_div]
      have hself : (dist x (μs k₀)) ^ r * idwWeight r x (μs k₀) = 1 := by
        rw [idwWeight_def, mul_one_div, div_self hd0.ne']
      have hden : (dist x (μs k₀)) ^ r * (∑ j, idwWeight r x (μs j)) =
          1 + ∑ j ∈ Finset.univ.erase k₀, q j x := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), mul_add, Finset.mul_sum, hself]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ hmul j
      have hnum : (dist x (μs k₀)) ^ r * idwWeight r x (μs k) = if k = k₀ then 1 else q k x := by
        split_ifs with hkk₀ <;> [exact hkk₀ ▸ hself; exact hmul k]
      rw [← mul_div_mul_left _ _ hd0.ne', hnum, hden]
  have hterm : ∀ j ∈ Finset.univ.erase k₀, ContinuousAt (q j) (μs k₀) := fun j hj ↦
    (Real.continuous_rpow_const hr.le).continuousAt.comp <|
      (continuous_id.dist continuous_const).continuousAt.div
        (continuous_id.dist continuous_const).continuousAt
        (dist_ne_zero.mpr fun hEq ↦ (Finset.mem_erase.mp hj).1 (hinj hEq.symm))
  have hnum : ContinuousAt (fun x ↦ if k = k₀ then (1 : ℝ) else q k x) (μs k₀) := by
    by_cases hkk₀ : k = k₀ <;> simp only [hkk₀, ↓reduceIte]
    exacts [continuousAt_const, hterm k (Finset.mem_erase.mpr ⟨hkk₀, Finset.mem_univ k⟩)]
  have hden : ContinuousAt (fun x ↦ 1 + ∑ j ∈ Finset.univ.erase k₀, q j x) (μs k₀) :=
    continuousAt_const.add (continuousAt_finset_sum _ hterm)
  exact (hnum.div hden (by rw [hsum0, add_zero]; exact one_ne_zero)).congr hEq.symm

section IDWCont
variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
private theorem continuousAt_idwInterpolate_of_weights {r : ℝ} {μs : Fin nParam → D}
    {vals : Fin nParam → E} {μ : D}
    (hw : ∀ k, ContinuousAt (fun x ↦ idwNormalizedWeight r μs x k) μ) :
    ContinuousAt (idwInterpolate r μs vals) μ := by
  rw [show idwInterpolate r μs vals = fun x ↦ ∑ k, idwNormalizedWeight r μs x k • vals k from
    funext fun x ↦ idwInterpolate_eq_sum_normalized r μs vals x]
  exact continuousAt_finset_sum Finset.univ fun k _ ↦ (hw k).smul continuousAt_const
/-- Continuity of `idwInterpolate` away from all training parameters. -/
theorem continuousAt_idwInterpolate_of_forall_ne [Nonempty (Fin nParam)] (r : ℝ)
    {μs : Fin nParam → D} (vals : Fin nParam → E) {μ : D} (hne : ∀ k, μ ≠ μs k) :
    ContinuousAt (idwInterpolate r μs vals) μ :=
  continuousAt_idwInterpolate_of_weights (continuousAt_idwNormalizedWeight_of_forall_ne r hne)
/-- Global continuity of `idwInterpolate` on `D` when training points are distinct and `0 < r`. -/
theorem continuous_idwInterpolate [Nonempty (Fin nParam)] {r : ℝ} (hr : 0 < r)
    {μs : Fin nParam → D} (hinj : Function.Injective μs) (vals : Fin nParam → E) :
    Continuous (idwInterpolate r μs vals) :=
  continuous_iff_continuousAt.mpr fun μ ↦ by
    by_cases hex : ∃ k₀, μ = μs k₀
    · rcases hex with ⟨k₀, rfl⟩
      exact continuousAt_idwInterpolate_of_weights
        (continuousAt_idwNormalizedWeight_at_node hr hinj k₀)
    · push Not at hex; exact continuousAt_idwInterpolate_of_forall_ne r vals hex
end IDWCont
end IDWMetric
end IDWInterpolation
end WindowOffsets

/-! ### 7. Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness on `N_V = N_E = 2`, `N_w = 2` windows over `[0, 1]`,
instantiating uniform and sample-count partitioning (2 parameter grids terminating at `N_w = 2`),
strict weighted-projection superiority over Euclidean projection, exact zero-jump continuity under
previous-window offsets, and `r = 2` IDW interpolation on `EuclideanSpace ℝ (Fin 2)`. -/
theorem timeWindowing_nonvacuity_witness :
    let T := uniformWindowGrid 1 2
    let N_t : Fin 2 → ℕ := fun _ ↦ 3
    let tGrid : Fin 2 → ℕ → ℝ := fun k n ↦
      if k = 0 then match n with | 0 => 0 | 1 => 1 / 4 | 2 => 1 / 2 | _ => 1
      else match n with | 0 => 0 | 1 => 1 / 3 | 2 => 2 / 3 | _ => 1
    let M_V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let M_E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
    let Φ : Matrix (Fin 2) (Fin 1) ℝ := !![3 / 5; 4 / 5]
    let wPrev : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![1, 0], ![0, 0], ![0, 0])
    let μs : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]]
    let vals : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    let μMid : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    IsWindowPartition 1 T ∧ (⋃ w : Fin 2, timeWindow T w) = Set.Icc 0 1 ∧
    (∀ k, IsFOMTimeGrid 1 (N_t k) (tGrid k)) ∧
    sampleWindowEndpoint 1 1 N_t tGrid 1 = 1 / 2 ∧ sampleWindowEndpoint 1 1 N_t tGrid 2 = 1 ∧
    M_V.PosDef ∧ M_E.PosDef ∧ Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Φ ∧
    fullNorm M_V M_E (wPrev - liftedState 0 0 0 Φ Φ Φ
        (windowInitWeighted M_V M_E 0 0 0 Φ Φ Φ wPrev)) <
      fullNorm M_V M_E (wPrev - liftedState 0 0 0 Φ Φ Φ
        (windowInitEuclidean 0 0 0 Φ Φ Φ wPrev)) ∧
    fullNorm M_V M_E (wPrev - liftedState wPrev.1 wPrev.2.1 wPrev.2.2 Φ Φ Φ
      (windowInitWeighted M_V M_E wPrev.1 wPrev.2.1 wPrev.2.2 Φ Φ Φ wPrev)) = 0 ∧
    idwInterpolate 2 μs vals (μs 0) = vals 0 ∧ idwInterpolate 2 μs vals (μs 1) = vals 1 ∧
    idwInterpolate 2 μs vals μMid = ![1 / 2, 1 / 2] ∧
    idwInterpolate 2 μs vals μMid ∈ convexHull ℝ (Set.range vals) := by
  intro T N_t tGrid MV ME Φ w0 μs vals μMid
  have hPart := isWindowPartition_uniformWindowGrid one_pos (show 0 < 2 by omega)
  have hinf2 : ∀ f : Fin 2 → ℝ, Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (f 1) :=
    fun f ↦ le_antisymm (le_min (Finset.inf'_le f (Finset.mem_univ 0))
      (Finset.inf'_le f (Finset.mem_univ 1))) (Finset.le_inf' _ _ fun k _ ↦ by
        fin_cases k <;> [exact min_le_left _ _; exact min_le_right _ _])
  have hGrid : ∀ k, IsFOMTimeGrid 1 (N_t k) (tGrid k) := fun k ↦ by
    fin_cases k <;>
    · refine ⟨by simp [tGrid], by simp [tGrid, N_t], fun i j hij hj ↦ ?_⟩
      dsimp only [tGrid, N_t] at hj ⊢; have hi : i < 3 := by omega
      interval_cases i <;> interval_cases j <;> norm_num
  have hT1 : sampleWindowEndpoint 1 1 N_t tGrid 1 = 1 / 2 := by
    rw [sampleWindowEndpoint_succ, sampleWindowEndpoint_zero, hinf2,
      latestStepBefore_of_nonpos (hGrid 0) le_rfl, latestStepBefore_of_nonpos (hGrid 1) le_rfl]
    simp only [extTimeGrid_apply, tGrid, N_t]; norm_num
  have hT2 : sampleWindowEndpoint 1 1 N_t tGrid 2 = 1 := by
    rw [sampleWindowEndpoint_succ, hT1, hinf2,
      latestStepBefore_eq_of_bracket (hGrid 0) (j := 1) (by decide) (by simp [tGrid]; norm_num)
        (by simp [tGrid]),
      latestStepBefore_eq_of_bracket (hGrid 1) (j := 1) (by decide) (by simp [tGrid]; norm_num)
        (by simp [tGrid]; norm_num)]
    simp only [extTimeGrid_apply, tGrid, N_t]; norm_num
  have hMV : MV.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hME : ME.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hΦ : Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Φ := by
    rw [Matrix.isQOrthonormal_def]; ext i j; fin_cases i; fin_cases j
    simp [Φ, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hstrict_proj : fullNorm MV ME (w0 - liftedState 0 0 0 Φ Φ Φ
        (windowInitWeighted MV ME 0 0 0 Φ Φ Φ w0)) <
      fullNorm MV ME (w0 - liftedState 0 0 0 Φ Φ Φ (windowInitEuclidean 0 0 0 Φ Φ Φ w0)) := by
    have hredV : galReducedMass MV Φ = !![34 / 25] := by
      ext i j; fin_cases i; fin_cases j
      simp [galReducedMass_def, MV, Φ, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hinvV : (galReducedMass MV Φ)⁻¹ = !![25 / 34] := by
      rw [hredV]
      exact Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply])
    have hne : windowInitEuclidean 0 0 0 Φ Φ Φ w0 ≠ windowInitWeighted MV ME 0 0 0 Φ Φ Φ w0 := by
      intro h; have h0 := congrArg (fun p ↦ p.1 0) h
      simp only [windowInitEuclidean_apply, windowInitWeighted_apply, hinvV, sub_zero,
        Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two] at h0
      simp [MV, Φ, w0] at h0; norm_num at h0
    have hΦi := hΦ.mulVec_injective
    exact lt_of_le_of_ne (windowInitWeighted_minimizes_fullNorm MV ME 0 0 0 Φ Φ Φ hMV hME hΦi hΦi
      hΦ w0 _) fun heq ↦ hne ((windowInitWeighted_minimizes_fullNorm_eq_iff MV ME 0 0 0 Φ Φ Φ
      hMV hME hΦi hΦi hΦ w0 _).mp heq.symm)
  have hzero_prev : fullNorm MV ME (w0 - liftedState w0.1 w0.2.1 w0.2.2 Φ Φ Φ
      (windowInitWeighted MV ME w0.1 w0.2.1 w0.2.2 Φ Φ Φ w0)) = 0 := by
    simp only [windowInitWeighted_apply, sub_self, Matrix.mulVec_zero, liftedState_def,
      liftedField_def, add_zero, fullNorm_zero]
  have hinj : Function.Injective μs := by
    intro i j hij; fin_cases i <;> fin_cases j <;> try rfl
    all_goals (have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hij
               simp [μs] at h0)
  have hd0 : dist μMid (μs 0) = 1 / 2 := by
    rw [EuclideanSpace.dist_eq]; simp [μMid, μs, Fin.sum_univ_two, Real.dist_eq]
  have hd1 : dist μMid (μs 1) = 1 / 2 := by
    rw [EuclideanSpace.dist_eq, show ∑ i : Fin 2, dist (μMid i) (μs 1 i) ^ 2 = (1 / 2) ^ 2 by
      simp [μMid, μs, Fin.sum_univ_two, Real.dist_eq]; norm_num, Real.sqrt_sq (by norm_num)]
  have hmid : idwInterpolate 2 μs vals μMid = ![1 / 2, 1 / 2] := by
    have hnot : ¬ ∃ k, dist μMid (μs k) = 0 := by
      rintro ⟨k, hk⟩; fin_cases k <;>
        [change dist μMid (μs 0) = 0 at hk; change dist μMid (μs 1) = 0 at hk] <;> linarith
    rw [idwInterpolate_def]; simp only [hnot, ↓reduceDIte]
    ext i; simp only [Fin.sum_univ_two, idwWeight_def, hd0, hd1, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, vals]; fin_cases i <;> norm_num
  exact ⟨hPart, hPart.iUnion_timeWindow_eq_Icc (by omega), hGrid, hT1, hT2, hMV, hME, hΦ,
    hstrict_proj, hzero_prev, idwInterpolate_reproductive 2 hinj vals 0,
    idwInterpolate_reproductive 2 hinj vals 1, hmid, idwInterpolate_mem_convexHull 2 μs vals μMid⟩

end Papers.arxiv_2104_11404
