module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue M. Lu, "Householder Dice: A Matrix-Free
   Algorithm for Simulating Dynamics on Gaussian and Random Orthogonal Ensembles",
   arXiv:2101.07464, https://arxiv.org/abs/2101.07464, DOI:
   https://doi.org/10.1109/tit.2021.3114351. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.HaarFactorization.HaarMeasure
public import PaperLib.Statistics.HighDimensional.SoftThresholding

import Mathlib.Tactic.Ring

/-!
# Iterative Random-Matrix Dynamics and Motivating Applications

Formalization of `` from arXiv:2101.07464 (Yue M. Lu, "Householder Dice"),
together with its Section 2 applications: ISTA for Lasso (``, ``)
and spectral estimation with subsampled Haar orthogonal sensing (``,
``). Uses standard Lean axioms.

## Main declarations

* `AccessMode`, `inDim`, `outDim`, `applyMode`: matrix access modes (`Q` vs `Qᴴ` / `Qᵀ`).
* `trajSide`, `trajDim`, `TrajVec`, `InitVec`, `StepFn`, `PrefixVec`, `OracleFn`: trajectory types.
* `oracleIterate`, `directTrajectory`, `oracleIterate_congr`, `measurable_directTrajectory`.
* `squareOracleIterate`, `squareDirectTrajectory`, `directTrajectory_square_eq`.
* `lassoObj`, `istaStep`, `ista_eq_directTrajectory`, `subsampledOrtho`, `spectralMat_mulVec_eq`.
-/

public section
noncomputable section

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix

namespace Papers.arxiv_2101_07464

/-! ### Access modes and matrix-vector actions -/
section AccessModes

/-- Matrix access mode at step `t` of `` (`Q` vs `Qᴴ` / `Qᵀ`). -/
inductive AccessMode | direct | adjoint deriving DecidableEq, Repr

/-- Input vector dimension for `applyMode` on an `m × n` matrix. -/
@[expose] def inDim (m n : ℕ) : AccessMode → ℕ | .direct => n | .adjoint => m

/-- Output vector dimension for `applyMode` on an `m × n` matrix. -/
@[expose] def outDim (m n : ℕ) : AccessMode → ℕ | .direct => m | .adjoint => n

@[simp] theorem inDim_direct (m n : ℕ) : inDim m n .direct = n := rfl
@[simp] theorem inDim_adjoint (m n : ℕ) : inDim m n .adjoint = m := rfl
@[simp] theorem inDim_square (n : ℕ) (mode : AccessMode) : inDim n n mode = n := by
  cases mode <;> rfl
@[simp] theorem outDim_direct (m n : ℕ) : outDim m n .direct = m := rfl
@[simp] theorem outDim_adjoint (m n : ℕ) : outDim m n .adjoint = n := rfl
@[simp] theorem outDim_square (n : ℕ) (mode : AccessMode) : outDim n n mode = n := by
  cases mode <;> rfl

/-- Apply `Q` (`.direct`) or `Qᴴ` (`.adjoint`) to a vector of matching input dimension. -/
def applyMode {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (Q : Matrix (Fin m) (Fin n) 𝕜)
    (mode : AccessMode) : (Fin (inDim m n mode) → 𝕜) → (Fin (outDim m n mode) → 𝕜) :=
  match mode with | .direct => Q.mulVec | .adjoint => Qᴴ.mulVec

@[simp] theorem applyMode_direct {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Q : Matrix (Fin m) (Fin n) 𝕜) (v : Fin n → 𝕜) : applyMode Q .direct v = Q *ᵥ v := by rfl
@[simp] theorem applyMode_adjoint {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Q : Matrix (Fin m) (Fin n) 𝕜) (v : Fin m → 𝕜) : applyMode Q .adjoint v = Qᴴ *ᵥ v := by rfl
theorem applyMode_adjoint_real {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ) (v : Fin m → ℝ) :
    applyMode Q .adjoint v = Qᵀ *ᵥ v := by
  rw [applyMode_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Joint measurability of `(Q, v) ↦ applyMode Q mode v`. -/
theorem measurable_applyMode {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] (mode : AccessMode) : Measurable fun p : Matrix (Fin m) (Fin n) 𝕜 ×
      (Fin (inDim m n mode) → 𝕜) ↦ applyMode p.1 mode p.2 := by
  cases mode
  · change Measurable fun p : Matrix (Fin m) (Fin n) 𝕜 × (Fin n → 𝕜) ↦ p.1 *ᵥ p.2
    refine measurable_pi_iff.mpr fun i ↦ ?_; simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)).mul
        ((measurable_pi_apply j).comp measurable_snd)
  · change Measurable fun p : Matrix (Fin m) (Fin n) 𝕜 × (Fin m → 𝕜) ↦ p.1ᴴ *ᵥ p.2
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have h1 : Measurable fun p : Matrix (Fin m) (Fin n) 𝕜 × (Fin m → 𝕜) ↦ p.1 j i :=
      (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_fst)
    exact (continuous_star.measurable.comp h1).mul ((measurable_pi_apply j).comp measurable_snd)

theorem measurable_applyMode_vec {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] (Q : Matrix (Fin m) (Fin n) 𝕜) (mode : AccessMode) :
    Measurable (applyMode Q mode) :=
  (measurable_applyMode mode).comp (measurable_const.prodMk measurable_id)

end AccessModes

/-! ### Trajectory dimension layout and vector casts -/
section TrajectoryLayout

/-- Access mode determining the dimension of trajectory index `i : Fin (T + d + 1)`. -/
def trajSide {T d : ℕ} (initMode : Fin d → AccessMode) (mode : Fin T → AccessMode)
    (finalMode : AccessMode) (i : Fin (T + d + 1)) : AccessMode :=
  if hi : i.1 < d then initMode ⟨i.1, hi⟩
  else if hit : i.1 < d + T then mode ⟨i.1 - d, by omega⟩ else finalMode

theorem trajSide_def {T d : ℕ} (initMode : Fin d → AccessMode) (mode : Fin T → AccessMode)
    (finalMode : AccessMode) (i : Fin (T + d + 1)) :
    trajSide initMode mode finalMode i = if hi : i.1 < d then initMode ⟨i.1, hi⟩
      else if hit : i.1 < d + T then mode ⟨i.1 - d, by omega⟩ else finalMode := by rfl

@[simp] theorem trajSide_init {T d : ℕ} (initMode : Fin d → AccessMode) (mode : Fin T → AccessMode)
    (finalMode : AccessMode) (i : Fin d) :
    trajSide initMode mode finalMode ⟨i.1, by omega⟩ = initMode i := by
  rw [trajSide_def]; split_ifs with h1 <;> first | rfl | exact absurd i.isLt h1
@[simp] theorem trajSide_step {T d : ℕ} (initMode : Fin d → AccessMode) (mode : Fin T → AccessMode)
    (finalMode : AccessMode) (t : Fin T) :
    trajSide initMode mode finalMode ⟨d + t.1, by omega⟩ = mode t := by
  rw [trajSide_def]; split_ifs with h1 h2
  · exfalso; simp at h1
  · congr 1; exact Fin.ext (by simp)
  · exfalso; simp [t.isLt] at h2
@[simp] theorem trajSide_final {T d : ℕ} (initMode : Fin d → AccessMode) (mode : Fin T → AccessMode)
    (finalMode : AccessMode) : trajSide initMode mode finalMode ⟨d + T, by omega⟩ = finalMode := by
  rw [trajSide_def]; split_ifs with h1 h2 <;> [exfalso; exfalso; rfl] <;> simp_all

/-- Dimension of trajectory vector `i : Fin (T + d + 1)` for an `m × n` matrix. -/
def trajDim (m n : ℕ) {T d : ℕ} (initMode : Fin d → AccessMode) (mode : Fin T → AccessMode)
    (finalMode : AccessMode) (i : Fin (T + d + 1)) : ℕ :=
  inDim m n (trajSide initMode mode finalMode i)

theorem trajDim_def (m n : ℕ) {T d : ℕ} (initMode : Fin d → AccessMode) (mode : Fin T → AccessMode)
    (finalMode : AccessMode) (i : Fin (T + d + 1)) :
    trajDim m n initMode mode finalMode i = inDim m n (trajSide initMode mode finalMode i) := by rfl
@[simp] theorem trajDim_init (m n : ℕ) {T d : ℕ} (initMode : Fin d → AccessMode)
    (mode : Fin T → AccessMode) (finalMode : AccessMode) (i : Fin d) :
    trajDim m n initMode mode finalMode ⟨i.1, by omega⟩ = inDim m n (initMode i) := by
  simp [trajDim_def]
@[simp] theorem trajDim_step_eq (m n T d : ℕ) (initMode : Fin d → AccessMode)
    (mode : Fin T → AccessMode) (finalMode : AccessMode) (t : Fin T) :
    trajDim m n initMode mode finalMode ⟨d + t.1, by omega⟩ = inDim m n (mode t) := by
  simp [trajDim_def]
@[simp] theorem trajDim_final (m n : ℕ) {T d : ℕ} (initMode : Fin d → AccessMode)
    (mode : Fin T → AccessMode) (finalMode : AccessMode) :
    trajDim m n initMode mode finalMode ⟨d + T, by omega⟩ = inDim m n finalMode := by
  simp [trajDim_def]
@[simp] theorem trajDim_square (n T d : ℕ) (initMode : Fin d → AccessMode)
    (mode : Fin T → AccessMode) (finalMode : AccessMode) (i : Fin (T + d + 1)) :
    trajDim n n initMode mode finalMode i = n := by simp [trajDim_def]

/-- Reindex a vector along an equality of dimensions `p = q`. -/
def castVec {𝕜 : Type*} {p q : ℕ} (h : p = q) (v : Fin p → 𝕜) : Fin q → 𝕜 :=
  fun i ↦ v (i.cast h.symm)

@[simp] theorem castVec_apply {𝕜 : Type*} {p q : ℕ} (h : p = q) (v : Fin p → 𝕜) (i : Fin q) :
    castVec h v i = v (i.cast h.symm) := by rfl
@[simp] theorem castVec_rfl {𝕜 : Type*} {p : ℕ} (v : Fin p → 𝕜) : castVec rfl v = v := by rfl
theorem castVec_castVec {𝕜 : Type*} {p q r : ℕ} (h₁ : p = q) (h₂ : q = r) (v : Fin p → 𝕜) :
    castVec h₂ (castVec h₁ v) = castVec (h₁.trans h₂) v := by rfl
@[simp] theorem castVec_symm_castVec {𝕜 : Type*} {p q : ℕ} (h : p = q) (v : Fin p → 𝕜) :
    castVec h.symm (castVec h v) = v := by rfl
theorem measurable_castVec {𝕜 : Type*} [MeasurableSpace 𝕜] {p q : ℕ} (h : p = q) :
    Measurable (castVec (𝕜 := 𝕜) h) :=
  measurable_pi_iff.mpr fun _ ↦ by simpa only [castVec_apply] using measurable_pi_apply _
theorem vecL2Norm_castVec {𝕜 : Type*} [RCLike 𝕜] {p q : ℕ} (h : p = q) (v : Fin p → 𝕜) :
    vecL2Norm (castVec h v) = vecL2Norm v := by subst h; simp

/-- Full dependent trajectory vector type of length `T + d + 1`. -/
@[expose, reducible] def TrajVec (𝕜 : Type*) (m n T d : ℕ) (initMode : Fin d → AccessMode)
    (mode : Fin T → AccessMode) (finalMode : AccessMode) : Type _ :=
  ∀ i : Fin (T + d + 1), Fin (trajDim m n initMode mode finalMode i) → 𝕜
/-- Initial window vector type of length `d + 1`. -/
@[expose, reducible] def InitVec (𝕜 : Type*) (m n T d : ℕ) (initMode : Fin d → AccessMode)
    (mode : Fin T → AccessMode) (finalMode : AccessMode) : Type _ :=
  ∀ i : Fin (d + 1), Fin (trajDim m n initMode mode finalMode ⟨i.1, by omega⟩) → 𝕜
/-- Step transition map type `f_t(M_t x_t, x_t, ..., x_{t-d})`. -/
@[expose, reducible] def StepFn (𝕜 : Type*) (m n T d : ℕ) (initMode : Fin d → AccessMode)
    (mode : Fin T → AccessMode) (finalMode : AccessMode) : Type _ :=
  ∀ t : Fin T, (Fin (outDim m n (mode t)) → 𝕜) → (∀ j : Fin (d + 1),
    Fin (trajDim m n initMode mode finalMode ⟨d + t.1 - j.1, by omega⟩) → 𝕜) →
    (Fin (trajDim m n initMode mode finalMode ⟨d + t.1 + 1, by omega⟩) → 𝕜)
/-- Length-`k` prefix of a trajectory vector. -/
@[expose, reducible] def PrefixVec (𝕜 : Type*) (m n T d : ℕ) (initMode : Fin d → AccessMode)
    (mode : Fin T → AccessMode) (finalMode : AccessMode) (k : ℕ) (hk : k ≤ T + d + 1) : Type _ :=
  ∀ i : Fin k, Fin (trajDim m n initMode mode finalMode ⟨i.1, by omega⟩) → 𝕜
/-- History-dependent matrix-vector product oracle type. -/
@[expose, reducible] def OracleFn (𝕜 : Type*) (m n T d : ℕ) (initMode : Fin d → AccessMode)
    (mode : Fin T → AccessMode) (finalMode : AccessMode) : Type _ :=
  ∀ t : Fin T, PrefixVec 𝕜 m n T d initMode mode finalMode (d + t.1 + 1) (by omega) →
    (Fin (outDim m n (mode t)) → 𝕜)

/-- Restrict a full trajectory to its length-`k` prefix. -/
def trajPrefix {𝕜 : Type*} {m n T d : ℕ} {initMode : Fin d → AccessMode}
    {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (x : TrajVec 𝕜 m n T d initMode mode finalMode) (k : ℕ) (hk : k ≤ T + d + 1) :
    PrefixVec 𝕜 m n T d initMode mode finalMode k hk := fun i ↦ x ⟨i.1, by omega⟩

@[simp] theorem trajPrefix_apply {𝕜 : Type*} {m n T d : ℕ} {initMode : Fin d → AccessMode}
    {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (x : TrajVec 𝕜 m n T d initMode mode finalMode) (k : ℕ) (hk : k ≤ T + d + 1) (i : Fin k) :
    trajPrefix x k hk i = x ⟨i.1, by omega⟩ := by rfl

end TrajectoryLayout

/-! ### Oracle iteration and direct simulation of `` -/
section Iteration

variable {𝕜 : Type*} {m n T d : ℕ} {initMode : Fin d → AccessMode}
  {mode : Fin T → AccessMode} {finalMode : AccessMode}

private def prefixIterate (yOracle : OracleFn 𝕜 m n T d initMode mode finalMode)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) :
    ∀ k : ℕ, (hk : k ≤ T) → PrefixVec 𝕜 m n T d initMode mode finalMode (d + k + 1) (by omega)
  | 0, _ => fun i ↦ xInit ⟨i.1, i.isLt⟩
  | k + 1, hk =>
    let prev := prefixIterate yOracle f xInit k (Nat.le_of_succ_le hk)
    let nextVec := f ⟨k, hk⟩ (yOracle ⟨k, hk⟩ prev) (fun j ↦ prev ⟨d + k - j.1, by omega⟩)
    fun i ↦ if hi : i.1 < d + k + 1 then prev ⟨i.1, hi⟩
      else castVec (by congr 1; apply Fin.ext; have := i.isLt; simp; omega) nextVec

private lemma prefixIterate_succ_lt (yOracle : OracleFn 𝕜 m n T d initMode mode finalMode)
    (f : StepFn 𝕜 m n T d initMode mode finalMode) (xInit : InitVec 𝕜 m n T d initMode mode
    finalMode) (k : ℕ) (hk : k + 1 ≤ T) (i : Fin (d + (k + 1) + 1)) (hi : i.1 < d + k + 1) :
    prefixIterate yOracle f xInit (k + 1) hk i =
      prefixIterate yOracle f xInit k (Nat.le_of_succ_le hk) ⟨i.1, hi⟩ := by
  dsimp only [prefixIterate]; split_ifs; rfl
private lemma prefixIterate_lt (yOracle : OracleFn 𝕜 m n T d initMode mode finalMode)
    (f : StepFn 𝕜 m n T d initMode mode finalMode) (xInit : InitVec 𝕜 m n T d initMode mode
    finalMode) (k k' : ℕ) (hk : k ≤ T) (hk' : k' ≤ T) (hle : k ≤ k') (i : Fin (d + k + 1)) :
    prefixIterate yOracle f xInit k' hk' ⟨i.1, by omega⟩ =
      prefixIterate yOracle f xInit k hk i := by
  induction k' with
  | zero => obtain rfl : k = 0 := (by omega); rfl
  | succ k' ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · rw [prefixIterate_succ_lt yOracle f xInit k' hk' ⟨i.1, by omega⟩ (by simp; omega)]
      exact ih (Nat.le_of_succ_le hk') (Nat.lt_succ_iff.mp hlt)
private lemma prefixIterate_step (yOracle : OracleFn 𝕜 m n T d initMode mode finalMode)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) (t : Fin T) :
    prefixIterate yOracle f xInit (t.1 + 1) t.isLt ⟨d + t.1 + 1, by omega⟩ =
      f t (yOracle t (prefixIterate yOracle f xInit t.1 (Nat.le_of_lt t.isLt)))
        (fun j ↦ prefixIterate yOracle f xInit t.1 (Nat.le_of_lt t.isLt)
          ⟨d + t.1 - j.1, by omega⟩) := by
  dsimp only [prefixIterate]; split_ifs with h <;> [exfalso; exact castVec_rfl _]; simp at h

/-- Generate the trajectory of length `T + d + 1` using history-dependent oracle `yOracle`. -/
def oracleIterate (yOracle : OracleFn 𝕜 m n T d initMode mode finalMode)
    (f : StepFn 𝕜 m n T d initMode mode finalMode) (xInit : InitVec 𝕜 m n T d initMode mode
    finalMode) : TrajVec 𝕜 m n T d initMode mode finalMode :=
  fun i ↦ prefixIterate yOracle f xInit T le_rfl ⟨i.1, by omega⟩

private lemma trajPrefix_oracleIterate (yOracle : OracleFn 𝕜 m n T d initMode mode finalMode)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) {k : ℕ} (hk : k ≤ T) :
    trajPrefix (oracleIterate yOracle f xInit) (d + k + 1) (by omega) =
      prefixIterate yOracle f xInit k hk := by
  ext i j; exact congrFun (prefixIterate_lt yOracle f xInit k T hk le_rfl hk i) j
/-- On the initial window `i : Fin (d + 1)`, `oracleIterate` agrees with `xInit`. -/
theorem oracleIterate_init (yOracle : OracleFn 𝕜 m n T d initMode mode finalMode)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) (i : Fin (d + 1)) :
    oracleIterate yOracle f xInit ⟨i.1, by omega⟩ = xInit i := by
  change prefixIterate yOracle f xInit T le_rfl ⟨i.1, by omega⟩ = _
  rw [prefixIterate_lt yOracle f xInit 0 T (Nat.zero_le T) le_rfl (Nat.zero_le T) ⟨i.1, i.isLt⟩]
  rfl
/-- One-step recurrence satisfied by `oracleIterate` at `t : Fin T`. -/
theorem oracleIterate_step (yOracle : OracleFn 𝕜 m n T d initMode mode finalMode)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) (t : Fin T) :
    oracleIterate yOracle f xInit ⟨d + t.1 + 1, by omega⟩ =
      f t (yOracle t (trajPrefix (oracleIterate yOracle f xInit) (d + t.1 + 1) (by omega)))
        (fun j : Fin (d + 1) ↦ oracleIterate yOracle f xInit ⟨d + t.1 - j.1, by omega⟩) := by
  have h1 : oracleIterate yOracle f xInit ⟨d + t.1 + 1, by omega⟩ =
      prefixIterate yOracle f xInit (t.1 + 1) t.isLt ⟨d + t.1 + 1, by omega⟩ :=
    prefixIterate_lt yOracle f xInit (t.1 + 1) T t.isLt le_rfl t.isLt ⟨d + t.1 + 1, by omega⟩
  rw [h1, prefixIterate_step, trajPrefix_oracleIterate yOracle f xInit (Nat.le_of_lt t.isLt)]
  congr 1; ext j idx
  exact (congrFun (congrFun (trajPrefix_oracleIterate yOracle f xInit (Nat.le_of_lt t.isLt))
    ⟨d + t.1 - j.1, by omega⟩) idx).symm
/-- Coupling congruence: if `y₁` agrees with `y₂` along `oracleIterate y₂ f xInit`, then
`oracleIterate y₁ f xInit = oracleIterate y₂ f xInit`. -/
theorem oracleIterate_congr (y₁ y₂ : OracleFn 𝕜 m n T d initMode mode finalMode)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) (h : ∀ t : Fin T,
      y₁ t (trajPrefix (oracleIterate y₂ f xInit) (d + t.1 + 1) (by omega)) =
        y₂ t (trajPrefix (oracleIterate y₂ f xInit) (d + t.1 + 1) (by omega))) :
    oracleIterate y₁ f xInit = oracleIterate y₂ f xInit := by
  have hpref : ∀ k : ℕ, (hk : k ≤ T) →
      prefixIterate y₁ f xInit k hk = prefixIterate y₂ f xInit k hk := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      have hkT : k < T := hk; have ihk := ih (Nat.le_of_lt hkT); ext i idx
      by_cases hi : i.1 < d + k + 1
      · rw [prefixIterate_succ_lt y₁ f xInit k hkT i hi,
          prefixIterate_succ_lt y₂ f xInit k hkT i hi, ihk]
      · have hi_eq : i.1 = d + k + 1 := by have := i.isLt; omega
        rcases i with ⟨iv, ilt⟩; dsimp at hi_eq; subst hi_eq
        rw [congrFun (prefixIterate_step y₁ f xInit ⟨k, hkT⟩) idx,
          congrFun (prefixIterate_step y₂ f xInit ⟨k, hkT⟩) idx, ihk,
          ← trajPrefix_oracleIterate y₂ f xInit (Nat.le_of_lt hkT), h ⟨k, hkT⟩]
  ext i idx; exact congrFun (congrFun (hpref T le_rfl) ⟨i.1, by omega⟩) idx

private lemma measurable_prefixIterate {Ω : Type*} [MeasurableSpace 𝕜] [MeasurableSpace Ω]
    (yOracle : Ω → OracleFn 𝕜 m n T d initMode mode finalMode)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : Ω → InitVec 𝕜 m n T d initMode mode finalMode) (hy : ∀ t : Fin T, Measurable fun p :
      Ω × PrefixVec 𝕜 m n T d initMode mode finalMode (d + t.1 + 1) (by omega) ↦ yOracle p.1 t p.2)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t))) (hx : Measurable xInit) :
    ∀ k : ℕ, (hk : k ≤ T) → Measurable fun ω ↦ prefixIterate (yOracle ω) f (xInit ω) k hk
  | 0, _ => measurable_pi_iff.mpr fun i ↦
    (measurable_pi_apply (⟨i.1, i.isLt⟩ : Fin (d + 1))).comp hx
  | k + 1, hk => by
    let prevFn := fun ω ↦ prefixIterate (yOracle ω) f (xInit ω) k (Nat.le_of_succ_le hk)
    have hprev := measurable_prefixIterate yOracle f xInit hy hf hx k (Nat.le_of_succ_le hk)
    have hnext := (hf ⟨k, hk⟩).comp (((hy ⟨k, hk⟩).comp (measurable_id.prodMk hprev)).prodMk
      (measurable_pi_iff.mpr fun j : Fin (d + 1) ↦
        (measurable_pi_apply (⟨d + k - j.1, by omega⟩ : Fin (d + k + 1))).comp hprev))
    refine measurable_pi_iff.mpr fun i ↦ ?_
    by_cases hi : i.1 < d + k + 1
    · rw [show (fun ω ↦ prefixIterate (yOracle ω) f (xInit ω) (k + 1) hk i) =
          fun ω ↦ prevFn ω ⟨i.1, hi⟩ from
        funext fun ω ↦ prefixIterate_succ_lt (yOracle ω) f (xInit ω) k hk i hi]
      exact (measurable_pi_apply (⟨i.1, hi⟩ : Fin (d + k + 1))).comp hprev
    · have hi_eq : i.1 = d + k + 1 := by have := i.isLt; omega
      have hcast : (fun ω ↦ prefixIterate (yOracle ω) f (xInit ω) (k + 1) hk i) = fun ω ↦
          castVec (by congr 1; apply Fin.ext; exact hi_eq.symm)
            (f ⟨k, hk⟩ (yOracle ω ⟨k, hk⟩ (prevFn ω))
              (fun j ↦ prevFn ω ⟨d + k - j.1, by omega⟩)) := by
        funext ω; dsimp only [prefixIterate]; split_ifs; rfl
      rw [hcast]; exact (measurable_castVec _).comp hnext

/-- Joint measurability of `oracleIterate`. -/
theorem measurable_oracleIterate {Ω : Type*} [MeasurableSpace 𝕜] [MeasurableSpace Ω]
    (yOracle : Ω → OracleFn 𝕜 m n T d initMode mode finalMode)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : Ω → InitVec 𝕜 m n T d initMode mode finalMode) (hy : ∀ t : Fin T, Measurable fun p :
      Ω × PrefixVec 𝕜 m n T d initMode mode finalMode (d + t.1 + 1) (by omega) ↦ yOracle p.1 t p.2)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t))) (hx : Measurable xInit) :
    Measurable fun ω ↦ oracleIterate (yOracle ω) f (xInit ω) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (⟨i.1, by omega⟩ : Fin (d + T + 1))).comp
    (measurable_prefixIterate yOracle f xInit hy hf hx T le_rfl)

/-- Direct simulation trajectory of `` using `M_t = Q` or `Qᴴ`. -/
def directTrajectory [RCLike 𝕜] (Q : Matrix (Fin m) (Fin n) 𝕜)
    (f : StepFn 𝕜 m n T d initMode mode finalMode) (xInit : InitVec 𝕜 m n T d initMode mode
    finalMode) : TrajVec 𝕜 m n T d initMode mode finalMode :=
  oracleIterate (fun t hist ↦ applyMode Q (mode t) (castVec
    (trajDim_step_eq m n T d initMode mode finalMode t) (hist ⟨d + t.1, by omega⟩))) f xInit

theorem directTrajectory_init [RCLike 𝕜] (Q : Matrix (Fin m) (Fin n) 𝕜)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) (i : Fin (d + 1)) :
    directTrajectory Q f xInit ⟨i.1, by omega⟩ = xInit i := oracleIterate_init _ f xInit i
theorem directTrajectory_step [RCLike 𝕜] (Q : Matrix (Fin m) (Fin n) 𝕜)
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 m n T d initMode mode finalMode) (t : Fin T) :
    directTrajectory Q f xInit ⟨d + t.1 + 1, by omega⟩ = f t (applyMode Q (mode t) (castVec
      (trajDim_step_eq m n T d initMode mode finalMode t) (directTrajectory Q f xInit ⟨d + t.1,
      by omega⟩))) (fun j : Fin (d + 1) ↦ directTrajectory Q f xInit ⟨d + t.1 - j.1, by omega⟩) :=
  oracleIterate_step _ f xInit t
/-- If `applyMode Q (mode t)` matches `yOracle t` along `oracleIterate yOracle f xInit`, then
`directTrajectory Q f xInit = oracleIterate yOracle f xInit`. -/
theorem directTrajectory_eq_oracleIterate [RCLike 𝕜] (Q : Matrix (Fin m) (Fin n) 𝕜)
    (yOracle : OracleFn 𝕜 m n T d initMode mode finalMode) (f : StepFn 𝕜 m n T d initMode mode
    finalMode) (xInit : InitVec 𝕜 m n T d initMode mode finalMode) (h : ∀ t : Fin T,
      applyMode Q (mode t) (castVec (trajDim_step_eq m n T d initMode mode finalMode t)
        ((oracleIterate yOracle f xInit) ⟨d + t.1, by omega⟩)) =
      yOracle t (trajPrefix (oracleIterate yOracle f xInit) (d + t.1 + 1) (by omega))) :
    directTrajectory Q f xInit = oracleIterate yOracle f xInit :=
  oracleIterate_congr _ yOracle f xInit h
/-- Joint measurability of `(Q, xInit) ↦ directTrajectory Q f xInit`. -/
theorem measurable_directTrajectory [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (f : StepFn 𝕜 m n T d initMode mode finalMode)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t))) :
    Measurable fun p : Matrix (Fin m) (Fin n) 𝕜 ×
        InitVec 𝕜 m n T d initMode mode finalMode ↦ directTrajectory p.1 f p.2 := by
  refine measurable_oracleIterate _ f Prod.snd (fun t ↦ ?_) hf measurable_snd
  exact (measurable_applyMode (mode t)).comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_castVec (trajDim_step_eq m n T d initMode mode finalMode t)).comp
      ((measurable_pi_apply (⟨d + t.1, by omega⟩ : Fin (d + t.1 + 1))).comp measurable_snd)))

end Iteration

/-! ### Cast-free square (`m = n`) trajectory specialization -/
section SquareIteration

variable {𝕜 : Type*} {n T d : ℕ}

/-- Matrix-vector action on square `n × n` matrices without dimension casts. -/
def squareApplyMode [RCLike 𝕜] (Q : Matrix (Fin n) (Fin n) 𝕜) (mode : AccessMode)
    (v : Fin n → 𝕜) : Fin n → 𝕜 :=
  match mode with | .direct => Q *ᵥ v | .adjoint => Qᴴ *ᵥ v

@[simp] theorem squareApplyMode_direct [RCLike 𝕜] (Q : Matrix (Fin n) (Fin n) 𝕜) (v : Fin n → 𝕜) :
    squareApplyMode Q .direct v = Q *ᵥ v := by rfl
@[simp] theorem squareApplyMode_adjoint [RCLike 𝕜] (Q : Matrix (Fin n) (Fin n) 𝕜)
    (v : Fin n → 𝕜) : squareApplyMode Q .adjoint v = Qᴴ *ᵥ v := by rfl
theorem squareApplyMode_adjoint_real (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    squareApplyMode Q .adjoint v = Qᵀ *ᵥ v := by
  rw [squareApplyMode_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial]
theorem squareApplyMode_eq_applyMode [RCLike 𝕜] (Q : Matrix (Fin n) (Fin n) 𝕜) (mode : AccessMode)
    (v : Fin n → 𝕜) : squareApplyMode Q mode v = castVec (outDim_square n mode)
      (applyMode Q mode (castVec (inDim_square n mode).symm v)) := by cases mode <;> rfl
theorem measurable_squareApplyMode [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (mode : AccessMode) :
    Measurable fun p : Matrix (Fin n) (Fin n) 𝕜 × (Fin n → 𝕜) ↦ squareApplyMode p.1 mode p.2 := by
  have h : (fun p : Matrix (Fin n) (Fin n) 𝕜 × (Fin n → 𝕜) ↦ squareApplyMode p.1 mode p.2) =
      fun p ↦ castVec (outDim_square n mode)
        (applyMode p.1 mode (castVec (inDim_square n mode).symm p.2)) := by
    ext p i; rw [squareApplyMode_eq_applyMode]
  rw [h]
  exact (measurable_castVec (outDim_square n mode)).comp ((measurable_applyMode mode).comp
    (measurable_fst.prodMk ((measurable_castVec (inDim_square n mode).symm).comp measurable_snd)))

private def sqInit : Fin d → AccessMode := fun _ ↦ .direct
private def sqMode : Fin T → AccessMode := fun _ ↦ .direct
private def sqOracle (yOracle : ∀ t : Fin T, (Fin (d + t.1 + 1) → Fin n → 𝕜) → (Fin n → 𝕜)) :
    OracleFn 𝕜 n n T d sqInit sqMode .direct := fun t hist ↦
  castVec (outDim_square n (sqMode t)).symm
    (yOracle t fun j ↦ castVec (trajDim_square n T d sqInit sqMode .direct _) (hist j))
private def sqStep (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜)) :
    StepFn 𝕜 n n T d sqInit sqMode .direct := fun t y win ↦
  castVec (trajDim_square n T d sqInit sqMode .direct _).symm (f t (castVec
    (outDim_square n (sqMode t)) y) fun j ↦ castVec (trajDim_square n T d sqInit sqMode .direct _)
      (win j))
private def sqInitVec (xInit : Fin (d + 1) → Fin n → 𝕜) :
    InitVec 𝕜 n n T d sqInit sqMode .direct := fun j ↦
  castVec (trajDim_square n T d sqInit sqMode .direct _).symm (xInit j)

/-- Cast-free square (`m = n`) oracle trajectory over `Fin (T + d + 1) → Fin n → 𝕜`. -/
def squareOracleIterate
    (yOracle : ∀ t : Fin T, (Fin (d + t.1 + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) : Fin (T + d + 1) → Fin n → 𝕜 :=
  fun i ↦ castVec (trajDim_square n T d sqInit sqMode .direct i)
    (oracleIterate (sqOracle yOracle) (sqStep f) (sqInitVec xInit) i)

theorem squareOracleIterate_init (yOracle : ∀ t : Fin T, (Fin (d + t.1 + 1) → Fin n → 𝕜) →
    (Fin n → 𝕜)) (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (i : Fin (d + 1)) :
    squareOracleIterate yOracle f xInit ⟨i.1, by omega⟩ = xInit i := by
  dsimp only [squareOracleIterate]; rw [oracleIterate_init]
  dsimp only [sqInitVec]; rw [castVec_castVec, castVec_rfl]
theorem squareOracleIterate_step (yOracle : ∀ t : Fin T, (Fin (d + t.1 + 1) → Fin n → 𝕜) →
    (Fin n → 𝕜)) (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (t : Fin T) :
    squareOracleIterate yOracle f xInit ⟨d + t.1 + 1, by omega⟩ =
      f t (yOracle t (fun j ↦ squareOracleIterate yOracle f xInit ⟨j.1, by omega⟩))
        (fun j ↦ squareOracleIterate yOracle f xInit ⟨d + t.1 - j.1, by omega⟩) := by
  dsimp only [squareOracleIterate]; rw [oracleIterate_step]
  dsimp only [sqOracle, sqStep]; rw [castVec_castVec, castVec_rfl]
  simp only [trajPrefix_apply, castVec_castVec, castVec_rfl]
theorem squareOracleIterate_congr
    (y₁ y₂ : ∀ t : Fin T, (Fin (d + t.1 + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (h : ∀ t : Fin T,
      y₁ t (fun j ↦ squareOracleIterate y₂ f xInit ⟨j.1, by omega⟩) =
        y₂ t (fun j ↦ squareOracleIterate y₂ f xInit ⟨j.1, by omega⟩)) :
    squareOracleIterate y₁ f xInit = squareOracleIterate y₂ f xInit := by
  ext i idx; dsimp only [squareOracleIterate]
  rw [oracleIterate_congr (sqOracle y₁) (sqOracle y₂) (sqStep f) (sqInitVec xInit)
    (fun t ↦ by dsimp only [sqOracle]; congr 1; exact h t)]
theorem measurable_squareOracleIterate {Ω : Type*} [MeasurableSpace 𝕜] [MeasurableSpace Ω]
    (yOracle : Ω → ∀ t : Fin T, (Fin (d + t.1 + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Ω → Fin (d + 1) → Fin n → 𝕜) (hy : ∀ t : Fin T,
      Measurable fun p : Ω × (Fin (d + t.1 + 1) → Fin n → 𝕜) ↦ yOracle p.1 t p.2)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t))) (hx : Measurable xInit) :
    Measurable fun ω ↦ squareOracleIterate (yOracle ω) f (xInit ω) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_; dsimp only [squareOracleIterate]
  refine (measurable_castVec (trajDim_square n T d sqInit sqMode .direct i)).comp
    ((measurable_pi_apply i).comp (measurable_oracleIterate (fun ω ↦ sqOracle (yOracle ω))
      (sqStep f) (fun ω ↦ sqInitVec (xInit ω)) (fun t ↦ ?_) (fun t ↦ ?_) ?_))
  · refine (measurable_castVec (outDim_square n (sqMode t)).symm).comp ((hy t).comp
      (measurable_fst.prodMk (measurable_pi_iff.mpr fun j ↦ (measurable_castVec (trajDim_square n
        T d sqInit sqMode .direct ⟨j.1, Nat.lt_of_lt_of_le j.isLt (by omega)⟩)).comp
        ((measurable_pi_apply j).comp measurable_snd))))
  · refine (measurable_castVec _).comp ((hf t).comp (Measurable.prodMk
      ((measurable_castVec (outDim_square n (sqMode t))).comp measurable_fst)
      (measurable_pi_iff.mpr fun j ↦ (measurable_castVec
        (trajDim_square n T d sqInit sqMode .direct _)).comp
        ((measurable_pi_apply j).comp measurable_snd))))
  · exact measurable_pi_iff.mpr fun j ↦ (measurable_castVec (trajDim_square n T d sqInit sqMode
      .direct ⟨j.1, by omega⟩).symm).comp ((measurable_pi_apply j).comp hx)

/-- Cast-free direct trajectory for square `n × n` matrices. -/
def squareDirectTrajectory [RCLike 𝕜] (mode : Fin T → AccessMode) (Q : Matrix (Fin n) (Fin n) 𝕜)
    (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) : Fin (T + d + 1) → Fin n → 𝕜 :=
  squareOracleIterate (fun t hist ↦ squareApplyMode Q (mode t) (hist ⟨d + t.1, by omega⟩)) f xInit

theorem squareDirectTrajectory_init [RCLike 𝕜] (mode : Fin T → AccessMode) (Q : Matrix (Fin n)
    (Fin n) 𝕜) (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (i : Fin (d + 1)) :
    squareDirectTrajectory mode Q f xInit ⟨i.1, by omega⟩ = xInit i :=
  squareOracleIterate_init _ f xInit i
theorem squareDirectTrajectory_step [RCLike 𝕜] (mode : Fin T → AccessMode) (Q : Matrix (Fin n)
    (Fin n) 𝕜) (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (t : Fin T) :
    squareDirectTrajectory mode Q f xInit ⟨d + t.1 + 1, by omega⟩ =
      f t (squareApplyMode Q (mode t) (squareDirectTrajectory mode Q f xInit ⟨d + t.1, by omega⟩))
        (fun j ↦ squareDirectTrajectory mode Q f xInit ⟨d + t.1 - j.1, by omega⟩) :=
  squareOracleIterate_step _ f xInit t
theorem squareDirectTrajectory_eq_squareOracleIterate [RCLike 𝕜] (mode : Fin T → AccessMode)
    (Q : Matrix (Fin n) (Fin n) 𝕜) (yOracle : ∀ t : Fin T, (Fin (d + t.1 + 1) → Fin n → 𝕜) →
    (Fin n → 𝕜)) (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInit : Fin (d + 1) → Fin n → 𝕜) (h : ∀ t : Fin T,
      squareApplyMode Q (mode t) (squareOracleIterate yOracle f xInit ⟨d + t.1, by omega⟩) =
        yOracle t (fun j ↦ squareOracleIterate yOracle f xInit ⟨j.1, by omega⟩)) :
    squareDirectTrajectory mode Q f xInit = squareOracleIterate yOracle f xInit :=
  squareOracleIterate_congr _ yOracle f xInit h
theorem measurable_squareDirectTrajectory [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (mode : Fin T → AccessMode) (f : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) →
    (Fin n → 𝕜)) (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t))) :
    Measurable fun p : Matrix (Fin n) (Fin n) 𝕜 × (Fin (d + 1) → Fin n → 𝕜) ↦
      squareDirectTrajectory mode p.1 f p.2 := by
  refine measurable_squareOracleIterate _ f Prod.snd (fun t ↦ ?_) hf measurable_snd
  exact (measurable_squareApplyMode (mode t)).comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_pi_apply (⟨d + t.1, by omega⟩ : Fin (d + t.1 + 1))).comp measurable_snd))

private lemma castVec_traj_congr' {m' n' T' d' q : ℕ}
    {initMode : Fin d' → AccessMode} {mode : Fin T' → AccessMode} {finalMode : AccessMode}
    {p₁ p₂ : Fin (T' + d' + 1)} (hp : p₁ = p₂) (h₁ : trajDim m' n' initMode mode finalMode p₁ = q)
    (h₂ : trajDim m' n' initMode mode finalMode p₂ = q)
    (v : TrajVec 𝕜 m' n' T' d' initMode mode finalMode) :
    castVec h₁ (v p₁) = castVec h₂ (v p₂) := by subst hp; rfl

/-- Equivalence between `directTrajectory` for `m = n` and `squareDirectTrajectory`. -/
theorem directTrajectory_square_eq [RCLike 𝕜] {initMode : Fin d → AccessMode}
    {mode : Fin T → AccessMode} {finalMode : AccessMode} (Q : Matrix (Fin n) (Fin n) 𝕜)
    (f : StepFn 𝕜 n n T d initMode mode finalMode)
    (xInit : InitVec 𝕜 n n T d initMode mode finalMode)
    (fSq : Fin T → (Fin n → 𝕜) → (Fin (d + 1) → Fin n → 𝕜) → (Fin n → 𝕜))
    (xInitSq : Fin (d + 1) → Fin n → 𝕜) (hInit : ∀ i : Fin (d + 1),
      castVec (trajDim_square n T d initMode mode finalMode ⟨i.1, by omega⟩) (xInit i) =
        xInitSq i)
    (hf : ∀ (t : Fin T) (y : Fin (outDim n n (mode t)) → 𝕜) (win : ∀ j : Fin (d + 1),
        Fin (trajDim n n initMode mode finalMode ⟨d + t.1 - j.1, by omega⟩) → 𝕜),
      castVec (trajDim_square n T d initMode mode finalMode ⟨d + t.1 + 1, by omega⟩) (f t y win) =
        fSq t (castVec (outDim_square n (mode t)) y) (fun j ↦ castVec (trajDim_square n T d
          initMode mode finalMode ⟨d + t.1 - j.1, by omega⟩) (win j))) :
    ∀ i : Fin (T + d + 1),
      castVec (trajDim_square n T d initMode mode finalMode i) (directTrajectory Q f xInit i) =
        squareDirectTrajectory mode Q fSq xInitSq i := by
  suffices hk : ∀ k : ℕ, k ≤ T + d → ∀ i : Fin (T + d + 1), i.1 = k →
      castVec (trajDim_square n T d initMode mode finalMode i) (directTrajectory Q f xInit i) =
        squareDirectTrajectory mode Q fSq xInitSq i from
    fun i ↦ hk i.1 (Nat.lt_succ_iff.mp i.isLt) i rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkT i hi; by_cases hkd : k ≤ d
    · let j : Fin (d + 1) := ⟨k, by omega⟩
      have hj : i = ⟨j.1, by omega⟩ := Fin.ext (by simp [j, hi])
      rw [castVec_traj_congr' hj _ (trajDim_square n T d initMode mode finalMode ⟨j.1, by omega⟩)
        _, directTrajectory_init]
      conv_rhs => rw [hj]
      rw [squareDirectTrajectory_init]; exact hInit j
    · let t : Fin T := ⟨k - d - 1, by omega⟩
      have ht : i = ⟨d + t.1 + 1, by omega⟩ := Fin.ext (by simp [t, hi]; omega)
      have hlt1 : d + t.1 < k := by simp [t]; omega
      rw [castVec_traj_congr' ht _ (trajDim_square n T d initMode mode finalMode
        ⟨d + t.1 + 1, by omega⟩) _, directTrajectory_step]
      conv_rhs => rw [ht]
      rw [squareDirectTrajectory_step, hf]; congr 1
      · rw [squareApplyMode_eq_applyMode]; congr 2
        rw [← ih (d + t.1) hlt1 (by omega) ⟨d + t.1, by omega⟩ rfl, castVec_castVec]
      · ext j idx; exact congrFun (ih (d + t.1 - j.1) (by omega) (by omega) _ rfl) idx

end SquareIteration

/-! ### Motivating applications from Section 2 -/
section Applications

private lemma applyMode_direct_cast {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ) {md : AccessMode}
    (hmd : md = .direct) (h1 : outDim m n md = m) (h2 : inDim m n md = n)
    (v : Fin (inDim m n md) → ℝ) :
    castVec h1 (applyMode Q md v) = Q *ᵥ castVec h2 v := by subst hmd; rfl
private lemma applyMode_adjoint_cast {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ) {md : AccessMode}
    (hmd : md = .adjoint) (h1 : outDim m n md = n) (h2 : inDim m n md = m)
    (v : Fin (inDim m n md) → ℝ) :
    castVec h1 (applyMode Q md v) = Qᵀ *ᵥ castVec h2 v := by
  subst hmd; exact applyMode_adjoint_real Q v

/-- Lasso objective function ``: `(1/2) * ‖y - Q x‖₂² + λ ‖x‖₁`. -/
def lassoObj {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (lam : ℝ)
    (beta : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * vecL2Norm (y - Q *ᵥ beta) ^ 2 + lam * ∑ i : Fin n, |beta i|
theorem lassoObj_def {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (lam : ℝ)
    (beta : Fin n → ℝ) : lassoObj Q y lam beta =
      (1 / 2 : ℝ) * vecL2Norm (y - Q *ᵥ beta) ^ 2 + lam * ∑ i : Fin n, |beta i| := by rfl

/-- One ISTA iteration ``: `x_{t+1} = η_{λτ}(x_t + τ Qᵀ (y - Q x_t))`. -/
def istaStep {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (lam tau : ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Real.softThreshold (lam * tau) ((x + tau • (Qᵀ *ᵥ (y - Q *ᵥ x))) i)
@[simp] theorem istaStep_apply {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (lam tau : ℝ) (x : Fin n → ℝ) (i : Fin n) : istaStep Q y lam tau x i =
      Real.softThreshold (lam * tau) ((x + tau • (Qᵀ *ᵥ (y - Q *ᵥ x))) i) := by rfl

/-- Equivalence with the `sign(u) * max(|u| - λτ, 0)` formula in ``. -/
theorem istaStep_apply_eq_sign_mul_max {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    {lam tau : ℝ} (hω : 0 ≤ lam * tau) (x : Fin n → ℝ) (i : Fin n) :
    istaStep Q y lam tau x i = (SignType.sign ((x + tau • (Qᵀ *ᵥ (y - Q *ᵥ x))) i) : ℝ) *
      max (|(x + tau • (Qᵀ *ᵥ (y - Q *ᵥ x))) i| - lam * tau) 0 := by
  let u : ℝ := (x + tau • (Qᵀ *ᵥ (y - Q *ᵥ x))) i
  change Real.softThreshold (lam * tau) u = (SignType.sign u : ℝ) * max (|u| - lam * tau) 0
  rw [Real.softThreshold_def]; rcases lt_trichotomy u 0 with hu | hu0 | hu
  · rw [abs_of_neg hu, sign_neg hu, SignType.coe_neg, SignType.coe_one,
      max_eq_right (by linarith : u - lam * tau ≤ 0), zero_sub, neg_one_mul]
  · rw [hu0]; simp [max_eq_right (by linarith : -(lam * tau) ≤ 0)]
  · rw [abs_of_pos hu, sign_pos hu, SignType.coe_one,
      max_eq_right (by linarith : -u - lam * tau ≤ 0), sub_zero, one_mul]

/-- Initial mode sequence (`d = 1`, `.direct`) for ISTA embedding. -/
def istaInitMode : Fin 1 → AccessMode := fun _ ↦ .direct

theorem istaInitMode_def : istaInitMode = fun _ ↦ .direct := (rfl)
@[simp] theorem istaInitMode_apply (i : Fin 1) : istaInitMode i = .direct := (rfl)

/-- Alternating access modes `.direct` (even steps) and `.adjoint` (odd steps) for ISTA. -/
def istaMode (K : ℕ) : Fin (2 * K) → AccessMode :=
  fun t ↦ if t.1 % 2 = 0 then .direct else .adjoint

theorem istaMode_def (K : ℕ) :
    istaMode K = fun t ↦ if t.1 % 2 = 0 then .direct else .adjoint := (rfl)
@[simp] theorem istaMode_even {K : ℕ} {t : Fin (2 * K)} (ht : t.1 % 2 = 0) :
    istaMode K t = .direct := ite_eq_left_iff.mpr fun h ↦ absurd ht h
@[simp] theorem istaMode_odd {K : ℕ} {t : Fin (2 * K)} (ht : t.1 % 2 ≠ 0) :
    istaMode K t = .adjoint := ite_eq_right_iff.mpr fun h ↦ absurd h ht

theorem istaDim_even_eq (m n K k : ℕ) (hk : k ≤ K) :
    trajDim m n istaInitMode (istaMode K) .direct ⟨1 + 2 * k, by omega⟩ = n := by
  rw [trajDim_def, trajSide_def]; split_ifs with h1 <;> [exfalso; simp [istaMode]; simp]; simp at h1
theorem istaDim_odd_eq (m n K k : ℕ) (hk : k < K) :
    trajDim m n istaInitMode (istaMode K) .direct ⟨1 + (2 * k + 1), by omega⟩ = m := by
  rw [trajDim_def, trajSide_def]; split_ifs with h1 h2 <;> [exfalso; simp [istaMode]; exfalso]
  · simp at h1
  · simp at h2; omega

/-- Step update maps embedding ISTA into `directTrajectory` with `T = 2 * K` and `d = 1`. -/
def istaStepFn {m n : ℕ} (K : ℕ) (y : Fin m → ℝ) (lam tau : ℝ) :
    StepFn ℝ m n (2 * K) 1 istaInitMode (istaMode K) .direct := fun t yMul win ↦
  if h : t.1 % 2 = 0 then
    have h_out : outDim m n (istaMode K t) = m := by simp [h]
    have h_next : m = trajDim m n istaInitMode (istaMode K) .direct ⟨1 + t.1 + 1, by omega⟩ :=
      ((congrArg (trajDim m n istaInitMode (istaMode K) .direct) (Fin.ext (by dsimp; omega))).trans
        (istaDim_odd_eq m n K (t.1 / 2) (by omega))).symm
    castVec h_next (y - castVec h_out yMul)
  else
    have h_out : outDim m n (istaMode K t) = n := by simp [h]
    have h_prev : trajDim m n istaInitMode (istaMode K) .direct ⟨1 + t.1 - 1, by omega⟩ = n :=
      (congrArg (trajDim m n istaInitMode (istaMode K) .direct) (Fin.ext (by dsimp; omega))).trans
        (istaDim_even_eq m n K (t.1 / 2) (by omega))
    have h_next : n = trajDim m n istaInitMode (istaMode K) .direct ⟨1 + t.1 + 1, by omega⟩ :=
      ((congrArg (trajDim m n istaInitMode (istaMode K) .direct) (Fin.ext (by dsimp; omega))).trans
        (istaDim_even_eq m n K (t.1 / 2 + 1) (by omega))).symm
    castVec h_next fun i ↦
      Real.softThreshold (lam * tau) ((castVec h_prev (win 1) + tau • castVec h_out yMul) i)

theorem istaStepFn_even {m n K : ℕ} (y : Fin m → ℝ) (lam tau : ℝ) {t : Fin (2 * K)}
    (ht : t.1 % 2 = 0) (yMul : Fin (outDim m n (istaMode K t)) → ℝ)
    (win : ∀ j : Fin 2, Fin (trajDim m n istaInitMode (istaMode K) .direct
      ⟨1 + t.1 - j.1, by omega⟩) → ℝ) :
    istaStepFn K y lam tau t yMul win =
      castVec ((congrArg (trajDim m n istaInitMode (istaMode K) .direct)
        (Fin.ext (by dsimp; omega))).trans (istaDim_odd_eq m n K (t.1 / 2) (by omega))).symm
        (y - castVec (by simp [ht] : outDim m n (istaMode K t) = m) yMul) := by
  dsimp only [istaStepFn]; rw [dite_eq_left ht]

theorem istaStepFn_odd {m n K : ℕ} (y : Fin m → ℝ) (lam tau : ℝ) {t : Fin (2 * K)}
    (ht : t.1 % 2 ≠ 0) (yMul : Fin (outDim m n (istaMode K t)) → ℝ)
    (win : ∀ j : Fin 2, Fin (trajDim m n istaInitMode (istaMode K) .direct
      ⟨1 + t.1 - j.1, by omega⟩) → ℝ) :
    istaStepFn K y lam tau t yMul win =
      castVec ((congrArg (trajDim m n istaInitMode (istaMode K) .direct)
        (Fin.ext (by dsimp; omega))).trans (istaDim_even_eq m n K (t.1 / 2 + 1) (by omega))).symm
        fun i ↦ Real.softThreshold (lam * tau)
          ((castVec ((congrArg (trajDim m n istaInitMode (istaMode K) .direct)
            (Fin.ext (by dsimp; omega))).trans (istaDim_even_eq m n K (t.1 / 2) (by omega)))
            (win 1) +
            tau • castVec (by simp [ht] : outDim m n (istaMode K t) = n) yMul) i) := by
  dsimp only [istaStepFn]; rw [dite_eq_right ht]

theorem measurable_istaStepFn {m n K : ℕ} (y : Fin m → ℝ) (lam tau : ℝ) :
    ∀ t : Fin (2 * K), Measurable (Function.uncurry (istaStepFn (n := n) K y lam tau t)) := by
  intro t; by_cases ht : t.1 % 2 = 0
  · have hfun : Function.uncurry (istaStepFn (n := n) K y lam tau t) =
        fun p ↦ castVec ((congrArg (trajDim m n istaInitMode (istaMode K) .direct)
          (Fin.ext (by dsimp; omega))).trans (istaDim_odd_eq m n K (t.1 / 2) (by omega))).symm
          (y - castVec (by simp [ht] : outDim m n (istaMode K t) = m) p.1) :=
      funext fun p ↦ istaStepFn_even y lam tau ht p.1 p.2
    rw [hfun]
    exact (measurable_castVec _).comp (measurable_const.sub ((measurable_castVec _).comp
      measurable_fst))
  · have hfun : Function.uncurry (istaStepFn (n := n) K y lam tau t) =
        fun p ↦ castVec ((congrArg (trajDim m n istaInitMode (istaMode K) .direct)
          (Fin.ext (by dsimp; omega))).trans
            (istaDim_even_eq m n K (t.1 / 2 + 1) (by omega))).symm
          (fun i ↦ Real.softThreshold (lam * tau)
            ((castVec ((congrArg (trajDim m n istaInitMode (istaMode K) .direct)
              (Fin.ext (by dsimp; omega))).trans (istaDim_even_eq m n K (t.1 / 2) (by omega)))
              (p.2 1) +
              tau • castVec (by simp [ht] : outDim m n (istaMode K t) = n) p.1) i)) :=
      funext fun p ↦ istaStepFn_odd y lam tau ht p.1 p.2
    rw [hfun]
    refine (measurable_castVec _).comp (measurable_pi_iff.mpr fun i ↦
      (Real.continuous_softThreshold (lam * tau)).measurable.comp ?_)
    have h1 : Measurable fun p : (Fin (outDim m n (istaMode K t)) → ℝ) ×
        (∀ j : Fin 2, Fin (trajDim m n istaInitMode (istaMode K) .direct
          ⟨1 + t.1 - j.1, by omega⟩) → ℝ) ↦
        castVec ((congrArg (trajDim m n istaInitMode (istaMode K) .direct)
          (Fin.ext (by dsimp; omega))).trans (istaDim_even_eq m n K (t.1 / 2) (by omega)))
          (p.2 1) :=
      (measurable_castVec _).comp ((measurable_pi_apply 1).comp measurable_snd)
    have h2 : Measurable fun p : (Fin (outDim m n (istaMode K t)) → ℝ) ×
        (∀ j : Fin 2, Fin (trajDim m n istaInitMode (istaMode K) .direct
          ⟨1 + t.1 - j.1, by omega⟩) → ℝ) ↦
        tau • castVec (by simp [ht] : outDim m n (istaMode K t) = n) p.1 :=
      measurable_pi_iff.mpr fun j ↦ measurable_const.mul ((measurable_pi_apply j).comp
        ((measurable_castVec (by simp [ht] : outDim m n (istaMode K t) = n)).comp measurable_fst))
    exact (measurable_pi_apply i).comp (h1.add h2)

/-- Initial condition `(0, x₀)` for the ISTA embedding into `directTrajectory`. -/
def istaInitVec {m n : ℕ} (K : ℕ) (x₀ : Fin n → ℝ) :
    InitVec ℝ m n (2 * K) 1 istaInitMode (istaMode K) .direct := fun i ↦
  if h : i.1 = 0 then 0 else castVec (by
    have hi1 : (⟨i.1, by omega⟩ : Fin (2 * K + 1 + 1)) = ⟨1 + 2 * 0, by omega⟩ :=
      Fin.ext (by have := i.isLt; simp; omega)
    rw [hi1]; exact (istaDim_even_eq m n K 0 (Nat.zero_le K)).symm) x₀

theorem istaInitVec_zero {m n : ℕ} (K : ℕ) (x₀ : Fin n → ℝ) :
    istaInitVec (m := m) K x₀ (0 : Fin 2) = 0 := by
  dsimp only [istaInitVec]; simp; rfl

theorem istaInitVec_one {m n : ℕ} (K : ℕ) (x₀ : Fin n → ℝ) :
    istaInitVec (m := m) K x₀ (1 : Fin 2) =
      castVec (istaDim_even_eq m n K 0 (Nat.zero_le K)).symm x₀ := by
  dsimp only [istaInitVec]; rw [dite_eq_right (by decide)]

theorem measurable_istaInitVec {m n : ℕ} (K : ℕ) :
    Measurable (istaInitVec (m := m) (n := n) K) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : i.1 = 0
  · simp only [istaInitVec, dite_eq_left hi]; exact measurable_const
  · simp only [istaInitVec, dite_eq_right hi]; exact measurable_castVec _

/-- `K` iterations of ISTA (``) coincide with the subsequence at indices
`1 + 2 * k` (`d + 2 * k` with `d = 1`) of `directTrajectory` over `T = 2 * K` alternating steps.
-/
theorem ista_eq_directTrajectory {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (lam tau : ℝ) (x₀ : Fin n → ℝ) (K : ℕ) : ∀ k : ℕ, (hk : k ≤ K) →
    castVec (istaDim_even_eq m n K k hk) (directTrajectory Q (istaStepFn K y lam tau)
      (istaInitVec K x₀) ⟨1 + 2 * k, by omega⟩) = (istaStep Q y lam tau)^[k] x₀ := by
  intro k hk; induction k with
  | zero =>
    rw [Function.iterate_zero, id_eq]
    have hidx : (⟨1 + 2 * 0, by omega⟩ : Fin (2 * K + 1 + 1)) = ⟨(1 : Fin 2).1, by omega⟩ := rfl
    rw [castVec_traj_congr' hidx (istaDim_even_eq m n K 0 hk) ((congrArg (trajDim m n istaInitMode
      (istaMode K) .direct) hidx.symm).trans (istaDim_even_eq m n K 0 hk)) _,
      directTrajectory_init Q (istaStepFn K y lam tau) (istaInitVec K x₀) (1 : Fin 2)]
    dsimp [istaInitVec]; rfl
  | succ k ih =>
    have hk_lt : k < K := hk; have ihk := ih (Nat.le_of_lt hk_lt)
    rw [Function.iterate_succ_apply']
    let t0 : Fin (2 * K) := ⟨2 * k, by omega⟩; let t1 : Fin (2 * K) := ⟨2 * k + 1, by omega⟩
    have ht0 : t0.1 % 2 = 0 := by dsimp [t0]; omega
    have ht1 : t1.1 % 2 ≠ 0 := by dsimp [t1]; omega
    have hmode0 : istaMode K t0 = .direct := by simp [istaMode, ht0]
    have hmode1 : istaMode K t1 = .adjoint := by simp [istaMode, ht1]
    have h_res : castVec (istaDim_odd_eq m n K k hk_lt) (directTrajectory Q
        (istaStepFn K y lam tau) (istaInitVec K x₀) ⟨1 + (2 * k + 1), by omega⟩) =
        y - Q *ᵥ (istaStep Q y lam tau)^[k] x₀ := by
      have heq0 : (⟨1 + (2 * k + 1), by omega⟩ : Fin (2 * K + 1 + 1)) =
          ⟨1 + t0.1 + 1, by omega⟩ := Fin.ext (by dsimp [t0]; omega)
      rw [castVec_traj_congr' heq0 (istaDim_odd_eq m n K k hk_lt) ((congrArg (trajDim m n
        istaInitMode (istaMode K) .direct) heq0.symm).trans (istaDim_odd_eq m n K k hk_lt)) _,
        directTrajectory_step]
      dsimp [istaStepFn]; split_ifs; rw [castVec_castVec, castVec_rfl]
      congr 1; rw [applyMode_direct_cast Q hmode0 (by simp [hmode0]) (by simp [hmode0])]; congr 1
    have heq1 : (⟨1 + 2 * (k + 1), by omega⟩ : Fin (2 * K + 1 + 1)) =
        ⟨1 + t1.1 + 1, by omega⟩ := Fin.ext (by dsimp [t1]; omega)
    rw [castVec_traj_congr' heq1 (istaDim_even_eq m n K (k + 1) hk) ((congrArg (trajDim m n
      istaInitMode (istaMode K) .direct) heq1.symm).trans (istaDim_even_eq m n K (k + 1) hk)) _,
      directTrajectory_step]
    dsimp [istaStepFn]; split_ifs with h
    · exfalso; exact ht1 h
    · rw [castVec_castVec, castVec_rfl]; ext i; simp only [istaStep_apply]; congr 2
      · exact congrFun ihk i
      · rw [applyMode_adjoint_cast Q hmode1 (by simp [istaMode, h]) (by simp [hmode1]),
          castVec_castVec]
        exact congrArg (fun v ↦ tau * (Qᵀ *ᵥ v) i) h_res

/-- Projection matrix `[I_n | 0_{n × (m - n)}]` selecting the first `n` coordinates. -/
def firstNRowsProj (m n : ℕ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
/-- Subsampled matrix `A = [I_n | 0_{n × (m - n)}] Q` from ``. -/
def subsampledOrtho (m n : ℕ) (_hnm : n ≤ m) (Q : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℝ := firstNRowsProj m n * Q

@[simp] theorem subsampledOrtho_apply (m n : ℕ) (hnm : n ≤ m) (Q : Matrix (Fin m) (Fin m) ℝ)
    (i : Fin n) (j : Fin m) : subsampledOrtho m n hnm Q i j = Q (i.castLE hnm) j := by
  rw [subsampledOrtho, Matrix.mul_apply]
  refine (Finset.sum_eq_single (i.castLE hnm) ?_ ?_).trans (by simp [firstNRowsProj])
  · intro b _ hb; have hne : (i : ℕ) ≠ (b : ℕ) := fun h ↦ hb (Fin.ext h.symm)
    simp [firstNRowsProj, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Spectral estimation matrix `D = (1 / m) A diag(y) Aᵀ` from ``. -/
def subsampledMatrix {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (y : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := ((1 : ℝ) / m) • (A * Matrix.diagonal y * Aᵀ)
theorem subsampledMatrix_def {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (y : Fin m → ℝ) :
    subsampledMatrix A y = ((1 : ℝ) / m) • (A * Matrix.diagonal y * Aᵀ) := by rfl
/-- Zero-pad a vector in `ℝ^n` to `ℝ^m`. -/
def padZeros (m n : ℕ) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun j ↦ if h : (j : ℕ) < n then x ⟨j.1, h⟩ else 0
theorem padZeros_def (m n : ℕ) (x : Fin n → ℝ) :
    padZeros m n x = fun j : Fin m ↦ if h : (j : ℕ) < n then x ⟨j.1, h⟩ else 0 := (rfl)
@[simp] theorem padZeros_apply_lt {m n : ℕ} (x : Fin n → ℝ) {j : Fin m} (hj : (j : ℕ) < n) :
    padZeros m n x j = x ⟨j.1, hj⟩ := by rw [padZeros_def]; dsimp only; exact dite_eq_left hj
@[simp] theorem padZeros_apply_ge {m n : ℕ} (x : Fin n → ℝ) {j : Fin m} (hj : ¬ (j : ℕ) < n) :
    padZeros m n x j = 0 := by rw [padZeros_def]; dsimp only; exact dite_eq_right hj
theorem measurable_padZeros (m n : ℕ) : Measurable (padZeros m n) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hj : (j : ℕ) < n
  · simp_rw [padZeros_apply_lt _ hj]; exact measurable_pi_apply (⟨j.1, hj⟩ : Fin n)
  · simp_rw [padZeros_apply_ge _ hj]; exact measurable_const

/-- Restrict a vector in `ℝ^m` to its first `n` coordinates (`n ≤ m`). -/
def truncHead (m n : ℕ) (hnm : n ≤ m) (v : Fin m → ℝ) : Fin n → ℝ := fun i ↦ v (i.castLE hnm)
theorem truncHead_def (m n : ℕ) (hnm : n ≤ m) (v : Fin m → ℝ) :
    truncHead m n hnm v = fun i ↦ v (i.castLE hnm) := (rfl)
@[simp] theorem truncHead_apply {m n : ℕ} (hnm : n ≤ m) (v : Fin m → ℝ) (i : Fin n) :
    truncHead m n hnm v i = v (i.castLE hnm) := (rfl)
@[simp] theorem truncHead_padZeros (m n : ℕ) (hnm : n ≤ m) (x : Fin n → ℝ) :
    truncHead m n hnm (padZeros m n x) = x := by ext i; simp [i.isLt]
theorem measurable_truncHead (m n : ℕ) (hnm : n ≤ m) : Measurable (truncHead m n hnm) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i.castLE hnm)

/-- Algebraic decomposition of `subsampledMatrix (subsampledOrtho m n hnm Q) y *ᵥ x` into
`Qᵀ` and `Q` multiplications. -/
theorem subsampledMatrix_mulVec_eq (m n : ℕ) (hnm : n ≤ m) (Q : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (x : Fin n → ℝ) :
    subsampledMatrix (subsampledOrtho m n hnm Q) y *ᵥ x =
      ((1 : ℝ) / m) • truncHead m n hnm (Q *ᵥ (Matrix.diagonal y *ᵥ (Qᵀ *ᵥ padZeros m n x))) := by
  have h1 : (subsampledOrtho m n hnm Q)ᵀ *ᵥ x = Qᵀ *ᵥ padZeros m n x := by
    ext k; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, subsampledOrtho_apply,
      padZeros]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ (j : ℕ) < n),
        Q j k * (if h : (j : ℕ) < n then x ⟨j.1, h⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ (j : ℕ) < n),
      hzero, add_zero]
    refine Finset.sum_bij (fun i _ ↦ i.castLE hnm) (fun i _ ↦ by simp [i.isLt])
      (fun a _ b _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ ↦ by simp [i.isLt])
  have h2 : ∀ w : Fin m → ℝ, subsampledOrtho m n hnm Q *ᵥ w = truncHead m n hnm (Q *ᵥ w) :=
    fun w ↦ by ext i; simp [Matrix.mulVec, dotProduct, truncHead]
  rw [subsampledMatrix_def, Matrix.smul_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, h1, h2]

/-- Two-step access mode sequence `[.adjoint, .direct]` for multiplying by `D`. -/
def spectralStepMode : Fin 2 → AccessMode := ![.adjoint, .direct]
/-- Step update maps embedding `v ↦ D *ᵥ v` into `squareDirectTrajectory` over `2` steps. -/
def spectralStepFn (m n : ℕ) (hnm : n ≤ m) (y : Fin m → ℝ) :
    Fin 2 → (Fin m → ℝ) → (Fin 1 → Fin m → ℝ) → (Fin m → ℝ)
  | ⟨0, _⟩ => fun yMul _ ↦ Matrix.diagonal y *ᵥ yMul
  | ⟨1, _⟩ => fun yMul _ ↦ ((1 : ℝ) / m) • padZeros m n (truncHead m n hnm yMul)

/-- Multiplication by `D` (``) with `A` from `` equals two
steps of `squareDirectTrajectory` alternating `Qᵀ` (`.adjoint`) and `Q` (`.direct`). -/
theorem spectralMat_mulVec_eq (m n : ℕ) (hnm : n ≤ m) (Q : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (x : Fin n → ℝ) :
    truncHead m n hnm (squareDirectTrajectory spectralStepMode Q (spectralStepFn m n hnm y)
        (fun _ ↦ padZeros m n x) ⟨2, by omega⟩) =
      subsampledMatrix (subsampledOrtho m n hnm Q) y *ᵥ x := by
  let x0 : Fin 1 → Fin m → ℝ := fun _ ↦ padZeros m n x
  rw [show (⟨2, by omega⟩ : Fin 3) = ⟨0 + (1 : Fin 2).1 + 1, by omega⟩ from rfl,
    squareDirectTrajectory_step spectralStepMode Q (spectralStepFn m n hnm y) x0 1]
  dsimp only [spectralStepFn]
  rw [show (⟨0 + (1 : Fin 2).1, by omega⟩ : Fin 3) = ⟨0 + (0 : Fin 2).1 + 1, by omega⟩ from rfl,
    squareDirectTrajectory_step spectralStepMode Q (spectralStepFn m n hnm y) x0 0]
  dsimp only [spectralStepFn]
  rw [show (⟨0 + (0 : Fin 2).1, by omega⟩ : Fin 3) = ⟨(0 : Fin 1).1, by omega⟩ from rfl,
    squareDirectTrajectory_init spectralStepMode Q (spectralStepFn m n hnm y) x0 0,
    show spectralStepMode 1 = .direct from rfl, show spectralStepMode 0 = .adjoint from rfl,
    squareApplyMode_adjoint_real, squareApplyMode_direct, subsampledMatrix_mulVec_eq]
  ext i; simp [x0, truncHead, padZeros, i.isLt]
end Applications

end Papers.arxiv_2101_07464
