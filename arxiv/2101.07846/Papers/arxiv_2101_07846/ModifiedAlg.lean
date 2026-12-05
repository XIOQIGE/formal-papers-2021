module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochen Schütz, David C. Seal, Jonas
   Zeifang, "Parallel-in-time high-order multiderivative IMEX solvers", arXiv:2101.07846 (v1),
   https://arxiv.org/abs/2101.07846, DOI: https://doi.org/10.1007/s10915-021-01733-3.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2101_07846.Parallel

/-!
# Modified Multiderivative IMEX Solver (Algorithm 2): Gauss–Seidel Buffer, Newton, and Parallelism

Section 6 (`sec_results_modifications.tex:1-60, 240-251, 319-343, 484`) of Schütz–Seal–Zeifang
(*Parallel-in-time high-order multiderivative IMEX solvers*, `arXiv:2101.07846v1`): Algorithm 2
(``, `\eqref{eq:predictmod}`, `\eqref{eq:correctmod}`), single-array in-place
Gauss–Seidel stage buffer equivalence, Banach contraction well-posedness, nonlinear Newton residual
formulation and stopping criteria, and parallel dependency DAG `ModHODep` and speedup invariance.
Sweep-wise third-order predictor and high-order convergence theorems for Algorithm 2 are proved in
`Papers/arxiv_2101_07846/ModifiedConvergence.lean`.

## Main declarations

- `gsStageFlux`, `modCorrectMap`, `IsModHBPCCorrect`, `modPredIdx`, `IsModHBPCStep`,
  `IsModHBPCTrajectory`: Gauss–Seidel mixed stage vector and relational specification of Algorithm 2
  (`\eqref{eq:predictmod}`, `\eqref{eq:correctmod}`).
- `gsBufferStep`, `gsBufferPrefix`, `gsSweepBuffer`, `gsBufferPrefix_eq_ite`,
  `gsBufferPrefix_eq_gsStageFlux`, `isModHBPCCorrect_gsSweepBuffer`,
  `existsUnique_isModHBPCCorrect`, `modStepSol`, `modTraj`, `modApprox`,
  `existsUnique_isModHBPCStep`, `existsUnique_isModHBPCTrajectory`: single-array in-place
  Gauss–Seidel stage solver proving the low-storage property and Banach contraction well-posedness.
- `predictResidual`, `modCorrectResidual`, `NewtonConverged`,
  `norm_sub_hbpcPredictStage_le_of_residual`, `norm_sub_gsSweepBuffer_le_of_residual`: nonlinear
  Newton residual formulation (`F(w̃) = f(w̃) - rhs = 0`) and a posteriori error bounds.
- `ModHODep`, `modStepSol_congr_of_modHODep`, `hoProc_predictor_eq_first_corrector`,
  `modHODep_interproc_iff_hoDep`, `isCausalSchedule_modHODep_hoSchedule`,
  `modHODep_lower_bound_of_causal`: task-graph dependencies, processor-0 locality of the modified
  predictor, and exact `2N + kmax - 1` critical-path makespan.

## Source correspondence

- `sec_results_modifications.tex`:
  - `L3-57` (Algorithm 2 ``, `\eqref{eq:predictmod}`, `\eqref{eq:correctmod}`)
  - `L58, L484` (`ModHODep`, processor-0 locality, speedup `N(kmax + 1)/(2N + kmax - 1)`)
  - `L246-251` (single-array in-place Gauss–Seidel storage equivalence)
  - `L322-342` (nonlinear residual `F(w̃) = f(w̃) - rhs` and relative/absolute Newton criteria).

## Formalization Notes

See `Papers/arxiv_2101_07846/Errata.lean` and `README.md#formalization-notes` (Erratum 2:
`\eqref{eq:correctmod}` at `sec_results_modifications.tex:45` writes `0, ..., s` inside the
`s`-stage quadrature `\II_l`; `gsStageFlux` uses `Fin (M + 1)` indexing with `s = M + 1`).
-/

public section

open scoped NNReal

namespace Papers.arxiv_2101_07846

open NumericalAnalysis

/-! ### Algorithm 2 (``), In-Place Gauss–Seidel Buffer, and Well-Posedness -/

section AlgorithmTwo
variable {E : Type*}

/-- Gauss–Seidel mixed stage vector for stage `l` (`\eqref{eq:correctmod}`,
`sec_results_modifications.tex:10-12, 45`): uses current-sweep stages `Wnext j` for `j < l` and
previous-sweep stages `Wprev j` for `l ≤ j`. -/
def gsStageFlux {s : ℕ} (Wprev Wnext : Fin s → E) (l j : Fin s) : E :=
  if j.1 < l.1 then Wnext j else Wprev j

lemma gsStageFlux_def {s : ℕ} (Wprev Wnext : Fin s → E) (l : Fin s) :
    gsStageFlux Wprev Wnext l = fun j ↦ if j.1 < l.1 then Wnext j else Wprev j := by rfl

@[simp, grind =] lemma gsStageFlux_apply {s : ℕ} (Wprev Wnext : Fin s → E) (l j : Fin s) :
    gsStageFlux Wprev Wnext l j = if j.1 < l.1 then Wnext j else Wprev j := by rfl

@[grind =] lemma gsStageFlux_self {s : ℕ} (Wprev Wnext : Fin s → E) (l : Fin s) :
    gsStageFlux Wprev Wnext l l = Wprev l := by simp [gsStageFlux]

@[simp, grind =] lemma gsStageFlux_same {s : ℕ} (W : Fin s → E) (l : Fin s) :
    gsStageFlux W W l = W := by ext j; simp [gsStageFlux]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fixed-point operator for stage `l` of the Gauss–Seidel corrector (`\eqref{eq:correctmod}`). -/
noncomputable def modCorrectMap {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) (Wprev Wnext : Fin (M + 1) → E)
    (uNext : E) (l : Fin (M + 1)) (y : E) : E :=
  hbpcCorrectMap ode T dt (gsStageFlux Wprev Wnext l) uNext l y

lemma modCorrectMap_def {M : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau (M + 1))
    (dt : ℝ) (Wprev Wnext : Fin (M + 1) → E) (uNext : E) (l : Fin (M + 1)) :
    modCorrectMap ode T dt Wprev Wnext uNext l =
      hbpcCorrectMap ode T dt (gsStageFlux Wprev Wnext l) uNext l := by rfl

@[simp, grind =] lemma modCorrectMap_apply_zero {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) (Wprev Wnext : Fin (M + 1) → E)
    (uNext y : E) :
    modCorrectMap ode T dt Wprev Wnext uNext 0 y = uNext := by simp [modCorrectMap]

@[simp, grind =] lemma modCorrectMap_apply_ne_zero {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) (Wprev Wnext : Fin (M + 1) → E)
    (uNext : E) {l : Fin (M + 1)} (hl : l ≠ 0) (y : E) :
    modCorrectMap ode T dt Wprev Wnext uNext l y =
      uNext + dt • (ode.phiI y - ode.phiI (Wprev l)) -
        (dt ^ 2 / 2) • (ode.dPhii y - ode.dPhii (Wprev l)) +
        rkQuad T dt (fun j ↦ ode.phi (gsStageFlux Wprev Wnext l j))
          (fun j ↦ ode.dotPhi (gsStageFlux Wprev Wnext l j)) l := by
  simp [modCorrectMap, hl]

/-- Relational specification of a Gauss–Seidel correction sweep `Wprev → Wnext`
(`\eqref{eq:correctmod}`). -/
def IsModHBPCCorrect {M : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau (M + 1))
    (dt : ℝ) (Wprev Wnext : Fin (M + 1) → E) (uNext : E) : Prop :=
  ∀ l : Fin (M + 1), modCorrectMap ode T dt Wprev Wnext uNext l (Wnext l) = Wnext l

lemma isModHBPCCorrect_def {M : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau (M + 1))
    (dt : ℝ) (Wprev Wnext : Fin (M + 1) → E) (uNext : E) :
    IsModHBPCCorrect ode T dt Wprev Wnext uNext =
      ∀ l : Fin (M + 1), modCorrectMap ode T dt Wprev Wnext uNext l (Wnext l) = Wnext l := by rfl

@[simp, grind =] lemma isModHBPCCorrect_iff {M : ℕ} {ode : SplitODE E}
    {T : TwoDerivativeButcherTableau (M + 1)} {dt : ℝ} {Wprev Wnext : Fin (M + 1) → E}
    {uNext : E} :
    IsModHBPCCorrect ode T dt Wprev Wnext uNext ↔
      ∀ l : Fin (M + 1), modCorrectMap ode T dt Wprev Wnext uNext l (Wnext l) = Wnext l := by rfl

/-- Previous-step sweep index `1` (`w^{n-1, [1], s}`) read by the modified predictor
`\eqref{eq:predictmod}` (`1 ≤ kmax`). -/
def modPredIdx (kmax : ℕ) (hkmax : 1 ≤ kmax) : Fin (kmax + 1) :=
  ⟨1, Nat.lt_succ_of_le hkmax⟩

lemma modPredIdx_def (kmax : ℕ) (hkmax : 1 ≤ kmax) :
    modPredIdx kmax hkmax = ⟨1, Nat.lt_succ_of_le hkmax⟩ := by rfl

@[simp, grind =] lemma modPredIdx_val (kmax : ℕ) (hkmax : 1 ≤ kmax) :
    (modPredIdx kmax hkmax).1 = 1 := by rfl

/-- Single-step predicate for Algorithm 2 (``, `1 ≤ kmax`): modified
predictor `\eqref{eq:predictmod}` seeded from `wPrevLast 1` and `kmax` Gauss–Seidel correction
sweeps `\eqref{eq:correctmod}`. -/
def IsModHBPCStep {M : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (hkmax : 1 ≤ kmax) (dt : ℝ) (wPrevLast : Fin (kmax + 1) → E)
    (W : Fin (kmax + 1) → Fin (M + 1) → E) : Prop :=
  IsHBPCPredict ode T dt (wPrevLast (modPredIdx kmax hkmax)) (W 0) ∧
    ∀ k : Fin kmax,
      IsModHBPCCorrect ode T dt (W k.castSucc) (W k.succ) (wPrevLast (hbpcPrevIdx kmax k))

lemma isModHBPCStep_def {M : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (hkmax : 1 ≤ kmax) (dt : ℝ) (wPrevLast : Fin (kmax + 1) → E)
    (W : Fin (kmax + 1) → Fin (M + 1) → E) :
    IsModHBPCStep ode T kmax hkmax dt wPrevLast W =
      (IsHBPCPredict ode T dt (wPrevLast (modPredIdx kmax hkmax)) (W 0) ∧
        ∀ k : Fin kmax,
          IsModHBPCCorrect ode T dt (W k.castSucc) (W k.succ)
            (wPrevLast (hbpcPrevIdx kmax k))) := by rfl

@[simp, grind =] lemma isModHBPCStep_iff {M : ℕ} {ode : SplitODE E}
    {T : TwoDerivativeButcherTableau (M + 1)} {kmax : ℕ} {hkmax : 1 ≤ kmax} {dt : ℝ}
    {wPrevLast : Fin (kmax + 1) → E} {W : Fin (kmax + 1) → Fin (M + 1) → E} :
    IsModHBPCStep ode T kmax hkmax dt wPrevLast W ↔
      IsHBPCPredict ode T dt (wPrevLast (modPredIdx kmax hkmax)) (W 0) ∧
        ∀ k : Fin kmax,
          IsModHBPCCorrect ode T dt (W k.castSucc) (W k.succ)
            (wPrevLast (hbpcPrevIdx kmax k)) := by rfl

/-- Multi-step trajectory predicate for Algorithm 2 (``, `1 ≤ kmax`). -/
def IsModHBPCTrajectory {M : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (hkmax : 1 ≤ kmax) (dt : ℝ)
    (sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → E) : Prop :=
  sol 0 = (fun _ _ ↦ ode.w0) ∧
    ∀ n : ℕ, IsModHBPCStep ode T kmax hkmax dt (fun k ↦ sol n k (Fin.last M)) (sol (n + 1))

lemma isModHBPCTrajectory_def {M : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (hkmax : 1 ≤ kmax) (dt : ℝ)
    (sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → E) :
    IsModHBPCTrajectory ode T kmax hkmax dt sol =
      (sol 0 = (fun _ _ ↦ ode.w0) ∧
        ∀ n : ℕ, IsModHBPCStep ode T kmax hkmax dt (fun k ↦ sol n k (Fin.last M))
          (sol (n + 1))) := by rfl

@[simp, grind =] lemma isModHBPCTrajectory_iff {M : ℕ} {ode : SplitODE E}
    {T : TwoDerivativeButcherTableau (M + 1)} {kmax : ℕ} {hkmax : 1 ≤ kmax} {dt : ℝ}
    {sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → E} :
    IsModHBPCTrajectory ode T kmax hkmax dt sol ↔
      sol 0 = (fun _ _ ↦ ode.w0) ∧
        ∀ n : ℕ, IsModHBPCStep ode T kmax hkmax dt (fun k ↦ sol n k (Fin.last M))
          (sol (n + 1)) := by rfl

section Complete
variable [CompleteSpace E] {M : ℕ} (ode : SplitODE E)
  (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
  (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
  {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
  (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ)

/-- Single-array in-place Gauss–Seidel stage update (`sec_results_modifications.tex:246-248`):
overwrites entry `l` of stage buffer `buf` with the unique Banach fixed point of
`hbpcCorrectMap ode T dt buf uNext l`. -/
noncomputable def gsBufferStep (buf : Fin (M + 1) → E) (uNext : E)
    (l : Fin (M + 1)) : Fin (M + 1) → E :=
  Function.update buf l (hbpcCorrectStage ode T dt hI hdI hθ hdt buf uNext l)

lemma gsBufferStep_def (buf : Fin (M + 1) → E) (uNext : E) (l : Fin (M + 1)) :
    gsBufferStep ode T dt hI hdI hθ hdt buf uNext l =
      Function.update buf l (hbpcCorrectStage ode T dt hI hdI hθ hdt buf uNext l) := by rfl

@[simp, grind =] lemma gsBufferStep_self (buf : Fin (M + 1) → E) (uNext : E) (l : Fin (M + 1)) :
    gsBufferStep ode T dt hI hdI hθ hdt buf uNext l l =
      hbpcCorrectStage ode T dt hI hdI hθ hdt buf uNext l := by simp [gsBufferStep]

lemma gsBufferStep_of_ne (buf : Fin (M + 1) → E) (uNext : E) {l j : Fin (M + 1)} (hne : j ≠ l) :
    gsBufferStep ode T dt hI hdI hθ hdt buf uNext l j = buf j := by simp [gsBufferStep, hne]

/-- Sequential in-place Gauss–Seidel buffer state after updating the first `m` stages `0, ..., m-1`
in a single stage array initialized to `Wprev`. -/
noncomputable def gsBufferPrefix (Wprev : Fin (M + 1) → E) (uNext : E) :
    ℕ → Fin (M + 1) → E
  | 0 => Wprev
  | m + 1 =>
    if hm : m < M + 1 then
      gsBufferStep ode T dt hI hdI hθ hdt (gsBufferPrefix Wprev uNext m) uNext ⟨m, hm⟩
    else gsBufferPrefix Wprev uNext m

@[simp, grind =] lemma gsBufferPrefix_zero (Wprev : Fin (M + 1) → E) (uNext : E) :
    gsBufferPrefix ode T dt hI hdI hθ hdt Wprev uNext 0 = Wprev := by rfl

lemma gsBufferPrefix_succ_of_lt (Wprev : Fin (M + 1) → E) (uNext : E) {m : ℕ} (hm : m < M + 1) :
    gsBufferPrefix ode T dt hI hdI hθ hdt Wprev uNext (m + 1) =
      gsBufferStep ode T dt hI hdI hθ hdt
        (gsBufferPrefix ode T dt hI hdI hθ hdt Wprev uNext m) uNext ⟨m, hm⟩ := by
  simp [gsBufferPrefix, hm]

/-- Full single-buffer Gauss–Seidel correction sweep `gsSweepBuffer` (`m = M + 1`). -/
noncomputable def gsSweepBuffer (Wprev : Fin (M + 1) → E) (uNext : E) : Fin (M + 1) → E :=
  gsBufferPrefix ode T dt hI hdI hθ hdt Wprev uNext (M + 1)

lemma gsSweepBuffer_def (Wprev : Fin (M + 1) → E) (uNext : E) :
    gsSweepBuffer ode T dt hI hdI hθ hdt Wprev uNext =
      gsBufferPrefix ode T dt hI hdI hθ hdt Wprev uNext (M + 1) := by rfl

private lemma gsBufferPrefix_preserve_above (Wprev : Fin (M + 1) → E) (uNext : E)
    {m : ℕ} (j : Fin (M + 1)) (hmj : m ≤ j.1) :
    gsBufferPrefix ode T dt hI hdI hθ hdt Wprev uNext m j = Wprev j := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm : m < M + 1 := lt_trans (Nat.lt_of_succ_le hmj) j.isLt
    have hne : j ≠ ⟨m, hm⟩ := fun heq ↦ by
      have := congr_arg Fin.val heq; dsimp at this; omega
    rw [gsBufferPrefix_succ_of_lt ode T dt hI hdI hθ hdt Wprev uNext hm,
      gsBufferStep_of_ne _ _ _ _ _ _ _ _ _ hne]
    exact ih (Nat.le_of_succ_le hmj)

private lemma gsBufferPrefix_preserve_below (Wprev : Fin (M + 1) → E) (uNext : E)
    {m k : ℕ} (hmk : m ≤ k) (j : Fin (M + 1)) (hjm : j.1 < m) :
    gsBufferPrefix ode T dt hI hdI hθ hdt Wprev uNext k j =
      gsBufferPrefix ode T dt hI hdI hθ hdt Wprev uNext m j := by
  induction k, hmk using Nat.le_induction with
  | base => rfl
  | succ k hmk ih =>
    by_cases hk : k < M + 1
    · have hne : j ≠ ⟨k, hk⟩ := fun heq ↦ by
        have := congr_arg Fin.val heq; dsimp at this; omega
      rw [gsBufferPrefix_succ_of_lt ode T dt hI hdI hθ hdt Wprev uNext hk,
        gsBufferStep_of_ne _ _ _ _ _ _ _ _ _ hne, ih]
    · simp [gsBufferPrefix, hk, ih]

/-- Exact low-storage invariant (`sec_results_modifications.tex:246-248`): after `m ≤ M + 1`
in-place stage updates, the single stage buffer holds `gsSweepBuffer` at `j < m` and `Wprev` at
`m ≤ j`. -/
theorem gsBufferPrefix_eq_ite (Wprev : Fin (M + 1) → E) (uNext : E) {m : ℕ} (hm : m ≤ M + 1)
    (j : Fin (M + 1)) :
    gsBufferPrefix ode T dt hI hdI hθ hdt Wprev uNext m j =
      if j.1 < m then gsSweepBuffer ode T dt hI hdI hθ hdt Wprev uNext j else Wprev j := by
  split_ifs with hjm
  · rw [gsSweepBuffer_def]
    exact (gsBufferPrefix_preserve_below ode T dt hI hdI hθ hdt Wprev uNext hm j hjm).symm
  · exact gsBufferPrefix_preserve_above ode T dt hI hdI hθ hdt Wprev uNext j (by omega)

/-- At stage `l`, the in-place buffer `gsBufferPrefix ... l.1` equals the Gauss–Seidel stage
vector `gsStageFlux Wprev (gsSweepBuffer ... Wprev uNext) l`. -/
theorem gsBufferPrefix_eq_gsStageFlux (Wprev : Fin (M + 1) → E) (uNext : E) (l : Fin (M + 1)) :
    gsBufferPrefix ode T dt hI hdI hθ hdt Wprev uNext l.1 =
      gsStageFlux Wprev (gsSweepBuffer ode T dt hI hdI hθ hdt Wprev uNext) l := by
  ext j
  rw [gsBufferPrefix_eq_ite ode T dt hI hdI hθ hdt Wprev uNext l.isLt.le j, gsStageFlux_apply]

/-- `gsSweepBuffer` satisfies the Gauss–Seidel corrector equations `IsModHBPCCorrect` using a
single overwritten stage array (`sec_results_modifications.tex:12, 246-248`). -/
theorem isModHBPCCorrect_gsSweepBuffer (Wprev : Fin (M + 1) → E) (uNext : E) :
    IsModHBPCCorrect ode T dt Wprev (gsSweepBuffer ode T dt hI hdI hθ hdt Wprev uNext) uNext := by
  intro l
  have hval : gsSweepBuffer ode T dt hI hdI hθ hdt Wprev uNext l =
      hbpcCorrectStage ode T dt hI hdI hθ hdt
        (gsBufferPrefix ode T dt hI hdI hθ hdt Wprev uNext l.1) uNext l := by
    rw [gsSweepBuffer_def,
      gsBufferPrefix_preserve_below ode T dt hI hdI hθ hdt Wprev uNext
        (Nat.succ_le_of_lt l.isLt) l (Nat.lt_succ_self l.1),
      gsBufferPrefix_succ_of_lt ode T dt hI hdI hθ hdt Wprev uNext l.isLt]
    exact gsBufferStep_self ode T dt hI hdI hθ hdt _ uNext l
  rw [modCorrectMap_def, ← gsBufferPrefix_eq_gsStageFlux ode T dt hI hdI hθ hdt Wprev uNext l, hval]
  exact isHBPCCorrect_iff.mp (isHBPCCorrect_hbpcCorrectStage ode T dt hI hdI hθ hdt _ uNext) l

/-- Uniqueness of solutions to `IsModHBPCCorrect` under the implicit Banach contraction condition
`|dt| * L_I + |dt|^2 / 2 * L_dI ≤ θ < 1`. -/
theorem eq_gsSweepBuffer_of_isModHBPCCorrect {Wprev Wnext : Fin (M + 1) → E} {uNext : E}
    (hW : IsModHBPCCorrect ode T dt Wprev Wnext uNext) :
    Wnext = gsSweepBuffer ode T dt hI hdI hθ hdt Wprev uNext := by
  have hgs := isModHBPCCorrect_gsSweepBuffer ode T dt hI hdI hθ hdt Wprev uNext
  ext l
  suffices ∀ n : ℕ, ∀ j : Fin (M + 1), j.1 = n →
      Wnext j = gsSweepBuffer ode T dt hI hdI hθ hdt Wprev uNext j from this l.1 l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro j hjn
    have hflux : gsStageFlux Wprev Wnext j =
        gsStageFlux Wprev (gsSweepBuffer ode T dt hI hdI hθ hdt Wprev uNext) j := by
      ext i; simp only [gsStageFlux_apply]
      split_ifs with hij
      · exact ih i.1 (by omega) i rfl
      · rfl
    have hfp₁ : hbpcCorrectMap ode T dt
        (gsStageFlux Wprev (gsSweepBuffer ode T dt hI hdI hθ hdt Wprev uNext) j) uNext j (Wnext j) =
        Wnext j := by simpa only [modCorrectMap_def, hflux] using hW j
    have hfp₂ : hbpcCorrectMap ode T dt
        (gsStageFlux Wprev (gsSweepBuffer ode T dt hI hdI hθ hdt Wprev uNext) j) uNext j
        (gsSweepBuffer ode T dt hI hdI hθ hdt Wprev uNext j) =
        gsSweepBuffer ode T dt hI hdI hθ hdt Wprev uNext j := hgs j
    have hc := contractingWith_hbpcCorrectMap ode T hI hdI hθ hdt
      (gsStageFlux Wprev (gsSweepBuffer ode T dt hI hdI hθ hdt Wprev uNext) j) uNext j
    exact (hc.fixedPoint_unique hfp₁).trans (hc.fixedPoint_unique hfp₂).symm

include hI hdI hθ hdt in
/-- Existence and uniqueness of the Gauss–Seidel correction sweep `IsModHBPCCorrect`. -/
theorem existsUnique_isModHBPCCorrect (Wprev : Fin (M + 1) → E) (uNext : E) :
    ∃! Wnext : Fin (M + 1) → E, IsModHBPCCorrect ode T dt Wprev Wnext uNext :=
  ⟨gsSweepBuffer ode T dt hI hdI hθ hdt Wprev uNext,
    isModHBPCCorrect_gsSweepBuffer ode T dt hI hdI hθ hdt Wprev uNext,
    fun _ hW ↦ eq_gsSweepBuffer_of_isModHBPCCorrect ode T dt hI hdI hθ hdt hW⟩

section WithUnitNodes
variable (hT : T.IsInUnitInterval) {kmax : ℕ} (hkmax : 1 ≤ kmax)

/-- Constructive single-step solver for Algorithm 2 (``, `1 ≤ kmax`). -/
noncomputable def modStepSol (wPrevLast : Fin (kmax + 1) → E)
    (k : Fin (kmax + 1)) : Fin (M + 1) → E :=
  Nat.rec
    (hbpcPredictStage ode T dt hI hdI hT hθ hdt (wPrevLast (modPredIdx kmax hkmax)))
    (fun m prev ↦
      if hm : m < kmax then
        gsSweepBuffer ode T dt hI hdI hθ hdt prev (wPrevLast (hbpcPrevIdx kmax ⟨m, hm⟩))
      else prev)
    k.1

@[simp, grind =] lemma modStepSol_zero (wPrevLast : Fin (kmax + 1) → E) :
    modStepSol ode T dt hI hdI hθ hdt hT hkmax wPrevLast 0 =
      hbpcPredictStage ode T dt hI hdI hT hθ hdt (wPrevLast (modPredIdx kmax hkmax)) := by rfl

@[simp, grind =] lemma modStepSol_succ (wPrevLast : Fin (kmax + 1) → E) (m : Fin kmax) :
    modStepSol ode T dt hI hdI hθ hdt hT hkmax wPrevLast m.succ =
      gsSweepBuffer ode T dt hI hdI hθ hdt
        (modStepSol ode T dt hI hdI hθ hdt hT hkmax wPrevLast m.castSucc)
        (wPrevLast (hbpcPrevIdx kmax m)) := by
  simp only [modStepSol, Fin.val_succ, m.isLt, ↓reduceDIte]; rfl

/-- `modStepSol` satisfies `IsModHBPCStep`. -/
theorem isModHBPCStep_modStepSol (wPrevLast : Fin (kmax + 1) → E) :
    IsModHBPCStep ode T kmax hkmax dt wPrevLast
      (modStepSol ode T dt hI hdI hθ hdt hT hkmax wPrevLast) :=
  ⟨isHBPCPredict_hbpcPredictStage ode T dt hI hdI hT hθ hdt _,
    fun m ↦ by
      rw [modStepSol_succ]
      exact isModHBPCCorrect_gsSweepBuffer ode T dt hI hdI hθ hdt _ _⟩

/-- Uniqueness of `IsModHBPCStep` solutions. -/
theorem eq_modStepSol_of_isModHBPCStep {wPrevLast : Fin (kmax + 1) → E}
    {W : Fin (kmax + 1) → Fin (M + 1) → E}
    (hW : IsModHBPCStep ode T kmax hkmax dt wPrevLast W) :
    W = modStepSol ode T dt hI hdI hθ hdt hT hkmax wPrevLast := by
  suffices ∀ k : Fin (kmax + 1), W k = modStepSol ode T dt hI hdI hθ hdt hT hkmax wPrevLast k from
    funext this
  intro k
  induction k using Fin.induction with
  | zero =>
    rw [modStepSol_zero]
    exact eq_hbpcPredictStage_of_isHBPCPredict hI hdI hT hθ hdt hW.1
  | succ m ih =>
    rw [modStepSol_succ, ← ih]
    exact eq_gsSweepBuffer_of_isModHBPCCorrect ode T dt hI hdI hθ hdt (hW.2 m)

include hI hdI hθ hdt hT in
/-- Existence and uniqueness of a single step of Algorithm 2 (``). -/
theorem existsUnique_isModHBPCStep (wPrevLast : Fin (kmax + 1) → E) :
    ∃! W : Fin (kmax + 1) → Fin (M + 1) → E,
      IsModHBPCStep ode T kmax hkmax dt wPrevLast W :=
  ⟨modStepSol ode T dt hI hdI hθ hdt hT hkmax wPrevLast,
    isModHBPCStep_modStepSol ode T dt hI hdI hθ hdt hT hkmax wPrevLast,
    fun _ hW ↦ eq_modStepSol_of_isModHBPCStep ode T dt hI hdI hθ hdt hT hkmax hW⟩

/-- Constructive multi-step trajectory of Algorithm 2 (``). -/
noncomputable def modTraj : ℕ → Fin (kmax + 1) → Fin (M + 1) → E
  | 0 => fun _ _ ↦ ode.w0
  | n + 1 =>
    modStepSol ode T dt hI hdI hθ hdt hT hkmax
      (fun k ↦ modTraj n k (Fin.last M))

@[simp, grind =] lemma modTraj_zero :
    modTraj ode T dt hI hdI hθ hdt hT hkmax 0 = fun _ _ ↦ ode.w0 := by rfl

@[simp, grind =] lemma modTraj_succ (n : ℕ) :
    modTraj ode T dt hI hdI hθ hdt hT hkmax (n + 1) =
      modStepSol ode T dt hI hdI hθ hdt hT hkmax
        (fun k ↦ modTraj ode T dt hI hdI hθ hdt hT hkmax n k (Fin.last M)) := by rfl

/-- Step-output approximation `w^n := w^{n-1, [kmax], s}` of Algorithm 2
(`sec_results_modifications.tex:54`). -/
noncomputable def modApprox (n : ℕ) : E :=
  modTraj ode T dt hI hdI hθ hdt hT hkmax n (Fin.last kmax) (Fin.last M)

lemma modApprox_def (n : ℕ) :
    modApprox ode T dt hI hdI hθ hdt hT hkmax n =
      modTraj ode T dt hI hdI hθ hdt hT hkmax n (Fin.last kmax) (Fin.last M) := by rfl

@[simp, grind =] lemma modApprox_zero :
    modApprox ode T dt hI hdI hθ hdt hT hkmax 0 = ode.w0 := by rfl

/-- `modTraj` satisfies `IsModHBPCTrajectory`. -/
theorem isModHBPCTrajectory_modTraj :
    IsModHBPCTrajectory ode T kmax hkmax dt (modTraj ode T dt hI hdI hθ hdt hT hkmax) :=
  ⟨rfl, fun n ↦ isModHBPCStep_modStepSol ode T dt hI hdI hθ hdt hT hkmax
    (fun k ↦ modTraj ode T dt hI hdI hθ hdt hT hkmax n k (Fin.last M))⟩

include hI hdI hθ hdt hT in
/-- Existence and uniqueness of multi-step trajectories of Algorithm 2
(``). -/
theorem existsUnique_isModHBPCTrajectory :
    ∃! sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → E,
      IsModHBPCTrajectory ode T kmax hkmax dt sol := by
  refine ⟨modTraj ode T dt hI hdI hθ hdt hT hkmax,
    isModHBPCTrajectory_modTraj ode T dt hI hdI hθ hdt hT hkmax, fun sol hsol ↦ ?_⟩
  suffices ∀ n : ℕ, sol n = modTraj ode T dt hI hdI hθ hdt hT hkmax n from funext this
  intro n
  induction n with
  | zero => exact hsol.1
  | succ n ih =>
    rw [modTraj_succ, ← ih]
    exact eq_modStepSol_of_isModHBPCStep ode T dt hI hdI hθ hdt hT hkmax (hsol.2 n)

end WithUnitNodes
end Complete
end AlgorithmTwo

/-! ### Nonlinear Newton Residuals and Stopping Criteria -/

section NewtonResidual
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonlinear predictor stage residual `F(w̃) = f(w̃) - rhs`
(`sec_results_modifications.tex:324-330`):
`f(w̃) = w̃ - c_l Δt Φ_I(w̃) + ((c_l Δt)^2 / 2) \dot Φ_I(w̃)` minus
`rhs = u₁ + c_l Δt Φ_E(u₁) + ((c_l Δt)^2 / 2) \dot Φ_E(u₁)`. -/
noncomputable def predictResidual {s : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau s)
    (dt : ℝ) (u₁ : E) (l : Fin s) (wTilde : E) : E :=
  (wTilde - (T.nodes l * dt) • ode.phiI wTilde + ((T.nodes l * dt) ^ 2 / 2) • ode.dPhii wTilde) -
    (u₁ + (T.nodes l * dt) • ode.phiE u₁ + ((T.nodes l * dt) ^ 2 / 2) • ode.dPhie u₁)

lemma predictResidual_def {s : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau s)
    (dt : ℝ) (u₁ : E) (l : Fin s) (wTilde : E) :
    predictResidual ode T dt u₁ l wTilde =
      (wTilde - (T.nodes l * dt) • ode.phiI wTilde +
          ((T.nodes l * dt) ^ 2 / 2) • ode.dPhii wTilde) -
        (u₁ + (T.nodes l * dt) • ode.phiE u₁ + ((T.nodes l * dt) ^ 2 / 2) • ode.dPhie u₁) := by
  rfl

/-- Exact algebraic identity `predictResidual ... w̃ = w̃ - hbpcPredictMap ... w̃`. -/
@[simp, grind =] theorem predictResidual_eq_sub_hbpcPredictMap {s : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau s) (dt : ℝ) (u₁ : E) (l : Fin s) (wTilde : E) :
    predictResidual ode T dt u₁ l wTilde = wTilde - hbpcPredictMap ode T dt u₁ l wTilde := by
  rw [predictResidual_def, hbpcPredictMap_apply]; module

/-- `predictResidual ... w̃ = 0` iff `w̃` solves the predictor fixed-point equation. -/
theorem predictResidual_eq_zero_iff {s : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau s) (dt : ℝ) (u₁ : E) (l : Fin s) (wTilde : E) :
    predictResidual ode T dt u₁ l wTilde = 0 ↔ hbpcPredictMap ode T dt u₁ l wTilde = wTilde := by
  rw [predictResidual_eq_sub_hbpcPredictMap, sub_eq_zero, eq_comm]

/-- Nonlinear Gauss–Seidel corrector stage residual `F(w̃) = f(w̃) - rhs` for `l ≠ 0` and
`w̃ - uNext` at `l = 0` (`sec_results_modifications.tex:332-335`). -/
noncomputable def modCorrectResidual {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) (Wprev Wnext : Fin (M + 1) → E)
    (uNext : E) (l : Fin (M + 1)) (wTilde : E) : E :=
  if l = 0 then wTilde - uNext
  else
    (wTilde - dt • ode.phiI wTilde + (dt ^ 2 / 2) • ode.dPhii wTilde) -
      (uNext - dt • ode.phiI (Wprev l) + (dt ^ 2 / 2) • ode.dPhii (Wprev l) +
        rkQuad T dt (fun j ↦ ode.phi (gsStageFlux Wprev Wnext l j))
          (fun j ↦ ode.dotPhi (gsStageFlux Wprev Wnext l j)) l)

lemma modCorrectResidual_def {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) (Wprev Wnext : Fin (M + 1) → E)
    (uNext : E) (l : Fin (M + 1)) (wTilde : E) :
    modCorrectResidual ode T dt Wprev Wnext uNext l wTilde =
      if l = 0 then wTilde - uNext
      else
        (wTilde - dt • ode.phiI wTilde + (dt ^ 2 / 2) • ode.dPhii wTilde) -
          (uNext - dt • ode.phiI (Wprev l) + (dt ^ 2 / 2) • ode.dPhii (Wprev l) +
            rkQuad T dt (fun j ↦ ode.phi (gsStageFlux Wprev Wnext l j))
              (fun j ↦ ode.dotPhi (gsStageFlux Wprev Wnext l j)) l) := by rfl

/-- Exact algebraic identity `modCorrectResidual ... w̃ = w̃ - modCorrectMap ... w̃`. -/
@[simp, grind =] theorem modCorrectResidual_eq_sub_modCorrectMap {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) (Wprev Wnext : Fin (M + 1) → E)
    (uNext : E) (l : Fin (M + 1)) (wTilde : E) :
    modCorrectResidual ode T dt Wprev Wnext uNext l wTilde =
      wTilde - modCorrectMap ode T dt Wprev Wnext uNext l wTilde := by
  by_cases hl : l = 0
  · subst hl; simp [modCorrectResidual]
  · simp only [modCorrectResidual_def, hl, ↓reduceIte, modCorrectMap_apply_ne_zero _ _ _ _ _ _ hl]
    module

/-- `modCorrectResidual ... w̃ = 0` iff `w̃` solves the Gauss–Seidel corrector stage equation. -/
theorem modCorrectResidual_eq_zero_iff {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) (Wprev Wnext : Fin (M + 1) → E)
    (uNext : E) (l : Fin (M + 1)) (wTilde : E) :
    modCorrectResidual ode T dt Wprev Wnext uNext l wTilde = 0 ↔
      modCorrectMap ode T dt Wprev Wnext uNext l wTilde = wTilde := by
  rw [modCorrectResidual_eq_sub_modCorrectMap, sub_eq_zero, eq_comm]

/-- Combined relative/absolute Newton convergence predicate
(`sec_results_modifications.tex:337-340`, where `epsRel = 10⁻⁶` and `epsAbs = 10⁻¹⁴` in the
benchmark solver). -/
def NewtonConverged (epsRel epsAbs : ℝ) (resInit resCur : E) : Prop :=
  ‖resCur‖ ≤ epsRel * ‖resInit‖ ∨ ‖resCur‖ ≤ epsAbs

omit [NormedSpace ℝ E] in
lemma newtonConverged_def (epsRel epsAbs : ℝ) (resInit resCur : E) :
    NewtonConverged epsRel epsAbs resInit resCur =
      (‖resCur‖ ≤ epsRel * ‖resInit‖ ∨ ‖resCur‖ ≤ epsAbs) := by rfl

omit [NormedSpace ℝ E] in
@[simp, grind =] lemma newtonConverged_iff {epsRel epsAbs : ℝ} {resInit resCur : E} :
    NewtonConverged epsRel epsAbs resInit resCur ↔
      ‖resCur‖ ≤ epsRel * ‖resInit‖ ∨ ‖resCur‖ ≤ epsAbs := by rfl

/-- A posteriori Banach error bound for an approximate Newton iterate `wTilde` of the predictor:
`‖wTilde - hbpcPredictStage ... u₁ l‖ ≤ (1 - θ)⁻¹ * ‖predictResidual ... wTilde‖`. -/
theorem norm_sub_hbpcPredictStage_le_of_residual [CompleteSpace E] {s : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau s) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ) (u₁ : E) (l : Fin s) (wTilde : E) :
    ‖wTilde - hbpcPredictStage ode T dt hI hdI hT hθ hdt u₁ l‖ ≤
      (1 - θ)⁻¹ * ‖predictResidual ode T dt u₁ l wTilde‖ := by
  let wStar := hbpcPredictStage ode T dt hI hdI hT hθ hdt u₁ l
  have hc := contractingWith_hbpcPredictMap ode T hI hdI hT hθ hdt u₁ l
  have hfp : hbpcPredictMap ode T dt u₁ l wStar = wStar :=
    isHBPCPredict_iff.mp (isHBPCPredict_hbpcPredictStage ode T dt hI hdI hT hθ hdt u₁) l
  have hd := hc.apriori_dist_iterate_fixedPoint_le wTilde 0
  simp only [Function.iterate_zero, id_eq, pow_zero, mul_one, dist_eq_norm] at hd
  rw [← hc.fixedPoint_unique hfp] at hd
  rw [predictResidual_eq_sub_hbpcPredictMap, ← div_eq_inv_mul]
  exact hd

/-- A posteriori Banach error bound for an approximate Newton iterate `wTilde` of stage `l` of the
Gauss–Seidel corrector under `NewtonConverged`. -/
theorem norm_sub_gsSweepBuffer_le_of_residual [CompleteSpace E] {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ) (Wprev : Fin (M + 1) → E) (uNext : E)
    (l : Fin (M + 1)) (wTilde resInit : E) {epsRel epsAbs : ℝ}
    (hconv : NewtonConverged epsRel epsAbs resInit
      (modCorrectResidual ode T dt Wprev (gsSweepBuffer ode T dt hI hdI hθ hdt Wprev uNext)
        uNext l wTilde)) :
    ‖wTilde - gsSweepBuffer ode T dt hI hdI hθ hdt Wprev uNext l‖ ≤
      (1 - θ)⁻¹ * max (epsRel * ‖resInit‖) epsAbs := by
  let Wstar := gsSweepBuffer ode T dt hI hdI hθ hdt Wprev uNext
  have hc := contractingWith_hbpcCorrectMap ode T hI hdI hθ hdt
    (gsStageFlux Wprev Wstar l) uNext l
  have hfp : hbpcCorrectMap ode T dt (gsStageFlux Wprev Wstar l) uNext l (Wstar l) = Wstar l :=
    isModHBPCCorrect_gsSweepBuffer ode T dt hI hdI hθ hdt Wprev uNext l
  have hd := hc.apriori_dist_iterate_fixedPoint_le wTilde 0
  simp only [Function.iterate_zero, id_eq, pow_zero, mul_one, dist_eq_norm] at hd
  rw [← hc.fixedPoint_unique hfp] at hd
  have hres_le : ‖modCorrectResidual ode T dt Wprev Wstar uNext l wTilde‖ ≤
      max (epsRel * ‖resInit‖) epsAbs := by
    rcases hconv with h1 | h2
    · exact h1.trans (le_max_left _ _)
    · exact h2.trans (le_max_right _ _)
  rw [modCorrectResidual_eq_sub_modCorrectMap, modCorrectMap_def] at hres_le
  have hpos : 0 ≤ (1 - θ)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hθ.2.le)
  calc ‖wTilde - Wstar l‖
      ≤ ‖wTilde - hbpcCorrectMap ode T dt (gsStageFlux Wprev Wstar l) uNext l wTilde‖ /
          (1 - θ) := hd
    _ = (1 - θ)⁻¹ *
          ‖wTilde - hbpcCorrectMap ode T dt (gsStageFlux Wprev Wstar l) uNext l wTilde‖ :=
        div_eq_inv_mul _ _
    _ ≤ (1 - θ)⁻¹ * max (epsRel * ‖resInit‖) epsAbs := mul_le_mul_of_nonneg_left hres_le hpos

end NewtonResidual

/-! ### Parallel Dependency Graph `ModHODep` and Speedup Invariance -/

section ModParallel

/-- Direct task dependency relation of Algorithm 2 (`sec_results_modifications.tex:58`):
identical to `HODep` on all correction sweeps `k ≥ 1`, while predictor `(n, 0)` reads `(n - 1, 1)`
(`min (0 + 1) kmax = 1` for `1 ≤ kmax`), unifying all inter-step edges as `min (v.2.1 + 1) kmax`. -/
def ModHODep (N kmax : ℕ) (u v : TaskNode N kmax) : Prop :=
  (u.1 = v.1 ∧ u.2.1 + 1 = v.2.1) ∨
    (u.1.1 + 1 = v.1.1 ∧ u.2.1 = min (v.2.1 + 1) kmax)

lemma modHODep_def (N kmax : ℕ) (u v : TaskNode N kmax) :
    ModHODep N kmax u v =
      ((u.1 = v.1 ∧ u.2.1 + 1 = v.2.1) ∨
        (u.1.1 + 1 = v.1.1 ∧ u.2.1 = min (v.2.1 + 1) kmax)) := by rfl

@[simp, grind =] lemma modHODep_iff {N kmax : ℕ} {u v : TaskNode N kmax} :
    ModHODep N kmax u v ↔
      (u.1 = v.1 ∧ u.2.1 + 1 = v.2.1) ∨
        (u.1.1 + 1 = v.1.1 ∧ u.2.1 = min (v.2.1 + 1) kmax) := by rfl

/-- Algorithmic dependency bridge for Algorithm 2: `modStepSol` at `(nCur, k)` depends only on
previous-step sweeps `j` having a `ModHODep` edge into `(nCur, m)` for some `m ≤ k`. -/
theorem modStepSol_congr_of_modHODep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {M N kmax : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ) (hT : T.IsInUnitInterval)
    (hkmax : 1 ≤ kmax) {nPrev nCur : Fin N} (hn : nPrev.1 + 1 = nCur.1)
    {wPrev₁ wPrev₂ : Fin (kmax + 1) → E} (k : Fin (kmax + 1))
    (hdep : ∀ j : Fin (kmax + 1),
      (∃ m : Fin (kmax + 1), m ≤ k ∧ ModHODep N kmax (nPrev, j) (nCur, m)) →
        wPrev₁ j = wPrev₂ j) :
    modStepSol ode T dt hI hdI hθ hdt hT hkmax wPrev₁ k =
      modStepSol ode T dt hI hdI hθ hdt hT hkmax wPrev₂ k := by
  suffices ∀ m : Fin (kmax + 1), m ≤ k →
      modStepSol ode T dt hI hdI hθ hdt hT hkmax wPrev₁ m =
        modStepSol ode T dt hI hdI hθ hdt hT hkmax wPrev₂ m from this k le_rfl
  intro m
  induction m using Fin.induction with
  | zero =>
    intro _
    have h1 := hdep (modPredIdx kmax hkmax)
      ⟨0, Fin.zero_le k, Or.inr ⟨hn, by simp [Nat.min_eq_left hkmax]⟩⟩
    rw [modStepSol_zero, modStepSol_zero, h1]
  | succ i ih =>
    intro hik
    have hprev := hdep (hbpcPrevIdx kmax i)
      ⟨i.succ, hik, Or.inr ⟨hn, by simp [hbpcPrevIdx_val, Fin.val_succ]⟩⟩
    rw [modStepSol_succ, modStepSol_succ, ih (i.castSucc_lt_succ.le.trans hik), hprev]

/-- Processor-0 locality of the modified predictor (`sec_results_modifications.tex:58`): under
paired processor assignment `hoProc (n, k) = ⌊k / 2⌋`, both `(nPrev, 1)` and `(nCur, 0)` reside on
processor `0`, so the modified predictor requires zero inter-processor communication. -/
theorem hoProc_predictor_eq_first_corrector {N kmax : ℕ} (hkmax : 1 ≤ kmax)
    (nPrev nCur : Fin N) :
    hoProc (N := N) (kmax := kmax) (nPrev, modPredIdx kmax hkmax) = 0 ∧
      hoProc (N := N) (kmax := kmax) (nCur, 0) = 0 := by
  simp [hoProc_apply]

/-- Inter-processor communication edges of `ModHODep` and `HODep` are identical (`1 ≤ kmax`):
whenever `hoProc u ≠ hoProc v`, `ModHODep N kmax u v ↔ HODep N kmax u v`. -/
theorem modHODep_interproc_iff_hoDep {N kmax : ℕ} (hkmax : 1 ≤ kmax)
    {u v : TaskNode N kmax} (hne : hoProc u ≠ hoProc v) :
    ModHODep N kmax u v ↔ HODep N kmax u v := by
  rw [modHODep_iff, hoDep_iff]
  by_cases hv0 : v.2 = 0
  · simp only [hoProc_apply, hv0, Fin.val_zero, zero_add, ↓reduceIte] at hne ⊢
    constructor
    · rintro (⟨_, hk⟩ | ⟨_, hk⟩)
      · omega
      · rw [Nat.min_eq_left hkmax] at hk; omega
    · rintro (⟨_, hk⟩ | ⟨_, hk⟩) <;> omega
  · have hv0_val : v.2.1 ≠ 0 := fun h ↦ hv0 (Fin.ext h)
    simp [hv0_val]

/-- `hoSchedule` (`2 * n + k`) remains causal for `ModHODep N kmax`. -/
theorem isCausalSchedule_modHODep_hoSchedule {N kmax : ℕ} :
    IsCausalSchedule (ModHODep N kmax) hoSchedule := by
  rw [isCausalSchedule_iff]
  rintro ⟨n₁, k₁⟩ ⟨n₂, k₂⟩ (⟨hn, hk⟩ | ⟨hn, hk⟩) <;> dsimp only at hn hk
  · subst hn; simp only [hoSchedule_apply]; omega
  · simp only [hoSchedule_apply]; omega

/-- Critical-path makespan lower bound for `ModHODep` (`0 < N`, `1 ≤ kmax`): ANY causal schedule
`σ` for `ModHODep N kmax` satisfies `2 * N + kmax - 2 ≤ σ (⟨N - 1, _⟩, Fin.last kmax)`, matching
`hoSchedule_max_eq` and establishing the exact `2 * N + kmax - 1` cycle count (`hoSpeedup` in
``, `sec_results_modifications.tex:484`). -/
theorem modHODep_lower_bound_of_causal {N kmax : ℕ} (hN : 0 < N) (hkmax : 1 ≤ kmax)
    {σ : TaskNode N kmax → ℕ} (hσ : IsCausalSchedule (ModHODep N kmax) σ) :
    2 * N + kmax - 2 ≤ σ (⟨N - 1, by omega⟩, Fin.last kmax) := by
  have hσ' := isCausalSchedule_iff.mp hσ
  have hspine : ∀ n : ℕ, ∀ hn : n < N, 2 * n + 1 ≤ σ (⟨n, hn⟩, ⟨1, by omega⟩) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h01 := hσ' (⟨0, hn⟩, ⟨0, by omega⟩) (⟨0, hn⟩, ⟨1, by omega⟩) (Or.inl ⟨rfl, rfl⟩)
      omega
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have h10 := hσ' (⟨n, by omega⟩, ⟨1, by omega⟩) (⟨n + 1, hn⟩, ⟨0, by omega⟩)
        (Or.inr ⟨rfl, by simp [Nat.min_eq_left hkmax]⟩)
      have h01 := hσ' (⟨n + 1, hn⟩, ⟨0, by omega⟩) (⟨n + 1, hn⟩, ⟨1, by omega⟩)
        (Or.inl ⟨rfl, rfl⟩)
      omega
  have htail : ∀ j : ℕ, ∀ hj : j + 1 ≤ kmax,
      2 * N - 1 + j ≤ σ (⟨N - 1, by omega⟩, ⟨j + 1, by omega⟩) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h := hspine (N - 1) (by omega)
      have h1 : (⟨0 + 1, by omega⟩ : Fin (kmax + 1)) = ⟨1, by omega⟩ := by ext; simp
      rw [h1]; omega
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hlt := hσ' (⟨N - 1, by omega⟩, ⟨j + 1, by omega⟩)
        (⟨N - 1, by omega⟩, ⟨j + 1 + 1, by omega⟩) (Or.inl ⟨rfl, rfl⟩)
      omega
  have hlast := htail (kmax - 1) (by omega)
  have hfin : (⟨kmax - 1 + 1, by omega⟩ : Fin (kmax + 1)) = Fin.last kmax := by
    ext; simp; omega
  rw [hfin] at hlast; omega

end ModParallel

end Papers.arxiv_2101_07846
