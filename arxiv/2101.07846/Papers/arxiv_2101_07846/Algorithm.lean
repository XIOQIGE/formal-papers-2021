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

public import Papers.arxiv_2101_07846.Defs

/-!
# Algorithm 1 (`HBPC(q, k_max)`) and Banach Contraction Well-Posedness

Relational and constructive Banach-fixed-point formulations of Algorithm 1 (``,
`\eqref{eq:predict}`, `\eqref{eq:correct}`), comparison with the unparallelized one-step scheme of
Seal–Schütz (2019), two-step general-linear non-Runge–Kutta structure, and explicit-quadrature
decomposition (`sec_algorithm.tex:152-225`) from Schütz–Seal–Zeifang (*Parallel-in-time
high-order multiderivative IMEX solvers*, `arXiv:2101.07846v1`).

## Main declarations

- `hbpcPrevIdx`, `hbpcPredictMap`, `IsHBPCPredict`, `hbpcCorrectMap`, `IsHBPCCorrect`,
  `IsHBPCStep`, `IsHBPCTrajectory`: relational specification of Algorithm 1 (``).
- `contractingWith_hbpcPredictMap`, `contractingWith_hbpcCorrectMap`, `hbpcPredictStage`,
  `hbpcCorrectStage`, `hbpcStepSol`, `hbpcTraj`, `hbpcApprox`, `existsUnique_isHBPCStep`,
  `existsUnique_isHBPCTrajectory`: Banach contraction existence and uniqueness on Banach spaces.
- `IsSerialHBPCStep`, `IsSerialHBPCTrajectory`, `isHBPCStep_zero_iff_isSerialHBPCStep`,
  `hbpcTraj_zero_indep_kmax`, `not_exists_oneStep_from_final_stage`,
  `hbpcCorrectMap_sub_indep_quad`: structural properties corresponding to the three Remarks in
  `sec_algorithm.tex:197-225`.

## Source correspondence

- `sec_algorithm.tex`:
  - Algorithm 1 (``, `\eqref{eq:predict}`, `\eqref{eq:correct}`):
    `IsHBPCStep`, `IsHBPCTrajectory`, `hbpcStepSol`, `hbpcTraj`, `hbpcApprox`,
    `existsUnique_isHBPCStep`, `existsUnique_isHBPCTrajectory`.
  - Remarks (`sec_algorithm.tex:197-225`): `IsSerialHBPCStep`, `IsSerialHBPCTrajectory`,
    `isHBPCStep_zero_iff_isSerialHBPCStep`, `hbpcTraj_zero_indep_kmax`,
    `not_exists_oneStep_from_final_stage`, `hbpcCorrectMap_sub_indep_quad`.

## Formalization Notes

See `Papers/arxiv_2101_07846/Errata.lean` and `README.md#formalization-notes`:
`sec_algorithm.tex:175` passes `s + 1` zero-indexed arguments to `s`-argument `\II_l`.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2101_07846

open NumericalAnalysis

section AlgorithmOne
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Closed previous-step iterate lookup index `min (k + 2) kmax` used in `\eqref{eq:correct}`:
reads iterate `k + 2` while `k + 1 < kmax` and clamps to `kmax` when `k = kmax - 1`. -/
def hbpcPrevIdx (kmax : ℕ) (k : Fin kmax) : Fin (kmax + 1) :=
  ⟨min (k.1 + 2) kmax, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Definitional unfolding of `hbpcPrevIdx`. -/
lemma hbpcPrevIdx_def (kmax : ℕ) (k : Fin kmax) :
    hbpcPrevIdx kmax k = ⟨min (k.1 + 2) kmax, Nat.lt_succ_of_le (min_le_right _ _)⟩ := by rfl

@[simp, grind =] lemma hbpcPrevIdx_val (kmax : ℕ) (k : Fin kmax) :
    (hbpcPrevIdx kmax k).1 = min (k.1 + 2) kmax := by rfl

/-- When `k + 1 = kmax`, `hbpcPrevIdx kmax k = Fin.last kmax`. -/
theorem hbpcPrevIdx_last (kmax : ℕ) (k : Fin kmax) (hk : k.1 + 1 = kmax) :
    hbpcPrevIdx kmax k = Fin.last kmax := by
  ext; simp only [hbpcPrevIdx_val, Fin.val_last]; omega

/-- When `k + 2 ≤ kmax`, `(hbpcPrevIdx kmax k).1 = k.1 + 2`. -/
theorem hbpcPrevIdx_eq_add_two (kmax : ℕ) (k : Fin kmax) (hk : k.1 + 2 ≤ kmax) :
    (hbpcPrevIdx kmax k).1 = k.1 + 2 := by
  simp only [hbpcPrevIdx_val]; omega

/-- Fixed-point operator for Algorithm 1 predictor stage `l` (`\eqref{eq:predict}`):
`y ↦ u₀ + (c_l * Δt) • (Φ_I(y) + Φ_E(u₀)) + ((c_l * Δt)^2 / 2) • (\dot Φ_E(u₀) - \dot Φ_I(y))`. -/
noncomputable def hbpcPredictMap {s : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau s)
    (dt : ℝ) (u₀ : E) (l : Fin s) (y : E) : E :=
  u₀ + (T.nodes l * dt) • (ode.phiI y + ode.phiE u₀) +
    ((T.nodes l * dt) ^ 2 / 2) • (ode.dPhie u₀ - ode.dPhii y)

/-- Definitional unfolding of `hbpcPredictMap`. -/
lemma hbpcPredictMap_def {s : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau s)
    (dt : ℝ) (u₀ : E) (l : Fin s) :
    hbpcPredictMap ode T dt u₀ l = fun y ↦
      u₀ + (T.nodes l * dt) • (ode.phiI y + ode.phiE u₀) +
        ((T.nodes l * dt) ^ 2 / 2) • (ode.dPhie u₀ - ode.dPhii y) := by rfl

@[simp, grind =] lemma hbpcPredictMap_apply {s : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau s) (dt : ℝ) (u₀ : E) (l : Fin s) (y : E) :
    hbpcPredictMap ode T dt u₀ l y =
      u₀ + (T.nodes l * dt) • (ode.phiI y + ode.phiE u₀) +
        ((T.nodes l * dt) ^ 2 / 2) • (ode.dPhie u₀ - ode.dPhii y) := by rfl

/-- Relational specification of the Algorithm 1 predictor stage vector (`\eqref{eq:predict}`). -/
def IsHBPCPredict {s : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau s) (dt : ℝ)
    (u₀ : E) (W₀ : Fin s → E) : Prop :=
  ∀ l : Fin s, hbpcPredictMap ode T dt u₀ l (W₀ l) = W₀ l

/-- Definitional unfolding of `IsHBPCPredict`. -/
lemma isHBPCPredict_def {s : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau s) (dt : ℝ)
    (u₀ : E) (W₀ : Fin s → E) :
    IsHBPCPredict ode T dt u₀ W₀ =
      ∀ l : Fin s, hbpcPredictMap ode T dt u₀ l (W₀ l) = W₀ l := by rfl

@[simp, grind =] lemma isHBPCPredict_iff {s : ℕ} {ode : SplitODE E}
    {T : TwoDerivativeButcherTableau s} {dt : ℝ} {u₀ : E} {W₀ : Fin s → E} :
    IsHBPCPredict ode T dt u₀ W₀ ↔
      ∀ l : Fin s, hbpcPredictMap ode T dt u₀ l (W₀ l) = W₀ l := by rfl

/-- Fixed-point operator for Algorithm 1 corrector stage `l` (`\eqref{eq:correct}`):
exact FSAL copy `uNext` at `l = 0`, and implicit-explicit multiderivative deferred correction
update at `l ≠ 0`. -/
noncomputable def hbpcCorrectMap {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) (Wprev : Fin (M + 1) → E)
    (uNext : E) (l : Fin (M + 1)) (y : E) : E :=
  if l = 0 then uNext
  else
    uNext + dt • (ode.phiI y - ode.phiI (Wprev l)) -
      (dt ^ 2 / 2) • (ode.dPhii y - ode.dPhii (Wprev l)) +
      rkQuad T dt (fun j ↦ ode.phi (Wprev j)) (fun j ↦ ode.dotPhi (Wprev j)) l

/-- Definitional unfolding of `hbpcCorrectMap`. -/
lemma hbpcCorrectMap_def {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) (Wprev : Fin (M + 1) → E)
    (uNext : E) (l : Fin (M + 1)) :
    hbpcCorrectMap ode T dt Wprev uNext l = fun y ↦
      if l = 0 then uNext
      else
        uNext + dt • (ode.phiI y - ode.phiI (Wprev l)) -
          (dt ^ 2 / 2) • (ode.dPhii y - ode.dPhii (Wprev l)) +
          rkQuad T dt (fun j ↦ ode.phi (Wprev j)) (fun j ↦ ode.dotPhi (Wprev j)) l := by rfl

@[simp, grind =] lemma hbpcCorrectMap_apply_zero {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) (Wprev : Fin (M + 1) → E)
    (uNext y : E) :
    hbpcCorrectMap ode T dt Wprev uNext 0 y = uNext := by
  simp [hbpcCorrectMap]

@[simp, grind =] lemma hbpcCorrectMap_apply_ne_zero {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) (Wprev : Fin (M + 1) → E)
    (uNext : E) {l : Fin (M + 1)} (hl : l ≠ 0) (y : E) :
    hbpcCorrectMap ode T dt Wprev uNext l y =
      uNext + dt • (ode.phiI y - ode.phiI (Wprev l)) -
        (dt ^ 2 / 2) • (ode.dPhii y - ode.dPhii (Wprev l)) +
        rkQuad T dt (fun j ↦ ode.phi (Wprev j)) (fun j ↦ ode.dotPhi (Wprev j)) l := by
  simp [hbpcCorrectMap, hl]

/-- Remark (`sec_algorithm.tex:223-225`): there is no implicitness in the Runge–Kutta quadrature
`\II_l`; varying the unknown `y` in `hbpcCorrectMap` at `l ≠ 0` depends solely on the implicit
flux differences `Φ_I(y₁) - Φ_I(y₂)` and `\dot Φ_I(y₁) - \dot Φ_I(y₂)`. -/
theorem hbpcCorrectMap_sub_indep_quad {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) (Wprev : Fin (M + 1) → E)
    (uNext : E) {l : Fin (M + 1)} (hl : l ≠ 0) (y₁ y₂ : E) :
    hbpcCorrectMap ode T dt Wprev uNext l y₁ - hbpcCorrectMap ode T dt Wprev uNext l y₂ =
      dt • (ode.phiI y₁ - ode.phiI y₂) - (dt ^ 2 / 2) • (ode.dPhii y₁ - ode.dPhii y₂) := by
  simp only [hbpcCorrectMap_apply_ne_zero _ _ _ _ _ hl]
  module

/-- Relational specification of Algorithm 1 correction sweep `Wprev → Wnext`
(`\eqref{eq:correct}`). -/
def IsHBPCCorrect {M : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau (M + 1))
    (dt : ℝ) (Wprev : Fin (M + 1) → E) (uNext : E) (Wnext : Fin (M + 1) → E) : Prop :=
  ∀ l : Fin (M + 1), hbpcCorrectMap ode T dt Wprev uNext l (Wnext l) = Wnext l

/-- Definitional unfolding of `IsHBPCCorrect`. -/
lemma isHBPCCorrect_def {M : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau (M + 1))
    (dt : ℝ) (Wprev : Fin (M + 1) → E) (uNext : E) (Wnext : Fin (M + 1) → E) :
    IsHBPCCorrect ode T dt Wprev uNext Wnext =
      ∀ l : Fin (M + 1), hbpcCorrectMap ode T dt Wprev uNext l (Wnext l) = Wnext l := by rfl

@[simp, grind =] lemma isHBPCCorrect_iff {M : ℕ} {ode : SplitODE E}
    {T : TwoDerivativeButcherTableau (M + 1)} {dt : ℝ} {Wprev : Fin (M + 1) → E}
    {uNext : E} {Wnext : Fin (M + 1) → E} :
    IsHBPCCorrect ode T dt Wprev uNext Wnext ↔
      ∀ l : Fin (M + 1), hbpcCorrectMap ode T dt Wprev uNext l (Wnext l) = Wnext l := by rfl

/-- Full single-step predicate for Algorithm 1 (``): given previous final-stage
vector `wPrevLast : Fin (kmax + 1) → E`, `W : Fin (kmax + 1) → Fin (M + 1) → E` solves the
predictor (`k = 0`) and all `kmax` corrector sweeps. -/
def IsHBPCStep {M : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (dt : ℝ) (wPrevLast : Fin (kmax + 1) → E)
    (W : Fin (kmax + 1) → Fin (M + 1) → E) : Prop :=
  IsHBPCPredict ode T dt (wPrevLast 0) (W 0) ∧
    ∀ k : Fin kmax,
      IsHBPCCorrect ode T dt (W k.castSucc) (wPrevLast (hbpcPrevIdx kmax k)) (W k.succ)

/-- Definitional unfolding of `IsHBPCStep`. -/
lemma isHBPCStep_def {M : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (dt : ℝ) (wPrevLast : Fin (kmax + 1) → E)
    (W : Fin (kmax + 1) → Fin (M + 1) → E) :
    IsHBPCStep ode T kmax dt wPrevLast W =
      (IsHBPCPredict ode T dt (wPrevLast 0) (W 0) ∧
        ∀ k : Fin kmax,
          IsHBPCCorrect ode T dt (W k.castSucc) (wPrevLast (hbpcPrevIdx kmax k))
            (W k.succ)) := by rfl

@[simp, grind =] lemma isHBPCStep_iff {M : ℕ} {ode : SplitODE E}
    {T : TwoDerivativeButcherTableau (M + 1)} {kmax : ℕ} {dt : ℝ}
    {wPrevLast : Fin (kmax + 1) → E} {W : Fin (kmax + 1) → Fin (M + 1) → E} :
    IsHBPCStep ode T kmax dt wPrevLast W ↔
      IsHBPCPredict ode T dt (wPrevLast 0) (W 0) ∧
        ∀ k : Fin kmax,
          IsHBPCCorrect ode T dt (W k.castSucc) (wPrevLast (hbpcPrevIdx kmax k))
            (W k.succ) := by rfl

/-- Multi-step trajectory predicate for Algorithm 1: `sol 0` seeds the constant `w_0` state
`Y^0` (`w^{-1, k, s} := w_0`), and for each `n`, `sol (n + 1)` solves `IsHBPCStep` advancing from
the previous step's final-stage values. -/
def IsHBPCTrajectory {M : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (dt : ℝ) (sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → E) : Prop :=
  sol 0 = (fun _ _ ↦ ode.w0) ∧
    ∀ n : ℕ, IsHBPCStep ode T kmax dt (fun k ↦ sol n k (Fin.last M)) (sol (n + 1))

/-- Definitional unfolding of `IsHBPCTrajectory`. -/
lemma isHBPCTrajectory_def {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ) (dt : ℝ)
    (sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → E) :
    IsHBPCTrajectory ode T kmax dt sol =
      (sol 0 = (fun _ _ ↦ ode.w0) ∧
        ∀ n : ℕ, IsHBPCStep ode T kmax dt (fun k ↦ sol n k (Fin.last M)) (sol (n + 1))) := by rfl

@[simp, grind =] lemma isHBPCTrajectory_iff {M : ℕ} {ode : SplitODE E}
    {T : TwoDerivativeButcherTableau (M + 1)} {kmax : ℕ} {dt : ℝ}
    {sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → E} :
    IsHBPCTrajectory ode T kmax dt sol ↔
      sol 0 = (fun _ _ ↦ ode.w0) ∧
        ∀ n : ℕ, IsHBPCStep ode T kmax dt (fun k ↦ sol n k (Fin.last M)) (sol (n + 1)) := by rfl

/-- Single-step predicate for the original unparallelized scheme of Seal–Schütz (2019) referenced
in Remark (`sec_algorithm.tex:197-204`), where every predictor and corrector stage evaluates the
previous-step base state at `w^n` (`wPrevFinal`). -/
def IsSerialHBPCStep {M : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (dt : ℝ) (wn : E) (W : Fin (kmax + 1) → Fin (M + 1) → E) : Prop :=
  IsHBPCPredict ode T dt wn (W 0) ∧
    ∀ k : Fin kmax, IsHBPCCorrect ode T dt (W k.castSucc) wn (W k.succ)

/-- Definitional unfolding of `IsSerialHBPCStep`. -/
lemma isSerialHBPCStep_def {M : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (dt : ℝ) (wn : E) (W : Fin (kmax + 1) → Fin (M + 1) → E) :
    IsSerialHBPCStep ode T kmax dt wn W =
      (IsHBPCPredict ode T dt wn (W 0) ∧
        ∀ k : Fin kmax, IsHBPCCorrect ode T dt (W k.castSucc) wn (W k.succ)) := by rfl

@[simp, grind =] lemma isSerialHBPCStep_iff {M : ℕ} {ode : SplitODE E}
    {T : TwoDerivativeButcherTableau (M + 1)} {kmax : ℕ} {dt : ℝ} {wn : E}
    {W : Fin (kmax + 1) → Fin (M + 1) → E} :
    IsSerialHBPCStep ode T kmax dt wn W ↔
      IsHBPCPredict ode T dt wn (W 0) ∧
        ∀ k : Fin kmax, IsHBPCCorrect ode T dt (W k.castSucc) wn (W k.succ) := by rfl

/-- Trajectory predicate for the original serial scheme (`sec_algorithm.tex:197-204`). -/
def IsSerialHBPCTrajectory {M : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau (M + 1))
    (kmax : ℕ) (dt : ℝ) (sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → E) : Prop :=
  sol 0 = (fun _ _ ↦ ode.w0) ∧
    ∀ n : ℕ, IsSerialHBPCStep ode T kmax dt (sol n (Fin.last kmax) (Fin.last M)) (sol (n + 1))

/-- Definitional unfolding of `IsSerialHBPCTrajectory`. -/
lemma isSerialHBPCTrajectory_def {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (kmax : ℕ) (dt : ℝ)
    (sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → E) :
    IsSerialHBPCTrajectory ode T kmax dt sol =
      (sol 0 = (fun _ _ ↦ ode.w0) ∧
        ∀ n : ℕ,
          IsSerialHBPCStep ode T kmax dt (sol n (Fin.last kmax) (Fin.last M))
            (sol (n + 1))) := by rfl

@[simp, grind =] lemma isSerialHBPCTrajectory_iff {M : ℕ} {ode : SplitODE E}
    {T : TwoDerivativeButcherTableau (M + 1)} {kmax : ℕ} {dt : ℝ}
    {sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → E} :
    IsSerialHBPCTrajectory ode T kmax dt sol ↔
      sol 0 = (fun _ _ ↦ ode.w0) ∧
        ∀ n : ℕ,
          IsSerialHBPCStep ode T kmax dt (sol n (Fin.last kmax) (Fin.last M))
            (sol (n + 1)) := by rfl

/-- At `kmax = 0` (pure predictor), `IsHBPCStep` and `IsSerialHBPCStep` coincide. -/
theorem isHBPCStep_zero_iff_isSerialHBPCStep {M : ℕ} {ode : SplitODE E}
    {T : TwoDerivativeButcherTableau (M + 1)} {dt : ℝ} {wPrev : Fin 1 → E}
    {W : Fin 1 → Fin (M + 1) → E} :
    IsHBPCStep ode T 0 dt wPrev W ↔ IsSerialHBPCStep ode T 0 dt (wPrev (Fin.last 0)) W := by
  simp [IsHBPCStep, IsSerialHBPCStep]

section Contraction

/-- Contraction property of `hbpcPredictMap ode T dt u₀ l` under `T.IsInUnitInterval` and
`|dt| * L_I + |dt| ^ 2 / 2 * L_dI ≤ θ < 1`. -/
theorem contractingWith_hbpcPredictMap {s : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau s) {L_I L_dI : ℝ≥0} (hI : LipschitzWith L_I ode.phiI)
    (hdI : LipschitzWith L_dI ode.dPhii) (hT : T.IsInUnitInterval) {dt θ : ℝ}
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ)
    (u₀ : E) (l : Fin s) :
    ContractingWith ⟨θ, hθ.1⟩ (hbpcPredictMap ode T dt u₀ l) := by
  refine ⟨by exact_mod_cast hθ.2, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hc : |T.nodes l| ≤ 1 := abs_le.mpr ⟨by linarith [(hT l).1], (hT l).2⟩
  have hcdt : |T.nodes l * dt| ≤ |dt| := by
    rw [abs_mul]
    simpa [one_mul] using mul_le_mul_of_nonneg_right hc (abs_nonneg dt)
  have hsq : |T.nodes l * dt| ^ 2 ≤ |dt| ^ 2 := by
    nlinarith [abs_nonneg (T.nodes l * dt), abs_nonneg dt]
  have hdiff : hbpcPredictMap ode T dt u₀ l x - hbpcPredictMap ode T dt u₀ l y =
      (T.nodes l * dt) • (ode.phiI x - ode.phiI y) -
        ((T.nodes l * dt) ^ 2 / 2) • (ode.dPhii x - ode.dPhii y) := by
    simp only [hbpcPredictMap_apply]
    module
  have h1 : ‖ode.phiI x - ode.phiI y‖ ≤ ↑L_I * ‖x - y‖ := by
    simpa [dist_eq_norm] using hI.dist_le_mul x y
  have h2 : ‖ode.dPhii x - ode.dPhii y‖ ≤ ↑L_dI * ‖x - y‖ := by
    simpa [dist_eq_norm] using hdI.dist_le_mul x y
  calc ‖hbpcPredictMap ode T dt u₀ l x - hbpcPredictMap ode T dt u₀ l y‖
      ≤ ‖(T.nodes l * dt) • (ode.phiI x - ode.phiI y)‖ +
          ‖((T.nodes l * dt) ^ 2 / 2) • (ode.dPhii x - ode.dPhii y)‖ := by
        rw [hdiff]
        exact norm_sub_le _ _
    _ = |T.nodes l * dt| * ‖ode.phiI x - ode.phiI y‖ +
          (|T.nodes l * dt| ^ 2 / 2) * ‖ode.dPhii x - ode.dPhii y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_two, abs_pow]
    _ ≤ |dt| * (↑L_I * ‖x - y‖) + (|dt| ^ 2 / 2) * (↑L_dI * ‖x - y‖) := by gcongr
    _ = (|dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI) * ‖x - y‖ := by ring
    _ ≤ θ * ‖x - y‖ := mul_le_mul_of_nonneg_right hdt (norm_nonneg _)

/-- Contraction property of `hbpcCorrectMap ode T dt Wprev uNext l` under
`|dt| * L_I + |dt| ^ 2 / 2 * L_dI ≤ θ < 1`. -/
theorem contractingWith_hbpcCorrectMap {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    {dt θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ)
    (Wprev : Fin (M + 1) → E) (uNext : E) (l : Fin (M + 1)) :
    ContractingWith ⟨θ, hθ.1⟩ (hbpcCorrectMap ode T dt Wprev uNext l) := by
  refine ⟨by exact_mod_cast hθ.2, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hl : l = 0
  · subst hl
    simp only [hbpcCorrectMap_apply_zero, sub_self, norm_zero]
    exact mul_nonneg hθ.1 (norm_nonneg _)
  have hdiff := hbpcCorrectMap_sub_indep_quad ode T dt Wprev uNext hl x y
  have h1 : ‖ode.phiI x - ode.phiI y‖ ≤ ↑L_I * ‖x - y‖ := by
    simpa [dist_eq_norm] using hI.dist_le_mul x y
  have h2 : ‖ode.dPhii x - ode.dPhii y‖ ≤ ↑L_dI * ‖x - y‖ := by
    simpa [dist_eq_norm] using hdI.dist_le_mul x y
  calc ‖hbpcCorrectMap ode T dt Wprev uNext l x - hbpcCorrectMap ode T dt Wprev uNext l y‖
      ≤ ‖dt • (ode.phiI x - ode.phiI y)‖ + ‖(dt ^ 2 / 2) • (ode.dPhii x - ode.dPhii y)‖ := by
        rw [hdiff]
        exact norm_sub_le _ _
    _ = |dt| * ‖ode.phiI x - ode.phiI y‖ + (|dt| ^ 2 / 2) * ‖ode.dPhii x - ode.dPhii y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_two, abs_pow]
    _ ≤ |dt| * (↑L_I * ‖x - y‖) + (|dt| ^ 2 / 2) * (↑L_dI * ‖x - y‖) := by gcongr
    _ = (|dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI) * ‖x - y‖ := by ring
    _ ≤ θ * ‖x - y‖ := mul_le_mul_of_nonneg_right hdt (norm_nonneg _)

section Complete
variable [CompleteSpace E]

/-- Unique Banach fixed-point predictor stage vector `W₀ : Fin s → E` for `\eqref{eq:predict}`. -/
noncomputable def hbpcPredictStage {s : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau s) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ) (u₀ : E) (l : Fin s) : E :=
  (contractingWith_hbpcPredictMap ode T hI hdI hT hθ hdt u₀ l).fixedPoint
    (hbpcPredictMap ode T dt u₀ l)

/-- Definitional unfolding of `hbpcPredictStage`. -/
lemma hbpcPredictStage_def {s : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau s)
    (dt : ℝ) {L_I L_dI : ℝ≥0} (hI : LipschitzWith L_I ode.phiI)
    (hdI : LipschitzWith L_dI ode.dPhii) (hT : T.IsInUnitInterval) {θ : ℝ}
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ)
    (u₀ : E) (l : Fin s) :
    hbpcPredictStage ode T dt hI hdI hT hθ hdt u₀ l =
      (contractingWith_hbpcPredictMap ode T hI hdI hT hθ hdt u₀ l).fixedPoint
        (hbpcPredictMap ode T dt u₀ l) := by rfl

/-- `hbpcPredictStage` is a fixed point of `hbpcPredictMap`. -/
@[grind =] lemma hbpcPredictMap_hbpcPredictStage {s : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau s) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ) (u₀ : E) (l : Fin s) :
    hbpcPredictMap ode T dt u₀ l (hbpcPredictStage ode T dt hI hdI hT hθ hdt u₀ l) =
      hbpcPredictStage ode T dt hI hdI hT hθ hdt u₀ l :=
  (contractingWith_hbpcPredictMap ode T hI hdI hT hθ hdt u₀ l).fixedPoint_isFixedPt

/-- Fixed-point equation satisfied by each component of `hbpcPredictStage`. -/
theorem hbpcPredictStage_eq {s : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau s) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ) (u₀ : E) (l : Fin s) :
    hbpcPredictStage ode T dt hI hdI hT hθ hdt u₀ l =
      u₀ + (T.nodes l * dt) •
          (ode.phiI (hbpcPredictStage ode T dt hI hdI hT hθ hdt u₀ l) + ode.phiE u₀) +
        ((T.nodes l * dt) ^ 2 / 2) •
          (ode.dPhie u₀ - ode.dPhii (hbpcPredictStage ode T dt hI hdI hT hθ hdt u₀ l)) := by
  simpa [hbpcPredictMap_apply] using
    (hbpcPredictMap_hbpcPredictStage ode T dt hI hdI hT hθ hdt u₀ l).symm

/-- Whenever `T.nodes l = 0`, the predictor stage equals `u₀`. -/
theorem hbpcPredictStage_eq_of_nodes_zero {s : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau s) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ) (u₀ : E) {l : Fin s}
    (hl : T.nodes l = 0) :
    hbpcPredictStage ode T dt hI hdI hT hθ hdt u₀ l = u₀ := by
  rw [hbpcPredictStage_eq, hl]
  simp

/-- `hbpcPredictStage` satisfies `IsHBPCPredict`. -/
theorem isHBPCPredict_hbpcPredictStage {s : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau s) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ) (u₀ : E) :
    IsHBPCPredict ode T dt u₀ (hbpcPredictStage ode T dt hI hdI hT hθ hdt u₀) :=
  fun l ↦ hbpcPredictMap_hbpcPredictStage ode T dt hI hdI hT hθ hdt u₀ l

/-- Uniqueness of `IsHBPCPredict` solutions. -/
theorem eq_hbpcPredictStage_of_isHBPCPredict {s : ℕ} {ode : SplitODE E}
    {T : TwoDerivativeButcherTableau s} {dt : ℝ} {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ) {u₀ : E} {W₀ : Fin s → E}
    (hW : IsHBPCPredict ode T dt u₀ W₀) :
    W₀ = hbpcPredictStage ode T dt hI hdI hT hθ hdt u₀ :=
  funext fun l ↦
    (contractingWith_hbpcPredictMap ode T hI hdI hT hθ hdt u₀ l).fixedPoint_unique (hW l)

/-- Unique Banach fixed-point corrector stage vector `Wnext : Fin (M + 1) → E` for
`\eqref{eq:correct}`. -/
noncomputable def hbpcCorrectStage {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ)
    (Wprev : Fin (M + 1) → E) (uNext : E) (l : Fin (M + 1)) : E :=
  (contractingWith_hbpcCorrectMap ode T hI hdI hθ hdt Wprev uNext l).fixedPoint
    (hbpcCorrectMap ode T dt Wprev uNext l)

/-- Definitional unfolding of `hbpcCorrectStage`. -/
lemma hbpcCorrectStage_def {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ)
    (Wprev : Fin (M + 1) → E) (uNext : E) (l : Fin (M + 1)) :
    hbpcCorrectStage ode T dt hI hdI hθ hdt Wprev uNext l =
      (contractingWith_hbpcCorrectMap ode T hI hdI hθ hdt Wprev uNext l).fixedPoint
        (hbpcCorrectMap ode T dt Wprev uNext l) := by rfl

/-- `hbpcCorrectStage` is a fixed point of `hbpcCorrectMap`. -/
@[simp, grind =] lemma hbpcCorrectMap_hbpcCorrectStage {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ)
    (Wprev : Fin (M + 1) → E) (uNext : E) (l : Fin (M + 1)) :
    hbpcCorrectMap ode T dt Wprev uNext l
        (hbpcCorrectStage ode T dt hI hdI hθ hdt Wprev uNext l) =
      hbpcCorrectStage ode T dt hI hdI hθ hdt Wprev uNext l :=
  (contractingWith_hbpcCorrectMap ode T hI hdI hθ hdt Wprev uNext l).fixedPoint_isFixedPt

/-- FSAL stage `l = 0` evaluation of `hbpcCorrectStage`. -/
@[simp, grind =] lemma hbpcCorrectStage_zero {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ)
    (Wprev : Fin (M + 1) → E) (uNext : E) :
    hbpcCorrectStage ode T dt hI hdI hθ hdt Wprev uNext 0 = uNext := by
  have h := hbpcCorrectMap_hbpcCorrectStage ode T dt hI hdI hθ hdt Wprev uNext 0
  rw [hbpcCorrectMap_apply_zero] at h
  exact h.symm

/-- Fixed-point equation satisfied by `hbpcCorrectStage` at `l ≠ 0`. -/
theorem hbpcCorrectStage_eq_of_ne_zero {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ)
    (Wprev : Fin (M + 1) → E) (uNext : E) {l : Fin (M + 1)} (hl : l ≠ 0) :
    hbpcCorrectStage ode T dt hI hdI hθ hdt Wprev uNext l =
      uNext + dt • (ode.phiI (hbpcCorrectStage ode T dt hI hdI hθ hdt Wprev uNext l) -
          ode.phiI (Wprev l)) -
        (dt ^ 2 / 2) • (ode.dPhii (hbpcCorrectStage ode T dt hI hdI hθ hdt Wprev uNext l) -
          ode.dPhii (Wprev l)) +
        rkQuad T dt (fun j ↦ ode.phi (Wprev j)) (fun j ↦ ode.dotPhi (Wprev j)) l := by
  simpa [hbpcCorrectMap_apply_ne_zero _ _ _ _ _ hl] using
    (hbpcCorrectMap_hbpcCorrectStage ode T dt hI hdI hθ hdt Wprev uNext l).symm

/-- `hbpcCorrectStage` satisfies `IsHBPCCorrect`. -/
theorem isHBPCCorrect_hbpcCorrectStage {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ)
    (Wprev : Fin (M + 1) → E) (uNext : E) :
    IsHBPCCorrect ode T dt Wprev uNext
      (hbpcCorrectStage ode T dt hI hdI hθ hdt Wprev uNext) :=
  fun l ↦ hbpcCorrectMap_hbpcCorrectStage ode T dt hI hdI hθ hdt Wprev uNext l

/-- Uniqueness of `IsHBPCCorrect` solutions. -/
theorem eq_hbpcCorrectStage_of_isHBPCCorrect {M : ℕ} {ode : SplitODE E}
    {T : TwoDerivativeButcherTableau (M + 1)} {dt : ℝ} {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ)
    {Wprev : Fin (M + 1) → E} {uNext : E} {Wnext : Fin (M + 1) → E}
    (hW : IsHBPCCorrect ode T dt Wprev uNext Wnext) :
    Wnext = hbpcCorrectStage ode T dt hI hdI hθ hdt Wprev uNext :=
  funext fun l ↦
    (contractingWith_hbpcCorrectMap ode T hI hdI hθ hdt Wprev uNext l).fixedPoint_unique (hW l)

/-- Unique Algorithm 1 single-step solution block `W : Fin (kmax + 1) → Fin (M + 1) → E`
advancing from previous final-stage vector `wPrev`. -/
noncomputable def hbpcStepSol {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ)
    (kmax : ℕ) (wPrev : Fin (kmax + 1) → E) (k : Fin (kmax + 1)) : Fin (M + 1) → E :=
  Nat.rec (hbpcPredictStage ode T dt hI hdI hT hθ hdt (wPrev 0))
    (fun m prev ↦
      let idx : Fin (kmax + 1) := ⟨min (m + 2) kmax, Nat.lt_succ_of_le (min_le_right _ _)⟩
      hbpcCorrectStage ode T dt hI hdI hθ hdt prev (wPrev idx))
    k.1

/-- Definitional unfolding of `hbpcStepSol` at iterate `0`. -/
@[simp, grind =] lemma hbpcStepSol_zero {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ)
    (kmax : ℕ) (wPrev : Fin (kmax + 1) → E) :
    hbpcStepSol ode T dt hI hdI hT hθ hdt kmax wPrev 0 =
      hbpcPredictStage ode T dt hI hdI hT hθ hdt (wPrev 0) := by rfl

/-- Definitional unfolding of `hbpcStepSol` at successor iterate `k.succ`. -/
@[simp, grind =] lemma hbpcStepSol_succ {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ)
    (kmax : ℕ) (wPrev : Fin (kmax + 1) → E) (k : Fin kmax) :
    hbpcStepSol ode T dt hI hdI hT hθ hdt kmax wPrev k.succ =
      hbpcCorrectStage ode T dt hI hdI hθ hdt
        (hbpcStepSol ode T dt hI hdI hT hθ hdt kmax wPrev k.castSucc)
        (wPrev (hbpcPrevIdx kmax k)) := by rfl

/-- `hbpcStepSol` satisfies `IsHBPCStep`. -/
theorem isHBPCStep_hbpcStepSol {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ)
    (kmax : ℕ) (wPrev : Fin (kmax + 1) → E) :
    IsHBPCStep ode T kmax dt wPrev (hbpcStepSol ode T dt hI hdI hT hθ hdt kmax wPrev) :=
  ⟨isHBPCPredict_hbpcPredictStage ode T dt hI hdI hT hθ hdt (wPrev 0),
    fun k ↦ isHBPCCorrect_hbpcCorrectStage ode T dt hI hdI hθ hdt
      (hbpcStepSol ode T dt hI hdI hT hθ hdt kmax wPrev k.castSucc) (wPrev (hbpcPrevIdx kmax k))⟩

/-- Uniqueness of single-step solutions `IsHBPCStep` under the Banach contraction condition. -/
theorem eq_hbpcStepSol_of_isHBPCStep {M : ℕ} {ode : SplitODE E}
    {T : TwoDerivativeButcherTableau (M + 1)} {dt : ℝ} {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ)
    {kmax : ℕ} {wPrev : Fin (kmax + 1) → E} {W : Fin (kmax + 1) → Fin (M + 1) → E}
    (hW : IsHBPCStep ode T kmax dt wPrev W) :
    W = hbpcStepSol ode T dt hI hdI hT hθ hdt kmax wPrev := by
  rw [isHBPCStep_iff] at hW
  have hstep : ∀ k : Fin (kmax + 1),
      W k = hbpcStepSol ode T dt hI hdI hT hθ hdt kmax wPrev k := by
    intro k
    induction k using Fin.induction with
    | zero =>
      rw [hbpcStepSol_zero]
      exact eq_hbpcPredictStage_of_isHBPCPredict hI hdI hT hθ hdt hW.1
    | succ k ih =>
      rw [hbpcStepSol_succ]
      have hk := hW.2 k
      rw [ih] at hk
      exact eq_hbpcCorrectStage_of_isHBPCCorrect hI hdI hθ hdt hk
  exact funext hstep

/-- Existence and uniqueness (`∃!`) of single-step solutions of Algorithm 1 on a Banach space
`E`. -/
theorem existsUnique_isHBPCStep {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ)
    (kmax : ℕ) (wPrev : Fin (kmax + 1) → E) :
    ∃! W : Fin (kmax + 1) → Fin (M + 1) → E, IsHBPCStep ode T kmax dt wPrev W :=
  ⟨hbpcStepSol ode T dt hI hdI hT hθ hdt kmax wPrev,
    isHBPCStep_hbpcStepSol ode T dt hI hdI hT hθ hdt kmax wPrev,
    fun _ hW ↦ eq_hbpcStepSol_of_isHBPCStep hI hdI hT hθ hdt hW⟩

/-- Unique Algorithm 1 trajectory `sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → E`:
`hbpcTraj ... 0 = fun _ _ ↦ ode.w0` and `hbpcTraj ... (n + 1)` equals the `n`-th step
`(w^{n, [k], l})` advancing from `t^n` to `t^{n+1}`. -/
noncomputable def hbpcTraj {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ) (kmax : ℕ) :
    ℕ → Fin (kmax + 1) → Fin (M + 1) → E
  | 0 => fun _ _ ↦ ode.w0
  | n + 1 => hbpcStepSol ode T dt hI hdI hT hθ hdt kmax
      (fun k ↦ hbpcTraj ode T dt hI hdI hT hθ hdt kmax n k (Fin.last M))

/-- Value of `hbpcTraj` at initial index `0`. -/
lemma hbpcTraj_zero {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ) (kmax : ℕ) :
    hbpcTraj ode T dt hI hdI hT hθ hdt kmax 0 = fun _ _ ↦ ode.w0 := by rfl

/-- Componentwise value of `hbpcTraj` at initial index `0`. -/
@[simp, grind =] lemma hbpcTraj_zero_apply {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ) (kmax : ℕ)
    (k : Fin (kmax + 1)) (l : Fin (M + 1)) :
    hbpcTraj ode T dt hI hdI hT hθ hdt kmax 0 k l = ode.w0 := by rfl

@[simp, grind =] lemma hbpcTraj_succ {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ) (kmax n : ℕ) :
    hbpcTraj ode T dt hI hdI hT hθ hdt kmax (n + 1) =
      hbpcStepSol ode T dt hI hdI hT hθ hdt kmax
        (fun k ↦ hbpcTraj ode T dt hI hdI hT hθ hdt kmax n k (Fin.last M)) := by rfl

/-- `hbpcTraj` satisfies `IsHBPCTrajectory`. -/
theorem isHBPCTrajectory_hbpcTraj {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ) (kmax : ℕ) :
    IsHBPCTrajectory ode T kmax dt (hbpcTraj ode T dt hI hdI hT hθ hdt kmax) :=
  ⟨(by rfl), fun _ ↦ isHBPCStep_hbpcStepSol ode T dt hI hdI hT hθ hdt kmax _⟩

/-- Uniqueness of multi-step trajectories `IsHBPCTrajectory` under the contraction bound. -/
theorem eq_hbpcTraj_of_isHBPCTrajectory {M : ℕ} {ode : SplitODE E}
    {T : TwoDerivativeButcherTableau (M + 1)} {dt : ℝ} {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ) {kmax : ℕ}
    {sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → E}
    (hsol : IsHBPCTrajectory ode T kmax dt sol) :
    sol = hbpcTraj ode T dt hI hdI hT hθ hdt kmax := by
  rw [isHBPCTrajectory_iff] at hsol
  have htraj : ∀ n : ℕ, sol n = hbpcTraj ode T dt hI hdI hT hθ hdt kmax n := by
    intro n
    induction n with
    | zero => rw [hsol.1, hbpcTraj_zero]
    | succ n ih =>
      have hn := hsol.2 n
      rw [ih] at hn
      rw [hbpcTraj_succ]
      exact eq_hbpcStepSol_of_isHBPCStep hI hdI hT hθ hdt hn
  exact funext htraj

/-- Existence and uniqueness (`∃!`) of global Algorithm 1 trajectories on a Banach space `E`. -/
theorem existsUnique_isHBPCTrajectory {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ) (kmax : ℕ) :
    ∃! sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → E, IsHBPCTrajectory ode T kmax dt sol :=
  ⟨hbpcTraj ode T dt hI hdI hT hθ hdt kmax,
    isHBPCTrajectory_hbpcTraj ode T dt hI hdI hT hθ hdt kmax,
    fun _ hsol ↦ eq_hbpcTraj_of_isHBPCTrajectory hI hdI hT hθ hdt hsol⟩

/-- FSAL numerical solution readout `w^n` at time `t^n` (`w^0 = w_0`,
`w^{n+1} = w^{n,[kmax],s}`). -/
noncomputable def hbpcApprox {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ) (kmax n : ℕ) : E :=
  hbpcTraj ode T dt hI hdI hT hθ hdt kmax n (Fin.last kmax) (Fin.last M)

/-- Definitional unfolding of `hbpcApprox`. -/
lemma hbpcApprox_def {M : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau (M + 1))
    (dt : ℝ) {L_I L_dI : ℝ≥0} (hI : LipschitzWith L_I ode.phiI)
    (hdI : LipschitzWith L_dI ode.dPhii) (hT : T.IsInUnitInterval) {θ : ℝ}
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ)
    (kmax n : ℕ) :
    hbpcApprox ode T dt hI hdI hT hθ hdt kmax n =
      hbpcTraj ode T dt hI hdI hT hθ hdt kmax n (Fin.last kmax) (Fin.last M) := by rfl

@[simp, grind =] lemma hbpcApprox_zero {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ) (kmax : ℕ) :
    hbpcApprox ode T dt hI hdI hT hθ hdt kmax 0 = ode.w0 := by rfl

/-- Evaluation of `hbpcApprox` at step `n + 1`. -/
lemma hbpcApprox_succ {M : ℕ} (ode : SplitODE E) (T : TwoDerivativeButcherTableau (M + 1))
    (dt : ℝ) {L_I L_dI : ℝ≥0} (hI : LipschitzWith L_I ode.phiI)
    (hdI : LipschitzWith L_dI ode.dPhii) (hT : T.IsInUnitInterval) {θ : ℝ}
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ)
    (kmax n : ℕ) :
    hbpcApprox ode T dt hI hdI hT hθ hdt kmax (n + 1) =
      hbpcStepSol ode T dt hI hdI hT hθ hdt kmax
        (fun k ↦ hbpcTraj ode T dt hI hdI hT hθ hdt kmax n k (Fin.last M))
        (Fin.last kmax) (Fin.last M) := by rfl

/-- Decoupling of the predictor iterate `k = 0` (`sec_parallel.tex:4-5`, `sec_algorithm.tex:195`):
for every `kmax : ℕ` and step `n : ℕ`, the predictor stage vector `hbpcTraj ... kmax n 0` is
completely independent of `kmax` and equals the pure-predictor rollout (`kmax = 0`). -/
theorem hbpcTraj_zero_indep_kmax {M : ℕ} (ode : SplitODE E)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) {L_I L_dI : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
    (hT : T.IsInUnitInterval) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ θ) (kmax n : ℕ) :
    hbpcTraj ode T dt hI hdI hT hθ hdt kmax n 0 =
      hbpcTraj ode T dt hI hdI hT hθ hdt 0 n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hbpcTraj_succ, hbpcTraj_succ, hbpcStepSol_zero, hbpcStepSol_zero, ih]

end Complete
end Contraction

/-- Remark (`sec_algorithm.tex:219-221`, "Alg. 1 is not a Runge–Kutta method"): for any nontrivial
normed space `E`, `kmax ≥ 1`, and tableau `T`, solutions of `IsHBPCStep` on the zero vector field
depend on multiple previous-step iterate history entries (`wPrev 0` vs `wPrev (Fin.last kmax)`) and
cannot be determined by a one-step map of the single state value `w^n = wPrev (Fin.last kmax)`. -/
theorem not_exists_oneStep_from_final_stage [Nontrivial E] {M kmax : ℕ} (hkmax : 1 ≤ kmax)
    (T : TwoDerivativeButcherTableau (M + 1)) (dt : ℝ) :
    ¬ ∃ F : E → Fin (kmax + 1) → Fin (M + 1) → E,
        ∀ (wPrev : Fin (kmax + 1) → E) (W : Fin (kmax + 1) → Fin (M + 1) → E),
          IsHBPCStep ⟨0, 0, 0, 1⟩ T kmax dt wPrev W → W = F (wPrev (Fin.last kmax)) := by
  rintro ⟨F, hF⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let ode0 : SplitODE E := ⟨0, 0, 0, 1⟩
  have hne_idx : (0 : Fin (kmax + 1)) ≠ Fin.last kmax := by
    intro h0
    have hval := congr_arg Fin.val h0
    simp only [Fin.val_zero, Fin.val_last] at hval
    omega
  let w₁ : Fin (kmax + 1) → E := fun k ↦ if k = 0 then v else 0
  let W₁ : Fin (kmax + 1) → Fin (M + 1) → E := fun k _ ↦ if k = 0 then v else 0
  let w₂ : Fin (kmax + 1) → E := fun _ ↦ 0
  let W₂ : Fin (kmax + 1) → Fin (M + 1) → E := fun _ _ ↦ 0
  have hstep1 : IsHBPCStep ode0 T kmax dt w₁ W₁ := by
    rw [isHBPCStep_iff]
    refine ⟨fun l ↦ ?_, fun m l ↦ ?_⟩
    · simp [ode0, w₁, W₁, SplitODE.dPhii_apply, SplitODE.dPhie_apply]
    · have hprev0 : hbpcPrevIdx kmax m ≠ 0 := by
        intro hp
        have hval := congr_arg Fin.val hp
        simp only [hbpcPrevIdx_val, Fin.val_zero] at hval
        omega
      by_cases hl : l = 0
      · subst hl
        simp [w₁, W₁, hprev0]
      · simp [ode0, w₁, W₁, hl, hprev0, rkQuad_apply, SplitODE.phi_apply, SplitODE.dotPhi_apply,
          SplitODE.dPhii_apply, SplitODE.dPhie_apply]
  have hstep2 : IsHBPCStep ode0 T kmax dt w₂ W₂ := by
    rw [isHBPCStep_iff]
    refine ⟨fun l ↦ ?_, fun m l ↦ ?_⟩
    · simp [ode0, w₂, W₂, SplitODE.dPhii_apply, SplitODE.dPhie_apply]
    · by_cases hl : l = 0
      · subst hl; simp [w₂, W₂]
      · simp [ode0, w₂, W₂, hl, rkQuad_apply, SplitODE.phi_apply, SplitODE.dotPhi_apply,
          SplitODE.dPhii_apply, SplitODE.dPhie_apply]
  have hlast : w₁ (Fin.last kmax) = w₂ (Fin.last kmax) := by simp [w₁, w₂, hne_idx.symm]
  have heq : W₁ = W₂ := (hF w₁ W₁ hstep1).trans (by rw [hlast]; exact (hF w₂ W₂ hstep2).symm)
  have h00 := congr_fun (congr_fun heq 0) 0
  simp only [W₁, W₂, ↓reduceIte] at h00
  exact hv h00

end AlgorithmOne

end Papers.arxiv_2101_07846
