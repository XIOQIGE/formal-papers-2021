module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12016.ModelAndParams

/-!
# RSDFO Algorithm: State, Transitions, Preliminary Bounds, and Trajectory Invariants

Formalization of Algorithm 1 (``), preliminary step-length and gradient-norm
bounds, and trajectory invariants for both literal and repaired RSDFO in Sections 2.1–2.2 of
Cartis and Roberts, *Scalable Subspace Methods for Derivative-Free Nonlinear Least-Squares
Optimization* (`arXiv:2102.12016`).

## Main declarations

- **Algorithm 1 state & transitions**: `RSDFOState`, `rsdfoRatio`, `mul_le_sub_of_le_rsdfoRatio`,
  `IsCriticalityCondition`, `IsLiteralRSDFOStep`, `IsLiteralRSDFOTrajectory`, `IsRSDFOStep`,
  `IsRSDFOTrajectory`, and `IsRSDFOStep.*` step accessors.
- **Preliminary bounds**: `step_lower_bound`, `eventually_successful`,
  `norm_gradHat_ge_min_of_not_isCriticalityCondition`, `norm_gradHat_ge_epsG`.
- **Trajectory invariants**: `IsRSDFOTrajectory.delta_pos`, `IsRSDFOTrajectory.delta_le_deltaMax`,
  `IsRSDFOTrajectory.eval_sub_eval_pos_of_not_crit`, `IsRSDFOTrajectory.f_succ_le`,
  `IsRSDFOTrajectory.f_le_of_le`, `IsRSDFOTrajectory.f_le_init`,
  `IsRSDFOTrajectory.x_mem_extendedLevelSet`,
  `IsRSDFOTrajectory.closedBall_subset_extendedLevelSet`,
  `IsRSDFOTrajectory.checkModel_zero`, `IsRSDFOTrajectory.checkModel_succ_false_of_checkModel`,
  `IsRSDFOTrajectory.x_eq_Q_eq_delta_le_of_checkModel_succ`,
  `IsRSDFOTrajectory.isWellAligned_succ_iff_of_checkModel_succ`, and `IsLiteralRSDFOTrajectory.*`.

## Source correspondence

`dfbgn.tex` (``, Sections 2.1–2.2, lines 322–473):
``, ``, ``
(`RSDFOState`, `rsdfoRatio`, `IsCriticalityCondition`, `IsLiteralRSDFOStep`, `IsRSDFOStep`),
`` (`step_lower_bound`), ``
(`eventually_successful`), and ``
(`norm_gradHat_ge_min_of_not_isCriticalityCondition`, `norm_gradHat_ge_epsG`).

## Formalization Notes

In literal Algorithm 1 (`alg_rsdfo`, `dfbgn.tex` lines 331–353): (1) criticality sets
`CHECK_MODEL = TRUE` even when `mHat_k` is already `Q_k`-fully linear, permitting consecutive
`CHECK_MODEL = TRUE` states; (2) when `η₁ ≤ ρ_k < η₂` and `mHat_k` is not `Q_k`-fully linear,
ratio acceptance moves `x_{k+1} = x_k + s_k` and sets `Δ_{k+1} = max(γ_dec Δ_k, ‖sHat_k‖)` while
setting `CHECK_MODEL = TRUE` (`Q_{k+1} = Q_k`), breaking well-alignment invariance and leaving
`Δ_{k+1}` unshrunk outside `S`. Both literal and repaired predicates are formalized.
-/

open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2102_12016

/-! ### Algorithm 1 State, Ratio, Criticality, Literal and Repaired Transitions -/

section Algorithm
@[expose] public section

/-- State of RSDFO (`alg_rsdfo`) at the beginning of iteration `k`. -/
@[ext]
structure RSDFOState (n p : ℕ) where
  /-- Current iterate `x_k ∈ ℝⁿ`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current trust-region radius `Δ_k`. -/
  Δ : ℝ
  /-- Flag `CHECK_MODEL` entering iteration `k`. -/
  checkModel : Bool
  /-- Subspace matrix `Q_k ∈ ℝ^{n × p}`. -/
  Q : Matrix (Fin n) (Fin p) ℝ
  /-- Reduced quadratic model `mHat_k` on `ℝᵖ`. -/
  mHat : ReducedQuadModel p
  /-- Tentative subspace step `sHat_k ∈ ℝᵖ`. -/
  sHat : EuclideanSpace ℝ (Fin p)

/-- Actual-to-predicted reduction ratio `ρ_k` (`eq_ratio_generic`). -/
noncomputable def rsdfoRatio {n p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (mHat : ReducedQuadModel p) (sHat : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (f x - f (x + Q.toEuclideanLin sHat)) / (mHat.eval 0 - mHat.eval sHat)
theorem rsdfoRatio_def {n p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (mHat : ReducedQuadModel p) (sHat : EuclideanSpace ℝ (Fin p)) : rsdfoRatio f Q x mHat sHat =
      (f x - f (x + Q.toEuclideanLin sHat)) / (mHat.eval 0 - mHat.eval sHat) := rfl
theorem mul_le_sub_of_le_rsdfoRatio {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin p) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {mHat : ReducedQuadModel p} {sHat : EuclideanSpace ℝ (Fin p)} {η : ℝ}
    (hden : 0 < mHat.eval 0 - mHat.eval sHat) (hρ : η ≤ rsdfoRatio f Q x mHat sHat) :
    η * (mHat.eval 0 - mHat.eval sHat) ≤ f x - f (x + Q.toEuclideanLin sHat) := by
  rw [rsdfoRatio_def] at hρ; exact (le_div_iff₀ hden).mp hρ

/-- Criticality-step entry condition (`alg_rsdfo` line 338). -/
def IsCriticalityCondition {p : ℕ} (P : RSDFOParams) (mHat : ReducedQuadModel p) (Δ : ℝ)
    (fullyLin : Prop) : Prop :=
  ‖mHat.gradHat‖ < P.εC ∧ (‖mHat.gradHat‖ < P.μ⁻¹ * Δ ∨ ¬ fullyLin)
@[simp, grind =] theorem isCriticalityCondition_iff {p : ℕ} (P : RSDFOParams)
    (mHat : ReducedQuadModel p) (Δ : ℝ) (fullyLin : Prop) :
    IsCriticalityCondition P mHat Δ fullyLin ↔
      ‖mHat.gradHat‖ < P.εC ∧ (‖mHat.gradHat‖ < P.μ⁻¹ * Δ ∨ ¬ fullyLin) := Iff.rfl
theorem isCriticalityCondition_def {p : ℕ} (P : RSDFOParams) (mHat : ReducedQuadModel p)
    (Δ : ℝ) (fullyLin : Prop) : IsCriticalityCondition P mHat Δ fullyLin =
      (‖mHat.gradHat‖ < P.εC ∧ (‖mHat.gradHat‖ < P.μ⁻¹ * Δ ∨ ¬ fullyLin)) := rfl
theorem not_isCriticalityCondition_iff {p : ℕ} (P : RSDFOParams) (mHat : ReducedQuadModel p)
    (Δ : ℝ) (fullyLin : Prop) : ¬ IsCriticalityCondition P mHat Δ fullyLin ↔
      P.εC ≤ ‖mHat.gradHat‖ ∨ (P.μ⁻¹ * Δ ≤ ‖mHat.gradHat‖ ∧ fullyLin) := by
  rw [isCriticalityCondition_iff, not_and_or, not_or, not_lt, not_lt, not_not]

/-- Literal one-step transition relation of Algorithm 1 (`dfbgn.tex` lines 331–353). -/
def IsLiteralRSDFOStep {n p : ℕ} (P : RSDFOParams) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (st stNext : RSDFOState n p) : Prop :=
  let fullyLin := IsQFullyLinear f st.Q st.x st.Δ P.κef P.κeg st.mHat
  let ρ := rsdfoRatio f st.Q st.x st.mHat st.sHat
  st.mHat.eval 0 = f st.x ∧ st.mHat.hessHat.IsSymm ∧ ‖st.mHat.hessHat‖ ≤ P.κH ∧
    IsCauchyStep P st.mHat st.Δ st.sHat ∧ (st.checkModel = true → fullyLin) ∧
    (stNext.checkModel = true → stNext.Q = st.Q) ∧
    (IsCriticalityCondition P st.mHat st.Δ fullyLin →
      stNext.x = st.x ∧ stNext.Δ = P.γC * st.Δ ∧ stNext.checkModel = true) ∧
    (¬ IsCriticalityCondition P st.mHat st.Δ fullyLin → ‖st.sHat‖ < P.βF * st.Δ →
      stNext.x = st.x ∧ stNext.Δ = P.γF * st.Δ ∧ (stNext.checkModel = true ↔ ¬ fullyLin)) ∧
    (¬ IsCriticalityCondition P st.mHat st.Δ fullyLin → P.βF * st.Δ ≤ ‖st.sHat‖ →
      (P.η₁ ≤ ρ → stNext.x = st.x + st.Q.toEuclideanLin st.sHat) ∧ (ρ < P.η₁ → stNext.x = st.x) ∧
      (P.η₂ ≤ ρ → stNext.Δ = min (max (P.γinc * st.Δ) (P.γincBar * ‖st.sHat‖)) P.Δmax) ∧
      (P.η₁ ≤ ρ → ρ < P.η₂ → stNext.Δ = max (P.γdec * st.Δ) ‖st.sHat‖) ∧
      (ρ < P.η₁ → stNext.Δ = min (P.γdec * st.Δ) ‖st.sHat‖) ∧
      (stNext.checkModel = false ↔ P.η₂ ≤ ρ ∨ fullyLin))
theorem isLiteralRSDFOStep_def {n p : ℕ} (P : RSDFOParams) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (st stNext : RSDFOState n p) : IsLiteralRSDFOStep P f st stNext =
      (let fullyLin := IsQFullyLinear f st.Q st.x st.Δ P.κef P.κeg st.mHat
      let ρ := rsdfoRatio f st.Q st.x st.mHat st.sHat
      st.mHat.eval 0 = f st.x ∧ st.mHat.hessHat.IsSymm ∧ ‖st.mHat.hessHat‖ ≤ P.κH ∧
        IsCauchyStep P st.mHat st.Δ st.sHat ∧ (st.checkModel = true → fullyLin) ∧
        (stNext.checkModel = true → stNext.Q = st.Q) ∧
        (IsCriticalityCondition P st.mHat st.Δ fullyLin →
          stNext.x = st.x ∧ stNext.Δ = P.γC * st.Δ ∧ stNext.checkModel = true) ∧
        (¬ IsCriticalityCondition P st.mHat st.Δ fullyLin → ‖st.sHat‖ < P.βF * st.Δ →
          stNext.x = st.x ∧ stNext.Δ = P.γF * st.Δ ∧ (stNext.checkModel = true ↔ ¬ fullyLin)) ∧
        (¬ IsCriticalityCondition P st.mHat st.Δ fullyLin → P.βF * st.Δ ≤ ‖st.sHat‖ →
          (P.η₁ ≤ ρ → stNext.x = st.x + st.Q.toEuclideanLin st.sHat) ∧
          (ρ < P.η₁ → stNext.x = st.x) ∧
          (P.η₂ ≤ ρ → stNext.Δ = min (max (P.γinc * st.Δ) (P.γincBar * ‖st.sHat‖)) P.Δmax) ∧
          (P.η₁ ≤ ρ → ρ < P.η₂ → stNext.Δ = max (P.γdec * st.Δ) ‖st.sHat‖) ∧
          (ρ < P.η₁ → stNext.Δ = min (P.γdec * st.Δ) ‖st.sHat‖) ∧
          (stNext.checkModel = false ↔ P.η₂ ≤ ρ ∨ fullyLin))) := rfl

/-- Trajectory predicate for literal Algorithm 1 (`dfbgn.tex` lines 329–353). -/
def IsLiteralRSDFOTrajectory {n p : ℕ} (P : RSDFOParams)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (traj : ℕ → RSDFOState n p) : Prop :=
  (traj 0).x = x₀ ∧ (traj 0).Δ = P.Δ₀ ∧ (traj 0).checkModel = false ∧
    ∀ k : ℕ, IsLiteralRSDFOStep P f (traj k) (traj (k + 1))
theorem isLiteralRSDFOTrajectory_def {n p : ℕ} (P : RSDFOParams)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (traj : ℕ → RSDFOState n p) : IsLiteralRSDFOTrajectory P f x₀ traj =
      ((traj 0).x = x₀ ∧ (traj 0).Δ = P.Δ₀ ∧ (traj 0).checkModel = false ∧
        ∀ k : ℕ, IsLiteralRSDFOStep P f (traj k) (traj (k + 1))) := rfl

/-- Faithfully repaired one-step transition relation of Algorithm 1: criticality sets
`checkModelNext = !fullyLin`, and ratio acceptance requires `η₂ ≤ ρ ∨ (η₁ ≤ ρ ∧ fullyLin)`. -/
def IsRSDFOStep {n p : ℕ} (P : RSDFOParams) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (st stNext : RSDFOState n p) : Prop :=
  let fullyLin := IsQFullyLinear f st.Q st.x st.Δ P.κef P.κeg st.mHat
  let ρ := rsdfoRatio f st.Q st.x st.mHat st.sHat
  let accepted := P.η₂ ≤ ρ ∨ (P.η₁ ≤ ρ ∧ fullyLin)
  st.mHat.eval 0 = f st.x ∧ st.mHat.hessHat.IsSymm ∧ ‖st.mHat.hessHat‖ ≤ P.κH ∧
    IsCauchyStep P st.mHat st.Δ st.sHat ∧ (st.checkModel = true → fullyLin) ∧
    (stNext.checkModel = true → stNext.Q = st.Q) ∧
    (IsCriticalityCondition P st.mHat st.Δ fullyLin →
      stNext.x = st.x ∧ stNext.Δ = P.γC * st.Δ ∧ (stNext.checkModel = true ↔ ¬ fullyLin)) ∧
    (¬ IsCriticalityCondition P st.mHat st.Δ fullyLin → ‖st.sHat‖ < P.βF * st.Δ →
      stNext.x = st.x ∧ stNext.Δ = P.γF * st.Δ ∧ (stNext.checkModel = true ↔ ¬ fullyLin)) ∧
    (¬ IsCriticalityCondition P st.mHat st.Δ fullyLin → P.βF * st.Δ ≤ ‖st.sHat‖ →
      (accepted → stNext.x = st.x + st.Q.toEuclideanLin st.sHat) ∧ (¬ accepted → stNext.x = st.x) ∧
      (P.η₂ ≤ ρ → stNext.Δ = min (max (P.γinc * st.Δ) (P.γincBar * ‖st.sHat‖)) P.Δmax) ∧
      (P.η₁ ≤ ρ → ρ < P.η₂ → fullyLin → stNext.Δ = max (P.γdec * st.Δ) ‖st.sHat‖) ∧
      (¬ accepted → stNext.Δ = min (P.γdec * st.Δ) ‖st.sHat‖) ∧
      (stNext.checkModel = true ↔ ρ < P.η₂ ∧ ¬ fullyLin))
theorem isRSDFOStep_def {n p : ℕ} (P : RSDFOParams) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (st stNext : RSDFOState n p) : IsRSDFOStep P f st stNext =
      (let fullyLin := IsQFullyLinear f st.Q st.x st.Δ P.κef P.κeg st.mHat
      let ρ := rsdfoRatio f st.Q st.x st.mHat st.sHat
      let accepted := P.η₂ ≤ ρ ∨ (P.η₁ ≤ ρ ∧ fullyLin)
      st.mHat.eval 0 = f st.x ∧ st.mHat.hessHat.IsSymm ∧ ‖st.mHat.hessHat‖ ≤ P.κH ∧
        IsCauchyStep P st.mHat st.Δ st.sHat ∧ (st.checkModel = true → fullyLin) ∧
        (stNext.checkModel = true → stNext.Q = st.Q) ∧
        (IsCriticalityCondition P st.mHat st.Δ fullyLin →
          stNext.x = st.x ∧ stNext.Δ = P.γC * st.Δ ∧ (stNext.checkModel = true ↔ ¬ fullyLin)) ∧
        (¬ IsCriticalityCondition P st.mHat st.Δ fullyLin → ‖st.sHat‖ < P.βF * st.Δ →
          stNext.x = st.x ∧ stNext.Δ = P.γF * st.Δ ∧ (stNext.checkModel = true ↔ ¬ fullyLin)) ∧
        (¬ IsCriticalityCondition P st.mHat st.Δ fullyLin → P.βF * st.Δ ≤ ‖st.sHat‖ →
          (accepted → stNext.x = st.x + st.Q.toEuclideanLin st.sHat) ∧
          (¬ accepted → stNext.x = st.x) ∧
          (P.η₂ ≤ ρ → stNext.Δ = min (max (P.γinc * st.Δ) (P.γincBar * ‖st.sHat‖)) P.Δmax) ∧
          (P.η₁ ≤ ρ → ρ < P.η₂ → fullyLin → stNext.Δ = max (P.γdec * st.Δ) ‖st.sHat‖) ∧
          (¬ accepted → stNext.Δ = min (P.γdec * st.Δ) ‖st.sHat‖) ∧
          (stNext.checkModel = true ↔ ρ < P.η₂ ∧ ¬ fullyLin))) := rfl

/-- Trajectory predicate for faithfully repaired Algorithm 1. -/
def IsRSDFOTrajectory {n p : ℕ} (P : RSDFOParams)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (traj : ℕ → RSDFOState n p) : Prop :=
  (traj 0).x = x₀ ∧ (traj 0).Δ = P.Δ₀ ∧ (traj 0).checkModel = false ∧
    ∀ k : ℕ, IsRSDFOStep P f (traj k) (traj (k + 1))
theorem isRSDFOTrajectory_def {n p : ℕ} (P : RSDFOParams)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (traj : ℕ → RSDFOState n p) : IsRSDFOTrajectory P f x₀ traj =
      ((traj 0).x = x₀ ∧ (traj 0).Δ = P.Δ₀ ∧ (traj 0).checkModel = false ∧
        ∀ k : ℕ, IsRSDFOStep P f (traj k) (traj (k + 1))) := rfl

section StepAccessors
variable {n p : ℕ} {P : RSDFOParams} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {st stNext : RSDFOState n p}
theorem IsRSDFOStep.eval_zero_eq (h : IsRSDFOStep P f st stNext) : st.mHat.eval 0 = f st.x := h.1
theorem IsRSDFOStep.hessHat_isSymm (h : IsRSDFOStep P f st stNext) : st.mHat.hessHat.IsSymm := h.2.1
theorem IsRSDFOStep.norm_hessHat_le (h : IsRSDFOStep P f st stNext) : ‖st.mHat.hessHat‖ ≤ P.κH :=
  h.2.2.1
theorem IsRSDFOStep.isCauchyStep (h : IsRSDFOStep P f st stNext) :
    IsCauchyStep P st.mHat st.Δ st.sHat := h.2.2.2.1
theorem IsRSDFOStep.isQFullyLinear_of_checkModel (h : IsRSDFOStep P f st stNext)
    (hc : st.checkModel = true) : IsQFullyLinear f st.Q st.x st.Δ P.κef P.κeg st.mHat :=
  h.2.2.2.2.1 hc
theorem IsRSDFOStep.Q_eq_of_checkModel_succ (h : IsRSDFOStep P f st stNext)
    (hc : stNext.checkModel = true) : stNext.Q = st.Q := h.2.2.2.2.2.1 hc
private lemma IsRSDFOStep.checkModel_succ_conseq (h : IsRSDFOStep P f st stNext)
    (hc : stNext.checkModel = true) :
    stNext.x = st.x ∧ ¬ IsQFullyLinear f st.Q st.x st.Δ P.κef P.κeg st.mHat ∧
      (stNext.Δ = P.γC * st.Δ ∨ stNext.Δ = P.γF * st.Δ ∨
        stNext.Δ = min (P.γdec * st.Δ) ‖st.sHat‖) := by
  classical
  rcases h with ⟨_, _, _, _, _, _, hcrit, hsaf, hrat⟩
  by_cases hC : IsCriticalityCondition P st.mHat st.Δ
      (IsQFullyLinear f st.Q st.x st.Δ P.κef P.κeg st.mHat)
  · rcases hcrit hC with ⟨hx, hΔ, hcm⟩; exact ⟨hx, hcm.mp hc, Or.inl hΔ⟩
  · by_cases hF : ‖st.sHat‖ < P.βF * st.Δ
    · rcases hsaf hC hF with ⟨hx, hΔ, hcm⟩; exact ⟨hx, hcm.mp hc, Or.inr (Or.inl hΔ)⟩
    · have hr := hrat hC (not_lt.mp hF); have hcond := hr.2.2.2.2.2.mp hc
      have hna : ¬ (P.η₂ ≤ rsdfoRatio f st.Q st.x st.mHat st.sHat ∨
          (P.η₁ ≤ rsdfoRatio f st.Q st.x st.mHat st.sHat ∧
            IsQFullyLinear f st.Q st.x st.Δ P.κef P.κeg st.mHat)) :=
        fun ha ↦ ha.elim (not_le_of_gt hcond.1) (fun ⟨_, hl⟩ ↦ hcond.2 hl)
      exact ⟨hr.2.1 hna, hcond.2, Or.inr (Or.inr (hr.2.2.2.2.1 hna))⟩
theorem IsRSDFOStep.not_isQFullyLinear_of_checkModel_succ (h : IsRSDFOStep P f st stNext)
    (hc : stNext.checkModel = true) : ¬ IsQFullyLinear f st.Q st.x st.Δ P.κef P.κeg st.mHat :=
  (h.checkModel_succ_conseq hc).2.1
theorem IsRSDFOStep.checkModel_succ_false_of_checkModel (h : IsRSDFOStep P f st stNext)
    (hc : st.checkModel = true) : stNext.checkModel = false := by
  by_contra hne
  exact h.not_isQFullyLinear_of_checkModel_succ (Bool.eq_true_of_not_eq_false hne)
    (h.isQFullyLinear_of_checkModel hc)
theorem IsRSDFOStep.x_eq_of_checkModel_succ (h : IsRSDFOStep P f st stNext)
    (hc : stNext.checkModel = true) : stNext.x = st.x := (h.checkModel_succ_conseq hc).1
theorem IsRSDFOStep.delta_le_of_checkModel_succ (hP : P.IsAdmissible)
    (h : IsRSDFOStep P f st stNext) (hc : stNext.checkModel = true) : stNext.Δ ≤ st.Δ := by
  have hΔ := h.isCauchyStep.nonneg_radius
  rcases (h.checkModel_succ_conseq hc).2.2 with h1 | h1 | h1 <;> rw [h1]
  · exact mul_le_of_le_one_left hΔ hP.γC_lt_one.le
  · exact mul_le_of_le_one_left hΔ hP.γF_lt_one.le
  · exact le_trans (min_le_left _ _) (mul_le_of_le_one_left hΔ hP.γdec_lt_one.le)
end StepAccessors

end
end Algorithm

/-! ### Preliminary Step and Gradient Bounds -/

section PreliminaryBounds
@[expose] public section

/-- **Step-length lower bound (``)**: any `IsCauchyStep` obeys
`c₂ * min Δ (‖gHat‖ / max ‖HHat‖ 1) ≤ ‖sHat‖`. -/
theorem step_lower_bound {p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    {mHat : ReducedQuadModel p} {Δ : ℝ} {sHat : EuclideanSpace ℝ (Fin p)}
    (hcauchy : IsCauchyStep P mHat Δ sHat) :
    c2Const P * min Δ (‖mHat.gradHat‖ / max ‖mHat.hessHat‖ 1) ≤ ‖sHat‖ := by
  set g := mHat.gradHat; set H := mHat.hessHat; set M := max ‖H‖ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hc2_nonneg := c2Const_nonneg hP.c₁_pos.le
  by_cases hΔ_le : Δ ≤ 0
  · rw [le_antisymm hΔ_le hcauchy.nonneg_radius]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hc2_nonneg (min_le_left _ _)) (norm_nonneg sHat)
  · have hΔ_pos := lt_of_not_ge hΔ_le
    by_cases hg0 : ‖g‖ = 0
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hc2_nonneg
        (by rw [hg0, zero_div]; exact min_le_right _ _)) (norm_nonneg sHat)
    · have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
      set δ := min Δ (‖g‖ / M); have hδ_pos := lt_min hΔ_pos (div_pos hg_pos hM_pos)
      have hMδ_le : M * δ ≤ ‖g‖ := (mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le).trans_eq
        (mul_div_cancel₀ _ hM_pos.ne')
      have heval_upper : mHat.eval 0 - mHat.eval sHat ≤
          ‖g‖ * ‖sHat‖ + (1 / 2 : ℝ) * M * ‖sHat‖ ^ 2 := by
        rw [mHat.eval_zero_sub]
        have hcs1 := (neg_le_abs _).trans (abs_real_inner_le_norm g sHat)
        have h2 : ‖H.toEuclideanLin sHat‖ ≤ M * ‖sHat‖ := (norm_toEuclideanLin_le H sHat).trans
          (mul_le_mul_of_nonneg_right (le_max_left ‖H‖ 1) (norm_nonneg sHat))
        have h3 : -⟪sHat, H.toEuclideanLin sHat⟫_ℝ ≤ M * ‖sHat‖ ^ 2 :=
          (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_left h2 (norm_nonneg sHat)).trans_eq (by ring)))
        linarith
      have hmul_δ : P.c₁ * ‖g‖ * δ ^ 2 ≤ ‖g‖ * ‖sHat‖ * δ + (1 / 2 : ℝ) * (M * δ) * ‖sHat‖ ^ 2 :=
        ((mul_le_mul_of_nonneg_right (hcauchy.reduction_ge.trans heval_upper) hδ_pos.le).trans_eq
          (by ring)).trans_eq' (by ring)
      have hquad : (1 / 2 : ℝ) * (M * δ) * ‖sHat‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖g‖ * ‖sHat‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMδ_le (by norm_num)) (sq_nonneg _)
      have hcancel : P.c₁ * δ ^ 2 ≤ ‖sHat‖ * δ + (1 / 2 : ℝ) * ‖sHat‖ ^ 2 := by nlinarith [hg_pos]
      have hsqrt_le := Real.sqrt_le_sqrt
        (show (1 + 2 * P.c₁) * δ ^ 2 ≤ (‖sHat‖ + δ) ^ 2 by linarith)
      rw [Real.sqrt_mul (by linarith [hP.c₁_pos]), Real.sqrt_sq hδ_pos.le,
        Real.sqrt_sq (by linarith [norm_nonneg sHat, hδ_pos])] at hsqrt_le
      rw [c2Const_eq_sqrt_sub_one hP.c₁_pos.le]; linarith

/-- **Eventually very successful radius bound (``)**: if `mHat` is
`Q`-fully linear on `0 < Δ ≤ c₀ * ‖gHat‖` with `‖HHat‖ ≤ κH` and `βF ≤ c₂`, then neither
criticality nor safety is called and `η₂ ≤ ρ`. -/
theorem eventually_successful {n p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {Q : Matrix (Fin n) (Fin p) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ} {mHat : ReducedQuadModel p}
    {sHat : EuclideanSpace ℝ (Fin p)}
    (hβ : P.βF ≤ c2Const P) (hH : ‖mHat.hessHat‖ ≤ P.κH)
    (hcauchy : IsCauchyStep P mHat Δ sHat) (hΔ_pos : 0 < Δ)
    (hlin : IsQFullyLinear f Q x Δ P.κef P.κeg mHat)
    (hΔ : Δ ≤ c0Const P * ‖mHat.gradHat‖) :
    ¬ IsCriticalityCondition P mHat Δ (IsQFullyLinear f Q x Δ P.κef P.κeg mHat) ∧
      P.βF * Δ ≤ ‖sHat‖ ∧ P.η₂ ≤ rsdfoRatio f Q x mHat sHat := by
  have hg_pos : 0 < ‖mHat.gradHat‖ := by
    by_contra hle; have h0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, mul_zero] at hΔ; linarith
  have hnotCrit : ¬ IsCriticalityCondition P mHat Δ (IsQFullyLinear f Q x Δ P.κef P.κeg mHat) := by
    rw [not_isCriticalityCondition_iff]; refine Or.inr ⟨?_, hlin⟩
    rw [inv_mul_le_iff₀ hP.μ_pos]
    exact hΔ.trans (mul_le_mul_of_nonneg_right (c0Const_le_μ P) (norm_nonneg _))
  have hM_pos : 0 < max ‖mHat.hessHat‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hΔ_le_κH : Δ ≤ ‖mHat.gradHat‖ / max ‖mHat.hessHat‖ 1 := by
    have h1 := hΔ.trans (mul_le_mul_of_nonneg_right (c0Const_le_inv_κH P) (norm_nonneg _))
    rw [one_div_mul_eq_div] at h1
    exact h1.trans (div_le_div_of_nonneg_left (norm_nonneg _) hM_pos (max_le hH hP.one_le_κH))
  have hmin_eq := min_eq_left hΔ_le_κH
  have hsaf : P.βF * Δ ≤ ‖sHat‖ := by
    have hlb := step_lower_bound hP hcauchy; rw [hmin_eq] at hlb
    exact le_trans (mul_le_mul_of_nonneg_right hβ hΔ_pos.le) hlb
  have hden_ge : P.c₁ * ‖mHat.gradHat‖ * Δ ≤ mHat.eval 0 - mHat.eval sHat := by
    have hred := hcauchy.reduction_ge; rwa [hmin_eq] at hred
  have hden_pos := lt_of_lt_of_le (mul_pos (mul_pos hP.c₁_pos hg_pos) hΔ_pos) hden_ge
  have herr0 := hlin.abs_sub_eval_zero_le hΔ_pos.le
  have herr1 := hlin.abs_sub_eval_le hcauchy.norm_le
  have hρ_sub : |rsdfoRatio f Q x mHat sHat - 1| ≤ 1 - P.η₂ := by
    rw [rsdfoRatio_def]
    have hdiff : (f x - f (x + Q.toEuclideanLin sHat)) / (mHat.eval 0 - mHat.eval sHat) - 1 =
        ((f x - mHat.eval 0) - (f (x + Q.toEuclideanLin sHat) - mHat.eval sHat)) /
          (mHat.eval 0 - mHat.eval sHat) := by field_simp [hden_pos.ne']; ring
    rw [hdiff, abs_div, abs_of_pos hden_pos]
    have hnum_le : |(f x - mHat.eval 0) - (f (x + Q.toEuclideanLin sHat) - mHat.eval sHat)| ≤
        2 * P.κef * Δ ^ 2 := (abs_sub _ _).trans (by linarith)
    have hmul_κ : 2 * P.κef * Δ ≤ P.c₁ * (1 - P.η₂) * ‖mHat.gradHat‖ :=
      (mul_le_mul_of_nonneg_left (hΔ.trans (mul_le_mul_of_nonneg_right (c0Const_le_error_ratio P)
        (norm_nonneg _))) (mul_pos two_pos hP.κef_pos).le).trans_eq (by field_simp [hP.κef_pos.ne'])
    have hdiv_le : 2 * P.κef * Δ ^ 2 / (P.c₁ * ‖mHat.gradHat‖ * Δ) ≤ 1 - P.η₂ := by
      rw [div_le_iff₀ (mul_pos (mul_pos hP.c₁_pos hg_pos) hΔ_pos)]
      calc 2 * P.κef * Δ ^ 2 = (2 * P.κef * Δ) * Δ := by ring
        _ ≤ (P.c₁ * (1 - P.η₂) * ‖mHat.gradHat‖) * Δ := mul_le_mul_of_nonneg_right hmul_κ hΔ_pos.le
        _ = (1 - P.η₂) * (P.c₁ * ‖mHat.gradHat‖ * Δ) := by ring
    exact (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans
      ((div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg zero_le_two hP.κef_pos.le) (sq_nonneg Δ))
        (mul_pos (mul_pos hP.c₁_pos hg_pos) hΔ_pos) hden_ge).trans hdiv_le)
  exact ⟨hnotCrit, hsaf, by linarith [(abs_le.mp hρ_sub).1]⟩

/-- First part of ``: when criticality is not called,
`min εC (μ⁻¹ Δ) ≤ ‖gHat‖`. -/
theorem norm_gradHat_ge_min_of_not_isCriticalityCondition {p : ℕ} {P : RSDFOParams}
    {mHat : ReducedQuadModel p} {Δ : ℝ} {fullyLin : Prop}
    (hcrit : ¬ IsCriticalityCondition P mHat Δ fullyLin) :
    min P.εC (P.μ⁻¹ * Δ) ≤ ‖mHat.gradHat‖ := by
  rw [not_isCriticalityCondition_iff] at hcrit
  exact hcrit.elim (le_trans (min_le_left _ _)) (fun h ↦ le_trans (min_le_right _ _) h.1)

/-- Second part of ``: if criticality is not called, `Q` is well-aligned,
and `ε ≤ ‖∇ f x‖` (with `0 ≤ Δ`), then `ε_g(ε) ≤ ‖gHat‖`. -/
theorem norm_gradHat_ge_epsG {n p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {Q : Matrix (Fin n) (Fin p) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ} {mHat : ReducedQuadModel p} {ε : ℝ}
    (hΔ : 0 ≤ Δ)
    (hcrit : ¬ IsCriticalityCondition P mHat Δ (IsQFullyLinear f Q x Δ P.κef P.κeg mHat))
    (halign : IsWellAligned P.αQ f Q x) (hgrad : ε ≤ ‖gradient f x‖) :
    epsG P ε ≤ ‖mHat.gradHat‖ := by
  rw [not_isCriticalityCondition_iff] at hcrit
  rcases hcrit with hεC | ⟨hμ, hlin⟩
  · exact le_trans (epsG_le_εC P ε) hεC
  · have hΔ_le : Δ ≤ P.μ * ‖mHat.gradHat‖ :=
      (by field_simp [hP.μ_pos.ne'] : Δ = P.μ * (P.μ⁻¹ * Δ)).symm ▸
        mul_le_mul_of_nonneg_left hμ hP.μ_pos.le
    have hgrad_err := hlin.norm_transpose_grad_sub_gradHat_le hΔ
    have htri := norm_le_norm_sub_add (Q.transpose.toEuclideanLin (gradient f x)) mHat.gradHat
    have hbound : P.αQ * ε ≤ (P.κeg * P.μ + 1) * ‖mHat.gradHat‖ := by
      calc P.αQ * ε ≤ P.αQ * ‖gradient f x‖ := mul_le_mul_of_nonneg_left hgrad hP.αQ_pos.le
        _ ≤ ‖Q.transpose.toEuclideanLin (gradient f x)‖ := halign.le
        _ ≤ ‖Q.transpose.toEuclideanLin (gradient f x) - mHat.gradHat‖ + ‖mHat.gradHat‖ := htri
        _ ≤ P.κeg * Δ + ‖mHat.gradHat‖ := by gcongr
        _ ≤ P.κeg * (P.μ * ‖mHat.gradHat‖) + ‖mHat.gradHat‖ := by
            have := hP.κeg_nonneg; gcongr
        _ = (P.κeg * P.μ + 1) * ‖mHat.gradHat‖ := by ring
    exact le_trans (epsG_le_aligned P ε) ((div_le_iff₀ (add_pos_of_nonneg_of_pos
      (mul_nonneg hP.κeg_nonneg hP.μ_pos.le) zero_lt_one)).mpr (by linarith))

end
end PreliminaryBounds

/-! ### Trajectory Invariants -/

section TrajectoryInvariants
@[expose] public section

private lemma step_delta_pos_and_le_deltaMax {n p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    {st stNext : RSDFOState n p} (hΔ_pos : 0 < st.Δ) (hΔ_max : st.Δ ≤ P.Δmax)
    (hcauchy : IsCauchyStep P st.mHat st.Δ st.sHat)
    (hcases : stNext.Δ = P.γC * st.Δ ∨ stNext.Δ = P.γF * st.Δ ∨
      stNext.Δ = min (max (P.γinc * st.Δ) (P.γincBar * ‖st.sHat‖)) P.Δmax ∨
      stNext.Δ = max (P.γdec * st.Δ) ‖st.sHat‖ ∨
      (P.βF * st.Δ ≤ ‖st.sHat‖ ∧ stNext.Δ = min (P.γdec * st.Δ) ‖st.sHat‖)) :
    0 < stNext.Δ ∧ stNext.Δ ≤ P.Δmax := by
  rcases hcases with h | h | h | h | ⟨hs, h⟩ <;> rw [h]
  · exact ⟨mul_pos hP.γC_pos hΔ_pos,
      le_trans (mul_le_of_le_one_left hΔ_pos.le hP.γC_lt_one.le) hΔ_max⟩
  · exact ⟨mul_pos hP.γF_pos hΔ_pos,
      le_trans (mul_le_of_le_one_left hΔ_pos.le hP.γF_lt_one.le) hΔ_max⟩
  · exact ⟨lt_min (lt_max_of_lt_left (mul_pos hP.γinc_pos hΔ_pos)) hP.Δmax_pos, min_le_right _ _⟩
  · exact ⟨lt_max_of_lt_left (mul_pos hP.γdec_pos hΔ_pos),
      le_trans (max_le (mul_le_of_le_one_left hΔ_pos.le hP.γdec_lt_one.le) hcauchy.norm_le) hΔ_max⟩
  · exact ⟨lt_min (mul_pos hP.γdec_pos hΔ_pos) (lt_of_lt_of_le (mul_pos hP.βF_pos hΔ_pos) hs),
      le_trans (min_le_left _ _)
        (le_trans (mul_le_of_le_one_left hΔ_pos.le hP.γdec_lt_one.le) hΔ_max)⟩

private lemma eval_sub_eval_pos_of_not_crit_aux {p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    {mHat : ReducedQuadModel p} {Δ : ℝ} {sHat : EuclideanSpace ℝ (Fin p)} {fullyLin : Prop}
    (hΔ_pos : 0 < Δ) (hcauchy : IsCauchyStep P mHat Δ sHat)
    (hnotCrit : ¬ IsCriticalityCondition P mHat Δ fullyLin) : 0 < mHat.eval 0 - mHat.eval sHat := by
  have hg_pos := lt_of_lt_of_le (lt_min hP.εC_pos (mul_pos (inv_pos.mpr hP.μ_pos) hΔ_pos))
    (norm_gradHat_ge_min_of_not_isCriticalityCondition hnotCrit)
  have hM_pos : 0 < max ‖mHat.hessHat‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact lt_of_lt_of_le (mul_pos (mul_pos hP.c₁_pos hg_pos) (lt_min hΔ_pos (div_pos hg_pos hM_pos)))
    hcauchy.reduction_ge

private lemma step_f_le {n p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {st stNext : RSDFOState n p}
    (hΔ_pos : 0 < st.Δ) (hcauchy : IsCauchyStep P st.mHat st.Δ st.sHat)
    (hcases : stNext.x = st.x ∨ (∃ fullyLin : Prop, ¬ IsCriticalityCondition P st.mHat st.Δ
      fullyLin ∧ P.η₁ ≤ rsdfoRatio f st.Q st.x st.mHat st.sHat ∧
      stNext.x = st.x + st.Q.toEuclideanLin st.sHat)) : f stNext.x ≤ f st.x := by
  rcases hcases with hx | ⟨_, hnotCrit, hρ, hx⟩
  · rw [hx]
  · have hden := eval_sub_eval_pos_of_not_crit_aux hP hΔ_pos hcauchy hnotCrit
    have hdiff := mul_le_sub_of_le_rsdfoRatio hden hρ
    have hpos := mul_nonneg hP.η₁_pos.le hden.le; rw [hx]; linarith

private lemma f_le_of_succ_le {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {traj : ℕ → RSDFOState n p} (hsucc : ∀ m, f (traj (m + 1)).x ≤ f (traj m).x)
    {j k : ℕ} (hjk : j ≤ k) : f (traj k).x ≤ f (traj j).x := by
  induction k with
  | zero => obtain rfl : j = 0 := Nat.le_zero.mp hjk; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · exact le_trans (hsucc k) (ih (Nat.lt_succ_iff.mp hlt))

section RepairedTrajectoryInvariants
variable {n p : ℕ} {P : RSDFOParams} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {x₀ : EuclideanSpace ℝ (Fin n)} {traj : ℕ → RSDFOState n p}

private lemma IsRSDFOTrajectory.delta_bounds (hP : P.IsAdmissible)
    (htraj : IsRSDFOTrajectory P f x₀ traj) (k : ℕ) : 0 < (traj k).Δ ∧ (traj k).Δ ≤ P.Δmax := by
  induction k with
  | zero => rw [htraj.2.1]; exact ⟨hP.Δ₀_pos, hP.Δ₀_le_Δmax⟩
  | succ k ih =>
    classical
    have hstep := htraj.2.2.2 k
    refine step_delta_pos_and_le_deltaMax hP ih.1 ih.2 hstep.isCauchyStep ?_
    set fl := IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat
    set ρ := rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat
    by_cases hC : IsCriticalityCondition P (traj k).mHat (traj k).Δ fl
    · exact Or.inl (hstep.2.2.2.2.2.2.1 hC).2.1
    · by_cases hF : ‖(traj k).sHat‖ < P.βF * (traj k).Δ
      · exact Or.inr (Or.inl (hstep.2.2.2.2.2.2.2.1 hC hF).2.1)
      · have hs := not_lt.mp hF; have hr := hstep.2.2.2.2.2.2.2.2 hC hs
        by_cases h2 : P.η₂ ≤ ρ
        · exact Or.inr (Or.inr (Or.inl (hr.2.2.1 h2)))
        · by_cases ha : P.η₂ ≤ ρ ∨ (P.η₁ ≤ ρ ∧ fl)
          · exact Or.inr (Or.inr (Or.inr (Or.inl (hr.2.2.2.1
              (ha.elim (fun h ↦ absurd h h2) And.left) (lt_of_not_ge h2)
              (ha.elim (fun h ↦ absurd h h2) And.right)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hs, hr.2.2.2.2.1 ha⟩)))
theorem IsRSDFOTrajectory.delta_pos (hP : P.IsAdmissible)
    (htraj : IsRSDFOTrajectory P f x₀ traj) (k : ℕ) : 0 < (traj k).Δ :=
  (htraj.delta_bounds hP k).1
theorem IsRSDFOTrajectory.delta_le_deltaMax (hP : P.IsAdmissible)
    (htraj : IsRSDFOTrajectory P f x₀ traj) (k : ℕ) : (traj k).Δ ≤ P.Δmax :=
  (htraj.delta_bounds hP k).2
theorem IsRSDFOTrajectory.eval_sub_eval_pos_of_not_crit (hP : P.IsAdmissible)
    (htraj : IsRSDFOTrajectory P f x₀ traj) {k : ℕ}
    (hnotCrit : ¬ IsCriticalityCondition P (traj k).mHat (traj k).Δ
      (IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat)) :
    0 < (traj k).mHat.eval 0 - (traj k).mHat.eval (traj k).sHat :=
  eval_sub_eval_pos_of_not_crit_aux hP (htraj.delta_pos hP k) (htraj.2.2.2 k).isCauchyStep hnotCrit
theorem IsRSDFOTrajectory.f_succ_le (hP : P.IsAdmissible)
    (htraj : IsRSDFOTrajectory P f x₀ traj) (k : ℕ) : f (traj (k + 1)).x ≤ f (traj k).x := by
  classical
  have hstep := htraj.2.2.2 k
  refine step_f_le hP (htraj.delta_pos hP k) hstep.isCauchyStep ?_
  set fl := IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat
  set ρ := rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat
  by_cases hC : IsCriticalityCondition P (traj k).mHat (traj k).Δ fl
  · exact Or.inl (hstep.2.2.2.2.2.2.1 hC).1
  · by_cases hF : ‖(traj k).sHat‖ < P.βF * (traj k).Δ
    · exact Or.inl (hstep.2.2.2.2.2.2.2.1 hC hF).1
    · have hr := hstep.2.2.2.2.2.2.2.2 hC (not_lt.mp hF)
      by_cases ha : P.η₂ ≤ ρ ∨ (P.η₁ ≤ ρ ∧ fl)
      · exact Or.inr ⟨fl, hC, ha.elim (le_trans hP.η₁_le_η₂) And.left, hr.1 ha⟩
      · exact Or.inl (hr.2.1 ha)
theorem IsRSDFOTrajectory.f_le_of_le (hP : P.IsAdmissible)
    (htraj : IsRSDFOTrajectory P f x₀ traj) {j k : ℕ} (hjk : j ≤ k) :
    f (traj k).x ≤ f (traj j).x := f_le_of_succ_le (htraj.f_succ_le hP) hjk
theorem IsRSDFOTrajectory.f_le_init (hP : P.IsAdmissible)
    (htraj : IsRSDFOTrajectory P f x₀ traj) (k : ℕ) : f (traj k).x ≤ f x₀ := by
  simpa [htraj.1] using htraj.f_le_of_le hP (Nat.zero_le k)
theorem IsRSDFOTrajectory.x_mem_extendedLevelSet (hP : P.IsAdmissible)
    (htraj : IsRSDFOTrajectory P f x₀ traj) (k : ℕ) : (traj k).x ∈ extendedLevelSet f x₀ P.Δmax :=
  ⟨(traj k).x, htraj.f_le_init hP k, by simpa using hP.Δmax_pos.le⟩
theorem IsRSDFOTrajectory.closedBall_subset_extendedLevelSet (hP : P.IsAdmissible)
    (htraj : IsRSDFOTrajectory P f x₀ traj) (k : ℕ) :
    Metric.closedBall (traj k).x (traj k).Δ ⊆ extendedLevelSet f x₀ P.Δmax :=
  Papers.arxiv_2102_12016.closedBall_subset_extendedLevelSet
    (htraj.f_le_init hP k) (htraj.delta_le_deltaMax hP k)
theorem IsRSDFOTrajectory.checkModel_zero (htraj : IsRSDFOTrajectory P f x₀ traj) :
    (traj 0).checkModel = false := htraj.2.2.1
theorem IsRSDFOTrajectory.checkModel_succ_false_of_checkModel
    (htraj : IsRSDFOTrajectory P f x₀ traj) {k : ℕ} (hc : (traj k).checkModel = true) :
    (traj (k + 1)).checkModel = false := (htraj.2.2.2 k).checkModel_succ_false_of_checkModel hc
theorem IsRSDFOTrajectory.x_eq_Q_eq_delta_le_of_checkModel_succ (hP : P.IsAdmissible)
    (htraj : IsRSDFOTrajectory P f x₀ traj) {k : ℕ} (hc : (traj (k + 1)).checkModel = true) :
    (traj (k + 1)).x = (traj k).x ∧ (traj (k + 1)).Q = (traj k).Q ∧
      (traj (k + 1)).Δ ≤ (traj k).Δ :=
  ⟨(htraj.2.2.2 k).x_eq_of_checkModel_succ hc, (htraj.2.2.2 k).Q_eq_of_checkModel_succ hc,
   (htraj.2.2.2 k).delta_le_of_checkModel_succ hP hc⟩
theorem IsRSDFOTrajectory.isWellAligned_succ_iff_of_checkModel_succ
    (htraj : IsRSDFOTrajectory P f x₀ traj) {k : ℕ} (hc : (traj (k + 1)).checkModel = true) :
    IsWellAligned P.αQ f (traj (k + 1)).Q (traj (k + 1)).x ↔
      IsWellAligned P.αQ f (traj k).Q (traj k).x := by
  rw [(htraj.2.2.2 k).Q_eq_of_checkModel_succ hc, (htraj.2.2.2 k).x_eq_of_checkModel_succ hc]
end RepairedTrajectoryInvariants

section LiteralTrajectoryInvariants
variable {n p : ℕ} {P : RSDFOParams} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {x₀ : EuclideanSpace ℝ (Fin n)} {traj : ℕ → RSDFOState n p}

private lemma IsLiteralRSDFOTrajectory.delta_bounds (hP : P.IsAdmissible)
    (htraj : IsLiteralRSDFOTrajectory P f x₀ traj) (k : ℕ) :
    0 < (traj k).Δ ∧ (traj k).Δ ≤ P.Δmax := by
  induction k with
  | zero => rw [htraj.2.1]; exact ⟨hP.Δ₀_pos, hP.Δ₀_le_Δmax⟩
  | succ k ih =>
    classical
    have hstep := htraj.2.2.2 k
    refine step_delta_pos_and_le_deltaMax hP ih.1 ih.2 hstep.2.2.2.1 ?_
    set fl := IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat
    set ρ := rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat
    by_cases hC : IsCriticalityCondition P (traj k).mHat (traj k).Δ fl
    · exact Or.inl (hstep.2.2.2.2.2.2.1 hC).2.1
    · by_cases hF : ‖(traj k).sHat‖ < P.βF * (traj k).Δ
      · exact Or.inr (Or.inl (hstep.2.2.2.2.2.2.2.1 hC hF).2.1)
      · have hs := not_lt.mp hF; have hr := hstep.2.2.2.2.2.2.2.2 hC hs
        by_cases h2 : P.η₂ ≤ ρ
        · exact Or.inr (Or.inr (Or.inl (hr.2.2.1 h2)))
        · by_cases h1 : P.η₁ ≤ ρ
          · exact Or.inr (Or.inr (Or.inr (Or.inl (hr.2.2.2.1 h1 (lt_of_not_ge h2)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hs, hr.2.2.2.2.1 (lt_of_not_ge h1)⟩)))
theorem IsLiteralRSDFOTrajectory.delta_pos (hP : P.IsAdmissible)
    (htraj : IsLiteralRSDFOTrajectory P f x₀ traj) (k : ℕ) : 0 < (traj k).Δ :=
  (htraj.delta_bounds hP k).1
theorem IsLiteralRSDFOTrajectory.delta_le_deltaMax (hP : P.IsAdmissible)
    (htraj : IsLiteralRSDFOTrajectory P f x₀ traj) (k : ℕ) : (traj k).Δ ≤ P.Δmax :=
  (htraj.delta_bounds hP k).2
theorem IsLiteralRSDFOTrajectory.f_succ_le (hP : P.IsAdmissible)
    (htraj : IsLiteralRSDFOTrajectory P f x₀ traj) (k : ℕ) : f (traj (k + 1)).x ≤ f (traj k).x := by
  classical
  have hstep := htraj.2.2.2 k
  refine step_f_le hP (htraj.delta_pos hP k) hstep.2.2.2.1 ?_
  set fl := IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat
  set ρ := rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat
  by_cases hC : IsCriticalityCondition P (traj k).mHat (traj k).Δ fl
  · exact Or.inl (hstep.2.2.2.2.2.2.1 hC).1
  · by_cases hF : ‖(traj k).sHat‖ < P.βF * (traj k).Δ
    · exact Or.inl (hstep.2.2.2.2.2.2.2.1 hC hF).1
    · have hr := hstep.2.2.2.2.2.2.2.2 hC (not_lt.mp hF)
      by_cases h1 : P.η₁ ≤ ρ
      · exact Or.inr ⟨fl, hC, h1, hr.1 h1⟩
      · exact Or.inl (hr.2.1 (lt_of_not_ge h1))
theorem IsLiteralRSDFOTrajectory.f_le_of_le (hP : P.IsAdmissible)
    (htraj : IsLiteralRSDFOTrajectory P f x₀ traj) {j k : ℕ} (hjk : j ≤ k) :
    f (traj k).x ≤ f (traj j).x := f_le_of_succ_le (htraj.f_succ_le hP) hjk
theorem IsLiteralRSDFOTrajectory.f_le_init (hP : P.IsAdmissible)
    (htraj : IsLiteralRSDFOTrajectory P f x₀ traj) (k : ℕ) : f (traj k).x ≤ f x₀ := by
  simpa [htraj.1] using htraj.f_le_of_le hP (Nat.zero_le k)
end LiteralTrajectoryInvariants

end
end TrajectoryInvariants

end Papers.arxiv_2102_12016
