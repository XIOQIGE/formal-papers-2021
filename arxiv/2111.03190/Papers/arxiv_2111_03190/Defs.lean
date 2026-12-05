module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Greif, Yunhui He, "A closed-form
   multigrid smoothing factor for an additive Vanka-type smoother applied to the Poisson
   equation", arXiv:2111.03190, https://arxiv.org/abs/2111.03190. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSchwarz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Topology.Order.IntermediateValue

/-!
# Additive Vanka Operators and Local Fourier Analysis Foundations

Core algebraic definitions and local Fourier analysis (LFA) minimax machinery for additive
Vanka-type multigrid smoothers applied to finite-difference discretizations of the Poisson
equation.

## Main declarations

* `Papers.arxiv_2111_03190.vankaOperator`: the matrix additive Vanka preconditioner
  `M = ∑ i, (V i)ᵀ * W i * (A i)⁻¹ * V i` and its bridge
  `Papers.arxiv_2111_03190.vankaOperator_eq_additiveSchwarzPrecondInv` to
  `Matrix.additiveSchwarzPrecondInv`.
* `Papers.arxiv_2111_03190.relaxationErrorOp`: the single-step damped relaxation error operator
  `S = 1 - ω • (M * A_h)`.
* `Papers.arxiv_2111_03190.lfaLowFreq` and `Papers.arxiv_2111_03190.lfaHighFreq`: standard
  coarsening (`H = 2h`) low- and high-frequency Fourier regions `[-π/2, π/2)^d` and
  `[-π/2, 3π/2)^d \ [-π/2, π/2)^d`.
* `Papers.arxiv_2111_03190.lfaSmoothingFactor`,
  `Papers.arxiv_2111_03190.lfaScalarSmoothingFactor`, and
  `Papers.arxiv_2111_03190.lfaOptSmoothingFactor`: LFA smoothing factor `μ(ω)` and optimal
  smoothing factor `μ_opt = ⨅ ω, μ(ω)`.
* `Papers.arxiv_2111_03190.twoGridErrorOp` and `Papers.arxiv_2111_03190.lfaTwoGridFactor`:
  two-grid error-propagation operator `E = S^{ν₂} (I - P A_H⁻¹ R A_h) S^{ν₁}` and LFA two-grid
  convergence factor `ρ`.
* `Papers.arxiv_2111_03190.lfaScalarSmoothingFactor_opt`: exact closed-form minimax optimization
  formula `μ_opt = (b - a) / (b + a)` uniquely attained at `ω_opt = 2 / (a + b)` whenever the
  high-frequency symbol product `σ(θ)` has sharp range `[a, b]` with `0 < a < b`.
* `Papers.arxiv_2111_03190.cos_mem_lfaHighFreq_domain` and
  `Papers.arxiv_2111_03190.exists_mem_lfaHighFreq_cos_eq`: exact cosine-coordinate image
  `[-1, 1]^d \ (0, 1]^d` of `lfaHighFreq d`.

## Source correspondence

`mass_Vanka.tex` (`arXiv:2111.03190`):
* Section 2 (``), eqs. `` and
  ``: `vankaOperator`, `relaxationErrorOp`.
* Section 3 (``), Definition 3.1 (``), eqs.
  `` and `(7)`: `lfaLowFreq`, `lfaHighFreq`,
  `lfaSmoothingFactor`, `lfaScalarSmoothingFactor`, `lfaOptSmoothingFactor`,
  `lfaScalarSmoothingFactor_opt`.
* Section 4 (``), Definition 4.1
  (``), eq. ``:
  `twoGridErrorOp`, `lfaTwoGridFactor`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for the 3D Jacobi scaling note).
-/

@[expose] public section

namespace Papers.arxiv_2111_03190

open scoped BigOperators Matrix

/-! ### 1. Matrix Additive Vanka and Relaxation Operators -/

section VankaOperators

variable {ι n K : Type*} [Fintype ι] [CommRing K]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

/-- The additive Vanka preconditioner `M = ∑ i, (V i)ᵀ * W i * (A i)⁻¹ * V i` built from patch
restriction operators `V i`, patch weight matrices `W i`, and local patch matrices `A i`. -/
noncomputable def vankaOperator (V : ∀ i, Matrix (m i) n K)
    (W : ∀ i, Matrix (m i) (m i) K) (A : ∀ i, Matrix (m i) (m i) K) : Matrix n n K :=
  ∑ i, (V i)ᵀ * W i * (A i)⁻¹ * V i

/-- Definitional expansion of `vankaOperator`. -/
theorem vankaOperator_def (V : ∀ i, Matrix (m i) n K)
    (W : ∀ i, Matrix (m i) (m i) K) (A : ∀ i, Matrix (m i) (m i) K) :
    vankaOperator V W A = ∑ i, (V i)ᵀ * W i * (A i)⁻¹ * V i :=
  rfl

/-- Bridge expressing `vankaOperator` as `Matrix.additiveSchwarzPrecondInv` with weighted local
solvers `fun i ↦ A i * (W i)⁻¹` whenever each weight matrix `W i` is invertible. -/
theorem vankaOperator_eq_additiveSchwarzPrecondInv (V : ∀ i, Matrix (m i) n K)
    {W : ∀ i, Matrix (m i) (m i) K} (A : ∀ i, Matrix (m i) (m i) K)
    (hW : ∀ i, IsUnit (W i).det) :
    vankaOperator V W A =
      Matrix.additiveSchwarzPrecondInv V (fun i ↦ A i * (W i)⁻¹) := by
  rw [vankaOperator_def, Matrix.additiveSchwarzPrecondInv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv]
  · simp only [Matrix.mul_assoc]
  · exact hW i

/-- The single-step damped relaxation error operator `S = 1 - ω • (M * A_h)` with relaxation
parameter `ω`. -/
def relaxationErrorOp [Fintype n] [DecidableEq n]
    (ω : ℝ) (M A_h : Matrix n n ℝ) : Matrix n n ℝ :=
  1 - ω • (M * A_h)

/-- Definitional expansion of `relaxationErrorOp`. -/
theorem relaxationErrorOp_def [Fintype n] [DecidableEq n]
    (ω : ℝ) (M A_h : Matrix n n ℝ) :
    relaxationErrorOp ω M A_h = 1 - ω • (M * A_h) :=
  rfl

/-- The two-grid error-propagation operator `E = S^{ν₂} * (1 - P * A_H⁻¹ * R * A_h) * S^{ν₁}`
for `ν₁` pre-smoothing and `ν₂` post-smoothing steps. -/
noncomputable def twoGridErrorOp {n_c : Type*} [Fintype n] [DecidableEq n]
    [Fintype n_c] [DecidableEq n_c]
    (S A_h : Matrix n n K) (P : Matrix n n_c K) (R : Matrix n_c n K)
    (A_H : Matrix n_c n_c K) (ν₁ ν₂ : ℕ) : Matrix n n K :=
  S ^ ν₂ * (1 - P * A_H⁻¹ * R * A_h) * S ^ ν₁

/-- Definitional expansion of `twoGridErrorOp`. -/
theorem twoGridErrorOp_def {n_c : Type*} [Fintype n] [DecidableEq n]
    [Fintype n_c] [DecidableEq n_c]
    (S A_h : Matrix n n K) (P : Matrix n n_c K) (R : Matrix n_c n K)
    (A_H : Matrix n_c n_c K) (ν₁ ν₂ : ℕ) :
    twoGridErrorOp S A_h P R A_H ν₁ ν₂ = S ^ ν₂ * (1 - P * A_H⁻¹ * R * A_h) * S ^ ν₁ :=
  rfl

end VankaOperators

/-! ### 2. Local Fourier Analysis Frequency Domains and Smoothing Factors -/

section LFA

/-- The low-frequency Fourier domain `T^low = [-π/2, π/2)^d` for standard coarsening `H = 2h`. -/
def lfaLowFreq (d : ℕ) : Set (Fin d → ℝ) :=
  {θ | ∀ i, θ i ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2)}

/-- The high-frequency Fourier domain `T^high = [-π/2, 3π/2)^d \ [-π/2, π/2)^d` for standard
coarsening `H = 2h`. -/
def lfaHighFreq (d : ℕ) : Set (Fin d → ℝ) :=
  {θ | ∀ i, θ i ∈ Set.Ico (-Real.pi / 2) (3 * Real.pi / 2)} \ lfaLowFreq d

/-- Membership characterization for `lfaHighFreq 1`. -/
theorem mem_lfaHighFreq1_iff (θ : Fin 1 → ℝ) :
    θ ∈ lfaHighFreq 1 ↔ Real.pi / 2 ≤ θ 0 ∧ θ 0 < 3 * Real.pi / 2 := by
  simp only [lfaHighFreq, lfaLowFreq, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Ico,
    Fin.forall_fin_one]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hnot⟩
    refine ⟨?_, hhi⟩
    by_contra hlt
    push Not at hlt
    exact hnot ⟨hlo, hlt⟩
  · rintro ⟨hge, hhi⟩
    refine ⟨⟨by linarith [Real.pi_pos], hhi⟩, fun ⟨_, hlt⟩ ↦ by linarith⟩

/-- General LFA smoothing factor `μ(ω) = sup_{θ ∈ T^high} ρ(S̃(θ, ω))` for a symbol spectral-radius
family `ρSymbol : (Fin d → ℝ) → ℝ → ℝ`. -/
noncomputable def lfaSmoothingFactor (d : ℕ) (ρSymbol : (Fin d → ℝ) → ℝ → ℝ) (ω : ℝ) : ℝ :=
  sSup (Set.image (fun θ ↦ ρSymbol θ ω) (lfaHighFreq d))

/-- Scalar-symbol LFA smoothing factor `μ(ω) = sup_{θ ∈ T^high} |1 - ω * σ(θ)|` where
`σ(θ) = M̃(θ) Ã_h(θ)` is the scalar symbol of `M A_h`. -/
noncomputable def lfaScalarSmoothingFactor (d : ℕ) (σ : (Fin d → ℝ) → ℝ) (ω : ℝ) : ℝ :=
  lfaSmoothingFactor d (fun θ ω' ↦ |1 - ω' * σ θ|) ω

/-- Definitional expansion of `lfaScalarSmoothingFactor`. -/
theorem lfaScalarSmoothingFactor_def (d : ℕ) (σ : (Fin d → ℝ) → ℝ) (ω : ℝ) :
    lfaScalarSmoothingFactor d σ ω =
      sSup (Set.image (fun θ ↦ |1 - ω * σ θ|) (lfaHighFreq d)) :=
  rfl

/-- Optimal LFA smoothing factor `μ_opt = inf_{ω ∈ ℝ} μ(ω)`. -/
noncomputable def lfaOptSmoothingFactor (μ : ℝ → ℝ) : ℝ :=
  ⨅ ω : ℝ, μ ω

/-- Definitional expansion of `lfaOptSmoothingFactor`. -/
theorem lfaOptSmoothingFactor_def (μ : ℝ → ℝ) :
    lfaOptSmoothingFactor μ = ⨅ ω : ℝ, μ ω :=
  rfl

/-- LFA two-grid convergence factor `ρ(ω) = sup_{θ ∈ T^low} ρ(Ẽ(θ, ω))`. -/
noncomputable def lfaTwoGridFactor (d : ℕ) (ρTwoGrid : (Fin d → ℝ) → ℝ → ℝ) (ω : ℝ) : ℝ :=
  sSup (Set.image (fun θ ↦ ρTwoGrid θ ω) (lfaLowFreq d))

end LFA

/-! ### 3. Minimax Optimization of `|1 - ω y|` over `[a, b]` -/

section MinimaxOpt

private lemma abs_one_sub_mul_le_max {a b y ω : ℝ} (hay : a ≤ y) (hyb : y ≤ b) :
    |1 - ω * y| ≤ max |1 - ω * a| |1 - ω * b| := by
  rw [abs_le]
  constructor
  · by_cases hω : 0 ≤ ω
    · have h1 : ω * y ≤ ω * b := mul_le_mul_of_nonneg_left hyb hω
      have h2 : -(1 - ω * b) ≤ |1 - ω * b| := neg_le_abs _
      linarith [le_max_right |1 - ω * a| |1 - ω * b|]
    · push Not at hω
      have h1 : ω * y ≤ ω * a := mul_le_mul_of_nonpos_left hay hω.le
      have h2 : -(1 - ω * a) ≤ |1 - ω * a| := neg_le_abs _
      linarith [le_max_left |1 - ω * a| |1 - ω * b|]
  · by_cases hω : 0 ≤ ω
    · have h1 : ω * a ≤ ω * y := mul_le_mul_of_nonneg_left hay hω
      have h2 : 1 - ω * a ≤ |1 - ω * a| := le_abs_self _
      linarith [le_max_left |1 - ω * a| |1 - ω * b|]
    · push Not at hω
      have h1 : ω * b ≤ ω * y := mul_le_mul_of_nonpos_left hyb hω.le
      have h2 : 1 - ω * b ≤ |1 - ω * b| := le_abs_self _
      linarith [le_max_right |1 - ω * a| |1 - ω * b|]

/-- For `0 < a ≤ b`, at `ω_opt = 2 / (a + b)`, the two endpoint magnitudes `|1 - ω_opt * a|` and
`|1 - ω_opt * b|` both equal `(b - a) / (b + a)`. -/
theorem opt_relaxation_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    max |1 - (2 / (a + b)) * a| |1 - (2 / (a + b)) * b| = (b - a) / (b + a) := by
  have hab_pos : 0 < a + b := by linarith
  have h1 : 1 - (2 / (a + b)) * a = (b - a) / (b + a) := by
    rw [div_mul_eq_mul_div, one_sub_div hab_pos.ne']
    congr 1 <;> ring
  have h2 : 1 - (2 / (a + b)) * b = -((b - a) / (b + a)) := by
    rw [div_mul_eq_mul_div, one_sub_div hab_pos.ne', ← neg_div]
    congr 1 <;> ring
  have hnonneg : 0 ≤ (b - a) / (b + a) := div_nonneg (by linarith) (by linarith)
  rw [h1, h2, abs_neg, abs_of_nonneg hnonneg, max_self]

/-- Uniqueness of the optimal relaxation parameter: for `0 < a < b` and `ω ≠ 2 / (a + b)`,
`max |1 - ω * a| |1 - ω * b| > (b - a) / (b + a)`. -/
theorem opt_relaxation_strict_lt {a b ω : ℝ} (ha : 0 < a) (hab : a < b)
    (hω : ω ≠ 2 / (a + b)) :
    (b - a) / (b + a) < max |1 - ω * a| |1 - ω * b| := by
  have hab_pos : 0 < a + b := by linarith
  have hba_pos : 0 < b + a := by linarith
  rcases lt_or_gt_of_ne hω with hlt | hgt
  · have hmul : ω * (a + b) < 2 := (lt_div_iff₀ hab_pos).mp hlt
    have hdiff : (b - a) / (b + a) < 1 - ω * a := by
      rw [div_lt_iff₀ hba_pos]
      nlinarith
    exact lt_of_lt_of_le hdiff (le_trans (le_abs_self _) (le_max_left _ _))
  · have hmul : 2 < ω * (a + b) := (div_lt_iff₀ hab_pos).mp hgt
    have hdiff : (b - a) / (b + a) < -(1 - ω * b) := by
      rw [div_lt_iff₀ hba_pos]
      nlinarith
    exact lt_of_lt_of_le hdiff (le_trans (neg_le_abs _) (le_max_right _ _))

/-- If the high-frequency symbol product `σ(θ)` has exact range `[a, b]` on `lfaHighFreq d`
with `0 < a`, then `lfaScalarSmoothingFactor d σ ω = max |1 - ω * a| |1 - ω * b|`. -/
theorem lfaScalarSmoothingFactor_eq_max {d : ℕ} {σ : (Fin d → ℝ) → ℝ} {a b : ℝ}
    (h_range : ∀ θ ∈ lfaHighFreq d, a ≤ σ θ ∧ σ θ ≤ b)
    (h_min : ∃ θ ∈ lfaHighFreq d, σ θ = a)
    (h_max : ∃ θ ∈ lfaHighFreq d, σ θ = b) (ω : ℝ) :
    lfaScalarSmoothingFactor d σ ω = max |1 - ω * a| |1 - ω * b| := by
  rw [lfaScalarSmoothingFactor_def]
  obtain ⟨θa, hθa, hσa⟩ := h_min
  obtain ⟨θb, hθb, hσb⟩ := h_max
  have hne : (Set.image (fun θ ↦ |1 - ω * σ θ|) (lfaHighFreq d)).Nonempty :=
    ⟨|1 - ω * σ θa|, ⟨θa, hθa, rfl⟩⟩
  have hbdd : BddAbove (Set.image (fun θ ↦ |1 - ω * σ θ|) (lfaHighFreq d)) := by
    refine ⟨max |1 - ω * a| |1 - ω * b|, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    exact abs_one_sub_mul_le_max (h_range θ hθ).1 (h_range θ hθ).2
  apply le_antisymm
  · exact csSup_le hne fun _ ⟨θ, hθ, hEq⟩ ↦
      hEq ▸ abs_one_sub_mul_le_max (h_range θ hθ).1 (h_range θ hθ).2
  · apply max_le
    · exact le_csSup hbdd ⟨θa, hθa, by dsimp only; rw [hσa]⟩
    · exact le_csSup hbdd ⟨θb, hθb, by dsimp only; rw [hσb]⟩

/-- Closed-form optimal smoothing factor theorem: if `σ(θ)` has sharp range `[a, b]` on
`lfaHighFreq d` with `0 < a < b`, then `lfaOptSmoothingFactor (lfaScalarSmoothingFactor d σ)`
equals `(b - a) / (b + a)`, is achieved at `ω_opt = 2 / (a + b)`, and is strictly exceeded at
every other `ω ≠ 2 / (a + b)`. -/
theorem lfaScalarSmoothingFactor_opt {d : ℕ} {σ : (Fin d → ℝ) → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    (h_range : ∀ θ ∈ lfaHighFreq d, a ≤ σ θ ∧ σ θ ≤ b)
    (h_min : ∃ θ ∈ lfaHighFreq d, σ θ = a)
    (h_max : ∃ θ ∈ lfaHighFreq d, σ θ = b) :
    lfaOptSmoothingFactor (lfaScalarSmoothingFactor d σ) = (b - a) / (b + a) ∧
      lfaScalarSmoothingFactor d σ (2 / (a + b)) = (b - a) / (b + a) ∧
      ∀ ω : ℝ, ω ≠ 2 / (a + b) →
        (b - a) / (b + a) < lfaScalarSmoothingFactor d σ ω := by
  have hat : lfaScalarSmoothingFactor d σ (2 / (a + b)) = (b - a) / (b + a) := by
    rw [lfaScalarSmoothingFactor_eq_max h_range h_min h_max, opt_relaxation_eq ha hab.le]
  have huniq : ∀ ω : ℝ, ω ≠ 2 / (a + b) →
      (b - a) / (b + a) < lfaScalarSmoothingFactor d σ ω := by
    intro ω hω
    rw [lfaScalarSmoothingFactor_eq_max h_range h_min h_max]
    exact opt_relaxation_strict_lt ha hab hω
  have hinf : lfaOptSmoothingFactor (lfaScalarSmoothingFactor d σ) = (b - a) / (b + a) := by
    rw [lfaOptSmoothingFactor_def]
    apply le_antisymm
    · rw [← hat]
      exact ciInf_le ⟨(b - a) / (b + a), by
        rintro _ ⟨ω, rfl⟩
        dsimp only
        by_cases hω : ω = 2 / (a + b)
        · rw [hω, hat]
        · exact (huniq ω hω).le⟩ (2 / (a + b))
    · refine le_ciInf fun ω ↦ ?_
      by_cases hω : ω = 2 / (a + b)
      · rw [hω, hat]
      · exact (huniq ω hω).le
  exact ⟨hinf, hat, huniq⟩

end MinimaxOpt

/-! ### 4. Cosine-Coordinate Image of `lfaHighFreq d` -/

section HighFreqCosImage

/-- For `t ∈ [π/2, 3π/2)`, `cos t ∈ [-1, 0]`. -/
theorem cos_mem_Icc_neg_one_zero_of_mem_Ico {t : ℝ}
    (ht1 : Real.pi / 2 ≤ t) (ht2 : t < 3 * Real.pi / 2) :
    Real.cos t ∈ Set.Icc (-1) 0 := by
  refine ⟨Real.neg_one_le_cos t, ?_⟩
  have hsub1 : 0 ≤ t - Real.pi / 2 := by linarith
  have hsub2 : t - Real.pi / 2 ≤ Real.pi := by linarith
  have hcos_eq : Real.cos t = -Real.sin (t - Real.pi / 2) := by
    have h1 : t = (t - Real.pi / 2) + Real.pi / 2 := by ring
    conv_lhs => rw [h1]
    rw [Real.cos_add_pi_div_two]
  rw [hcos_eq, Left.neg_nonpos_iff]
  exact Real.sin_nonneg_of_nonneg_of_le_pi hsub1 hsub2

/-- Every `x ∈ [-1, 0]` is `cos t` for some `t ∈ [π/2, π] ⊆ [π/2, 3π/2)`. -/
theorem exists_mem_Ico_pi_div_two_cos_eq {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 0) :
    ∃ t ∈ Set.Ico (Real.pi / 2) (3 * Real.pi / 2), Real.cos t = x := by
  have hle : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hmem : x ∈ Set.Icc (Real.cos Real.pi) (Real.cos (Real.pi / 2)) := by
    rw [Real.cos_pi, Real.cos_pi_div_two]
    exact hx
  obtain ⟨t, ht_icc, ht_cos⟩ :=
    intermediate_value_Icc' hle Real.continuous_cos.continuousOn hmem
  exact ⟨t, ⟨ht_icc.1, by linarith [ht_icc.2, Real.pi_pos]⟩, ht_cos⟩

/-- Every `x ∈ [-1, 1]` is `cos t` for some `t ∈ [-π/2, 3π/2)`. -/
theorem exists_mem_Ico_full_cos_eq {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ t ∈ Set.Ico (-Real.pi / 2) (3 * Real.pi / 2), Real.cos t = x := by
  by_cases hx0 : x ≤ 0
  · obtain ⟨t, ht, hcos⟩ := exists_mem_Ico_pi_div_two_cos_eq ⟨hx.1, hx0⟩
    exact ⟨t, ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩, hcos⟩
  · push Not at hx0
    have hle : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have hmem : x ∈ Set.Icc (Real.cos (Real.pi / 2)) (Real.cos 0) := by
      rw [Real.cos_pi_div_two, Real.cos_zero]
      exact ⟨hx0.le, hx.2⟩
    obtain ⟨t, ht_icc, ht_cos⟩ :=
      intermediate_value_Icc' hle Real.continuous_cos.continuousOn hmem
    exact ⟨t, ⟨by linarith [ht_icc.1, Real.pi_pos], by linarith [ht_icc.2, Real.pi_pos]⟩, ht_cos⟩

/-- Every `θ ∈ lfaHighFreq d` maps under `i ↦ cos (θ i)` into `[-1, 1]^d \ (0, 1]^d`. -/
theorem cos_mem_lfaHighFreq_domain {d : ℕ} {θ : Fin d → ℝ} (hθ : θ ∈ lfaHighFreq d) :
    (∀ i, Real.cos (θ i) ∈ Set.Icc (-1) 1) ∧ ¬(∀ i, 0 < Real.cos (θ i)) := by
  refine ⟨fun i ↦ ⟨Real.neg_one_le_cos (θ i), Real.cos_le_one (θ i)⟩, ?_⟩
  intro hpos
  simp only [lfaHighFreq, lfaLowFreq, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Ico] at hθ
  apply hθ.2
  intro i
  refine ⟨(hθ.1 i).1, ?_⟩
  by_contra hge
  push Not at hge
  have hle0 := (cos_mem_Icc_neg_one_zero_of_mem_Ico hge (hθ.1 i).2).2
  linarith [hpos i]

/-- Conversely, every `x ∈ [-1, 1]^d \ (0, 1]^d` is realized as `i ↦ cos (θ i)` for some
`θ ∈ lfaHighFreq d`. -/
theorem exists_mem_lfaHighFreq_cos_eq {d : ℕ} {x : Fin d → ℝ}
    (hx_box : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1)
    (hx_not_pos : ¬(∀ i, 0 < x i)) :
    ∃ θ ∈ lfaHighFreq d, ∀ i, Real.cos (θ i) = x i := by
  classical
  push Not at hx_not_pos
  obtain ⟨i₀, hi₀⟩ := hx_not_pos
  obtain ⟨t₀, ht₀, hcos₀⟩ := exists_mem_Ico_pi_div_two_cos_eq ⟨(hx_box i₀).1, hi₀⟩
  have hother : ∀ i : Fin d, ∃ t ∈ Set.Ico (-Real.pi / 2) (3 * Real.pi / 2), Real.cos t = x i :=
    fun i ↦ exists_mem_Ico_full_cos_eq (hx_box i)
  let θ : Fin d → ℝ := fun i ↦ if i = i₀ then t₀ else (hother i).choose
  refine ⟨θ, ?_, ?_⟩
  · simp only [lfaHighFreq, lfaLowFreq, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Ico]
    refine ⟨fun i ↦ ?_, fun hlow ↦ ?_⟩
    · dsimp only [θ]
      split_ifs with hi
      · exact ⟨by linarith [ht₀.1, Real.pi_pos], ht₀.2⟩
      · exact (hother i).choose_spec.1
    · have h0 := (hlow i₀).2
      simp only [θ, ↓reduceIte] at h0
      linarith [ht₀.1]
  · intro i
    dsimp only [θ]
    split_ifs with hi
    · subst hi; exact hcos₀
    · exact (hother i).choose_spec.2

end HighFreqCosImage

end Papers.arxiv_2111_03190
