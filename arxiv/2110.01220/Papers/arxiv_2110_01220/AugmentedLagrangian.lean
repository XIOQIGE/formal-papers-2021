module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liping Pang, Menglong Xue, Na Xu, "A New
   Sequential Optimality Condition of Cardinality-Constrained Optimization Problems and
   Application", arXiv:2110.01220, https://arxiv.org/abs/2110.01220. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01220.Preliminaries
public import Papers.arxiv_2110_01220.Semialgebraic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Safeguarded Augmented Lagrangian Method: Penalty Calculus, Level Boundedness, and KL Bounds

Section 5 augmented Lagrangian infrastructure, joint gradient calculus, semialgebraic penalty
closure, level boundedness, and Safeguarded Augmented Lagrangian Method (SALM) sequence and KL
estimates for cardinality-constrained programs on `EuclideanSpace ℝ (Fin n)` (`arXiv:2110.01220v1`).

## Main declarations

- Multipliers & safeguard boxes: `AugmentedMultipliers`, `AugmentedMultipliers.IsNonneg`,
  `SafeguardBounds`, `SafeguardBounds.IsAdmissible`, `AugmentedMultipliers.MemSafeguardBox`.
- Augmented Lagrangian & joint calculus: `augPenalty`, `augLagrangian`, `pureRelaxPenalty`,
  `pureRelaxPenalty_eq_zero_iff`, `contDiff_augPenalty`, `contDiff_augLagrangian`,
  `contDiff_pureRelaxPenalty`, `salmNextMultipliers`, `gradient_rho_mul_augPenalty`,
  `gradient_augLagrangian`, `gradient_rho_mul_pureRelaxPenalty`, `smul_gradient_pureRelaxPenalty`.
- Semialgebraic closure & level boundedness: `HasSemialgebraicConstraints`,
  `isSemialgebraicJointFun_augPenalty`, `isSemialgebraicJointFun_pureRelaxPenalty`, `auxYPenalty`,
  `isLevelBounded_auxYPenalty`, `isLevelBounded_augLagrangian`.
- SALM traces & convergence sublemmas: `salmU`, `salmV`, `salmR`, `salmStepResidual`, `SALMTrace`,
  `approxMult`, `IsSALMRun`, `IsAccumulationPoint`, `rho_pos`, `monotone_rho`,
  `eventually_rho_eq_or_tendsto_atTop`, `tendsto_salmStepResidual_zero_of_eventually_rho_eq`,
  `tendsto_primalGradResidual_zero`, `eventually_approxMult_lam_eq_zero`,
  `exists_bound_rho_mul_norm_grad_pureRelaxPenalty`, `tendsto_rho_mul_sq_hadamard_zero_of_kl`.

## Source correspondence

Anchored to `arXiv:2110.01220v1`, Section 5 (lines 448–578, 636–640, and 681–741):
- Lines 449–456 (`\eqref{aug_funtion}`) & 553: `AugmentedMultipliers`, `augPenalty`,
  `augLagrangian`, `augPenalty_eq_sub_div`.
- Lines 458–498 (``, `\eqref{AL_sub_pro}`–`\eqref{rho_bound}`): `SafeguardBounds`,
  `MemSafeguardBox`, `salmNextMultipliers`, `salmU`, `salmV`, `salmR`, `salmStepResidual`,
  `SALMTrace`, `approxMult`, `IsSALMRun`, `IsAccumulationPoint`.
- Lines 548–575 (``, ``, ``):
  `HasSemialgebraicConstraints`, `isSemialgebraicJointFun_augPenalty`,
  `isSemialgebraicJointFun_pureRelaxPenalty`, `auxYPenalty`, `isLevelBounded_auxYPenalty`,
  `isLevelBounded_augLagrangian`.
- Lines 636–640 & 681–741 (`\eqref{b-lam-satis}`, `\eqref{semi1}`, `\eqref{semi2}`):
  `pureRelaxPenalty`, `gradient_augLagrangian`, `eventually_rho_eq_or_tendsto_atTop`,
  `tendsto_salmStepResidual_zero_of_eventually_rho_eq`, `tendsto_primalGradResidual_zero`,
  `eventually_approxMult_lam_eq_zero`, `exists_bound_rho_mul_norm_grad_pureRelaxPenalty`,
  `tendsto_rho_mul_sq_hadamard_zero_of_kl`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff
namespace Papers.arxiv_2110_01220

open Optimization

/-! ### 1. Augmented Multipliers and Safeguard Boxes -/
/-- Multiplier tuple $\Lambda = (\lambda, \mu, \gamma, \delta, \eta)$ for the augmented
Lagrangian of the continuous relaxation of a cardinality-constrained program. -/
@[ext] structure AugmentedMultipliers (n m p : ℕ) where
  /-- Inequality constraint multiplier vector $\lambda \in \mathbb{R}^m$. -/
  lam : EuclideanSpace ℝ (Fin m)
  /-- Equality constraint multiplier vector $\mu \in \mathbb{R}^p$. -/
  mu : EuclideanSpace ℝ (Fin p)
  /-- Hadamard complementarity multiplier vector $\gamma \in \mathbb{R}^n$. -/
  gam : EuclideanSpace ℝ (Fin n)
  /-- Relaxed cardinality inequality multiplier $\delta \in \mathbb{R}$. -/
  delta : ℝ
  /-- Upper box multiplier vector $\eta \in \mathbb{R}^n$ for $y - e \le 0$. -/
  eta : EuclideanSpace ℝ (Fin n)
/-- Safeguard box endpoints $(\lambda_{\max}, \mu_{\min}, \mu_{\max}, \gamma_{\min},
\gamma_{\max}, \delta_{\max}, \eta_{\max})$ governing the safeguarded multipliers in SALM. -/
@[ext] structure SafeguardBounds where
  /-- Upper bound $\lambda_{\max}$ on safeguarded inequality multipliers. -/
  lamMax : ℝ
  /-- Lower bound $\mu_{\min}$ on safeguarded equality multipliers. -/
  muMin : ℝ
  /-- Upper bound $\mu_{\max}$ on safeguarded equality multipliers. -/
  muMax : ℝ
  /-- Lower bound $\gamma_{\min}$ on safeguarded complementarity multipliers. -/
  gamMin : ℝ
  /-- Upper bound $\gamma_{\max}$ on safeguarded complementarity multipliers. -/
  gamMax : ℝ
  /-- Upper bound $\delta_{\max}$ on the safeguarded cardinality-slack multiplier. -/
  deltaMax : ℝ
  /-- Upper bound $\eta_{\max}$ on safeguarded upper-box multipliers. -/
  etaMax : ℝ
/-- Admissibility conditions $\lambda_{\max} > 0$, $\mu_{\min} < \mu_{\max}$, $\gamma_{\min} <
\gamma_{\max}$, $\delta_{\max} > 0$, and $\eta_{\max} > 0$ on `SafeguardBounds`. -/
def SafeguardBounds.IsAdmissible (B : SafeguardBounds) : Prop :=
  0 < B.lamMax ∧ B.muMin < B.muMax ∧ B.gamMin < B.gamMax ∧ 0 < B.deltaMax ∧ 0 < B.etaMax
theorem SafeguardBounds.isAdmissible_def (B : SafeguardBounds) :
    B.IsAdmissible = (0 < B.lamMax ∧ B.muMin < B.muMax ∧ B.gamMin < B.gamMax ∧
      0 < B.deltaMax ∧ 0 < B.etaMax) := rfl
@[simp, grind =] theorem SafeguardBounds.isAdmissible_iff {B : SafeguardBounds} :
    B.IsAdmissible ↔ 0 < B.lamMax ∧ B.muMin < B.muMax ∧ B.gamMin < B.gamMax ∧
      0 < B.deltaMax ∧ 0 < B.etaMax := Iff.rfl
namespace AugmentedMultipliers
section Basic
variable {n m p : ℕ}
/-- Zero multiplier tuple `(0, 0, 0, 0, 0)`. -/
instance instZero : Zero (AugmentedMultipliers n m p) where zero := ⟨0, 0, 0, 0, 0⟩
@[simp, grind =] theorem zero_lam : (0 : AugmentedMultipliers n m p).lam = 0 := rfl
@[simp, grind =] theorem zero_mu : (0 : AugmentedMultipliers n m p).mu = 0 := rfl
@[simp, grind =] theorem zero_gam : (0 : AugmentedMultipliers n m p).gam = 0 := rfl
@[simp, grind =] theorem zero_delta : (0 : AugmentedMultipliers n m p).delta = 0 := rfl
@[simp, grind =] theorem zero_eta : (0 : AugmentedMultipliers n m p).eta = 0 := rfl
/-- Nonnegativity $\lambda \ge 0$, $\delta \ge 0$, and $\eta \ge 0$ of inequality multipliers. -/
def IsNonneg (Λ : AugmentedMultipliers n m p) : Prop :=
  (∀ i, 0 ≤ Λ.lam i) ∧ 0 ≤ Λ.delta ∧ (∀ l, 0 ≤ Λ.eta l)
theorem isNonneg_def (Λ : AugmentedMultipliers n m p) :
    Λ.IsNonneg = ((∀ i, 0 ≤ Λ.lam i) ∧ 0 ≤ Λ.delta ∧ (∀ l, 0 ≤ Λ.eta l)) := rfl
@[simp, grind =] theorem isNonneg_iff {Λ : AugmentedMultipliers n m p} :
    Λ.IsNonneg ↔ (∀ i, 0 ≤ Λ.lam i) ∧ 0 ≤ Λ.delta ∧ (∀ l, 0 ≤ Λ.eta l) := Iff.rfl
/-- The zero multiplier tuple satisfies `IsNonneg`. -/
theorem isNonneg_zero : (0 : AugmentedMultipliers n m p).IsNonneg :=
  ⟨fun _ ↦ le_rfl, le_rfl, fun _ ↦ le_rfl⟩
/-- Safeguard box membership $\bar{\lambda} \in [0, \lambda_{\max}]^m$, $\bar{\mu} \in
[\mu_{\min}, \mu_{\max}]^p$, $\bar{\gamma} \in [\gamma_{\min}, \gamma_{\max}]^n$, $\bar{\delta}
\in [0, \delta_{\max}]$, and $\bar{\eta} \in [0, \eta_{\max}]^n$. -/
def MemSafeguardBox (Λ : AugmentedMultipliers n m p) (B : SafeguardBounds) : Prop :=
  (∀ i, Λ.lam i ∈ Set.Icc 0 B.lamMax) ∧ (∀ j, Λ.mu j ∈ Set.Icc B.muMin B.muMax) ∧
    (∀ l, Λ.gam l ∈ Set.Icc B.gamMin B.gamMax) ∧ Λ.delta ∈ Set.Icc 0 B.deltaMax ∧
    (∀ l, Λ.eta l ∈ Set.Icc 0 B.etaMax)
theorem memSafeguardBox_def (Λ : AugmentedMultipliers n m p) (B : SafeguardBounds) :
    Λ.MemSafeguardBox B = ((∀ i, Λ.lam i ∈ Set.Icc 0 B.lamMax) ∧
      (∀ j, Λ.mu j ∈ Set.Icc B.muMin B.muMax) ∧ (∀ l, Λ.gam l ∈ Set.Icc B.gamMin B.gamMax) ∧
      Λ.delta ∈ Set.Icc 0 B.deltaMax ∧ (∀ l, Λ.eta l ∈ Set.Icc 0 B.etaMax)) := rfl
@[simp, grind =] theorem memSafeguardBox_iff {Λ : AugmentedMultipliers n m p}
    {B : SafeguardBounds} : Λ.MemSafeguardBox B ↔ (∀ i, Λ.lam i ∈ Set.Icc 0 B.lamMax) ∧
      (∀ j, Λ.mu j ∈ Set.Icc B.muMin B.muMax) ∧ (∀ l, Λ.gam l ∈ Set.Icc B.gamMin B.gamMax) ∧
      Λ.delta ∈ Set.Icc 0 B.deltaMax ∧ (∀ l, Λ.eta l ∈ Set.Icc 0 B.etaMax) := Iff.rfl
/-- Every multiplier tuple inside a safeguard box satisfies `IsNonneg`. -/
theorem MemSafeguardBox.isNonneg {Λ : AugmentedMultipliers n m p} {B : SafeguardBounds}
    (h : Λ.MemSafeguardBox B) : Λ.IsNonneg :=
  ⟨fun i ↦ (h.1 i).1, h.2.2.2.1.1, fun l ↦ (h.2.2.2.2 l).1⟩
private lemma norm_le_sqrt_mul_of_abs_le {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hM : 0 ≤ M) (hv : ∀ i, |v i| ≤ M) : ‖v‖ ≤ Real.sqrt d * M := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hM)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  exact (Finset.sum_le_sum fun i _ ↦ by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv i) 2).trans_eq (by simp)
/-- Componentwise absolute bound on `Λ.lam` from `MemSafeguardBox`. -/
theorem MemSafeguardBox.abs_lam_le {Λ : AugmentedMultipliers n m p} {B : SafeguardBounds}
    (h : Λ.MemSafeguardBox B) (i : Fin m) : |Λ.lam i| ≤ max B.lamMax 0 := by
  rw [abs_of_nonneg (h.1 i).1]; exact (h.1 i).2.trans (le_max_left _ _)
/-- Componentwise absolute bound on `Λ.mu` from `MemSafeguardBox`. -/
theorem MemSafeguardBox.abs_mu_le {Λ : AugmentedMultipliers n m p} {B : SafeguardBounds}
    (h : Λ.MemSafeguardBox B) (j : Fin p) : |Λ.mu j| ≤ max |B.muMin| |B.muMax| :=
  abs_le.2 ⟨by linarith [(h.2.1 j).1, le_abs_self (-B.muMin), abs_neg B.muMin,
      le_max_left |B.muMin| |B.muMax|],
    (h.2.1 j).2.trans ((le_abs_self B.muMax).trans (le_max_right _ _))⟩
/-- Componentwise absolute bound on `Λ.gam` from `MemSafeguardBox`. -/
theorem MemSafeguardBox.abs_gam_le {Λ : AugmentedMultipliers n m p} {B : SafeguardBounds}
    (h : Λ.MemSafeguardBox B) (l : Fin n) : |Λ.gam l| ≤ max |B.gamMin| |B.gamMax| :=
  abs_le.2 ⟨by linarith [(h.2.2.1 l).1, le_abs_self (-B.gamMin), abs_neg B.gamMin,
      le_max_left |B.gamMin| |B.gamMax|],
    (h.2.2.1 l).2.trans ((le_abs_self B.gamMax).trans (le_max_right _ _))⟩
/-- Scalar absolute bound on `Λ.delta` from `MemSafeguardBox`. -/
theorem MemSafeguardBox.abs_delta_le {Λ : AugmentedMultipliers n m p} {B : SafeguardBounds}
    (h : Λ.MemSafeguardBox B) : |Λ.delta| ≤ max B.deltaMax 0 := by
  rw [abs_of_nonneg h.2.2.2.1.1]; exact h.2.2.2.1.2.trans (le_max_left _ _)
/-- Componentwise absolute bound on `Λ.eta` from `MemSafeguardBox`. -/
theorem MemSafeguardBox.abs_eta_le {Λ : AugmentedMultipliers n m p} {B : SafeguardBounds}
    (h : Λ.MemSafeguardBox B) (l : Fin n) : |Λ.eta l| ≤ max B.etaMax 0 := by
  rw [abs_of_nonneg (h.2.2.2.2 l).1]; exact (h.2.2.2.2 l).2.trans (le_max_left _ _)
/-- Euclidean norm bound on `Λ.gam` from `MemSafeguardBox`. -/
theorem MemSafeguardBox.norm_gam_le {Λ : AugmentedMultipliers n m p} {B : SafeguardBounds}
    (h : Λ.MemSafeguardBox B) : ‖Λ.gam‖ ≤ Real.sqrt n * max |B.gamMin| |B.gamMax| :=
  norm_le_sqrt_mul_of_abs_le (le_trans (abs_nonneg _) (le_max_left _ _)) h.abs_gam_le
/-- Euclidean norm bound on `Λ.eta` from `MemSafeguardBox`. -/
theorem MemSafeguardBox.norm_eta_le {Λ : AugmentedMultipliers n m p} {B : SafeguardBounds}
    (h : Λ.MemSafeguardBox B) : ‖Λ.eta‖ ≤ Real.sqrt n * max B.etaMax 0 :=
  norm_le_sqrt_mul_of_abs_le (le_max_right _ _) h.abs_eta_le
end Basic
end AugmentedMultipliers

/-! ### 2. Augmented Penalty, Augmented Lagrangian, and Exact Joint Gradients -/
section PrivateJointCalculusHelpers
variable {n : ℕ}
private abbrev JointSpace (n : ℕ) := WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
private def fstCLM (n : ℕ) : JointSpace n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap
private def sndCLM (n : ℕ) : JointSpace n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap
private lemma fstCLM_apply (z : JointSpace n) : fstCLM n z = z.ofLp.1 := rfl
private lemma sndCLM_apply (z : JointSpace n) : sndCLM n z = z.ofLp.2 := rfl
private lemma sum_smul_toLp_joint {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (u v : ι → EuclideanSpace ℝ (Fin n)) : ∑ i ∈ s, c i • WithLp.toLp 2 (u i, v i) =
      WithLp.toLp 2 (∑ i ∈ s, c i • u i, ∑ i ∈ s, c i • v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp_rw [Finset.sum_insert ha, ih]; rfl
private lemma sum_smul_basisVec_apply (c : Fin n → ℝ) (k : Fin n) :
    (∑ l : Fin n, c l • basisVec l) k = c k := by
  have h0 : (∑ l : Fin n, c l • basisVec l) k = ∑ l : Fin n, c l * basisVec l k := by
    simp [Finset.sum_apply]
  rw [h0]; simp [basisVec_apply, Finset.sum_ite_eq]
private lemma smul_add5_toLp_joint (ρ : ℝ) (a₁ a₂ a₃ b₃ b₄ b₅ : EuclideanSpace ℝ (Fin n)) :
    ρ • (WithLp.toLp 2 (a₁, (0 : EuclideanSpace ℝ (Fin n))) + WithLp.toLp 2 (a₂, 0) +
      WithLp.toLp 2 (a₃, b₃) + WithLp.toLp 2 (0, b₄) + WithLp.toLp 2 (0, b₅)) =
      WithLp.toLp 2 (ρ • a₁ + ρ • a₂ + ρ • a₃, ρ • b₃ + ρ • b₄ + ρ • b₅) := by
  apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_ <;> ext k <;> simp
private lemma hasGradientAt_add_const {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {g : H → ℝ} {g' x : H} (hg : HasGradientAt g g' x) (c : ℝ) :
    HasGradientAt (fun w ↦ g w + c) g' x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢; exact hg.add_const c
private lemma hasGradientAt_sub_const {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {g : H → ℝ} {g' x : H} (hg : HasGradientAt g g' x) (c : ℝ) :
    HasGradientAt (fun w ↦ g w - c) g' x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢; exact hg.sub_const c
private lemma congr_hasGradientAt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {f' g' x : H} (hf : HasGradientAt f f' x) (h : f' = g') :
    HasGradientAt f g' x := h ▸ hf
private lemma hasGradientAt_add_joint {f g : JointSpace n → ℝ} {f' g' z : JointSpace n}
    (hf : HasGradientAt f f' z) (hg : HasGradientAt g g' z) :
    HasGradientAt (fun w ↦ f w + g w) (f' + g') z := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢; rw [map_add]; exact hf.add hg
private lemma hasGradientAt_const_mul_joint (c : ℝ) {f : JointSpace n → ℝ} {f' z : JointSpace n}
    (hf : HasGradientAt f f' z) : HasGradientAt (fun w ↦ c * f w) (c • f') z := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢; rw [map_smul]; exact hf.const_mul c
private lemma hasGradientAt_sum_joint {ι : Type*} (s : Finset ι) {f : ι → JointSpace n → ℝ}
    {f' : ι → JointSpace n} {z : JointSpace n} (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) z) :
    HasGradientAt (fun w ↦ ∑ i ∈ s, f i w) (∑ i ∈ s, f' i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [hasGradientAt_iff_hasFDerivAt]; simpa using hasFDerivAt_const (0 : ℝ) z
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact hasGradientAt_add_joint (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma hasGradientAt_comp_fst {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {g' x y : EuclideanSpace ℝ (Fin n)} (hg : HasGradientAt g g' x) :
    HasGradientAt (fun z : JointSpace n ↦ g z.ofLp.1) (WithLp.toLp 2 (g', 0))
      (WithLp.toLp 2 (x, y)) := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
  refine (hg.comp (WithLp.toLp 2 (x, y)) (fstCLM n).hasFDerivAt).congr_fderiv ?_
  ext v; simp [fstCLM_apply, WithLp.prod_inner_apply]
private lemma hasGradientAt_comp_snd {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {g' x y : EuclideanSpace ℝ (Fin n)} (hg : HasGradientAt g g' y) :
    HasGradientAt (fun z : JointSpace n ↦ g z.ofLp.2) (WithLp.toLp 2 (0, g'))
      (WithLp.toLp 2 (x, y)) := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
  refine (hg.comp (WithLp.toLp 2 (x, y)) (sndCLM n).hasFDerivAt).congr_fderiv ?_
  ext v; simp [sndCLM_apply, WithLp.prod_inner_apply]
private lemma hasGradientAt_hadamard_coord (l : Fin n) (x y : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    HasGradientAt (fun z : JointSpace n ↦ z.ofLp.1 l * z.ofLp.2 l + c)
      (WithLp.toLp 2 (y l • basisVec l, x l • basisVec l)) (WithLp.toLp 2 (x, y)) := by
  have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) l).comp (fstCLM n)).hasFDerivAt
    (x := WithLp.toLp 2 (x, y))
  have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) l).comp (sndCLM n)).hasFDerivAt
    (x := WithLp.toLp 2 (x, y))
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((h1.mul h2).add_const c).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, fstCLM_apply, sndCLM_apply,
    PiLp.proj_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply,
    inner_smul_left, inner_basisVec_left, starRingEnd_apply, star_trivial]; ring
private lemma hasGradientAt_sparsity_linear (κ : ℤ) (c : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z : JointSpace n ↦ (n : ℝ) - (κ : ℝ) - ⟪onesVec n, z.ofLp.2⟫_ℝ + c)
      (WithLp.toLp 2 (0, -onesVec n)) (WithLp.toLp 2 (x, y)) := by
  have hlin : HasGradientAt (fun w : EuclideanSpace ℝ (Fin n) ↦
      (n : ℝ) - (κ : ℝ) - ⟪onesVec n, w⟫_ℝ + c) (-onesVec n) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((hasFDerivAt_const ((n : ℝ) - (κ : ℝ)) y).sub
      (innerSL ℝ (onesVec n)).hasFDerivAt).add_const c).congr_fderiv ?_
    ext v; simp
  simpa using hasGradientAt_comp_snd (x := x) hlin
private lemma norm_hadamardProd_le (u v : EuclideanSpace ℝ (Fin n)) :
    ‖hadamardProd u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin n, (u i * v i) ^ 2 = ∑ i : Fin n, u i ^ 2 * v i ^ 2 := by simp_rw [mul_pow]
    _ ≤ ∑ i : Fin n, u i ^ 2 * ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs, sq_abs] using
            pow_le_pow_left₀ (abs_nonneg (v i)) (PiLp.norm_apply_le v i) 2) (sq_nonneg _)
    _ = (∑ i : Fin n, u i ^ 2) * ‖v‖ ^ 2 := (Finset.sum_mul _ _ _).symm
private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
end PrivateJointCalculusHelpers
namespace CardinalityProgram
section PenaltyAndGradient
variable {n m p : ℕ}
/-- Shifted quadratic penalty part $p(x, y, \Lambda, \rho)$ of the augmented Lagrangian of `P`. -/
noncomputable def augPenalty (P : CardinalityProgram n m p) (x y : EuclideanSpace ℝ (Fin n))
    (Λ : AugmentedMultipliers n m p) (ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (‖vecPosPart (P.ineqVec x + (1 / ρ) • Λ.lam)‖ ^ 2 +
    ‖P.eqVec x + (1 / ρ) • Λ.mu‖ ^ 2 + ‖hadamardProd x y + (1 / ρ) • Λ.gam‖ ^ 2 +
    max ((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ + Λ.delta / ρ) 0 ^ 2 +
    ‖vecPosPart (y - onesVec n + (1 / ρ) • Λ.eta)‖ ^ 2)
theorem augPenalty_def (P : CardinalityProgram n m p) (x y : EuclideanSpace ℝ (Fin n))
    (Λ : AugmentedMultipliers n m p) (ρ : ℝ) :
    P.augPenalty x y Λ ρ = (1 / 2 : ℝ) * (‖vecPosPart (P.ineqVec x + (1 / ρ) • Λ.lam)‖ ^ 2 +
      ‖P.eqVec x + (1 / ρ) • Λ.mu‖ ^ 2 + ‖hadamardProd x y + (1 / ρ) • Λ.gam‖ ^ 2 +
      max ((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ + Λ.delta / ρ) 0 ^ 2 +
      ‖vecPosPart (y - onesVec n + (1 / ρ) • Λ.eta)‖ ^ 2) := rfl
/-- Augmented Lagrangian $\mathscr{L}(x, y, \Lambda, \rho) = f(x) + \rho \, p(x, y, \Lambda,
\rho)$ for the continuous relaxation of `P`. -/
noncomputable def augLagrangian (P : CardinalityProgram n m p) (x y : EuclideanSpace ℝ (Fin n))
    (Λ : AugmentedMultipliers n m p) (ρ : ℝ) : ℝ := P.obj x + ρ * P.augPenalty x y Λ ρ
theorem augLagrangian_def (P : CardinalityProgram n m p) (x y : EuclideanSpace ℝ (Fin n))
    (Λ : AugmentedMultipliers n m p) (ρ : ℝ) :
    P.augLagrangian x y Λ ρ = P.obj x + ρ * P.augPenalty x y Λ ρ := rfl
/-- Unshifted relaxation penalty $\bar{p}(x, y) = p(x, y, 0, \rho)$. -/
noncomputable def pureRelaxPenalty (P : CardinalityProgram n m p)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * (‖vecPosPart (P.ineqVec x)‖ ^ 2 + ‖P.eqVec x‖ ^ 2 + ‖hadamardProd x y‖ ^ 2 +
    max ((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ) 0 ^ 2 +
    ‖vecPosPart (y - onesVec n)‖ ^ 2)
theorem pureRelaxPenalty_def (P : CardinalityProgram n m p) (x y : EuclideanSpace ℝ (Fin n)) :
    P.pureRelaxPenalty x y =
      (1 / 2 : ℝ) * (‖vecPosPart (P.ineqVec x)‖ ^ 2 + ‖P.eqVec x‖ ^ 2 + ‖hadamardProd x y‖ ^ 2 +
        max ((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ) 0 ^ 2 +
        ‖vecPosPart (y - onesVec n)‖ ^ 2) := rfl
/-- `P.augPenalty x y Λ ρ` is always nonnegative. -/
theorem augPenalty_nonneg (P : CardinalityProgram n m p) (x y : EuclideanSpace ℝ (Fin n))
    (Λ : AugmentedMultipliers n m p) (ρ : ℝ) : 0 ≤ P.augPenalty x y Λ ρ := by
  rw [augPenalty_def]; positivity
/-- `P.pureRelaxPenalty x y` is always nonnegative. -/
theorem pureRelaxPenalty_nonneg (P : CardinalityProgram n m p) (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ P.pureRelaxPenalty x y := by rw [pureRelaxPenalty_def]; positivity
@[simp, grind =] theorem augPenalty_zero (P : CardinalityProgram n m p)
    (x y : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    P.augPenalty x y 0 ρ = P.pureRelaxPenalty x y := by simp [augPenalty_def, pureRelaxPenalty_def]
/-- For `ρ ≠ 0`, `p(x, y, Λ, ρ) = (ℒ(x, y, Λ, ρ) - f(x)) / ρ`. -/
theorem augPenalty_eq_sub_div (P : CardinalityProgram n m p) (x y : EuclideanSpace ℝ (Fin n))
    (Λ : AugmentedMultipliers n m p) {ρ : ℝ} (hρ : ρ ≠ 0) :
    (P.augLagrangian x y Λ ρ - P.obj x) / ρ = P.augPenalty x y Λ ρ := by
  rw [augLagrangian_def, add_sub_cancel_left, mul_div_cancel_left₀ _ hρ]
/-- Lower bound `(1 / 2) * ‖hadamardProd x y‖ ^ 2 ≤ P.pureRelaxPenalty x y`. -/
theorem half_sq_norm_hadamardProd_le_pureRelaxPenalty (P : CardinalityProgram n m p)
    (x y : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) * ‖hadamardProd x y‖ ^ 2 ≤ P.pureRelaxPenalty x y := by
  rw [pureRelaxPenalty_def]; linarith [sq_nonneg ‖vecPosPart (P.ineqVec x)‖, sq_nonneg ‖P.eqVec x‖,
    sq_nonneg (max ((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ) 0),
    sq_nonneg ‖vecPosPart (y - onesVec n)‖]
/-- `P.pureRelaxPenalty x y = 0` holds iff `(x, y)` is feasible for the continuous relaxation. -/
theorem pureRelaxPenalty_eq_zero_iff (P : CardinalityProgram n m p)
    {x y : EuclideanSpace ℝ (Fin n)} : P.pureRelaxPenalty x y = 0 ↔ P.IsRelaxFeasible x y := by
  rw [pureRelaxPenalty_def, isRelaxFeasible_iff]
  refine ⟨fun h0 ↦ ?_, fun ⟨hg, hh, hxy, hsp, hy⟩ ↦ ?_⟩
  · have hn1 := sq_nonneg ‖vecPosPart (P.ineqVec x)‖; have hn2 := sq_nonneg ‖P.eqVec x‖
    have hn3 := sq_nonneg ‖hadamardProd x y‖
    have hn4 := sq_nonneg (max ((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ) 0)
    have hn5 := sq_nonneg ‖vecPosPart (y - onesVec n)‖
    have hg0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith : ‖vecPosPart (P.ineqVec x)‖ ^ 2 = 0))
    have hh0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith : ‖P.eqVec x‖ ^ 2 = 0))
    have hxy0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith : ‖hadamardProd x y‖ ^ 2 = 0))
    have hsp0 := sq_eq_zero_iff.1
      (by linarith : max ((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ) 0 ^ 2 = 0)
    have hy0 := norm_eq_zero.1
      (sq_eq_zero_iff.1 (by linarith : ‖vecPosPart (y - onesVec n)‖ ^ 2 = 0))
    refine ⟨fun i ↦ by simpa using vecPosPart_eq_zero_iff.1 hg0 i,
      fun j ↦ by simpa using congr_arg (fun v ↦ v j) hh0, hxy0, max_eq_right_iff.1 hsp0,
      vecLe_iff.2 fun l ↦ ?_⟩
    have hl := vecPosPart_eq_zero_iff.1 hy0 l
    simp only [PiLp.sub_apply, onesVec_apply] at hl; linarith [onesVec_apply n l]
  · have hg0 : vecPosPart (P.ineqVec x) = 0 := vecPosPart_eq_zero_iff.2 fun i ↦ by simpa using hg i
    have hh0 : P.eqVec x = 0 := by ext j; simpa using hh j
    have hy0 : vecPosPart (y - onesVec n) = 0 := vecPosPart_eq_zero_iff.2 fun l ↦ by
      have hyl : y l ≤ onesVec n l := vecLe_iff.1 hy l; simp only [PiLp.sub_apply]; linarith
    rw [hg0, hh0, hxy, max_eq_right hsp, hy0]; simp
private lemma augPenalty_coord_expand (P : CardinalityProgram n m p)
    (x y : EuclideanSpace ℝ (Fin n)) (Λ : AugmentedMultipliers n m p) (ρ : ℝ) :
    P.augPenalty x y Λ ρ = (∑ i : Fin m, (1 / 2 : ℝ) * max (P.ineqCon i x + Λ.lam i / ρ) 0 ^ 2) +
      (∑ j : Fin p, (1 / 2 : ℝ) * (P.eqCon j x + Λ.mu j / ρ) ^ 2) +
      (∑ l : Fin n, (1 / 2 : ℝ) * (x l * y l + Λ.gam l / ρ) ^ 2) +
      (1 / 2 : ℝ) * max ((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ + Λ.delta / ρ) 0 ^ 2 +
      (∑ l : Fin n, (1 / 2 : ℝ) * max (y l - 1 + Λ.eta l / ρ) 0 ^ 2) := by
  rw [augPenalty_def, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [vecPosPart_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, ineqVec_apply,
    eqVec_apply, hadamardProd_apply, onesVec_apply, smul_eq_mul, one_div_mul_eq_div, mul_add,
    Finset.mul_sum]
/-- Joint $C^1$ regularity of `P.augPenalty` on `WithLp 2` when `P.IsSmooth`. -/
theorem IsSmooth.contDiff_augPenalty {P : CardinalityProgram n m p} (hP : P.IsSmooth)
    (Λ : AugmentedMultipliers n m p) (ρ : ℝ) :
    ContDiff ℝ 1 (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      P.augPenalty z.ofLp.1 z.ofLp.2 Λ ρ) := by
  have heq : (fun z : JointSpace n ↦ P.augPenalty z.ofLp.1 z.ofLp.2 Λ ρ) = fun z ↦
      (∑ i : Fin m, (1 / 2 : ℝ) * max (P.ineqCon i z.ofLp.1 + Λ.lam i / ρ) 0 ^ 2) +
      (∑ j : Fin p, (1 / 2 : ℝ) * (P.eqCon j z.ofLp.1 + Λ.mu j / ρ) ^ 2) +
      (∑ l : Fin n, (1 / 2 : ℝ) * (z.ofLp.1 l * z.ofLp.2 l + Λ.gam l / ρ) ^ 2) + (1 / 2 : ℝ) *
        max ((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, z.ofLp.2⟫_ℝ + Λ.delta / ρ) 0 ^ 2 +
      (∑ l : Fin n, (1 / 2 : ℝ) * max (z.ofLp.2 l - 1 + Λ.eta l / ρ) 0 ^ 2) :=
    funext fun z ↦ P.augPenalty_coord_expand z.ofLp.1 z.ofLp.2 Λ ρ
  rw [heq]
  have h1 : ContDiff ℝ 1 (fun z : JointSpace n ↦
      ∑ i : Fin m, (1 / 2 : ℝ) * max (P.ineqCon i z.ofLp.1 + Λ.lam i / ρ) 0 ^ 2) :=
    ContDiff.sum fun i _ ↦ contDiff_one_half_sq_posPart_comp
      (((hP.contDiff_ineqCon i).comp (fstCLM n).contDiff).add contDiff_const)
  have h2 : ContDiff ℝ 1 (fun z : JointSpace n ↦
      ∑ j : Fin p, (1 / 2 : ℝ) * (P.eqCon j z.ofLp.1 + Λ.mu j / ρ) ^ 2) :=
    ContDiff.sum fun j _ ↦ contDiff_one_half_sq_comp
      (((hP.contDiff_eqCon j).comp (fstCLM n).contDiff).add contDiff_const)
  have h3 : ContDiff ℝ 1 (fun z : JointSpace n ↦
      ∑ l : Fin n, (1 / 2 : ℝ) * (z.ofLp.1 l * z.ofLp.2 l + Λ.gam l / ρ) ^ 2) :=
    ContDiff.sum fun l _ ↦ contDiff_one_half_sq_comp
      ((((contDiff_coord l).comp (fstCLM n).contDiff).mul
        ((contDiff_coord l).comp (sndCLM n).contDiff)).add contDiff_const)
  have h4 : ContDiff ℝ 1 (fun z : JointSpace n ↦ (1 / 2 : ℝ) *
      max ((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, z.ofLp.2⟫_ℝ + Λ.delta / ρ) 0 ^ 2) :=
    contDiff_one_half_sq_posPart_comp
      ((contDiff_const.sub ((innerSL ℝ (onesVec n)).contDiff.comp (sndCLM n).contDiff)).add
        contDiff_const)
  have h5 : ContDiff ℝ 1 (fun z : JointSpace n ↦
      ∑ l : Fin n, (1 / 2 : ℝ) * max (z.ofLp.2 l - 1 + Λ.eta l / ρ) 0 ^ 2) :=
    ContDiff.sum fun l _ ↦ contDiff_one_half_sq_posPart_comp
      ((((contDiff_coord l).comp (sndCLM n).contDiff).sub contDiff_const).add contDiff_const)
  exact (((h1.add h2).add h3).add h4).add h5
/-- Joint $C^1$ regularity of `P.augLagrangian` on `WithLp 2` when `P.IsSmooth`. -/
theorem IsSmooth.contDiff_augLagrangian {P : CardinalityProgram n m p} (hP : P.IsSmooth)
    (Λ : AugmentedMultipliers n m p) (ρ : ℝ) :
    ContDiff ℝ 1 (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      P.augLagrangian z.ofLp.1 z.ofLp.2 Λ ρ) :=
  (hP.contDiff_obj.comp (fstCLM n).contDiff).add (contDiff_const.mul (hP.contDiff_augPenalty Λ ρ))
/-- Joint $C^1$ regularity of `P.pureRelaxPenalty` on `WithLp 2` when `P.IsSmooth`. -/
theorem IsSmooth.contDiff_pureRelaxPenalty {P : CardinalityProgram n m p} (hP : P.IsSmooth) :
    ContDiff ℝ 1 (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      P.pureRelaxPenalty z.ofLp.1 z.ofLp.2) := by
  simpa only [augPenalty_zero] using hP.contDiff_augPenalty 0 1
/-- Approximate multiplier update map from Step 3 of SALM. -/
noncomputable def salmNextMultipliers (P : CardinalityProgram n m p)
    (x y : EuclideanSpace ℝ (Fin n)) (barΛ : AugmentedMultipliers n m p) (ρ : ℝ) :
    AugmentedMultipliers n m p :=
  ⟨vecPosPart (ρ • P.ineqVec x + barΛ.lam), ρ • P.eqVec x + barΛ.mu,
    ρ • hadamardProd x y + barΛ.gam,
    max (ρ * ((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ) + barΛ.delta) 0,
    vecPosPart (ρ • (y - onesVec n) + barΛ.eta)⟩
theorem salmNextMultipliers_def (P : CardinalityProgram n m p)
    (x y : EuclideanSpace ℝ (Fin n)) (barΛ : AugmentedMultipliers n m p) (ρ : ℝ) :
    P.salmNextMultipliers x y barΛ ρ =
      { lam := vecPosPart (ρ • P.ineqVec x + barΛ.lam), mu := ρ • P.eqVec x + barΛ.mu,
        gam := ρ • hadamardProd x y + barΛ.gam,
        delta := max (ρ * ((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ) + barΛ.delta) 0,
        eta := vecPosPart (ρ • (y - onesVec n) + barΛ.eta) } := rfl
@[simp, grind =] theorem salmNextMultipliers_lam (P : CardinalityProgram n m p)
    (x y : EuclideanSpace ℝ (Fin n)) (barΛ : AugmentedMultipliers n m p) (ρ : ℝ) :
    (P.salmNextMultipliers x y barΛ ρ).lam = vecPosPart (ρ • P.ineqVec x + barΛ.lam) := rfl
@[simp, grind =] theorem salmNextMultipliers_mu (P : CardinalityProgram n m p)
    (x y : EuclideanSpace ℝ (Fin n)) (barΛ : AugmentedMultipliers n m p) (ρ : ℝ) :
    (P.salmNextMultipliers x y barΛ ρ).mu = ρ • P.eqVec x + barΛ.mu := rfl
@[simp, grind =] theorem salmNextMultipliers_gam (P : CardinalityProgram n m p)
    (x y : EuclideanSpace ℝ (Fin n)) (barΛ : AugmentedMultipliers n m p) (ρ : ℝ) :
    (P.salmNextMultipliers x y barΛ ρ).gam = ρ • hadamardProd x y + barΛ.gam := rfl
@[simp, grind =] theorem salmNextMultipliers_delta (P : CardinalityProgram n m p)
    (x y : EuclideanSpace ℝ (Fin n)) (barΛ : AugmentedMultipliers n m p) (ρ : ℝ) :
    (P.salmNextMultipliers x y barΛ ρ).delta =
      max (ρ * ((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ) + barΛ.delta) 0 := rfl
@[simp, grind =] theorem salmNextMultipliers_eta (P : CardinalityProgram n m p)
    (x y : EuclideanSpace ℝ (Fin n)) (barΛ : AugmentedMultipliers n m p) (ρ : ℝ) :
    (P.salmNextMultipliers x y barΛ ρ).eta = vecPosPart (ρ • (y - onesVec n) + barΛ.eta) := rfl
/-- The updated approximate multipliers `P.salmNextMultipliers x y barΛ ρ` satisfy `IsNonneg`. -/
theorem salmNextMultipliers_isNonneg (P : CardinalityProgram n m p)
    (x y : EuclideanSpace ℝ (Fin n)) (barΛ : AugmentedMultipliers n m p) (ρ : ℝ) :
    (P.salmNextMultipliers x y barΛ ρ).IsNonneg :=
  ⟨fun i ↦ vecPosPart_nonneg _ i, le_max_right _ _, fun l ↦ vecPosPart_nonneg _ l⟩
private lemma rho_mul_max_div_eq {ρ : ℝ} (hρ : 0 < ρ) (a b : ℝ) :
    ρ * max (a + b / ρ) 0 = max (ρ * a + b) 0 := by
  have h1 : ρ * (a + b / ρ) = ρ * a + b := by field_simp [hρ.ne']
  rcases le_total (a + b / ρ) 0 with h | h
  · rw [max_eq_right h, max_eq_right (by rw [← h1]; exact mul_nonpos_of_nonneg_of_nonpos hρ.le h),
      mul_zero]
  · rw [max_eq_left h, max_eq_left (by rw [← h1]; exact mul_nonneg hρ.le h), h1]
private lemma hasGradientAt_rho_mul_augPenalty {P : CardinalityProgram n m p} (hP : P.IsSmooth)
    (x y : EuclideanSpace ℝ (Fin n)) (barΛ : AugmentedMultipliers n m p) {ρ : ℝ} (hρ : 0 < ρ) :
    HasGradientAt (fun z : JointSpace n ↦ ρ * P.augPenalty z.ofLp.1 z.ofLp.2 barΛ ρ) (WithLp.toLp 2
        (P.gradCombo x (P.salmNextMultipliers x y barΛ ρ).lam
            (P.salmNextMultipliers x y barΛ ρ).mu +
          hadamardProd (P.salmNextMultipliers x y barΛ ρ).gam y,
          hadamardProd (P.salmNextMultipliers x y barΛ ρ).gam x -
            (P.salmNextMultipliers x y barΛ ρ).delta • onesVec n +
            (P.salmNextMultipliers x y barΛ ρ).eta))
      (WithLp.toLp 2 (x, y)) := by
  have heq : (fun z : JointSpace n ↦ P.augPenalty z.ofLp.1 z.ofLp.2 barΛ ρ) = fun z ↦
      (∑ i : Fin m, (1 / 2 : ℝ) * max (P.ineqCon i z.ofLp.1 + barΛ.lam i / ρ) 0 ^ 2) +
      (∑ j : Fin p, (1 / 2 : ℝ) * (P.eqCon j z.ofLp.1 + barΛ.mu j / ρ) ^ 2) +
      (∑ l : Fin n, (1 / 2 : ℝ) * (z.ofLp.1 l * z.ofLp.2 l + barΛ.gam l / ρ) ^ 2) + (1 / 2 : ℝ) *
        max ((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, z.ofLp.2⟫_ℝ + barΛ.delta / ρ) 0 ^ 2 +
      (∑ l : Fin n, (1 / 2 : ℝ) * max (z.ofLp.2 l - 1 + barΛ.eta l / ρ) 0 ^ 2) :=
    funext fun z ↦ P.augPenalty_coord_expand z.ofLp.1 z.ofLp.2 barΛ ρ
  have hg1 := congr_hasGradientAt (hasGradientAt_sum_joint (Finset.univ : Finset (Fin m))
    fun i _ ↦ by
      simpa only [WithLp.ofLp_toLp] using hasGradientAt_half_sq_posPart (hasGradientAt_comp_fst
        (y := y) (hasGradientAt_add_const (hP.differentiable_ineqCon i x).hasGradientAt
          (barΛ.lam i / ρ))))
    (by simpa only [smul_zero, Finset.sum_const_zero] using (sum_smul_toLp_joint Finset.univ
      (fun i : Fin m ↦ max (P.ineqCon i x + barΛ.lam i / ρ) 0) (fun i ↦ ∇ (P.ineqCon i) x)
      (fun _ ↦ 0)))
  have hg2 := congr_hasGradientAt (hasGradientAt_sum_joint (Finset.univ : Finset (Fin p))
    fun j _ ↦ by
      simpa only [WithLp.ofLp_toLp] using hasGradientAt_half_sq (hasGradientAt_comp_fst (y := y)
        (hasGradientAt_add_const (hP.differentiable_eqCon j x).hasGradientAt (barΛ.mu j / ρ))))
    (by simpa only [smul_zero, Finset.sum_const_zero] using (sum_smul_toLp_joint Finset.univ
      (fun j : Fin p ↦ P.eqCon j x + barΛ.mu j / ρ) (fun j ↦ ∇ (P.eqCon j) x) (fun _ ↦ 0)))
  have hg3 := congr_hasGradientAt (hasGradientAt_sum_joint (Finset.univ : Finset (Fin n))
    fun l _ ↦ by
      simpa only [WithLp.ofLp_toLp] using hasGradientAt_half_sq
        (hasGradientAt_hadamard_coord l x y (barΛ.gam l / ρ)))
    (sum_smul_toLp_joint Finset.univ (fun l : Fin n ↦ x l * y l + barΛ.gam l / ρ)
      (fun l ↦ y l • basisVec l) (fun l ↦ x l • basisVec l))
  have hg4 : HasGradientAt (fun z : JointSpace n ↦ (1 / 2 : ℝ) *
      max ((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, z.ofLp.2⟫_ℝ + barΛ.delta / ρ) 0 ^ 2)
      (WithLp.toLp 2 (0, max ((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ +
        barΛ.delta / ρ) 0 • (-onesVec n))) (WithLp.toLp 2 (x, y)) := by
    refine congr_hasGradientAt (by simpa only [WithLp.ofLp_toLp] using
      (hasGradientAt_half_sq_posPart
        (hasGradientAt_sparsity_linear P.sparsityBound (barΛ.delta / ρ) x y))) ?_
    apply WithLp.ofLp_injective 2; simp
  have hg5 := congr_hasGradientAt (hasGradientAt_sum_joint (Finset.univ : Finset (Fin n))
    fun l _ ↦ by
      simpa only [WithLp.ofLp_toLp] using hasGradientAt_half_sq_posPart (hasGradientAt_comp_snd
        (x := x) (hasGradientAt_add_const (hasGradientAt_sub_const (hasGradientAt_coord l y) 1)
          (barΛ.eta l / ρ))))
    (by simpa only [smul_zero, Finset.sum_const_zero] using (sum_smul_toLp_joint Finset.univ
      (fun l : Fin n ↦ max (y l - 1 + barΛ.eta l / ρ) 0) (fun _ ↦ 0) (fun l ↦ basisVec l)))
  have hpen := hasGradientAt_add_joint (hasGradientAt_add_joint
    (hasGradientAt_add_joint (hasGradientAt_add_joint hg1 hg2) hg3) hg4) hg5
  rw [← heq] at hpen
  refine congr_hasGradientAt (hasGradientAt_const_mul_joint ρ hpen) ?_
  rw [smul_add5_toLp_joint]; apply congrArg (WithLp.toLp 2); refine Prod.ext ?_ ?_
  · rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, gradCombo_def]
    have hlam_eq : ∑ i : Fin m, ρ • (max (P.ineqCon i x + barΛ.lam i / ρ) 0 • ∇ (P.ineqCon i) x) =
        ∑ i : Fin m, (P.salmNextMultipliers x y barΛ ρ).lam i • ∇ (P.ineqCon i) x :=
      Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, rho_mul_max_div_eq hρ]; rfl
    have hmu_eq : ∑ j : Fin p, ρ • ((P.eqCon j x + barΛ.mu j / ρ) • ∇ (P.eqCon j) x) =
        ∑ j : Fin p, (P.salmNextMultipliers x y barΛ ρ).mu j • ∇ (P.eqCon j) x :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hμ : ρ * (P.eqCon j x + barΛ.mu j / ρ) = ρ * P.eqCon j x + barΛ.mu j := by
          field_simp [hρ.ne']
        rw [smul_smul, hμ]; rfl
    have hgam_eq : ∑ l : Fin n, ρ • ((x l * y l + barΛ.gam l / ρ) • (y l • basisVec l)) =
        hadamardProd (P.salmNextMultipliers x y barΛ ρ).gam y := by
      ext k; simp_rw [smul_smul]; rw [sum_smul_basisVec_apply]
      simp only [hadamardProd_apply, salmNextMultipliers_gam, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      have hγ : ρ * (x k * y k + barΛ.gam k / ρ) = ρ * (x k * y k) + barΛ.gam k := by
        field_simp [hρ.ne']
      rw [← mul_assoc, hγ]
    rw [hlam_eq, hmu_eq, hgam_eq]
  · have hs1 : ρ • ∑ l : Fin n, (x l * y l + barΛ.gam l / ρ) • (x l • basisVec l) =
        hadamardProd (P.salmNextMultipliers x y barΛ ρ).gam x := by
      rw [Finset.smul_sum]; ext k; simp_rw [smul_smul]; rw [sum_smul_basisVec_apply]
      simp only [hadamardProd_apply, salmNextMultipliers_gam, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      have hγ : ρ * (x k * y k + barΛ.gam k / ρ) = ρ * (x k * y k) + barΛ.gam k := by
        field_simp [hρ.ne']
      rw [← mul_assoc, hγ]
    have hs_del : ρ • (max ((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ +
        barΛ.delta / ρ) 0 • (-onesVec n)) =
        -(P.salmNextMultipliers x y barΛ ρ).delta • onesVec n := by
      ext k; simp only [PiLp.smul_apply, PiLp.neg_apply, onesVec_apply, smul_eq_mul,
        salmNextMultipliers_delta]
      linarith [rho_mul_max_div_eq hρ ((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ)
        barΛ.delta]
    have hs2 : ρ • ∑ l : Fin n, max (y l - 1 + barΛ.eta l / ρ) 0 • basisVec l =
        (P.salmNextMultipliers x y barΛ ρ).eta := by
      rw [Finset.smul_sum]; ext k; simp_rw [smul_smul]; rw [sum_smul_basisVec_apply]
      simp only [salmNextMultipliers_eta, vecPosPart_apply, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, onesVec_apply, smul_eq_mul]
      exact rho_mul_max_div_eq hρ (y k - 1) (barΛ.eta k)
    rw [hs1, hs_del, hs2, sub_eq_add_neg, neg_smul]
/-- Exact joint gradient formula for `z ↦ ρ * P.augPenalty z.ofLp.1 z.ofLp.2 barΛ ρ` on `WithLp
2` when `P.IsSmooth` and `0 < ρ`. -/
theorem gradient_rho_mul_augPenalty {P : CardinalityProgram n m p} (hP : P.IsSmooth)
    (x y : EuclideanSpace ℝ (Fin n)) (barΛ : AugmentedMultipliers n m p) {ρ : ℝ} (hρ : 0 < ρ) :
    ∇ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        ρ * P.augPenalty z.ofLp.1 z.ofLp.2 barΛ ρ) (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (P.gradCombo x (P.salmNextMultipliers x y barΛ ρ).lam
            (P.salmNextMultipliers x y barΛ ρ).mu +
          hadamardProd (P.salmNextMultipliers x y barΛ ρ).gam y,
          hadamardProd (P.salmNextMultipliers x y barΛ ρ).gam x -
            (P.salmNextMultipliers x y barΛ ρ).delta • onesVec n +
            (P.salmNextMultipliers x y barΛ ρ).eta) :=
  (hasGradientAt_rho_mul_augPenalty hP x y barΛ hρ).gradient
/-- Exact joint gradient formula for `z ↦ P.augLagrangian z.ofLp.1 z.ofLp.2 barΛ ρ` on `WithLp 2`
when `P.IsSmooth` and `0 < ρ`. -/
theorem gradient_augLagrangian {P : CardinalityProgram n m p} (hP : P.IsSmooth)
    (x y : EuclideanSpace ℝ (Fin n)) (barΛ : AugmentedMultipliers n m p) {ρ : ℝ} (hρ : 0 < ρ) :
    ∇ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        P.augLagrangian z.ofLp.1 z.ofLp.2 barΛ ρ) (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (∇ P.obj x + P.gradCombo x (P.salmNextMultipliers x y barΛ ρ).lam
            (P.salmNextMultipliers x y barΛ ρ).mu +
          hadamardProd (P.salmNextMultipliers x y barΛ ρ).gam y,
          hadamardProd (P.salmNextMultipliers x y barΛ ρ).gam x -
            (P.salmNextMultipliers x y barΛ ρ).delta • onesVec n +
            (P.salmNextMultipliers x y barΛ ρ).eta) := by
  have hobj := hasGradientAt_comp_fst (y := y) (hP.differentiable_obj x).hasGradientAt
  have hsum : HasGradientAt (fun z : JointSpace n ↦ P.augLagrangian z.ofLp.1 z.ofLp.2 barΛ ρ)
      _ (WithLp.toLp 2 (x, y)) :=
    hasGradientAt_add_joint hobj (hasGradientAt_rho_mul_augPenalty hP x y barΛ hρ)
  refine (congr_hasGradientAt hsum ?_).gradient
  apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_ <;> ext k <;> simp [add_assoc]
/-- Exact joint gradient formula for `z ↦ ρ * P.pureRelaxPenalty z.ofLp.1 z.ofLp.2` on `WithLp 2`
when `P.IsSmooth` and `0 < ρ`. -/
theorem gradient_rho_mul_pureRelaxPenalty {P : CardinalityProgram n m p} (hP : P.IsSmooth)
    (x y : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∇ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        ρ * P.pureRelaxPenalty z.ofLp.1 z.ofLp.2) (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (P.gradCombo x (P.salmNextMultipliers x y 0 ρ).lam
            (P.salmNextMultipliers x y 0 ρ).mu +
          hadamardProd (P.salmNextMultipliers x y 0 ρ).gam y,
          hadamardProd (P.salmNextMultipliers x y 0 ρ).gam x -
            (P.salmNextMultipliers x y 0 ρ).delta • onesVec n +
            (P.salmNextMultipliers x y 0 ρ).eta) := by
  simpa only [augPenalty_zero] using gradient_rho_mul_augPenalty hP x y 0 hρ
/-- Scaling identity relating `ρ • ∇ pureRelaxPenalty` to `∇ (ρ * pureRelaxPenalty)` when
`P.IsSmooth`. -/
theorem smul_gradient_pureRelaxPenalty {P : CardinalityProgram n m p} (hP : P.IsSmooth)
    (ρ : ℝ) (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    ρ • ∇ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        P.pureRelaxPenalty z.ofLp.1 z.ofLp.2) z₀ =
      ∇ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        ρ * P.pureRelaxPenalty z.ofLp.1 z.ofLp.2) z₀ :=
  ((hasGradientAt_const_mul_joint ρ
    ((hP.contDiff_pureRelaxPenalty.differentiable one_ne_zero z₀).hasGradientAt)).gradient).symm
end PenaltyAndGradient

/-! ### 3. Semialgebraic Constraints and Level Boundedness of the Augmented Lagrangian -/
section SemialgebraicAndLevelBounded
variable {n m p : ℕ}
/-- Semialgebraicity of the bundled constraint maps `P.ineqVec` and `P.eqVec` of `P`. -/
def HasSemialgebraicConstraints (P : CardinalityProgram n m p) : Prop :=
  IsSemialgebraicVecMap P.ineqVec ∧ IsSemialgebraicVecMap P.eqVec
theorem hasSemialgebraicConstraints_def (P : CardinalityProgram n m p) :
    P.HasSemialgebraicConstraints =
      (IsSemialgebraicVecMap P.ineqVec ∧ IsSemialgebraicVecMap P.eqVec) := rfl
@[simp, grind =] theorem hasSemialgebraicConstraints_iff {P : CardinalityProgram n m p} :
    P.HasSemialgebraicConstraints ↔
      IsSemialgebraicVecMap P.ineqVec ∧ IsSemialgebraicVecMap P.eqVec := Iff.rfl
/-- Componentwise characterization of `HasSemialgebraicConstraints`. -/
theorem hasSemialgebraicConstraints_iff_forall {P : CardinalityProgram n m p} :
    P.HasSemialgebraicConstraints ↔
      (∀ i, IsSemialgebraicFun (P.ineqCon i)) ∧ (∀ j, IsSemialgebraicFun (P.eqCon j)) := by
  rw [hasSemialgebraicConstraints_iff, isSemialgebraicVecMap_iff_forall_coord,
    isSemialgebraicVecMap_iff_forall_coord]; rfl
/-- Joint semialgebraicity of `P.augPenalty` when `P.HasSemialgebraicConstraints`. -/
theorem HasSemialgebraicConstraints.isSemialgebraicJointFun_augPenalty
    {P : CardinalityProgram n m p} (hsa : P.HasSemialgebraicConstraints)
    (Λ : AugmentedMultipliers n m p) (ρ : ℝ) : IsSemialgebraicJointFun
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        P.augPenalty z.ofLp.1 z.ofLp.2 Λ ρ) := by
  obtain ⟨hg, hh⟩ := P.hasSemialgebraicConstraints_iff_forall.1 hsa
  have heq : (fun z : JointSpace n ↦ P.augPenalty z.ofLp.1 z.ofLp.2 Λ ρ) = fun z ↦
      (∑ i : Fin m, (1 / 2 : ℝ) • max (P.ineqCon i z.ofLp.1 + Λ.lam i / ρ) 0 ^ 2) +
      (∑ j : Fin p, (1 / 2 : ℝ) • (P.eqCon j z.ofLp.1 + Λ.mu j / ρ) ^ 2) +
      (∑ l : Fin n, (1 / 2 : ℝ) • (z.ofLp.1 l * z.ofLp.2 l + Λ.gam l / ρ) ^ 2) + (1 / 2 : ℝ) •
        max ((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, z.ofLp.2⟫_ℝ + Λ.delta / ρ) 0 ^ 2 +
      (∑ l : Fin n, (1 / 2 : ℝ) • max (z.ofLp.2 l - 1 + Λ.eta l / ρ) 0 ^ 2) :=
    funext fun z ↦ by simpa only [smul_eq_mul] using P.augPenalty_coord_expand z.ofLp.1 z.ofLp.2 Λ ρ
  rw [heq]
  have h1 := IsSemialgebraicJointFun.sum_smul (fun _ : Fin m ↦ (1 / 2 : ℝ)) fun i ↦
    (((hg i).comp_fst (k := n) |>.add (isSemialgebraicJointFun_const (Λ.lam i / ρ))).posPart).sq
  have h2 := IsSemialgebraicJointFun.sum_smul (fun _ : Fin p ↦ (1 / 2 : ℝ)) fun j ↦
    ((hh j).comp_fst (k := n) |>.add (isSemialgebraicJointFun_const (Λ.mu j / ρ))).sq
  have h3 := IsSemialgebraicJointFun.sum_smul (fun _ : Fin n ↦ (1 / 2 : ℝ)) fun l ↦
    (((isSemialgebraicJointFun_fst_coord (k := n) l).mul
      (isSemialgebraicJointFun_snd_coord (n := n) l)).add
      (isSemialgebraicJointFun_const (Λ.gam l / ρ))).sq
  have hlin := isSemialgebraicFun_linearMap (innerSL ℝ (onesVec n)).toLinearMap
  have h4 := ((((isSemialgebraicJointFun_const (n := n) (k := n)
    ((n : ℝ) - (P.sparsityBound : ℝ))).sub hlin.comp_snd).add
    (isSemialgebraicJointFun_const (Λ.delta / ρ))).posPart).sq.smul (1 / 2 : ℝ)
  have h5 := IsSemialgebraicJointFun.sum_smul (fun _ : Fin n ↦ (1 / 2 : ℝ)) fun l ↦
    ((((isSemialgebraicJointFun_snd_coord (n := n) l).sub (isSemialgebraicJointFun_const 1)).add
      (isSemialgebraicJointFun_const (Λ.eta l / ρ))).posPart).sq
  exact (((h1.add h2).add h3).add h4).add h5
/-- Joint semialgebraicity of `P.pureRelaxPenalty` when `P.HasSemialgebraicConstraints`. -/
theorem HasSemialgebraicConstraints.isSemialgebraicJointFun_pureRelaxPenalty
    {P : CardinalityProgram n m p} (hsa : P.HasSemialgebraicConstraints) : IsSemialgebraicJointFun
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        P.pureRelaxPenalty z.ofLp.1 z.ofLp.2) := by
  simpa only [augPenalty_zero] using hsa.isSemialgebraicJointFun_augPenalty 0 1
/-- Auxiliary $y$-variable penalty $T(y, \delta, \eta, \rho)$ from Lemma 5.2. -/
noncomputable def auxYPenalty (P : CardinalityProgram n m p) (y : EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (η : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) : ℝ :=
  (ρ / 2) * (max ((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ + δ / ρ) 0 ^ 2 +
    ‖vecPosPart (y - onesVec n + (1 / ρ) • η)‖ ^ 2)
theorem auxYPenalty_def (P : CardinalityProgram n m p) (y : EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (η : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) : P.auxYPenalty y δ η ρ =
      (ρ / 2) * (max ((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ + δ / ρ) 0 ^ 2 +
        ‖vecPosPart (y - onesVec n + (1 / ρ) • η)‖ ^ 2) := rfl
/-- Nonnegativity of `P.auxYPenalty y δ η ρ` when `0 ≤ ρ`. -/
theorem auxYPenalty_nonneg (P : CardinalityProgram n m p) (y : EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (η : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ P.auxYPenalty y δ η ρ := by rw [auxYPenalty_def]; positivity
/-- Pointwise lower bound `P.auxYPenalty y Λ.delta Λ.eta ρ ≤ ρ * P.augPenalty x y Λ ρ`. -/
theorem auxYPenalty_le_rho_mul_augPenalty (P : CardinalityProgram n m p)
    (x y : EuclideanSpace ℝ (Fin n)) (Λ : AugmentedMultipliers n m p) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    P.auxYPenalty y Λ.delta Λ.eta ρ ≤ ρ * P.augPenalty x y Λ ρ := by
  rw [auxYPenalty_def, augPenalty_def]
  have h0 : 0 ≤ ‖vecPosPart (P.ineqVec x + (1 / ρ) • Λ.lam)‖ ^ 2 +
      ‖P.eqVec x + (1 / ρ) • Λ.mu‖ ^ 2 + ‖hadamardProd x y + (1 / ρ) • Λ.gam‖ ^ 2 := by positivity
  nlinarith
/-- Level boundedness of `y ↦ P.auxYPenalty y δ η ρ` on `EuclideanSpace ℝ (Fin n)` for `ρ > 0`. -/
theorem isLevelBounded_auxYPenalty {P : CardinalityProgram n m p} (δ : ℝ)
    (η : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ) :
    IsLevelBounded (fun y ↦ P.auxYPenalty y δ η ρ) := by
  rw [isLevelBounded_iff]; intro α; rcases lt_or_ge α 0 with hα | hα
  · exact Bornology.isBounded_empty.subset fun y hy ↦ by
      linarith [P.auxYPenalty_nonneg y δ η hρ.le, mem_lowerLevelSet_iff.1 hy]
  · let C := Real.sqrt (2 * α / ρ)
    have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
    have hC_sq : C ^ 2 = 2 * α / ρ := Real.sq_sqrt (by positivity)
    let U := 1 + ‖η‖ / ρ + C
    have hU_nn : 0 ≤ U := by positivity
    let S := (n : ℝ) - (P.sparsityBound : ℝ) + δ / ρ - C
    let M := max U |S - (n : ℝ) * U|
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
      (r := Real.sqrt n * M)).subset fun y hy ↦ ?_
    have hy_le : P.auxYPenalty y δ η ρ ≤ α := mem_lowerLevelSet_iff.1 hy
    have hsum_le : max ((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ + δ / ρ) 0 ^ 2 +
        ‖vecPosPart (y - onesVec n + (1 / ρ) • η)‖ ^ 2 ≤ C ^ 2 := by
      rw [hC_sq, le_div_iff₀ hρ]; rw [auxYPenalty_def] at hy_le; linarith
    have hupper : ∀ l : Fin n, y l ≤ U := fun l ↦ by
      have hcoord_sq : max (y l - 1 + η l / ρ) 0 ^ 2 ≤
          ‖vecPosPart (y - onesVec n + (1 / ρ) • η)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hterm : vecPosPart (y - onesVec n + (1 / ρ) • η) l ^ 2 =
            max (y l - 1 + η l / ρ) 0 ^ 2 := by
          simp only [vecPosPart_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
            onesVec_apply, smul_eq_mul, one_div_mul_eq_div]
        rw [← hterm]; exact Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ l)
      have hle1 : y l - 1 + η l / ρ ≤ C := (le_max_left _ _).trans
        (le_of_sq_le_sq (hcoord_sq.trans ((le_add_of_nonneg_left (sq_nonneg _)).trans hsum_le))
          hC_nn)
      have hη_le : -‖η‖ ≤ η l := by
        linarith [neg_abs_le (η l), show |η l| ≤ ‖η‖ by simpa using PiLp.norm_apply_le η l]
      have hη_div : (-‖η‖) / ρ ≤ η l / ρ := div_le_div_of_nonneg_right hη_le hρ.le
      rw [neg_div] at hη_div; dsimp only [U]; linarith
    have hsum_ge : S ≤ ∑ k : Fin n, y k := by
      have hsp_le : (n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ + δ / ρ ≤ C :=
        (le_max_left _ _).trans (le_of_sq_le_sq
          ((le_add_of_nonneg_right (sq_nonneg _)).trans hsum_le) hC_nn)
      rw [inner_onesVec_left] at hsp_le; dsimp only [S]; linarith
    have habs : ∀ l : Fin n, |y l| ≤ M := fun l ↦ by
      have herase_le : ∑ k ∈ Finset.univ.erase l, y k ≤ (n : ℝ) * U :=
        (Finset.sum_le_sum fun k _ ↦ hupper k).trans ((by simp : _ ≤ ((Finset.univ.erase l).card :
          ℝ) * U).trans (mul_le_mul_of_nonneg_right
          (Nat.cast_le.2 (Finset.card_erase_le.trans_eq (Finset.card_fin n))) hU_nn))
      have hsplit := Finset.add_sum_erase Finset.univ y (Finset.mem_univ l)
      exact abs_le.2 ⟨by linarith [neg_abs_le (S - (n : ℝ) * U), le_max_right U |S - (n : ℝ) * U|],
        (hupper l).trans (le_max_left _ _)⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact AugmentedMultipliers.norm_le_sqrt_mul_of_abs_le (hU_nn.trans (le_max_left _ _)) habs
/-- Level boundedness of `P.augLagrangian` when `P.obj` is continuous and level bounded. -/
theorem isLevelBounded_augLagrangian {P : CardinalityProgram n m p}
    (hf_cont : Continuous P.obj) (hf_lb : IsLevelBounded P.obj)
    (Λ : AugmentedMultipliers n m p) {ρ : ℝ} (hρ : 0 < ρ) :
    IsLevelBounded (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      P.augLagrangian z.ofLp.1 z.ofLp.2 Λ ρ) := by
  rw [isLevelBounded_iff]; intro α; let Xα := lowerLevelSet P.obj α
  have hX_bdd : Bornology.IsBounded Xα := isLevelBounded_iff.1 hf_lb α
  rcases Xα.eq_empty_or_nonempty with hX_emp | hX_ne
  · refine Bornology.isBounded_empty.subset fun z hz ↦ ?_
    have hL : P.augLagrangian z.ofLp.1 z.ofLp.2 Λ ρ ≤ α := mem_lowerLevelSet_iff.1 hz
    have hx_mem : z.ofLp.1 ∈ Xα := mem_lowerLevelSet_iff.2 (by
      rw [augLagrangian_def] at hL
      linarith [mul_nonneg hρ.le (P.augPenalty_nonneg z.ofLp.1 z.ofLp.2 Λ ρ)])
    rw [hX_emp] at hx_mem; exact hx_mem
  · obtain ⟨x₀, _, hx₀_min⟩ :=
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hX_bdd.closure).exists_isMinOn
        hX_ne.closure hf_cont.continuousOn
    let Yβ := lowerLevelSet (fun y ↦ P.auxYPenalty y Λ.delta Λ.eta ρ) (α - P.obj x₀)
    have hY_bdd := isLevelBounded_iff.1 (isLevelBounded_auxYPenalty (P := P) Λ.delta Λ.eta hρ)
      (α - P.obj x₀)
    obtain ⟨Rx, hRx⟩ := hX_bdd.subset_closedBall 0; obtain ⟨Ry, hRy⟩ := hY_bdd.subset_closedBall 0
    let R := max Rx 0 + max Ry 0
    refine (Metric.isBounded_closedBall (x := (0 : JointSpace n)) (r := R)).subset fun z hz ↦ ?_
    have hL : P.obj z.ofLp.1 + ρ * P.augPenalty z.ofLp.1 z.ofLp.2 Λ ρ ≤ α :=
      mem_lowerLevelSet_iff.1 hz
    have hx_mem : z.ofLp.1 ∈ Xα := mem_lowerLevelSet_iff.2
      (by linarith [mul_nonneg hρ.le (P.augPenalty_nonneg z.ofLp.1 z.ofLp.2 Λ ρ)])
    have hm₀_le : P.obj x₀ ≤ P.obj z.ofLp.1 := hx₀_min (subset_closure hx_mem)
    have hy_mem : z.ofLp.2 ∈ Yβ := mem_lowerLevelSet_iff.2
      ((P.auxYPenalty_le_rho_mul_augPenalty z.ofLp.1 z.ofLp.2 Λ hρ.le).trans (by linarith))
    have hx_norm : ‖z.ofLp.1‖ ≤ max Rx 0 := (show ‖z.ofLp.1‖ ≤ Rx by
      simpa [Metric.mem_closedBall, dist_zero_right] using hRx hx_mem).trans (le_max_left _ _)
    have hy_norm : ‖z.ofLp.2‖ ≤ max Ry 0 := (show ‖z.ofLp.2‖ ≤ Ry by
      simpa [Metric.mem_closedBall, dist_zero_right] using hRy hy_mem).trans (le_max_left _ _)
    rw [Metric.mem_closedBall, dist_zero_right]; refine le_of_sq_le_sq ?_ (by positivity)
    rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2 ≤ R ^ 2
    have hx2 := pow_le_pow_left₀ (norm_nonneg _) hx_norm 2
    have hy2 := pow_le_pow_left₀ (norm_nonneg _) hy_norm 2
    have hcross : 0 ≤ 2 * max Rx 0 * max Ry 0 := by positivity
    dsimp only [R]; nlinarith
/-- Smooth specialization of `isLevelBounded_augLagrangian`. -/
theorem IsSmooth.isLevelBounded_augLagrangian {P : CardinalityProgram n m p} (hP : P.IsSmooth)
    (hf_lb : IsLevelBounded P.obj) (Λ : AugmentedMultipliers n m p) {ρ : ℝ} (hρ : 0 < ρ) :
    IsLevelBounded (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      P.augLagrangian z.ofLp.1 z.ofLp.2 Λ ρ) :=
  CardinalityProgram.isLevelBounded_augLagrangian hP.continuous_obj hf_lb Λ hρ
end SemialgebraicAndLevelBounded
end CardinalityProgram

/-! ### 4. Safeguarded Augmented Lagrangian Method (SALM) and Convergence Sublemmas -/
section SALMResiduals
variable {n m p : ℕ}
/-- Auxiliary box complementarity residual $R = \min\{-(y - e), \bar{\eta} / \rho\}$. -/
noncomputable def salmR (y : EuclideanSpace ℝ (Fin n)) (barΛ : AugmentedMultipliers n m p)
    (ρ : ℝ) : EuclideanSpace ℝ (Fin n) := vecMin (-(y - onesVec n)) ((1 / ρ) • barΛ.eta)
theorem salmR_def (y : EuclideanSpace ℝ (Fin n)) (barΛ : AugmentedMultipliers n m p) (ρ : ℝ) :
    salmR y barΛ ρ = vecMin (-(y - onesVec n)) ((1 / ρ) • barΛ.eta) := rfl
@[simp, grind =] theorem salmR_apply (y : EuclideanSpace ℝ (Fin n))
    (barΛ : AugmentedMultipliers n m p) (ρ : ℝ) (l : Fin n) :
    salmR y barΛ ρ l = min (-(y l - 1)) ((1 / ρ) * barΛ.eta l) := rfl
namespace CardinalityProgram
/-- Inequality complementarity residual $U = \min\{-g(x), \bar{\lambda} / \rho\}$. -/
noncomputable def salmU (P : CardinalityProgram n m p) (x : EuclideanSpace ℝ (Fin n))
    (barΛ : AugmentedMultipliers n m p) (ρ : ℝ) : EuclideanSpace ℝ (Fin m) :=
  vecMin (-P.ineqVec x) ((1 / ρ) • barΛ.lam)
theorem salmU_def (P : CardinalityProgram n m p) (x : EuclideanSpace ℝ (Fin n))
    (barΛ : AugmentedMultipliers n m p) (ρ : ℝ) :
    P.salmU x barΛ ρ = vecMin (-P.ineqVec x) ((1 / ρ) • barΛ.lam) := rfl
@[simp, grind =] theorem salmU_apply (P : CardinalityProgram n m p)
    (x : EuclideanSpace ℝ (Fin n)) (barΛ : AugmentedMultipliers n m p) (ρ : ℝ) (i : Fin m) :
    P.salmU x barΛ ρ i = min (-P.ineqCon i x) ((1 / ρ) * barΛ.lam i) := rfl
/-- Relaxed cardinality complementarity residual $V = \min\{-(n - \kappa - e^T y), \bar{\delta} /
\rho\}$. -/
noncomputable def salmV (P : CardinalityProgram n m p) (y : EuclideanSpace ℝ (Fin n))
    (barΛ : AugmentedMultipliers n m p) (ρ : ℝ) : ℝ :=
  min (-((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ)) (barΛ.delta / ρ)
theorem salmV_def (P : CardinalityProgram n m p) (y : EuclideanSpace ℝ (Fin n))
    (barΛ : AugmentedMultipliers n m p) (ρ : ℝ) : P.salmV y barΛ ρ =
      min (-((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ)) (barΛ.delta / ρ) := rfl
/-- Combined feasibility and complementarity residual $\max\{\|U\|, \|h(x)\|, \|x \circ y\|, |V|,
\|R\|\}$ in Step 4 of SALM. -/
noncomputable def salmStepResidual (P : CardinalityProgram n m p)
    (x y : EuclideanSpace ℝ (Fin n)) (barΛ : AugmentedMultipliers n m p) (ρ : ℝ) : ℝ :=
  max ‖P.salmU x barΛ ρ‖
    (max ‖P.eqVec x‖ (max ‖hadamardProd x y‖ (max |P.salmV y barΛ ρ| ‖salmR y barΛ ρ‖)))
theorem salmStepResidual_def (P : CardinalityProgram n m p) (x y : EuclideanSpace ℝ (Fin n))
    (barΛ : AugmentedMultipliers n m p) (ρ : ℝ) :
    P.salmStepResidual x y barΛ ρ = max ‖P.salmU x barΛ ρ‖
      (max ‖P.eqVec x‖ (max ‖hadamardProd x y‖ (max |P.salmV y barΛ ρ| ‖salmR y barΛ ρ‖))) := rfl
/-- `P.salmStepResidual x y barΛ ρ` is always nonnegative. -/
theorem salmStepResidual_nonneg (P : CardinalityProgram n m p) (x y : EuclideanSpace ℝ (Fin n))
    (barΛ : AugmentedMultipliers n m p) (ρ : ℝ) : 0 ≤ P.salmStepResidual x y barΛ ρ :=
  (norm_nonneg _).trans (le_max_left _ _)
/-- Upper bound `‖P.salmU x barΛ ρ‖ ≤ P.salmStepResidual x y barΛ ρ`. -/
theorem norm_salmU_le_salmStepResidual (P : CardinalityProgram n m p)
    (x y : EuclideanSpace ℝ (Fin n)) (barΛ : AugmentedMultipliers n m p) (ρ : ℝ) :
    ‖P.salmU x barΛ ρ‖ ≤ P.salmStepResidual x y barΛ ρ := le_max_left _ _
/-- Upper bound `‖P.eqVec x‖ ≤ P.salmStepResidual x y barΛ ρ`. -/
theorem norm_eqVec_le_salmStepResidual (P : CardinalityProgram n m p)
    (x y : EuclideanSpace ℝ (Fin n)) (barΛ : AugmentedMultipliers n m p) (ρ : ℝ) :
    ‖P.eqVec x‖ ≤ P.salmStepResidual x y barΛ ρ := (le_max_left _ _).trans (le_max_right _ _)
/-- Upper bound `‖hadamardProd x y‖ ≤ P.salmStepResidual x y barΛ ρ`. -/
theorem norm_hadamardProd_le_salmStepResidual (P : CardinalityProgram n m p)
    (x y : EuclideanSpace ℝ (Fin n)) (barΛ : AugmentedMultipliers n m p) (ρ : ℝ) :
    ‖hadamardProd x y‖ ≤ P.salmStepResidual x y barΛ ρ :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
/-- Upper bound `|P.salmV y barΛ ρ| ≤ P.salmStepResidual x y barΛ ρ`. -/
theorem abs_salmV_le_salmStepResidual (P : CardinalityProgram n m p)
    (x y : EuclideanSpace ℝ (Fin n)) (barΛ : AugmentedMultipliers n m p) (ρ : ℝ) :
    |P.salmV y barΛ ρ| ≤ P.salmStepResidual x y barΛ ρ :=
  (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
/-- Upper bound `‖salmR y barΛ ρ‖ ≤ P.salmStepResidual x y barΛ ρ`. -/
theorem norm_salmR_le_salmStepResidual (P : CardinalityProgram n m p)
    (x y : EuclideanSpace ℝ (Fin n)) (barΛ : AugmentedMultipliers n m p) (ρ : ℝ) :
    ‖salmR y barΛ ρ‖ ≤ P.salmStepResidual x y barΛ ρ :=
  (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
end CardinalityProgram
end SALMResiduals
/-- Execution trace of the Safeguarded Augmented Lagrangian Method (SALM), storing safeguard
`bounds`, step factors `tau` and `sigma`, gradient tolerances `eps`, iterates `(xSeq, ySeq)`,
safeguarded multipliers `barMult`, and penalties `rho`. -/
@[ext] structure SALMTrace (n m p : ℕ) where
  /-- Safeguard box endpoints governing `barMult`. -/
  bounds : SafeguardBounds
  /-- Sufficient feasibility reduction factor $\tau > 1$. -/
  tau : ℝ
  /-- Penalty growth factor $\sigma > 1$. -/
  sigma : ℝ
  /-- Subproblem gradient tolerance sequence $\varepsilon_{k+1} \ge 0$. -/
  eps : ℕ → ℝ
  /-- Primal iterate sequence $x^k \in \mathbb{R}^n$. -/
  xSeq : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Auxiliary relaxation iterate sequence $y^k \in \mathbb{R}^n$. -/
  ySeq : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Safeguarded multiplier sequence $\bar{\Lambda}^k$. -/
  barMult : ℕ → AugmentedMultipliers n m p
  /-- Penalty parameter sequence $\rho_k > 0$. -/
  rho : ℕ → ℝ
namespace SALMTrace
section TraceAPI
variable {n m p : ℕ}
/-- Step-`k + 1` approximate multiplier tuple along `tr`. -/
noncomputable def approxMult (P : CardinalityProgram n m p) (tr : SALMTrace n m p) (k : ℕ) :
    AugmentedMultipliers n m p :=
  P.salmNextMultipliers (tr.xSeq (k + 1)) (tr.ySeq (k + 1)) (tr.barMult k) (tr.rho k)
theorem approxMult_def (P : CardinalityProgram n m p) (tr : SALMTrace n m p) (k : ℕ) :
    tr.approxMult P k =
      P.salmNextMultipliers (tr.xSeq (k + 1)) (tr.ySeq (k + 1)) (tr.barMult k) (tr.rho k) := rfl
/-- Nonnegativity of `tr.approxMult P k`. -/
theorem approxMult_isNonneg (P : CardinalityProgram n m p) (tr : SALMTrace n m p) (k : ℕ) :
    (tr.approxMult P k).IsNonneg := P.salmNextMultipliers_isNonneg _ _ _ _
/-- Accumulation point `(xStar, yStar)` of the joint iterate sequence `(tr.xSeq k, tr.ySeq k)`. -/
def IsAccumulationPoint (tr : SALMTrace n m p) (xStar yStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  MapClusterPt (WithLp.toLp 2 (xStar, yStar)) atTop (fun k ↦ WithLp.toLp 2 (tr.xSeq k, tr.ySeq k))
theorem isAccumulationPoint_def (tr : SALMTrace n m p) (xStar yStar : EuclideanSpace ℝ (Fin n)) :
    tr.IsAccumulationPoint xStar yStar = MapClusterPt (WithLp.toLp 2 (xStar, yStar)) atTop
      (fun k ↦ WithLp.toLp 2 (tr.xSeq k, tr.ySeq k)) := rfl
@[simp, grind =] theorem isAccumulationPoint_iff {tr : SALMTrace n m p}
    {xStar yStar : EuclideanSpace ℝ (Fin n)} :
    tr.IsAccumulationPoint xStar yStar ↔ MapClusterPt (WithLp.toLp 2 (xStar, yStar)) atTop
      (fun k ↦ WithLp.toLp 2 (tr.xSeq k, tr.ySeq k)) := Iff.rfl
/-- Subsequence characterization of `SALMTrace.IsAccumulationPoint`. -/
theorem isAccumulationPoint_iff_exists_subseq {tr : SALMTrace n m p}
    {xStar yStar : EuclideanSpace ℝ (Fin n)} :
    tr.IsAccumulationPoint xStar yStar ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun r ↦ tr.xSeq (φ r)) atTop (𝓝 xStar) ∧
      Tendsto (fun r ↦ tr.ySeq (φ r)) atTop (𝓝 yStar) := by
  rw [isAccumulationPoint_iff]; refine ⟨fun hcl ↦ ?_, fun ⟨φ, hφ, hx, hy⟩ ↦ ?_⟩
  · obtain ⟨φ, hφ, htend⟩ := hcl.tendsto_subseq
    exact ⟨φ, hφ, ((fstCLM n).continuous.tendsto _).comp htend,
      ((sndCLM n).continuous.tendsto _).comp htend⟩
  · have hjoint : Tendsto ((fun k ↦ WithLp.toLp 2 (tr.xSeq k, tr.ySeq k)) ∘ φ) atTop
        (𝓝 (WithLp.toLp 2 (xStar, yStar))) :=
      ((WithLp.prod_continuous_toLp 2 _ _).tendsto (xStar, yStar)).comp (hx.prodMk_nhds hy)
    exact ClusterPt.mono hjoint.mapClusterPt (Filter.map_mono hφ.tendsto_atTop)
/-- Shifted-index subsequence characterization matching `(tr.xSeq (ψ r + 1), tr.ySeq (ψ r + 1))`. -/
theorem isAccumulationPoint_iff_exists_step_subseq {tr : SALMTrace n m p}
    {xStar yStar : EuclideanSpace ℝ (Fin n)} :
    tr.IsAccumulationPoint xStar yStar ↔ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun r ↦ tr.xSeq (ψ r + 1)) atTop (𝓝 xStar) ∧
      Tendsto (fun r ↦ tr.ySeq (ψ r + 1)) atTop (𝓝 yStar) := by
  rw [isAccumulationPoint_iff_exists_subseq]
  refine ⟨fun ⟨φ, hφ, hx, hy⟩ ↦ ?_, fun ⟨ψ, hψ, hx, hy⟩ ↦
    ⟨fun r ↦ ψ r + 1, fun r₁ r₂ hr ↦ Nat.add_lt_add_right (hψ hr) 1, hx, hy⟩⟩
  let ψ : ℕ → ℕ := fun r ↦ φ (r + 1) - 1
  have h1 : ∀ r, 1 ≤ φ (r + 1) := fun r ↦
    (Nat.succ_le_succ (Nat.zero_le r)).trans (hφ.id_le (r + 1))
  have hψ_eq : ∀ r, ψ r + 1 = φ (r + 1) := fun r ↦ Nat.sub_add_cancel (h1 r)
  have hψ_mono : StrictMono ψ := fun r₁ r₂ hr ↦ by
    have hlt := hφ (Nat.add_lt_add_right hr 1); have hge1 := h1 r₁; dsimp only [ψ]; omega
  have hshift := tendsto_add_atTop_nat 1
  exact ⟨ψ, hψ_mono, by simpa only [Function.comp_def, hψ_eq] using hx.comp hshift,
    by simpa only [Function.comp_def, hψ_eq] using hy.comp hshift⟩
end TraceAPI
end SALMTrace
namespace CardinalityProgram
section SALMConvergenceLemmas
variable {n m p : ℕ}
/-- Valid execution predicate for the Safeguarded Augmented Lagrangian Method (SALM) on `P`. -/
def IsSALMRun (P : CardinalityProgram n m p) (tr : SALMTrace n m p) : Prop :=
  tr.bounds.IsAdmissible ∧ 1 < tr.tau ∧ 1 < tr.sigma ∧ 0 < tr.rho 0 ∧
    (∀ k, 0 ≤ tr.eps k) ∧ Antitone tr.eps ∧ Tendsto tr.eps atTop (𝓝 0) ∧
    (∀ k, (tr.barMult k).MemSafeguardBox tr.bounds) ∧
    (∀ k, ‖∇ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        P.augLagrangian z.ofLp.1 z.ofLp.2 (tr.barMult k) (tr.rho k))
        (WithLp.toLp 2 (tr.xSeq (k + 1), tr.ySeq (k + 1)))‖ ≤ tr.eps k) ∧
    tr.rho 1 = tr.rho 0 ∧ (∀ s, tr.rho (s + 2) =
      if tr.tau * P.salmStepResidual (tr.xSeq (s + 2)) (tr.ySeq (s + 2))
          (tr.barMult (s + 1)) (tr.rho (s + 1)) ≤
        P.salmStepResidual (tr.xSeq (s + 1)) (tr.ySeq (s + 1)) (tr.barMult s) (tr.rho s)
      then tr.rho (s + 1) else tr.sigma * tr.rho (s + 1))
theorem isSALMRun_def (P : CardinalityProgram n m p) (tr : SALMTrace n m p) :
    P.IsSALMRun tr = (tr.bounds.IsAdmissible ∧ 1 < tr.tau ∧ 1 < tr.sigma ∧ 0 < tr.rho 0 ∧
      (∀ k, 0 ≤ tr.eps k) ∧ Antitone tr.eps ∧ Tendsto tr.eps atTop (𝓝 0) ∧
      (∀ k, (tr.barMult k).MemSafeguardBox tr.bounds) ∧
      (∀ k, ‖∇ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
          P.augLagrangian z.ofLp.1 z.ofLp.2 (tr.barMult k) (tr.rho k))
          (WithLp.toLp 2 (tr.xSeq (k + 1), tr.ySeq (k + 1)))‖ ≤ tr.eps k) ∧
      tr.rho 1 = tr.rho 0 ∧ (∀ s, tr.rho (s + 2) =
        if tr.tau * P.salmStepResidual (tr.xSeq (s + 2)) (tr.ySeq (s + 2))
            (tr.barMult (s + 1)) (tr.rho (s + 1)) ≤
          P.salmStepResidual (tr.xSeq (s + 1)) (tr.ySeq (s + 1)) (tr.barMult s) (tr.rho s)
        then tr.rho (s + 1) else tr.sigma * tr.rho (s + 1))) := rfl
@[simp, grind =] theorem isSALMRun_iff {P : CardinalityProgram n m p} {tr : SALMTrace n m p} :
    P.IsSALMRun tr ↔ tr.bounds.IsAdmissible ∧ 1 < tr.tau ∧ 1 < tr.sigma ∧ 0 < tr.rho 0 ∧
      (∀ k, 0 ≤ tr.eps k) ∧ Antitone tr.eps ∧ Tendsto tr.eps atTop (𝓝 0) ∧
      (∀ k, (tr.barMult k).MemSafeguardBox tr.bounds) ∧
      (∀ k, ‖∇ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
          P.augLagrangian z.ofLp.1 z.ofLp.2 (tr.barMult k) (tr.rho k))
          (WithLp.toLp 2 (tr.xSeq (k + 1), tr.ySeq (k + 1)))‖ ≤ tr.eps k) ∧
      tr.rho 1 = tr.rho 0 ∧ (∀ s, tr.rho (s + 2) =
        if tr.tau * P.salmStepResidual (tr.xSeq (s + 2)) (tr.ySeq (s + 2))
            (tr.barMult (s + 1)) (tr.rho (s + 1)) ≤
          P.salmStepResidual (tr.xSeq (s + 1)) (tr.ySeq (s + 1)) (tr.barMult s) (tr.rho s)
        then tr.rho (s + 1) else tr.sigma * tr.rho (s + 1)) := Iff.rfl
/-- Strict positivity `0 < tr.rho k` at every iteration of an `IsSALMRun`. -/
theorem IsSALMRun.rho_pos {P : CardinalityProgram n m p} {tr : SALMTrace n m p}
    (hrun : P.IsSALMRun tr) (k : ℕ) : 0 < tr.rho k := by
  rcases hrun with ⟨_, _, hsig, hrho0, _, _, _, _, _, hrho1, hrec⟩
  induction k with
  | zero => exact hrho0
  | succ k ih =>
    cases k with
    | zero => rwa [hrho1]
    | succ s => rw [hrec s]; split_ifs <;> [exact ih; exact mul_pos (zero_lt_one.trans hsig) ih]
/-- Monotonicity of the penalty sequence `tr.rho` along an `IsSALMRun`. -/
theorem IsSALMRun.monotone_rho {P : CardinalityProgram n m p} {tr : SALMTrace n m p}
    (hrun : P.IsSALMRun tr) : Monotone tr.rho := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hpos := hrun.rho_pos k; rcases hrun with ⟨_, _, hsig, _, _, _, _, _, _, hrho1, hrec⟩
  cases k with
  | zero => exact hrho1.symm.le
  | succ s => rw [hrec s]; split_ifs <;> [exact le_rfl; nlinarith]
/-- Penalty dichotomy for SALM: either `tr.rho` is eventually constant, or `tr.rho → +∞`. -/
theorem IsSALMRun.eventually_rho_eq_or_tendsto_atTop {P : CardinalityProgram n m p}
    {tr : SALMTrace n m p} (hrun : P.IsSALMRun tr) :
    (∃ K, ∀ k ≥ K, tr.rho k = tr.rho K) ∨ Tendsto tr.rho atTop atTop := by
  by_cases hconst : ∃ K, ∀ k ≥ K, tr.rho k = tr.rho K
  · exact Or.inl hconst
  · refine Or.inr ?_
    have hmono := hrun.monotone_rho; rcases hrun with ⟨_, _, hsig, hrho0, _, _, _, _, _, _, hrec⟩
    have hex_expand : ∀ K : ℕ, ∃ s ≥ K, tr.rho (s + 2) = tr.sigma * tr.rho (s + 1) := by
      intro K; by_contra hno; push Not at hno
      have hall_eq : ∀ d : ℕ, tr.rho (K + d + 1) = tr.rho (K + 1) := fun d ↦ by
        induction d with
        | zero => rfl
        | succ d ih =>
          have hstep := hrec (K + d)
          split_ifs at hstep <;> [exact hstep.trans ih;
            exact absurd hstep (hno (K + d) (Nat.le_add_right K d))]
      refine hconst ⟨K + 1, fun k hk ↦ ?_⟩
      have hk_eq : K + (k - (K + 1)) + 1 = k := by omega
      simpa only [hk_eq] using hall_eq (k - (K + 1))
    have hpow : ∀ N : ℕ, ∃ k : ℕ, tr.sigma ^ N * tr.rho 0 ≤ tr.rho k := fun N ↦ by
      induction N with
      | zero => exact ⟨0, by simp⟩
      | succ N ih =>
        obtain ⟨k, hk⟩ := ih; obtain ⟨s, hs, hstep⟩ := hex_expand k
        refine ⟨s + 2, ?_⟩; rw [hstep, pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left (hk.trans (hmono (hs.trans (Nat.le_succ s))))
          (zero_le_one.trans hsig.le)
    have hpow_top := (tendsto_pow_atTop_atTop_of_one_lt hsig).atTop_mul_const hrho0
    rw [Filter.tendsto_atTop] at hpow_top ⊢; intro B
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hpow_top B); obtain ⟨k₀, hk₀⟩ := hpow N
    exact eventually_atTop.2 ⟨k₀, fun k hk ↦ (hN N le_rfl).trans (hk₀.trans (hmono hk))⟩
/-- When `tr.rho` stabilizes from index `K` onward, the step residual converges to `0`. -/
theorem IsSALMRun.tendsto_salmStepResidual_zero_of_eventually_rho_eq
    {P : CardinalityProgram n m p} {tr : SALMTrace n m p} (hrun : P.IsSALMRun tr)
    {K : ℕ} (hK : ∀ k ≥ K, tr.rho k = tr.rho K) :
    Tendsto (fun k ↦ P.salmStepResidual (tr.xSeq (k + 1)) (tr.ySeq (k + 1))
      (tr.barMult k) (tr.rho k)) atTop (𝓝 0) := by
  let res : ℕ → ℝ := fun k ↦
    P.salmStepResidual (tr.xSeq (k + 1)) (tr.ySeq (k + 1)) (tr.barMult k) (tr.rho k)
  have hpos_rho := hrun.rho_pos; rcases hrun with ⟨_, htau, hsig, _, _, _, _, _, _, _, hrec⟩
  have htau_pos : 0 < tr.tau := zero_lt_one.trans htau
  have hcontr : ∀ s ≥ K, res (s + 1) ≤ (1 / tr.tau) * res s := fun s hs ↦ by
    have heq1 := hK (s + 1) (hs.trans (Nat.le_succ s))
    have heq2 := hK (s + 2) (hs.trans (Nat.le_add_right s 2)); have hstep := hrec s
    split_ifs at hstep with hcond
    · rw [one_div, le_inv_mul_iff₀ htau_pos]; exact hcond
    · linarith [lt_mul_of_one_lt_left (hpos_rho (s + 1)) hsig, heq1, heq2, hstep]
  have hgeom : ∀ d : ℕ, res (K + d) ≤ (1 / tr.tau) ^ d * res K := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      calc res (K + (d + 1)) = res ((K + d) + 1) := by ring_nf
        _ ≤ (1 / tr.tau) * res (K + d) := hcontr (K + d) (Nat.le_add_right K d)
        _ ≤ (1 / tr.tau) * ((1 / tr.tau) ^ d * res K) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (1 / tr.tau) ^ (d + 1) * res K := by rw [pow_succ', mul_assoc]
  have htend_shift : Tendsto (fun d : ℕ ↦ res (K + d)) atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun d : ℕ ↦ (1 / tr.tau) ^ d * res K) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one htau_pos).2 htau)).mul_const (res K)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow0
      (Eventually.of_forall fun _ ↦ P.salmStepResidual_nonneg _ _ _ _) (Eventually.of_forall hgeom)
  rw [← tendsto_add_atTop_iff_nat K]; simpa only [Nat.add_comm] using htend_shift
private lemma norm_fst_le_toLp (u v : EuclideanSpace ℝ (Fin n)) :
    ‖u‖ ≤ ‖(WithLp.toLp 2 (u, v) : JointSpace n)‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖u‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2; linarith [sq_nonneg ‖v‖]
/-- Along any `IsSALMRun` of a smooth `P`, the primal stationarity residual converges to `0`. -/
theorem IsSALMRun.tendsto_primalGradResidual_zero {P : CardinalityProgram n m p}
    (hP : P.IsSmooth) {tr : SALMTrace n m p} (hrun : P.IsSALMRun tr) :
    Tendsto (fun k ↦ ∇ P.obj (tr.xSeq (k + 1)) +
      P.gradCombo (tr.xSeq (k + 1)) (tr.approxMult P k).lam (tr.approxMult P k).mu +
      hadamardProd (tr.approxMult P k).gam (tr.ySeq (k + 1))) atTop (𝓝 0) := by
  have hpos := hrun.rho_pos; rcases hrun with ⟨_, _, _, _, _, _, heps0, _, hgrad, _, _⟩
  refine tendsto_zero_iff_norm_tendsto_zero.2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds heps0
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun k ↦ ?_))
  have hgk := hgrad k
  rw [P.gradient_augLagrangian hP (tr.xSeq (k + 1)) (tr.ySeq (k + 1)) (tr.barMult k) (hpos k)]
    at hgk
  exact (norm_fst_le_toLp _ _).trans hgk
/-- Along any step-subsequence converging to a relaxed-feasible `(xStar, yStar)`, every inactive
inequality multiplier `(tr.approxMult P (ψ r)).lam i` (`i ∉ P.activeIneq xStar`) vanishes
eventually. -/
theorem IsSALMRun.eventually_approxMult_lam_eq_zero {P : CardinalityProgram n m p}
    (hP : P.IsSmooth) {tr : SALMTrace n m p} (hrun : P.IsSALMRun tr)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {xStar yStar : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto (fun r ↦ tr.xSeq (ψ r + 1)) atTop (𝓝 xStar))
    (hfeas : P.IsRelaxFeasible xStar yStar) {i : Fin m} (hi : i ∉ P.activeIneq xStar) :
    ∀ᶠ r in atTop, (tr.approxMult P (ψ r)).lam i = 0 := by
  have hneg : P.ineqCon i xStar < 0 := hfeas.isFeasible.ineqCon_lt_zero_of_notMem_activeIneq hi
  have hgi_half : ∀ᶠ r in atTop, P.ineqCon i (tr.xSeq (ψ r + 1)) < P.ineqCon i xStar / 2 :=
    (((hP.continuous_ineqCon i).tendsto xStar).comp hx).eventually (Iio_mem_nhds (by linarith))
  rcases hrun.eventually_rho_eq_or_tendsto_atTop with ⟨K, hK⟩ | hrho_top
  · have hres0 : Tendsto (fun r ↦ P.salmStepResidual (tr.xSeq (ψ r + 1)) (tr.ySeq (ψ r + 1))
        (tr.barMult (ψ r)) (tr.rho (ψ r))) atTop (𝓝 0) :=
      (hrun.tendsto_salmStepResidual_zero_of_eventually_rho_eq hK).comp hψ.tendsto_atTop
    have hρK_pos := hrun.rho_pos K; have hbar_nn : ∀ r, 0 ≤ (tr.barMult (ψ r)).lam i :=
      fun r ↦ (hrun.2.2.2.2.2.2.2.1 (ψ r)).isNonneg.1 i
    filter_upwards [hgi_half, hres0.eventually (Iio_mem_nhds (by linarith :
        0 < -P.ineqCon i xStar / 2)),
      hψ.tendsto_atTop.eventually (eventually_ge_atTop K)] with r hgi hres hKr
    have hρ_eq := hK (ψ r) hKr
    have hres_K : P.salmStepResidual (tr.xSeq (ψ r + 1)) (tr.ySeq (ψ r + 1))
        (tr.barMult (ψ r)) (tr.rho K) < -P.ineqCon i xStar / 2 := by
      simpa only [Function.comp_def, hρ_eq] using hres
    have hcoord : |P.salmU (tr.xSeq (ψ r + 1)) (tr.barMult (ψ r)) (tr.rho K) i| ≤
        ‖P.salmU (tr.xSeq (ψ r + 1)) (tr.barMult (ψ r)) (tr.rho K)‖ := by
      simpa using PiLp.norm_apply_le (P.salmU (tr.xSeq (ψ r + 1)) (tr.barMult (ψ r)) (tr.rho K)) i
    have hUi_le := hcoord.trans (P.norm_salmU_le_salmStepResidual (tr.xSeq (ψ r + 1))
      (tr.ySeq (ψ r + 1)) (tr.barMult (ψ r)) (tr.rho K))
    have hUi_val : P.salmU (tr.xSeq (ψ r + 1)) (tr.barMult (ψ r)) (tr.rho K) i =
        (1 / tr.rho K) * (tr.barMult (ψ r)).lam i := by
      rw [salmU_apply]; refine min_eq_right ?_; by_contra hlt; push Not at hlt
      rw [salmU_apply, min_eq_left hlt.le, abs_of_pos (by linarith)] at hUi_le; linarith
    have hdiv_lt : (1 / tr.rho K) * (tr.barMult (ψ r)).lam i < -P.ineqCon i xStar / 2 := by
      rw [hUi_val, abs_of_nonneg (mul_nonneg (by positivity) (hbar_nn r))] at hUi_le
      exact hUi_le.trans_lt hres_K
    have hbar_lt : (tr.barMult (ψ r)).lam i < tr.rho K * (-P.ineqCon i xStar / 2) := by
      have hmul := mul_lt_mul_of_pos_left hdiv_lt hρK_pos
      have hcancel : tr.rho K * ((1 / tr.rho K) * (tr.barMult (ψ r)).lam i) =
          (tr.barMult (ψ r)).lam i := by field_simp [hρK_pos.ne']
      linarith
    have h1 := mul_lt_mul_of_pos_left hgi hρK_pos
    simp only [SALMTrace.approxMult_def, salmNextMultipliers_lam, vecPosPart_apply,
      PiLp.add_apply, PiLp.smul_apply, ineqVec_apply, smul_eq_mul, hρ_eq]
    exact max_eq_right (by linarith)
  · have hc_pos : 0 < -P.ineqCon i xStar / 2 := by linarith
    filter_upwards [hgi_half, (hrho_top.comp hψ.tendsto_atTop).eventually
      (eventually_ge_atTop (tr.bounds.lamMax / (-P.ineqCon i xStar / 2)))] with r hgi hρ_ge
    have hρ_pos := hrun.rho_pos (ψ r); have hbar_le := ((hrun.2.2.2.2.2.2.2.1 (ψ r)).1 i).2
    have hmul1 : tr.bounds.lamMax ≤ tr.rho (ψ r) * (-P.ineqCon i xStar / 2) :=
      (div_le_iff₀ hc_pos).1 hρ_ge
    have hmul2 := mul_le_mul_of_nonneg_left hgi.le hρ_pos.le
    simp only [SALMTrace.approxMult_def, salmNextMultipliers_lam, vecPosPart_apply,
      PiLp.add_apply, PiLp.smul_apply, ineqVec_apply, smul_eq_mul]
    exact max_eq_right (by linarith)
private lemma norm_grad_penalty_diff_le {P : CardinalityProgram n m p} (hP : P.IsSmooth)
    (x y : EuclideanSpace ℝ (Fin n)) {barΛ : AugmentedMultipliers n m p} {B : SafeguardBounds}
    (hbar : barΛ.MemSafeguardBox B) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖∇ (fun z : JointSpace n ↦ ρ * P.augPenalty z.ofLp.1 z.ofLp.2 barΛ ρ) (WithLp.toLp 2 (x, y)) -
      ∇ (fun z : JointSpace n ↦ ρ * P.pureRelaxPenalty z.ofLp.1 z.ofLp.2) (WithLp.toLp 2 (x, y))‖ ≤
      ((∑ i : Fin m, max B.lamMax 0 * ‖∇ (P.ineqCon i) x‖) +
        (∑ j : Fin p, max |B.muMin| |B.muMax| * ‖∇ (P.eqCon j) x‖) +
        (Real.sqrt n * max |B.gamMin| |B.gamMax|) * ‖y‖) +
      ((Real.sqrt n * max |B.gamMin| |B.gamMax|) * ‖x‖ +
        max B.deltaMax 0 * ‖onesVec n‖ + Real.sqrt n * max B.etaMax 0) := by
  rw [P.gradient_rho_mul_augPenalty hP x y barΛ hρ, P.gradient_rho_mul_pureRelaxPenalty hP x y hρ]
  set Λ := P.salmNextMultipliers x y barΛ ρ; set Λ₀ := P.salmNextMultipliers x y 0 ρ
  set u₁ := (P.gradCombo x Λ.lam Λ.mu + hadamardProd Λ.gam y) -
    (P.gradCombo x Λ₀.lam Λ₀.mu + hadamardProd Λ₀.gam y)
  set u₂ := (hadamardProd Λ.gam x - Λ.delta • onesVec n + Λ.eta) -
    (hadamardProd Λ₀.gam x - Λ₀.delta • onesVec n + Λ₀.eta)
  have hnorm_sum : ‖(WithLp.toLp 2 (u₁, u₂) : JointSpace n)‖ ≤ ‖u₁‖ + ‖u₂‖ := by
    refine le_of_sq_le_sq ?_ (add_nonneg (norm_nonneg u₁) (norm_nonneg u₂))
    rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 ≤ (‖u₁‖ + ‖u₂‖) ^ 2
    nlinarith [norm_nonneg u₁, norm_nonneg u₂]
  have hsub_eq : WithLp.toLp 2 (P.gradCombo x Λ.lam Λ.mu + hadamardProd Λ.gam y,
        hadamardProd Λ.gam x - Λ.delta • onesVec n + Λ.eta) -
      WithLp.toLp 2 (P.gradCombo x Λ₀.lam Λ₀.mu + hadamardProd Λ₀.gam y,
        hadamardProd Λ₀.gam x - Λ₀.delta • onesVec n + Λ₀.eta) = WithLp.toLp 2 (u₁, u₂) := rfl
  rw [hsub_eq]; refine hnorm_sum.trans (add_le_add ?_ ?_)
  · have hgc : P.gradCombo x Λ.lam Λ.mu - P.gradCombo x Λ₀.lam Λ₀.mu =
        (∑ i, (Λ.lam i - Λ₀.lam i) • ∇ (P.ineqCon i) x) + (∑ j, barΛ.mu j • ∇ (P.eqCon j) x) := by
      rw [gradCombo_def, gradCombo_def, add_sub_add_comm, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hμ : Λ.mu j - Λ₀.mu j = barΛ.mu j := by simp [Λ, Λ₀, salmNextMultipliers_mu]
        rw [← sub_smul, hμ]
    have hhd : hadamardProd Λ.gam y - hadamardProd Λ₀.gam y = hadamardProd barΛ.gam y := by
      ext k; simp [Λ, Λ₀, salmNextMultipliers_gam]; ring
    have hu₁ : u₁ = (∑ i, (Λ.lam i - Λ₀.lam i) • ∇ (P.ineqCon i) x) +
        (∑ j, barΛ.mu j • ∇ (P.eqCon j) x) + hadamardProd barΛ.gam y := by
      dsimp only [u₁]; rw [add_sub_add_comm, hgc, hhd]
    rw [hu₁]; have hlam_sum : ‖∑ i, (Λ.lam i - Λ₀.lam i) • ∇ (P.ineqCon i) x‖ ≤
        ∑ i, max B.lamMax 0 * ‖∇ (P.ineqCon i) x‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        have hlip : |Λ.lam i - Λ₀.lam i| ≤ |barΛ.lam i| := by
          simpa [Λ, Λ₀, salmNextMultipliers_lam] using
            abs_max_zero_sub_max_zero_le (ρ * P.ineqCon i x) (barΛ.lam i)
        exact mul_le_mul_of_nonneg_right (hlip.trans (hbar.abs_lam_le i)) (norm_nonneg _))
    have hmu_sum : ‖∑ j, barΛ.mu j • ∇ (P.eqCon j) x‖ ≤
        ∑ j, max |B.muMin| |B.muMax| * ‖∇ (P.eqCon j) x‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hbar.abs_mu_le j) (norm_nonneg _))
    have hgam_y := (norm_hadamardProd_le barΛ.gam y).trans
      (mul_le_mul_of_nonneg_right hbar.norm_gam_le (norm_nonneg _))
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add hlam_sum hmu_sum) hgam_y)
  · have hu₂ : u₂ = hadamardProd barΛ.gam x - (Λ.delta - Λ₀.delta) • onesVec n +
        (Λ.eta - Λ₀.eta) := by ext k; simp [u₂, Λ, Λ₀, salmNextMultipliers_gam]; ring
    rw [hu₂]; have hgam_x := (norm_hadamardProd_le barΛ.gam x).trans
      (mul_le_mul_of_nonneg_right hbar.norm_gam_le (norm_nonneg _))
    have hdel : ‖(Λ.delta - Λ₀.delta) • onesVec n‖ ≤ max B.deltaMax 0 * ‖onesVec n‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hlip : |Λ.delta - Λ₀.delta| ≤ |barΛ.delta| := by
        simpa [Λ, Λ₀, salmNextMultipliers_delta] using abs_max_zero_sub_max_zero_le
          (ρ * ((n : ℝ) - (P.sparsityBound : ℝ) - ⟪onesVec n, y⟫_ℝ)) barΛ.delta
      exact mul_le_mul_of_nonneg_right (hlip.trans hbar.abs_delta_le) (norm_nonneg _)
    have heta : ‖Λ.eta - Λ₀.eta‖ ≤ Real.sqrt n * max B.etaMax 0 := by
      refine (le_of_sq_le_sq ?_ (norm_nonneg _)).trans hbar.norm_eta_le
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hlip : |(Λ.eta - Λ₀.eta) l| ≤ |barΛ.eta l| := by
        simpa [Λ, Λ₀, salmNextMultipliers_eta] using
          abs_max_zero_sub_max_zero_le (ρ * (y l - 1)) (barΛ.eta l)
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hlip 2
    exact ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
      (add_le_add (add_le_add hgam_x hdel) heta)
/-- Along any convergent step-subsequence `(tr.xSeq (ψ r + 1), tr.ySeq (ψ r + 1)) → (xStar,
yStar)` of an `IsSALMRun` on a smooth `P`, `tr.rho (ψ r) * ‖∇ pureRelaxPenalty‖` is uniformly
bounded. -/
theorem IsSALMRun.exists_bound_rho_mul_norm_grad_pureRelaxPenalty
    {P : CardinalityProgram n m p} (hP : P.IsSmooth) {tr : SALMTrace n m p}
    (hrun : P.IsSALMRun tr) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {xStar yStar : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto (fun r ↦ tr.xSeq (ψ r + 1)) atTop (𝓝 xStar))
    (hy : Tendsto (fun r ↦ tr.ySeq (ψ r + 1)) atTop (𝓝 yStar)) : ∃ M > (0 : ℝ), ∀ r,
      tr.rho (ψ r) * ‖∇ (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        P.pureRelaxPenalty z.ofLp.1 z.ofLp.2)
        (WithLp.toLp 2 (tr.xSeq (ψ r + 1), tr.ySeq (ψ r + 1)))‖ ≤ M := by
  let B := tr.bounds
  let upperSeq : ℕ → ℝ := fun r ↦
    let x := tr.xSeq (ψ r + 1); let y := tr.ySeq (ψ r + 1)
    tr.eps (ψ r) + ‖∇ P.obj x‖ + (((∑ i : Fin m, max B.lamMax 0 * ‖∇ (P.ineqCon i) x‖) +
      (∑ j : Fin p, max |B.muMin| |B.muMax| * ‖∇ (P.eqCon j) x‖) +
      (Real.sqrt n * max |B.gamMin| |B.gamMax|) * ‖y‖) +
      ((Real.sqrt n * max |B.gamMin| |B.gamMax|) * ‖x‖ +
        max B.deltaMax 0 * ‖onesVec n‖ + Real.sqrt n * max B.etaMax 0))
  have hlim_eps := hrun.2.2.2.2.2.2.1.comp hψ.tendsto_atTop
  have hlim_f := ((continuous_norm.comp hP.continuous_gradient_obj).tendsto xStar).comp hx
  have hlim_g : Tendsto (fun r ↦ ∑ i : Fin m, max B.lamMax 0 *
      ‖∇ (P.ineqCon i) (tr.xSeq (ψ r + 1))‖) atTop
      (𝓝 (∑ i : Fin m, max B.lamMax 0 * ‖∇ (P.ineqCon i) xStar‖)) :=
    tendsto_sum_finset Finset.univ fun i _ ↦ tendsto_const_nhds.mul
      (((continuous_norm.comp (hP.continuous_gradient_ineqCon i)).tendsto xStar).comp hx)
  have hlim_h : Tendsto (fun r ↦ ∑ j : Fin p, max |B.muMin| |B.muMax| *
      ‖∇ (P.eqCon j) (tr.xSeq (ψ r + 1))‖) atTop
      (𝓝 (∑ j : Fin p, max |B.muMin| |B.muMax| * ‖∇ (P.eqCon j) xStar‖)) :=
    tendsto_sum_finset Finset.univ fun j _ ↦ tendsto_const_nhds.mul
      (((continuous_norm.comp (hP.continuous_gradient_eqCon j)).tendsto xStar).comp hx)
  have hlim_tot : Tendsto upperSeq atTop (𝓝 (0 + ‖∇ P.obj xStar‖ +
      (((∑ i : Fin m, max B.lamMax 0 * ‖∇ (P.ineqCon i) xStar‖) +
        (∑ j : Fin p, max |B.muMin| |B.muMax| * ‖∇ (P.eqCon j) xStar‖) +
        (Real.sqrt n * max |B.gamMin| |B.gamMax|) * ‖yStar‖) +
      ((Real.sqrt n * max |B.gamMin| |B.gamMax|) * ‖xStar‖ +
        max B.deltaMax 0 * ‖onesVec n‖ + Real.sqrt n * max B.etaMax 0)))) :=
    (hlim_eps.add hlim_f).add (((hlim_g.add hlim_h).add (tendsto_const_nhds.mul hy.norm)).add
      (((tendsto_const_nhds.mul hx.norm).add tendsto_const_nhds).add tendsto_const_nhds))
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto upperSeq hlim_tot).subset_closedBall 0
  refine ⟨max R 0 + 1, by positivity, fun r ↦ ?_⟩
  have hup_le : upperSeq r ≤ max R 0 + 1 := by
    have hmem := hR ⟨r, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    linarith [le_abs_self (upperSeq r), le_max_left R 0]
  refine le_trans ?_ hup_le; set x := tr.xSeq (ψ r + 1); set y := tr.ySeq (ψ r + 1)
  set barΛ := tr.barMult (ψ r); set ρ := tr.rho (ψ r); have hρ := hrun.rho_pos (ψ r)
  have hL_le : ‖∇ (fun z : JointSpace n ↦ P.augLagrangian z.ofLp.1 z.ofLp.2 barΛ ρ)
      (WithLp.toLp 2 (x, y))‖ ≤ tr.eps (ψ r) := hrun.2.2.2.2.2.2.2.2.1 (ψ r)
  have hsplit_L : ∇ (fun z : JointSpace n ↦ P.augLagrangian z.ofLp.1 z.ofLp.2 barΛ ρ)
      (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (∇ P.obj x, 0) +
        ∇ (fun z : JointSpace n ↦ ρ * P.augPenalty z.ofLp.1 z.ofLp.2 barΛ ρ)
          (WithLp.toLp 2 (x, y)) := by
    rw [P.gradient_augLagrangian hP x y barΛ hρ, P.gradient_rho_mul_augPenalty hP x y barΛ hρ]
    apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_ <;> ext k <;> simp [add_assoc]
  have hp_le : ‖∇ (fun z : JointSpace n ↦ ρ * P.augPenalty z.ofLp.1 z.ofLp.2 barΛ ρ)
      (WithLp.toLp 2 (x, y))‖ ≤ tr.eps (ψ r) + ‖∇ P.obj x‖ := by
    have hnorm_obj : ‖(WithLp.toLp 2 (∇ P.obj x, (0 : EuclideanSpace ℝ (Fin n))) : JointSpace n)‖ =
        ‖∇ P.obj x‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; simp
    have htri := norm_sub_le
      (∇ (fun z : JointSpace n ↦ P.augLagrangian z.ofLp.1 z.ofLp.2 barΛ ρ) (WithLp.toLp 2 (x, y)))
      (WithLp.toLp 2 (∇ P.obj x, (0 : EuclideanSpace ℝ (Fin n))))
    have hsub : ∇ (fun z : JointSpace n ↦ P.augLagrangian z.ofLp.1 z.ofLp.2 barΛ ρ)
          (WithLp.toLp 2 (x, y)) - WithLp.toLp 2 (∇ P.obj x, (0 : EuclideanSpace ℝ (Fin n))) =
        ∇ (fun z : JointSpace n ↦ ρ * P.augPenalty z.ofLp.1 z.ofLp.2 barΛ ρ)
          (WithLp.toLp 2 (x, y)) := by rw [hsplit_L, add_sub_cancel_left]
    rw [hsub, hnorm_obj] at htri; exact htri.trans (add_le_add hL_le le_rfl)
  have hsc : ρ * ‖∇ (fun z : JointSpace n ↦ P.pureRelaxPenalty z.ofLp.1 z.ofLp.2)
      (WithLp.toLp 2 (x, y))‖ = ‖∇ (fun z : JointSpace n ↦ ρ * P.pureRelaxPenalty z.ofLp.1 z.ofLp.2)
        (WithLp.toLp 2 (x, y))‖ := by
    rw [← P.smul_gradient_pureRelaxPenalty hP ρ (WithLp.toLp 2 (x, y)), norm_smul,
      Real.norm_of_nonneg hρ.le]
  rw [hsc]
  have htri2 := norm_sub_le
    (∇ (fun z : JointSpace n ↦ ρ * P.augPenalty z.ofLp.1 z.ofLp.2 barΛ ρ) (WithLp.toLp 2 (x, y)))
    (∇ (fun z : JointSpace n ↦ ρ * P.augPenalty z.ofLp.1 z.ofLp.2 barΛ ρ) (WithLp.toLp 2 (x, y)) -
      ∇ (fun z : JointSpace n ↦ ρ * P.pureRelaxPenalty z.ofLp.1 z.ofLp.2) (WithLp.toLp 2 (x, y)))
  rw [sub_sub_cancel] at htri2; exact htri2.trans (add_le_add hp_le
    (norm_grad_penalty_diff_le hP x y (hrun.2.2.2.2.2.2.2.1 (ψ r)) hρ))
/-- Under a gradient KL inequality for `P.pureRelaxPenalty` at a relaxed-feasible limit `(xStar,
yStar)`, `tr.rho (ψ r) * ‖hadamardProd (tr.xSeq (ψ r + 1)) (tr.ySeq (ψ r + 1))‖ ^ 2 → 0` and
`(tr.approxMult P (ψ r)).gam l * tr.ySeq (ψ r + 1) l → 0` for `l ∈ nonzeroSupport xStar`. -/
theorem IsSALMRun.tendsto_rho_mul_sq_hadamard_zero_of_kl
    {P : CardinalityProgram n m p} (hP : P.IsSmooth) {tr : SALMTrace n m p}
    (hrun : P.IsSALMRun tr) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {xStar yStar : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto (fun r ↦ tr.xSeq (ψ r + 1)) atTop (𝓝 xStar))
    (hy : Tendsto (fun r ↦ tr.ySeq (ψ r + 1)) atTop (𝓝 yStar))
    (hfeas : P.IsRelaxFeasible xStar yStar)
    (hkl : ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
        ‖z - WithLp.toLp 2 (xStar, yStar)‖ ≤ ε →
        C * |P.pureRelaxPenalty z.ofLp.1 z.ofLp.2 - P.pureRelaxPenalty xStar yStar| ^ θ ≤
          ‖∇ (fun w ↦ P.pureRelaxPenalty w.ofLp.1 w.ofLp.2) z‖) :
    Tendsto (fun r ↦ tr.rho (ψ r) *
        ‖hadamardProd (tr.xSeq (ψ r + 1)) (tr.ySeq (ψ r + 1))‖ ^ 2) atTop (𝓝 0) ∧
      ∀ l ∈ nonzeroSupport xStar,
        Tendsto (fun r ↦ (tr.approxMult P (ψ r)).gam l * tr.ySeq (ψ r + 1) l) atTop (𝓝 0) := by
  obtain ⟨M, _, hM_bound⟩ := hrun.exists_bound_rho_mul_norm_grad_pureRelaxPenalty hP hψ hx hy
  obtain ⟨ε, hε, C, hC, θ, hθ, hkl_ineq⟩ := hkl
  let zSeq : ℕ → JointSpace n := fun r ↦ WithLp.toLp 2 (tr.xSeq (ψ r + 1), tr.ySeq (ψ r + 1))
  let zStar : JointSpace n := WithLp.toLp 2 (xStar, yStar)
  have hz_tend : Tendsto zSeq atTop (𝓝 zStar) :=
    ((WithLp.prod_continuous_toLp 2 _ _).tendsto (xStar, yStar)).comp (hx.prodMk_nhds hy)
  have hpStar : P.pureRelaxPenalty xStar yStar = 0 := P.pureRelaxPenalty_eq_zero_iff.2 hfeas
  let pSeq : ℕ → ℝ := fun r ↦ P.pureRelaxPenalty (tr.xSeq (ψ r + 1)) (tr.ySeq (ψ r + 1))
  have hp_tend : Tendsto pSeq atTop (𝓝 0) := by
    have hcomp := (hP.contDiff_pureRelaxPenalty.continuous.tendsto zStar).comp hz_tend
    simpa only [Function.comp_def, zSeq, zStar, WithLp.ofLp_toLp, pSeq, hpStar] using hcomp
  have hz_ball : ∀ᶠ r in atTop, ‖zSeq r - zStar‖ ≤ ε :=
    ((tendsto_iff_norm_sub_tendsto_zero.1 hz_tend).eventually (Iio_mem_nhds hε)).mono
      fun _ hr ↦ hr.le
  have h1mθ_pos : 0 < 1 - θ := sub_pos.2 hθ.2
  have hrpow_tend : Tendsto (fun r ↦ 2 * C⁻¹ * M * (pSeq r) ^ (1 - θ)) atTop (𝓝 0) := by
    have h0 := ((Real.continuous_rpow_const h1mθ_pos.le).tendsto 0).comp hp_tend
    rw [Real.zero_rpow h1mθ_pos.ne'] at h0
    simpa [Function.comp_def] using h0.const_mul (2 * C⁻¹ * M)
  have hhad_tend : Tendsto (fun r ↦ tr.rho (ψ r) *
      ‖hadamardProd (tr.xSeq (ψ r + 1)) (tr.ySeq (ψ r + 1))‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow_tend
      (Eventually.of_forall fun r ↦ mul_nonneg (hrun.rho_pos (ψ r)).le (sq_nonneg _))
      (hz_ball.mono fun r hr ↦ ?_)
    have hρ_pos := hrun.rho_pos (ψ r); have hp_nn : 0 ≤ pSeq r := P.pureRelaxPenalty_nonneg _ _
    have hhad_le : tr.rho (ψ r) * ‖hadamardProd (tr.xSeq (ψ r + 1)) (tr.ySeq (ψ r + 1))‖ ^ 2 ≤
        2 * (tr.rho (ψ r) * pSeq r) := by
      have hmul := mul_le_mul_of_nonneg_left
        (P.half_sq_norm_hadamardProd_le_pureRelaxPenalty (tr.xSeq (ψ r + 1)) (tr.ySeq (ψ r + 1)))
        hρ_pos.le
      dsimp only [pSeq]; linarith
    have hrho_p_le : tr.rho (ψ r) * pSeq r ≤ C⁻¹ * M * (pSeq r) ^ (1 - θ) := by
      rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
      · rw [← hp0, mul_zero, Real.zero_rpow h1mθ_pos.ne', mul_zero]
      · have hkl_r := hkl_ineq (zSeq r) hr; rw [hpStar, sub_zero, abs_of_pos hp_pos] at hkl_r
        have hmul_p := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hkl_r hρ_pos.le).trans (hM_bound r))
          (Real.rpow_nonneg hp_pos.le (1 - θ))
        have hrpow_add : (pSeq r) ^ θ * (pSeq r) ^ (1 - θ) = pSeq r := by
          rw [← Real.rpow_add hp_pos, add_sub_cancel, Real.rpow_one]
        have hrew : tr.rho (ψ r) * (C * (pSeq r) ^ θ) * (pSeq r) ^ (1 - θ) =
            C * (tr.rho (ψ r) * pSeq r) := by
          calc tr.rho (ψ r) * (C * (pSeq r) ^ θ) * (pSeq r) ^ (1 - θ)
              = C * tr.rho (ψ r) * ((pSeq r) ^ θ * (pSeq r) ^ (1 - θ)) := by ring
            _ = C * (tr.rho (ψ r) * pSeq r) := by rw [hrpow_add, mul_assoc]
        rw [hrew] at hmul_p; have hmul_C := mul_le_mul_of_nonneg_left hmul_p (inv_pos.2 hC).le
        rw [inv_mul_cancel_left₀ hC.ne'] at hmul_C; linarith
    linarith
  refine ⟨hhad_tend, fun l hl ↦ ?_⟩
  have hxl_ne := mem_nonzeroSupport_iff.1 hl
  have hyl_zero := hfeas.eq_zero_of_mem_nonzeroSupport hl
  have hxl_tend : Tendsto (fun r ↦ tr.xSeq (ψ r + 1) l) atTop (𝓝 (xStar l)) := by
    simpa [Function.comp_def] using ((EuclideanSpace.proj l).continuous.tendsto xStar).comp hx
  have hyl_tend : Tendsto (fun r ↦ tr.ySeq (ψ r + 1) l) atTop (𝓝 0) := by
    simpa [Function.comp_def, hyl_zero] using
      ((EuclideanSpace.proj l).continuous.tendsto yStar).comp hy
  have hcoord_tend : Tendsto (fun r ↦ tr.rho (ψ r) *
      (tr.xSeq (ψ r + 1) l * tr.ySeq (ψ r + 1) l) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhad_tend
      (Eventually.of_forall fun r ↦ mul_nonneg (hrun.rho_pos (ψ r)).le (sq_nonneg _))
      (Eventually.of_forall fun r ↦ mul_le_mul_of_nonneg_left ?_ (hrun.rho_pos (ψ r)).le)
    rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.single_le_sum
      (f := fun k ↦ hadamardProd (tr.xSeq (ψ r + 1)) (tr.ySeq (ψ r + 1)) k ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ l)
  have hterm1 : Tendsto (fun r ↦ tr.rho (ψ r) * tr.xSeq (ψ r + 1) l *
      (tr.ySeq (ψ r + 1) l) ^ 2) atTop (𝓝 0) := by
    have hprod_tend : Tendsto (fun r ↦ (tr.xSeq (ψ r + 1) l)⁻¹ *
        (tr.rho (ψ r) * (tr.xSeq (ψ r + 1) l * tr.ySeq (ψ r + 1) l) ^ 2)) atTop (𝓝 0) := by
      simpa using (hxl_tend.inv₀ hxl_ne).mul hcoord_tend
    refine hprod_tend.congr' ((hxl_tend.eventually_ne hxl_ne).mono fun r hne ↦ ?_)
    field_simp [hne]
  have hterm2 : Tendsto (fun r ↦ (tr.barMult (ψ r)).gam l * tr.ySeq (ψ r + 1) l) atTop (𝓝 0) := by
    let G := max |tr.bounds.gamMin| |tr.bounds.gamMax|
    have habs_tend : Tendsto (fun r ↦ G * |tr.ySeq (ψ r + 1) l|) atTop (𝓝 0) := by
      simpa using hyl_tend.abs.const_mul G
    refine tendsto_zero_iff_norm_tendsto_zero.2
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds habs_tend
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun r ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hrun.2.2.2.2.2.2.2.1 (ψ r)).abs_gam_le l) (abs_nonneg _)
  have hsum_tend := hterm1.add hterm2; rw [add_zero] at hsum_tend
  refine hsum_tend.congr fun r ↦ ?_
  simp only [SALMTrace.approxMult_def, salmNextMultipliers_gam, PiLp.add_apply, PiLp.smul_apply,
    hadamardProd_apply, smul_eq_mul]; ring
end SALMConvergenceLemmas
end CardinalityProgram
end Papers.arxiv_2110_01220
