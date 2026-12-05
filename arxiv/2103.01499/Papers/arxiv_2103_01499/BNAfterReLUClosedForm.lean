module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolga Ergen, Arda Sahiner, Batu Ozturkler,
   John Pauly, Morteza Mardani, Mert Pilanci, "Demystifying Batch Normalization in ReLU
   Networks: Equivalent Convex Optimization Models and Implicit Regularization",
   arXiv:2103.01499 (v3, ICLR 2022), https://arxiv.org/abs/2103.01499. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2103_01499.ScalingAndDuality

import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Batch Normalization After ReLU: Scaling, Weak Duality, and Closed-Form Solution

Formalization of two-layer scalar-output ReLU networks with full-batch Batch Normalization (BN)
applied after the ReLU activation (`BN((X w_j)_+)`), covering:
- BN-after-ReLU rescaling invariance (`p₂^* = p_{2s}^*`) and weak duality (`d₂^* ≤ p_{2s}^*`),
- single-neuron closed-form optimal parameters and strong duality in the full row-rank regime
  (`n ≤ d`).

## Source correspondence

Corresponds to `iclr2022_conference.tex` (`arXiv:2103.01499v3`, ICLR 2022),
Appendix G (lines 1678–1728): Theorem G.2.
See `Papers/arxiv-2103.01499/BNAfterReLUConvexProgram.lean` and `README.md#formalization-notes`
for the repaired finite-dimensional convex program (Theorem G.1).
-/

public section
noncomputable section
namespace Papers.arxiv_2103_01499

open Matrix NeuralNetwork
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 0. Internal Linear-Algebra and Scaling Helpers -/

private lemma toEuclideanLin_pinv_cancel {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : A.rank = n) (b : EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin (A.pinv.toEuclideanLin b) = b := by
  have hfin : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin A, hA, finrank_euclideanSpace_fin]
  obtain ⟨x, hx⟩ := show b ∈ LinearMap.range A.toEuclideanLin from
    Submodule.eq_top_of_finrank_eq hfin ▸ Submodule.mem_top
  have hmul : ∃ x' : Fin m → ℝ, A *ᵥ x' = b.ofLp :=
    ⟨x.ofLp, by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hx⟩
  have hpinv : A *ᵥ (A.pinv *ᵥ b.ofLp) = b.ofLp :=
    (Matrix.isMoorePenroseInverse_pinv A).isInnerInverse.exists_mulVec_eq_iff.mp hmul
  ext i; simpa [Matrix.toLpLin_apply] using congrFun hpinv i

private lemma ciInf_add_scaled_penalty {α : Type*} {f R : α → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hf : ∀ x, 0 ≤ f x) (hR : ∀ x, 0 ≤ R x) (scale : ℝ → α → α)
    (hscale : ∀ {τ : ℝ}, 0 < τ → ∀ x, f (scale τ x) = f x ∧ R (scale τ x) = τ ^ 2 * R x) :
    (⨅ x : α, (f x + (β / 2) * R x)) = ⨅ x : α, f x := by
  by_cases hne : Nonempty α
  · have hbE : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hf x⟩
    have hbP : BddBelow (Set.range fun x ↦ f x + (β / 2) * R x) :=
      ⟨0, by rintro _ ⟨x, rfl⟩; exact add_nonneg (hf x) (mul_nonneg (by linarith) (hR x))⟩
    refine le_antisymm (le_ciInf fun x ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (ciInf_mono hbE fun x ↦ by linarith [mul_nonneg (by linarith : 0 ≤ β / 2) (hR x)])
    have hd : 0 < β * R x + 1 := by nlinarith [hR x]
    set τ := Real.sqrt (ε / (β * R x + 1))
    obtain ⟨hfτ, hRτ⟩ := hscale (Real.sqrt_pos.mpr (div_pos hε hd)) x
    have hb : (β / 2) * R (scale τ x) ≤ ε := by
      rw [hRτ, Real.sq_sqrt (div_nonneg hε.le hd.le),
        show β / 2 * (ε / (β * R x + 1) * R x) = (ε * (β * R x / 2)) / (β * R x + 1) by ring,
        div_le_iff₀ hd]
      nlinarith [hR x]
    exact (ciInf_le hbP (scale τ x)).trans (by linarith)
  · have : IsEmpty α := not_nonempty_iff.mp hne
    rw [iInf, iInf, show Set.range (fun x : α ↦ f x + (β / 2) * R x) = ∅ by ext; simp,
      show Set.range f = ∅ by ext; simp]

private lemma ciInf_eq_sInf_of_rescaling {α : Type*} {E S : α → ℝ} {P : α → Prop}
    (hE : ∀ x, 0 ≤ E x) (hS : ∀ x, 0 ≤ S x) (hP : Nonempty α → ∃ x, P x)
    (toE toS : α → α) (htoE : ∀ x, P x → E (toE x) = S x)
    (htoS : ∀ x, P (toS x) ∧ S (toS x) ≤ E x) :
    (⨅ x : α, E x) = sInf {val : ℝ | ∃ x : α, P x ∧ val = S x} := by
  by_cases hne : Nonempty α
  · obtain ⟨x₀, hx₀⟩ := hP hne
    have hbE : BddBelow (Set.range E) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hE x⟩
    have hbS : BddBelow {val : ℝ | ∃ x : α, P x ∧ val = S x} :=
      ⟨0, by rintro _ ⟨x, -, rfl⟩; exact hS x⟩
    refine le_antisymm (le_csInf ⟨_, x₀, hx₀, rfl⟩ ?_) (le_ciInf fun x ↦
      (csInf_le hbS ⟨toS x, (htoS x).1, rfl⟩).trans (htoS x).2)
    rintro _ ⟨x, hx, rfl⟩; rw [← htoE x hx]; exact ciInf_le hbE (toE x)
  · have : IsEmpty α := not_nonempty_iff.mp hne
    rw [iInf, show Set.range E = ∅ by ext; simp,
      show {val : ℝ | ∃ x : α, P x ∧ val = S x} = ∅ by ext; simp]

private lemma quadratic_dual_le_primal {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (y v yhat : H) :
    -(1 / 2 : ℝ) * ‖v - y‖ ^ 2 + (1 / 2 : ℝ) * ‖y‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖yhat - y‖ ^ 2 + ⟪v, yhat⟫_ℝ := by
  have h1 := norm_sub_sq_real v y; have h2 := norm_sub_sq_real yhat y
  have h3 : 0 ≤ ‖(yhat + v) - y‖ ^ 2 := sq_nonneg _
  have h4 : ‖(yhat + v) - y‖ ^ 2 =
      ‖yhat‖ ^ 2 + 2 * ⟪v, yhat⟫_ℝ + ‖v‖ ^ 2 - 2 * ⟪yhat, y⟫_ℝ - 2 * ⟪v, y⟫_ℝ + ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left, real_inner_comm v yhat]; ring
  linarith

private lemma csSup_le_csInf_of_pointwise {α β : Type*} {P : α → Prop} {Q : β → Prop}
    {D : α → ℝ} {S : β → ℝ} {a₀ : α} {b₀ : β} (ha₀ : P a₀) (hb₀ : Q b₀)
    (hle : ∀ {a b}, P a → Q b → D a ≤ S b) :
    sSup {v | ∃ a, P a ∧ v = D a} ≤ sInf {v | ∃ b, Q b ∧ v = S b} := by
  refine csSup_le ⟨D a₀, a₀, ha₀, rfl⟩ ?_; rintro _ ⟨_, ha, rfl⟩
  refine le_csInf ⟨S b₀, b₀, hb₀, rfl⟩ ?_; rintro _ ⟨_, hb, rfl⟩; exact hle ha hb

/-! ### 1. BN-After-ReLU Forward Map, Rescaling Equivalence, and Weak Duality -/

/-- Forward evaluation of a two-layer scalar BN-after-ReLU network, computing
`∑ j, wOut j • BN_{γ_j, α_j}((X w_{1,j})_+)`. -/
def bnAfterForward {n d m₁ : ℕ} (θ : TwoLayerScalarParams d m₁)
    (X : Matrix (Fin n) (Fin d) ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin m₁, θ.wOut j •
    batchNormVec (reluVec (X.toEuclideanLin (colVec θ.lastHidden.W j)))
      (θ.lastHidden.γ j) (θ.lastHidden.α j)

lemma bnAfterForward_def {n d m₁ : ℕ} (θ : TwoLayerScalarParams d m₁)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    bnAfterForward θ X = ∑ j : Fin m₁, θ.wOut j •
      batchNormVec (reluVec (X.toEuclideanLin (colVec θ.lastHidden.W j)))
        (θ.lastHidden.γ j) (θ.lastHidden.α j) := by rfl

/-- Weight-decay regularized primal objective for a two-layer scalar BN-after-ReLU network. -/
def bnAfterPrimalObj {n d m₁ : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (θ : TwoLayerScalarParams d m₁) : ℝ :=
  (1 / 2 : ℝ) * ‖bnAfterForward θ X - y‖ ^ 2 +
    (β / 2) * (θ.lastHidden.regSq + ∑ j : Fin m₁, θ.wOut j ^ 2)

lemma bnAfterPrimalObj_def {n d m₁ : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (θ : TwoLayerScalarParams d m₁) :
    bnAfterPrimalObj X y β θ = (1 / 2 : ℝ) * ‖bnAfterForward θ X - y‖ ^ 2 +
      (β / 2) * (θ.lastHidden.regSq + ∑ j : Fin m₁, θ.wOut j ^ 2) := by rfl

/-- Effective-regularization intermediate objective for two-layer scalar BN-after-ReLU. -/
def bnAfterEffRegObj {n d m₁ : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (θ : TwoLayerScalarParams d m₁) : ℝ :=
  (1 / 2 : ℝ) * ‖bnAfterForward θ X - y‖ ^ 2 +
    (β / 2) * ∑ j : Fin m₁, (θ.lastHidden.γ j ^ 2 + θ.lastHidden.α j ^ 2 + θ.wOut j ^ 2)

lemma bnAfterEffRegObj_def {n d m₁ : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (θ : TwoLayerScalarParams d m₁) :
    bnAfterEffRegObj X y β θ = (1 / 2 : ℝ) * ‖bnAfterForward θ X - y‖ ^ 2 +
      (β / 2) * ∑ j : Fin m₁,
        (θ.lastHidden.γ j ^ 2 + θ.lastHidden.α j ^ 2 + θ.wOut j ^ 2) := by rfl

/-- Scaled `ℓ₁`-regularized primal objective for two-layer scalar BN-after-ReLU. -/
def bnAfterScaledObj {n d m₁ : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (θ : TwoLayerScalarParams d m₁) : ℝ :=
  (1 / 2 : ℝ) * ‖bnAfterForward θ X - y‖ ^ 2 + β * ∑ j : Fin m₁, |θ.wOut j|

lemma bnAfterScaledObj_def {n d m₁ : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (θ : TwoLayerScalarParams d m₁) :
    bnAfterScaledObj X y β θ =
      (1 / 2 : ℝ) * ‖bnAfterForward θ X - y‖ ^ 2 + β * ∑ j : Fin m₁, |θ.wOut j| := by rfl

/-- Optimal value of the unscaled weight-decay BN-after-ReLU problem. -/
def bnAfterPrimalVal {n d : ℕ} (m₁ : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) : ℝ :=
  ⨅ θ : TwoLayerScalarParams d m₁, bnAfterPrimalObj X y β θ

lemma bnAfterPrimalVal_def {n d : ℕ} (m₁ : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    bnAfterPrimalVal m₁ X y β = ⨅ θ : TwoLayerScalarParams d m₁, bnAfterPrimalObj X y β θ := by
  rfl

/-- Optimal value of the unit-circle `ℓ₁`-scaled BN-after-ReLU problem. -/
def bnAfterScaledVal {n d : ℕ} (m₁ : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ θ : TwoLayerScalarParams d m₁,
    θ.lastHidden.IsUnitBN ∧ val = bnAfterScaledObj X y β θ}

lemma bnAfterScaledVal_def {n d : ℕ} (m₁ : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    bnAfterScaledVal m₁ X y β = sInf {val : ℝ | ∃ θ : TwoLayerScalarParams d m₁,
      θ.lastHidden.IsUnitBN ∧ val = bnAfterScaledObj X y β θ} := by rfl

/-- Dual feasibility predicate for two-layer scalar BN-after-ReLU networks. -/
def IsBNAfterDualFeasible {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (β : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ (w : EuclideanSpace ℝ (Fin d)) (γ α : ℝ), γ ^ 2 + α ^ 2 = 1 →
    |⟪v, batchNormVec (reluVec (X.toEuclideanLin w)) γ α⟫_ℝ| ≤ β

lemma isBNAfterDualFeasible_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (β : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsBNAfterDualFeasible X β v ↔
      ∀ (w : EuclideanSpace ℝ (Fin d)) (γ α : ℝ), γ ^ 2 + α ^ 2 = 1 →
        |⟪v, batchNormVec (reluVec (X.toEuclideanLin w)) γ α⟫_ℝ| ≤ β := by rfl

/-- Dual optimal value for two-layer scalar BN-after-ReLU networks. -/
def bnAfterDualVal {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) : ℝ :=
  sSup {val : ℝ | ∃ v : EuclideanSpace ℝ (Fin n),
    IsBNAfterDualFeasible X β v ∧ val = scalarDualObj y v}

lemma bnAfterDualVal_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    bnAfterDualVal X y β = sSup {val : ℝ | ∃ v : EuclideanSpace ℝ (Fin n),
      IsBNAfterDualFeasible X β v ∧ val = scalarDualObj y v} := by rfl

/-- The zero vector is dual-feasible for `IsBNAfterDualFeasible` whenever `0 ≤ β`. -/
theorem isBNAfterDualFeasible_zero {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) {β : ℝ}
    (hβ : 0 ≤ β) : IsBNAfterDualFeasible X β 0 := by
  rw [isBNAfterDualFeasible_def]; intro _ _ _ _; simpa using hβ

private def scaleFirstLayerWeights {d m₁ : ℕ} (τ : ℝ) (θ : TwoLayerScalarParams d m₁) :
    TwoLayerScalarParams d m₁ :=
  mkTwoLayerScalar (τ • θ.lastHidden.W) θ.lastHidden.γ θ.lastHidden.α θ.wOut

private lemma bnAfterForward_scaleFirstLayerWeights {n d m₁ : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (θ : TwoLayerScalarParams d m₁) (X : Matrix (Fin n) (Fin d) ℝ) :
    bnAfterForward (scaleFirstLayerWeights τ θ) X = bnAfterForward θ X := by
  rw [bnAfterForward_def, bnAfterForward_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol : colVec (scaleFirstLayerWeights τ θ).lastHidden.W j = τ • colVec θ.lastHidden.W j := by
    ext i; simp [scaleFirstLayerWeights]
  rw [hcol, map_smul, reluVec_smul_of_nonneg hτ.le, batchNormVec_smul_input hτ]
  simp only [scaleFirstLayerWeights, mkTwoLayerScalar_lastHidden, mkTwoLayerScalar_wOut]

/-- Effective-regularization reduction for BN-after-ReLU (`0 ≤ β`). -/
theorem bnAfterPrimalVal_eq_effReg {n d : ℕ} (m₁ : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    bnAfterPrimalVal m₁ X y β = ⨅ θ : TwoLayerScalarParams d m₁, bnAfterEffRegObj X y β θ := by
  have hd : ∀ θ : TwoLayerScalarParams d m₁, bnAfterPrimalObj X y β θ =
      bnAfterEffRegObj X y β θ + (β / 2) * ‖θ.lastHidden.W‖ ^ 2 := fun θ ↦ by
    rw [bnAfterPrimalObj_def, bnAfterEffRegObj_def, HiddenBNLayer.regSq_def]
    simp only [Finset.sum_add_distrib]; ring
  rw [bnAfterPrimalVal_def]; simp_rw [hd]
  refine ciInf_add_scaled_penalty hβ (fun _ ↦ by rw [bnAfterEffRegObj_def]; positivity)
    (fun _ ↦ sq_nonneg _) scaleFirstLayerWeights fun {τ} hτ θ ↦ ?_
  refine ⟨?_, ?_⟩
  · rw [bnAfterEffRegObj_def, bnAfterEffRegObj_def, bnAfterForward_scaleFirstLayerWeights hτ]
    simp only [scaleFirstLayerWeights, mkTwoLayerScalar_lastHidden, mkTwoLayerScalar_wOut]
  · simp only [scaleFirstLayerWeights, mkTwoLayerScalar_lastHidden, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]

/-- Equivalence between unscaled weight-decay and unit-circle `ℓ₁`-scaled BN-after-ReLU
objectives for `0 ≤ β`. -/
theorem bnAfter_scaling_equivalence {n d : ℕ} (m₁ : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    bnAfterPrimalVal m₁ X y β = bnAfterScaledVal m₁ X y β := by
  let bnN (L : HiddenBNLayer d m₁) (j : Fin m₁) : ℝ := Real.sqrt (L.γ j ^ 2 + L.α j ^ 2)
  let toE (θ : TwoLayerScalarParams d m₁) : TwoLayerScalarParams d m₁ :=
    mkTwoLayerScalar θ.lastHidden.W (fun j ↦ Real.sqrt |θ.wOut j| * θ.lastHidden.γ j)
      (fun j ↦ Real.sqrt |θ.wOut j| * θ.lastHidden.α j)
      (fun j ↦ θ.wOut j / Real.sqrt |θ.wOut j|)
  let toS (θ : TwoLayerScalarParams d m₁) : TwoLayerScalarParams d m₁ :=
    mkTwoLayerScalar θ.lastHidden.W
      (fun j ↦ if bnN θ.lastHidden j = 0 then 1 else θ.lastHidden.γ j / bnN θ.lastHidden j)
      (fun j ↦ if bnN θ.lastHidden j = 0 then 0 else θ.lastHidden.α j / bnN θ.lastHidden j)
      (fun j ↦ bnN θ.lastHidden j * θ.wOut j)
  rw [bnAfterPrimalVal_eq_effReg m₁ X y hβ, bnAfterScaledVal_def]
  refine ciInf_eq_sInf_of_rescaling (fun _ ↦ by rw [bnAfterEffRegObj_def]; positivity)
    (fun _ ↦ by rw [bnAfterScaledObj_def]; positivity)
    (fun _ ↦ ⟨mkTwoLayerScalar 0 (fun _ ↦ 1) (fun _ ↦ 0) 0, by
      rw [HiddenBNLayer.isUnitBN_iff, mkTwoLayerScalar_lastHidden]; intro _; norm_num⟩)
    toE toS (fun θ hUnit ↦ ?_) (fun θ ↦ ⟨?_, ?_⟩)
  · have hfwd : bnAfterForward (toE θ) X = bnAfterForward θ X := by
      rw [bnAfterForward_def, bnAfterForward_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [toE]; rw [mkTwoLayerScalar_lastHidden, mkTwoLayerScalar_wOut,
        batchNormVec_smul_params, smul_smul]
      by_cases hw : θ.wOut j = 0; · simp [hw]
      · rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr (abs_pos.mpr hw)).ne']
    rw [bnAfterEffRegObj_def, bnAfterScaledObj_def, hfwd]; congr 1
    have hsum : (∑ j : Fin m₁, ((toE θ).lastHidden.γ j ^ 2 + (toE θ).lastHidden.α j ^ 2 +
        (toE θ).wOut j ^ 2)) = ∑ j : Fin m₁, 2 * |θ.wOut j| := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [toE]; rw [mkTwoLayerScalar_lastHidden, mkTwoLayerScalar_wOut]
      have hj := (HiddenBNLayer.isUnitBN_iff _).mp hUnit j
      rcases (abs_nonneg (θ.wOut j)).eq_or_lt with hj0 | hpos
      · simp [abs_eq_zero.mp hj0.symm]
      · have hsq : Real.sqrt |θ.wOut j| ^ 2 = |θ.wOut j| := Real.sq_sqrt (abs_nonneg _)
        have h1 : (Real.sqrt |θ.wOut j| * θ.lastHidden.γ j) ^ 2 +
            (Real.sqrt |θ.wOut j| * θ.lastHidden.α j) ^ 2 = |θ.wOut j| := by nlinarith
        rw [h1, div_pow, ← sq_abs (θ.wOut j), hsq]; field_simp [hpos.ne']; ring
    rw [hsum, ← Finset.mul_sum]; ring
  · rw [HiddenBNLayer.isUnitBN_iff]; intro j; dsimp only [toS]; rw [mkTwoLayerScalar_lastHidden]
    dsimp only; split_ifs with hs; · norm_num
    · dsimp only [bnN] at hs ⊢
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact div_self fun h ↦ hs (by simp [h])
  · have hfwd : bnAfterForward (toS θ) X = bnAfterForward θ X := by
      rw [bnAfterForward_def, bnAfterForward_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [toS]; rw [mkTwoLayerScalar_lastHidden, mkTwoLayerScalar_wOut]; dsimp only
      split_ifs with hs
      · have hsq := Real.sq_sqrt (add_nonneg (sq_nonneg (θ.lastHidden.γ j))
          (sq_nonneg (θ.lastHidden.α j)))
        change bnN θ.lastHidden j ^ 2 = _ at hsq; rw [hs, zero_pow two_ne_zero] at hsq
        simp [hs, show θ.lastHidden.γ j = 0 by
            nlinarith [sq_nonneg (θ.lastHidden.γ j), sq_nonneg (θ.lastHidden.α j)],
          show θ.lastHidden.α j = 0 by
            nlinarith [sq_nonneg (θ.lastHidden.γ j), sq_nonneg (θ.lastHidden.α j)]]
      · rw [mul_comm (bnN θ.lastHidden j) (θ.wOut j), mul_smul, ← batchNormVec_smul_params,
          mul_div_cancel₀ _ hs, mul_div_cancel₀ _ hs]
    rw [bnAfterScaledObj_def, bnAfterEffRegObj_def, hfwd]
    have hle : ∑ j : Fin m₁, bnN θ.lastHidden j * |θ.wOut j| ≤ (1 / 2 : ℝ) * ∑ j : Fin m₁,
        (θ.lastHidden.γ j ^ 2 + θ.lastHidden.α j ^ 2 + θ.wOut j ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_; dsimp only [bnN]
      nlinarith [Real.sq_sqrt (add_nonneg (sq_nonneg (θ.lastHidden.γ j))
        (sq_nonneg (θ.lastHidden.α j))), sq_abs (θ.wOut j),
        sq_nonneg (Real.sqrt (θ.lastHidden.γ j ^ 2 + θ.lastHidden.α j ^ 2) - |θ.wOut j|)]
    have habs : (∑ j : Fin m₁, |(toS θ).wOut j|) =
        ∑ j : Fin m₁, bnN θ.lastHidden j * |θ.wOut j| := Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [toS, bnN]; rw [mkTwoLayerScalar_wOut, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith

private lemma abs_inner_bnAfterForward_le_of_dualFeasible {n d m₁ : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {β : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    {θ : TwoLayerScalarParams d m₁} (hUnit : θ.lastHidden.IsUnitBN)
    (hv : IsBNAfterDualFeasible X β v) :
    |⟪v, bnAfterForward θ X⟫_ℝ| ≤ β * ∑ j : Fin m₁, |θ.wOut j| := by
  rw [bnAfterForward_def, inner_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [inner_smul_right, abs_mul, mul_comm β]
  exact mul_le_mul_of_nonneg_left ((isBNAfterDualFeasible_def X β v).mp hv
    (colVec θ.lastHidden.W j) (θ.lastHidden.γ j) (θ.lastHidden.α j)
    ((HiddenBNLayer.isUnitBN_iff _).mp hUnit j)) (abs_nonneg _)

/-- Pointwise weak duality for two-layer scalar BN-after-ReLU networks. -/
theorem scalarDualObj_le_bnAfterScaledObj {n d m₁ : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    {θ : TwoLayerScalarParams d m₁} (hUnit : θ.lastHidden.IsUnitBN)
    (hv : IsBNAfterDualFeasible X β v) :
    scalarDualObj y v ≤ bnAfterScaledObj X y β θ := by
  rw [scalarDualObj_def, bnAfterScaledObj_def]
  have hpair := (le_abs_self _).trans (abs_inner_bnAfterForward_le_of_dualFeasible hUnit hv)
  exact (quadratic_dual_le_primal y v (bnAfterForward θ X)).trans (by linarith)

/-- Weak duality between the dual value and scaled primal value for `0 ≤ β`. -/
theorem bnAfterDualVal_le_scaledVal {n d : ℕ} (m₁ : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    bnAfterDualVal X y β ≤ bnAfterScaledVal m₁ X y β := by
  rw [bnAfterDualVal_def, bnAfterScaledVal_def]
  exact csSup_le_csInf_of_pointwise (a₀ := 0) (b₀ := mkTwoLayerScalar 0 (fun _ ↦ 1) (fun _ ↦ 0) 0)
    (isBNAfterDualFeasible_zero X hβ)
    (by rw [HiddenBNLayer.isUnitBN_iff, mkTwoLayerScalar_lastHidden]; intro _; norm_num)
    fun hv hU ↦ scalarDualObj_le_bnAfterScaledObj X y hU hv

/-- Weak duality between the dual value and unscaled primal value for `0 ≤ β`. -/
theorem bnAfterDualVal_le_primalVal {n d : ℕ} (m₁ : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    bnAfterDualVal X y β ≤ bnAfterPrimalVal m₁ X y β := by
  rw [bnAfter_scaling_equivalence m₁ X y hβ]; exact bnAfterDualVal_le_scaledVal m₁ X y hβ

/-! ### 2. Single-Neuron Closed-Form Solution in the Full Row-Rank Regime (`n ≤ d`) -/

/-- Closed-form optimal dual vector for BN-after-ReLU, projecting `y` onto the closed Euclidean
ball of radius `β`. -/
def bnAfterClosedFormDualVec {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (if β ≤ ‖y‖ then β / ‖y‖ else 1) • y

lemma bnAfterClosedFormDualVec_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    bnAfterClosedFormDualVec y β = (if β ≤ ‖y‖ then β / ‖y‖ else 1) • y := by rfl

private lemma norm_bnAfterClosedFormDualVec_le {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    {β : ℝ} (hβ : 0 ≤ β) : ‖bnAfterClosedFormDualVec y β‖ ≤ β := by
  rw [bnAfterClosedFormDualVec_def]; split_ifs with h
  · by_cases hy : y = 0; · simp [hy, hβ]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hβ (norm_nonneg y)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy)]
  · rw [one_smul]; exact (lt_of_not_ge h).le

/-- Unconditional dual feasibility of `bnAfterClosedFormDualVec y β` whenever `0 < n` and
`0 ≤ β`. -/
theorem isBNAfterDualFeasible_closedFormDualVec {n d : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    IsBNAfterDualFeasible X β (bnAfterClosedFormDualVec y β) := by
  rw [isBNAfterDualFeasible_def]; intro w γ α hunit
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (norm_batchNormVec_le_one hn _ hunit)).trans (norm_bnAfterClosedFormDualVec_le y hβ))

/-- Closed-form single-neuron optimal parameters for two-layer scalar BN-after-ReLU networks with
`m₁ ≥ 1` hidden neurons when `0 < n`. -/
def bnAfterClosedFormParams {n d : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) {m₁ : ℕ} (hm : 1 ≤ m₁) :
    TwoLayerScalarParams d m₁ :=
  let i0 : Fin m₁ := ⟨0, hm⟩
  let yMin : ℝ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i ↦ y.ofLp i
  let w₁ : EuclideanSpace ℝ (Fin d) := X.pinv.toEuclideanLin (y - yMin • onesVec n)
  let bn := closedFormBNParams y
  mkTwoLayerScalar (matOfCols fun j ↦ if j = i0 then w₁ else 0)
    (fun j ↦ if j = i0 then bn.1 else 1) (fun j ↦ if j = i0 then bn.2 else 0)
    (fun j ↦ if j = i0 then relu (‖y‖ - β) else 0)

lemma bnAfterClosedFormParams_def {n d : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) {m₁ : ℕ} (hm : 1 ≤ m₁) :
    bnAfterClosedFormParams hn X y β hm =
      let i0 : Fin m₁ := ⟨0, hm⟩
      let yMin : ℝ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i ↦ y.ofLp i
      let w₁ : EuclideanSpace ℝ (Fin d) := X.pinv.toEuclideanLin (y - yMin • onesVec n)
      let bn := closedFormBNParams y
      mkTwoLayerScalar (matOfCols fun j ↦ if j = i0 then w₁ else 0)
        (fun j ↦ if j = i0 then bn.1 else 1) (fun j ↦ if j = i0 then bn.2 else 0)
        (fun j ↦ if j = i0 then relu (‖y‖ - β) else 0) := by rfl

private lemma bnAfterClosedFormParams_wOut_eq {n d m₁ : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (hm : 1 ≤ m₁)
    (j : Fin m₁) :
    (bnAfterClosedFormParams hn X y β hm).wOut j =
      if j = ⟨0, hm⟩ then relu (‖y‖ - β) else 0 := by
  rw [bnAfterClosedFormParams_def]; dsimp only; rw [mkTwoLayerScalar_wOut]

/-- `bnAfterClosedFormParams` satisfies unit-circle BN normalization on every neuron. -/
theorem bnAfterClosedFormParams_isUnitBN {n d m₁ : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (hm : 1 ≤ m₁) :
    (bnAfterClosedFormParams hn X y β hm).lastHidden.IsUnitBN := by
  rw [HiddenBNLayer.isUnitBN_iff, bnAfterClosedFormParams_def]; dsimp only
  rw [mkTwoLayerScalar_lastHidden]; intro j; dsimp
  split_ifs; exacts [closedFormBNParams_sq_add_sq hn y, by norm_num]

private lemma reluVec_eq_self_of_nonneg {n : ℕ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : ∀ i : Fin n, 0 ≤ z.ofLp i) : reluVec z = z := by
  ext i; rw [reluVec_ofLp_apply]; exact max_eq_left (hz i)

/-- Under `X.rank = n` and `0 < n`, the first neuron's post-ReLU activation equals
`y - (min_i y_i) • 𝟏`, its centered component equals `centerVec y`, and for `y ≠ 0` its
normalized output equals `‖y‖⁻¹ • y`. -/
theorem bnAfterClosedFormParams_neuron0_activation {n d m₁ : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) (hm : 1 ≤ m₁)
    (hRank : X.rank = n) :
    let θStar := bnAfterClosedFormParams hn X y β hm
    let i0 : Fin m₁ := ⟨0, hm⟩
    let yMin : ℝ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i ↦ y.ofLp i
    let z₀ := reluVec (X.toEuclideanLin (colVec θStar.lastHidden.W i0))
    z₀ = y - yMin • onesVec n ∧ centerVec z₀ = centerVec y ∧
      (y ≠ 0 → batchNormVec z₀ (θStar.lastHidden.γ i0) (θStar.lastHidden.α i0) = ‖y‖⁻¹ • y) := by
  dsimp only; set i0 : Fin m₁ := ⟨0, hm⟩
  set yMin : ℝ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i ↦ y.ofLp i
  have hcol : colVec (bnAfterClosedFormParams hn X y β hm).lastHidden.W i0 =
      X.pinv.toEuclideanLin (y - yMin • onesVec n) := by
    rw [bnAfterClosedFormParams_def]; dsimp only
    rw [mkTwoLayerScalar_lastHidden, colVec_matOfCols, ite_eq_left rfl]
  have hlin : X.toEuclideanLin (colVec (bnAfterClosedFormParams hn X y β hm).lastHidden.W i0) =
      y - yMin • onesVec n := by rw [hcol, toEuclideanLin_pinv_cancel hRank]
  have hz₀ : reluVec (X.toEuclideanLin
      (colVec (bnAfterClosedFormParams hn X y β hm).lastHidden.W i0)) = y - yMin • onesVec n := by
    rw [hlin]; refine reluVec_eq_self_of_nonneg fun i ↦ ?_
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVec_ofLp_apply, mul_one,
      sub_nonneg]
    exact Finset.inf'_le (fun k ↦ y.ofLp k) (Finset.mem_univ i)
  have hcent : centerVec (reluVec (X.toEuclideanLin
      (colVec (bnAfterClosedFormParams hn X y β hm).lastHidden.W i0))) = centerVec y := by
    rw [hz₀, show y - yMin • onesVec n = y + (-yMin) • onesVec n by rw [neg_smul]; abel,
      centerVec_add_smul_onesVec hn]
  refine ⟨hz₀, hcent, fun hy ↦ ?_⟩
  have hγ : (bnAfterClosedFormParams hn X y β hm).lastHidden.γ i0 = (closedFormBNParams y).1 := by
    rw [bnAfterClosedFormParams_def]; dsimp only; rw [mkTwoLayerScalar_lastHidden]; dsimp
    exact ite_eq_left rfl
  have hα : (bnAfterClosedFormParams hn X y β hm).lastHidden.α i0 = (closedFormBNParams y).2 := by
    rw [bnAfterClosedFormParams_def]; dsimp only; rw [mkTwoLayerScalar_lastHidden]; dsimp
    exact ite_eq_left rfl
  rw [hγ, hα, batchNormVec_def, hcent, ← batchNormVec_def, batchNormVec_closedFormBNParams hn hy]

/-- Under `0 < n` and `X.rank = n`, dual feasibility for two-layer scalar BN-after-ReLU is
equivalent to `‖v‖ ≤ β` whenever `0 ≤ β`. -/
theorem isBNAfterDualFeasible_iff_norm_le {n d : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin d) ℝ) {β : ℝ} (hβ : 0 ≤ β) (hRank : X.rank = n)
    (v : EuclideanSpace ℝ (Fin n)) : IsBNAfterDualFeasible X β v ↔ ‖v‖ ≤ β := by
  refine ⟨fun hv ↦ ?_, fun hv w γ α hunit ↦ (abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (norm_batchNormVec_le_one hn _ hunit)).trans hv)⟩
  by_cases hv0 : v = 0; · simp [hv0, hβ]
  · set θv := bnAfterClosedFormParams hn X v β (le_refl 1); set i0 : Fin 1 := ⟨0, le_refl 1⟩
    have hact := (bnAfterClosedFormParams_neuron0_activation hn X v β (le_refl 1) hRank).2.2 hv0
    have hunit : θv.lastHidden.γ i0 ^ 2 + θv.lastHidden.α i0 ^ 2 = 1 :=
      (HiddenBNLayer.isUnitBN_iff _).mp (bnAfterClosedFormParams_isUnitBN hn X v β (le_refl 1)) i0
    have hfeas := (isBNAfterDualFeasible_def X β v).mp hv (colVec θv.lastHidden.W i0)
      (θv.lastHidden.γ i0) (θv.lastHidden.α i0) hunit
    rw [hact, inner_smul_right, real_inner_self_eq_norm_sq, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), abs_of_nonneg (sq_nonneg _),
      show ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖ by field_simp [norm_ne_zero_iff.mpr hv0]] at hfeas
    exact hfeas

/-- Exact forward prediction of `bnAfterClosedFormParams` under `0 < n`, `0 ≤ β`, and
`X.rank = n`. -/
theorem bnAfterClosedFormParams_forward {n d m₁ : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β)
    (hm : 1 ≤ m₁) (hRank : X.rank = n) :
    bnAfterForward (bnAfterClosedFormParams hn X y β hm) X =
      y - bnAfterClosedFormDualVec y β := by
  set i0 : Fin m₁ := ⟨0, hm⟩
  rw [bnAfterForward_def, Finset.sum_eq_single_of_mem i0 (Finset.mem_univ i0) fun j _ hj ↦ by
    rw [bnAfterClosedFormParams_wOut_eq, ite_eq_right hj, zero_smul],
    bnAfterClosedFormParams_wOut_eq, ite_eq_left rfl]
  by_cases hy : y = 0
  · rw [hy, norm_zero, zero_sub, relu_eq_zero_of_nonpos (neg_nonpos.mpr hβ), zero_smul,
      bnAfterClosedFormDualVec_def, smul_zero, sub_self]
  · rw [(bnAfterClosedFormParams_neuron0_activation hn X y β hm hRank).2.2 hy,
      bnAfterClosedFormDualVec_def]
    split_ifs with hle
    · rw [relu_eq_self_of_nonneg (sub_nonneg.mpr hle), smul_smul,
        show (‖y‖ - β) * ‖y‖⁻¹ = 1 - β / ‖y‖ by field_simp [norm_ne_zero_iff.mpr hy],
        sub_smul, one_smul]
    · rw [relu_eq_zero_of_nonpos (sub_neg.mpr (lt_of_not_ge hle)).le, zero_smul, one_smul,
        sub_self]

private lemma beta_mul_relu_norm_sub {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {β : ℝ}
    (hβ : 0 ≤ β) :
    β * relu (‖y‖ - β) =
      ⟪y, bnAfterClosedFormDualVec y β⟫_ℝ - ‖bnAfterClosedFormDualVec y β‖ ^ 2 := by
  rw [bnAfterClosedFormDualVec_def]; split_ifs with h
  · by_cases hy : y = 0; · simp [hy, le_antisymm (by simpa [hy] using h) hβ]
    · rw [relu_eq_self_of_nonneg (sub_nonneg.mpr h), inner_smul_right,
        real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hβ (norm_nonneg y)), mul_pow]
      field_simp [norm_ne_zero_iff.mpr hy]
  · rw [relu_eq_zero_of_nonpos (sub_neg.mpr (lt_of_not_ge h)).le, mul_zero, one_smul,
      real_inner_self_eq_norm_sq, sub_self]

/-- Exact equality between scaled primal objective at `bnAfterClosedFormParams` and dual
objective at `bnAfterClosedFormDualVec`. -/
theorem bnAfterScaledObj_closedFormParams {n d m₁ : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β)
    (hm : 1 ≤ m₁) (hRank : X.rank = n) :
    bnAfterScaledObj X y β (bnAfterClosedFormParams hn X y β hm) =
      scalarDualObj y (bnAfterClosedFormDualVec y β) := by
  set vStar := bnAfterClosedFormDualVec y β; set i0 : Fin m₁ := ⟨0, hm⟩
  have hsum : (∑ j : Fin m₁, |(bnAfterClosedFormParams hn X y β hm).wOut j|) =
      relu (‖y‖ - β) := by
    rw [Finset.sum_eq_single_of_mem i0 (Finset.mem_univ i0) fun j _ hj ↦ by
      rw [bnAfterClosedFormParams_wOut_eq, ite_eq_right hj, abs_zero],
      bnAfterClosedFormParams_wOut_eq, ite_eq_left rfl,
      abs_of_nonneg (relu_nonneg _)]
  rw [bnAfterScaledObj_def, scalarDualObj_def,
    bnAfterClosedFormParams_forward hn X y hβ hm hRank, hsum, beta_mul_relu_norm_sub y hβ,
    show (y - vStar) - y = -vStar by abel, show vStar - y = -(y - vStar) by abel, norm_neg,
    norm_neg, norm_sub_sq_real]
  linarith

/-- Closed-form optimality and strong duality in the full row-rank regime (`0 < n`, `1 ≤ m₁`,
`0 ≤ β`, `X.rank = n`): a single hidden neuron achieves the exact primal, scaled, and dual
optimum. -/
theorem bnAfter_closedForm_optimality {n d m₁ : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β)
    (hm : 1 ≤ m₁) (hRank : X.rank = n) :
    let θStar := bnAfterClosedFormParams hn X y β hm
    let vStar := bnAfterClosedFormDualVec y β
    θStar.lastHidden.IsUnitBN ∧ IsBNAfterDualFeasible X β vStar ∧
      bnAfterScaledObj X y β θStar = scalarDualObj y vStar ∧
      bnAfterScaledObj X y β θStar = bnAfterScaledVal m₁ X y β ∧
      bnAfterScaledVal m₁ X y β = bnAfterPrimalVal m₁ X y β ∧
      bnAfterPrimalVal m₁ X y β = bnAfterDualVal X y β ∧
      (∀ θ : TwoLayerScalarParams d m₁, θ.lastHidden.IsUnitBN →
        bnAfterScaledObj X y β θStar ≤ bnAfterScaledObj X y β θ) := by
  dsimp only; set θStar := bnAfterClosedFormParams hn X y β hm
  set vStar := bnAfterClosedFormDualVec y β
  have hUnit := bnAfterClosedFormParams_isUnitBN hn X y β hm
  have hDualFeas := isBNAfterDualFeasible_closedFormDualVec hn X y hβ
  have hObj := bnAfterScaledObj_closedFormParams hn X y hβ hm hRank
  have hScaled_le : bnAfterScaledVal m₁ X y β ≤ bnAfterScaledObj X y β θStar := by
    rw [bnAfterScaledVal_def]
    exact csInf_le ⟨0, by rintro _ ⟨θ, _, rfl⟩; rw [bnAfterScaledObj_def]; positivity⟩
      ⟨θStar, hUnit, rfl⟩
  have hDual_ge : scalarDualObj y vStar ≤ bnAfterDualVal X y β := by
    rw [bnAfterDualVal_def]; refine le_csSup ⟨(1 / 2 : ℝ) * ‖y‖ ^ 2, ?_⟩ ⟨vStar, hDualFeas, rfl⟩
    rintro _ ⟨v, _, rfl⟩; exact scalarDualObj_le_half_norm_sq y v
  have hWeak := bnAfterDualVal_le_scaledVal m₁ X y hβ
  have hScale := bnAfter_scaling_equivalence m₁ X y hβ
  exact ⟨hUnit, hDualFeas, hObj, le_antisymm (by linarith) hScaled_le,
    hScale.symm, by linarith,
    fun θ hθ ↦ hObj.trans_le (scalarDualObj_le_bnAfterScaledObj X y hθ hDualFeas)⟩

end Papers.arxiv_2103_01499
