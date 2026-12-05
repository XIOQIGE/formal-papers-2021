module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Waruszewski, Jeremy E. Kozdon, Lucas
   C. Wilcox, Thomas H. Gibson, Francis X. Giraldo, "Entropy Stable Discontinuous Galerkin
   Methods for Balance Laws in Non-Conservative Form: Applications to the Euler Equations with
   Gravity", arXiv:2110.15920, https://arxiv.org/abs/2110.15920, DOI:
   https://doi.org/10.1016/j.jcp.2022.111507. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Non-Conservative Balance Laws and Classical Entropy Balance (`arXiv:2110.15920v2`)

Continuous non-conservative balance law formulation and classical companion entropy balance
analysis from Waruszewski, Kozdon, Wilcox, Gibson, and Giraldo (`arXiv:2110.15920v2`,
`blesdg.tex`, Sections 2–3.1).

## Main declarations

- `Papers.arxiv_2110_15920`: `dotProductCLM`, `mulVecCLM`, `hasFDerivAt_uncurry_comp_diag`,
  `hasFDerivAt_comp_diag_of_differentiableAt`, `IsBalanceLawAt`, `IsBalanceLawOn`,
  `isBalanceLawAt_conservation_iff`, `IsEntropyVarsAt`, `IsEntropyFluxCompatibleAt`,
  `isEntropyFluxCompatibleAt_conservation_iff`, `spatialEntropyResidual`,
  `spatialEntropyResidual_conservation_eq`, `entropyProduction`, `hasDerivAt_eta_contract`,
  `deriv_eta_add_contract_eq`, `companion_balance_law_of_isBalanceLawAt`,
  `companion_balance_law_of_residual_zero`, `companion_balance_law_conservation`,
  `companion_balance_law_ae`, `companion_balance_law_of_lipschitzOn_ae`,
  `boxBoundaryEntropyFlux`, `integral_entropy_balance_box`.

## Source correspondence (`blesdg.tex`, ll. 367–528)

- Eq. (4) (Sec. 2): `IsBalanceLawAt`, `IsBalanceLawOn`, `isBalanceLawAt_conservation_iff`.
- Eqs. (8)–(12) (Sec. 3.1): `IsEntropyVarsAt`, `IsEntropyFluxCompatibleAt`,
  `spatialEntropyResidual`, `entropyProduction`, `companion_balance_law_of_isBalanceLawAt`,
  `companion_balance_law_of_residual_zero`, `companion_balance_law_of_lipschitzOn_ae`.
- Eq. (13) (Sec. 3.1): `boxBoundaryEntropyFlux`, `integral_entropy_balance_box`.
-/

@[expose] public section

namespace Papers.arxiv_2110_15920

open MeasureTheory Set Filter Topology
open scoped Matrix

noncomputable section

/-! ### 1. Vector Pairing CLMs and Partial-Derivative Chain Rules -/

section LinearHelpers

/-- Continuous linear functional `w ↦ v ⬝ᵥ w` on `Fin nc → ℝ`. -/
def dotProductCLM {nc : ℕ} (v : Fin nc → ℝ) : (Fin nc → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ v ⬝ᵥ w
      map_add' := fun w₁ w₂ ↦ dotProduct_add v w₁ w₂
      map_smul' := fun c w ↦ by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply] }

/-- Definitional expansion of `dotProductCLM`. -/
theorem dotProductCLM_def {nc : ℕ} (v : Fin nc → ℝ) :
    dotProductCLM v = LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ v ⬝ᵥ w
        map_add' := fun w₁ w₂ ↦ dotProduct_add v w₁ w₂
        map_smul' := fun c w ↦ by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply] } :=
  rfl

/-- Evaluation of `dotProductCLM v` at `w` is `v ⬝ᵥ w`. -/
@[simp, grind =]
theorem dotProductCLM_apply {nc : ℕ} (v w : Fin nc → ℝ) : dotProductCLM v w = v ⬝ᵥ w := rfl

/-- Additivity of `dotProductCLM` in its vector argument. -/
theorem dotProductCLM_add {nc : ℕ} (v₁ v₂ : Fin nc → ℝ) :
    dotProductCLM (v₁ + v₂) = dotProductCLM v₁ + dotProductCLM v₂ := by ext w; simp [add_dotProduct]

/-- Scalar homogeneity of `dotProductCLM` in its vector argument. -/
theorem dotProductCLM_smul {nc : ℕ} (c : ℝ) (v : Fin nc → ℝ) :
    dotProductCLM (c • v) = c • dotProductCLM v := by ext w; simp [smul_dotProduct]

/-- Evaluating `dotProductCLM v` at zero gives zero. -/
@[simp, grind =]
theorem dotProductCLM_zero {nc : ℕ} : dotProductCLM (0 : Fin nc → ℝ) = 0 := by ext w; simp

/-- Evaluating `dotProductCLM v` on the `α`-th basis vector extracts `v α`. -/
@[grind =]
theorem dotProductCLM_apply_single {nc : ℕ} (v : Fin nc → ℝ) (α : Fin nc) :
    dotProductCLM v (Pi.single α (1 : ℝ)) = v α := by
  classical
  simp [dotProduct, Pi.single_apply]

/-- Continuous linear map `w ↦ M *ᵥ w` from `Fin nd → ℝ` to `Fin nc → ℝ`. -/
def mulVecCLM {nc nd : ℕ} (M : Matrix (Fin nc) (Fin nd) ℝ) : (Fin nd → ℝ) →L[ℝ] (Fin nc → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ M *ᵥ w
      map_add' := Matrix.mulVec_add M
      map_smul' := fun c w ↦ by simp only [Matrix.mulVec_smul, RingHom.id_apply] }

/-- Definitional expansion of `mulVecCLM`. -/
theorem mulVecCLM_def {nc nd : ℕ} (M : Matrix (Fin nc) (Fin nd) ℝ) :
    mulVecCLM M = LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ M *ᵥ w
        map_add' := Matrix.mulVec_add M
        map_smul' := fun c w ↦ by simp only [Matrix.mulVec_smul, RingHom.id_apply] } := rfl

/-- Evaluation of `mulVecCLM M` at `w` is `M *ᵥ w`. -/
@[simp, grind =]
theorem mulVecCLM_apply {nc nd : ℕ} (M : Matrix (Fin nc) (Fin nd) ℝ) (w : Fin nd → ℝ) :
    mulVecCLM M w = M *ᵥ w := rfl

/-- Additivity of `mulVecCLM` in its matrix argument. -/
theorem mulVecCLM_add {nc nd : ℕ} (M₁ M₂ : Matrix (Fin nc) (Fin nd) ℝ) :
    mulVecCLM (M₁ + M₂) = mulVecCLM M₁ + mulVecCLM M₂ := by ext w i; simp [Matrix.add_mulVec]

/-- Scalar homogeneity of `mulVecCLM` in its matrix argument. -/
theorem mulVecCLM_smul {nc nd : ℕ} (c : ℝ) (M : Matrix (Fin nc) (Fin nd) ℝ) :
    mulVecCLM (c • M) = c • mulVecCLM M := by ext w i; simp [Matrix.smul_mulVec]

/-- Evaluating `mulVecCLM` at the zero matrix gives the zero continuous linear map. -/
@[simp, grind =]
theorem mulVecCLM_zero {nc nd : ℕ} : mulVecCLM (0 : Matrix (Fin nc) (Fin nd) ℝ) = 0 := by
  ext w i; simp

private lemma clm_ext_pi_single {nc : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L₁ L₂ : (Fin nc → ℝ) →L[ℝ] G}
    (h : ∀ α : Fin nc, L₁ (Pi.single α (1 : ℝ)) = L₂ (Pi.single α (1 : ℝ))) : L₁ = L₂ := by
  classical
  ext1 v
  rw [pi_eq_sum_univ v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hfun : (fun j : Fin nc ↦ if α = j then (1 : ℝ) else 0) = Pi.single α 1 :=
    funext fun j ↦ by simp [Pi.single_apply, eq_comm]
  rw [map_smul, map_smul, hfun, h α]

/-- Total-derivative chain rule on a product: if `(p₁, p₂) ↦ F p₁ p₂` has Fréchet derivative
`Dq.coprod Dx` at `(q x, x)` and `q` has Fréchet derivative `Dqx` at `x`, then
`y ↦ F (q y) y` has Fréchet derivative `Dq.comp Dqx + Dx` at `x`. -/
theorem hasFDerivAt_uncurry_comp_diag {E₁ E₂ G : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E₁ → E₂ → G} {q : E₂ → E₁}
    {Dq : E₁ →L[ℝ] G} {Dx : E₂ →L[ℝ] G} {Dqx : E₂ →L[ℝ] E₁} {x : E₂}
    (hF : HasFDerivAt (fun p : E₁ × E₂ ↦ F p.1 p.2) (Dq.coprod Dx) (q x, x))
    (hq : HasFDerivAt q Dqx x) : HasFDerivAt (fun y ↦ F (q y) y) (Dq.comp Dqx + Dx) x := by
  have hdiag : HasFDerivAt (fun y ↦ (q y, y)) (Dqx.prod (ContinuousLinearMap.id ℝ E₂)) x :=
    hq.prodMk (hasFDerivAt_id x)
  have hcomp : HasFDerivAt (fun y ↦ F (q y) y)
      ((Dq.coprod Dx).comp (Dqx.prod (ContinuousLinearMap.id ℝ E₂))) x :=
    HasFDerivAt.comp (f := fun y ↦ (q y, y)) (g := fun p : E₁ × E₂ ↦ F p.1 p.2) x hF hdiag
  refine hcomp.congr_fderiv ?_; ext v; simp

private lemma fderiv_uncurry_inl {E₁ E₂ G : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E₁ → E₂ → G} {q₀ : E₁} {x₀ : E₂}
    (hF : DifferentiableAt ℝ (fun p : E₁ × E₂ ↦ F p.1 p.2) (q₀, x₀)) :
    HasFDerivAt (fun q' ↦ F q' x₀)
      ((fderiv ℝ (fun p : E₁ × E₂ ↦ F p.1 p.2) (q₀, x₀)).comp (ContinuousLinearMap.inl ℝ E₁ E₂))
      q₀ :=
  HasFDerivAt.comp (f := fun q' ↦ (q', x₀)) (g := fun p : E₁ × E₂ ↦ F p.1 p.2) q₀
    hF.hasFDerivAt ((hasFDerivAt_id q₀).prodMk (hasFDerivAt_const x₀ q₀))

private lemma fderiv_uncurry_inr {E₁ E₂ G : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E₁ → E₂ → G} {q₀ : E₁} {x₀ : E₂}
    (hF : DifferentiableAt ℝ (fun p : E₁ × E₂ ↦ F p.1 p.2) (q₀, x₀)) :
    HasFDerivAt (fun y ↦ F q₀ y)
      ((fderiv ℝ (fun p : E₁ × E₂ ↦ F p.1 p.2) (q₀, x₀)).comp (ContinuousLinearMap.inr ℝ E₁ E₂))
      x₀ :=
  HasFDerivAt.comp (f := fun y ↦ (q₀, y)) (g := fun p : E₁ × E₂ ↦ F p.1 p.2) x₀
    hF.hasFDerivAt ((hasFDerivAt_const q₀ x₀).prodMk (hasFDerivAt_id x₀))

/-- Total-derivative chain rule in terms of partial Fréchet derivatives `fderiv` when
`(p₁, p₂) ↦ F p₁ p₂` is differentiable at `(q x, x)`. -/
theorem hasFDerivAt_comp_diag_of_differentiableAt {E₁ E₂ G : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E₁ → E₂ → G} {q : E₂ → E₁}
    {Dqx : E₂ →L[ℝ] E₁} {x : E₂}
    (hF : DifferentiableAt ℝ (fun p : E₁ × E₂ ↦ F p.1 p.2) (q x, x)) (hq : HasFDerivAt q Dqx x) :
    HasFDerivAt (fun y ↦ F (q y) y)
      ((fderiv ℝ (fun q' ↦ F q' x) (q x)).comp Dqx + fderiv ℝ (fun y ↦ F (q x) y) x) x := by
  have h1 := (fderiv_uncurry_inl hF).fderiv
  have h2 := (fderiv_uncurry_inr hF).fderiv
  have hcop : ((fderiv ℝ (fun q' ↦ F q' x) (q x)).coprod (fderiv ℝ (fun y ↦ F (q x) y) x)) =
      fderiv ℝ (fun p : E₁ × E₂ ↦ F p.1 p.2) (q x, x) := by
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_; simp [h1, h2]
  refine hasFDerivAt_uncurry_comp_diag ?_ hq; rw [hcop]; exact hF.hasFDerivAt

end LinearHelpers

/-! ### 2. Continuous Balance Law, Entropy Variables, and Compatibility -/

section BalanceLawDefinitions

/-- Pointwise classical solution predicate for the non-conservative balance law
`q_t + ∑ i, A_i(q, x) ∂_{x_i} h_i(q(x, t), x) = g(q, x)` at `(x, t)` with time derivative `qt`. -/
def IsBalanceLawAt {d nc nd : ℕ}
    (A : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Matrix (Fin nc) (Fin nd) ℝ)
    (h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nd → ℝ)
    (g : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ)
    (q : (Fin d → ℝ) → ℝ → Fin nc → ℝ) (x : Fin d → ℝ) (t : ℝ) (qt : Fin nc → ℝ) : Prop :=
  HasDerivAt (fun τ ↦ q x τ) qt t ∧
    (∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ h i (q y t) y) x) ∧
    qt + ∑ i : Fin d, A i (q x t) x *ᵥ fderiv ℝ (fun y ↦ h i (q y t) y) x (Pi.single i 1) =
      g (q x t) x

section IsBalanceLawAtAPI

variable {d nc nd : ℕ}
  {A : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Matrix (Fin nc) (Fin nd) ℝ}
  {h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nd → ℝ}
  {g : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
  {q : (Fin d → ℝ) → ℝ → Fin nc → ℝ} {x : Fin d → ℝ} {t : ℝ} {qt : Fin nc → ℝ}

/-- Definitional unfolding of `IsBalanceLawAt`. -/
@[grind =]
theorem isBalanceLawAt_iff :
    IsBalanceLawAt A h g q x t qt ↔
      HasDerivAt (fun τ ↦ q x τ) qt t ∧
        (∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ h i (q y t) y) x) ∧
        qt + ∑ i : Fin d, A i (q x t) x *ᵥ fderiv ℝ (fun y ↦ h i (q y t) y) x (Pi.single i 1) =
          g (q x t) x :=
  Iff.rfl

/-- Time derivative witness extracted from `IsBalanceLawAt`. -/
theorem IsBalanceLawAt.hasDerivAt (hb : IsBalanceLawAt A h g q x t qt) :
    HasDerivAt (fun τ ↦ q x τ) qt t := hb.1

/-- Spatial flux differentiability extracted from `IsBalanceLawAt`. -/
theorem IsBalanceLawAt.differentiableAt_flux (hb : IsBalanceLawAt A h g q x t qt) (i : Fin d) :
    DifferentiableAt ℝ (fun y ↦ h i (q y t) y) x := hb.2.1 i

/-- Pointwise PDE identity extracted from `IsBalanceLawAt`. -/
theorem IsBalanceLawAt.eq (hb : IsBalanceLawAt A h g q x t qt) :
    qt + ∑ i : Fin d, A i (q x t) x *ᵥ fderiv ℝ (fun y ↦ h i (q y t) y) x (Pi.single i 1) =
      g (q x t) x := hb.2.2

end IsBalanceLawAtAPI

/-- Classical balance-law solution predicate on space-time product `s ×ˢ I`. -/
def IsBalanceLawOn {d nc nd : ℕ}
    (A : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Matrix (Fin nc) (Fin nd) ℝ)
    (h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nd → ℝ)
    (g : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ)
    (q : (Fin d → ℝ) → ℝ → Fin nc → ℝ) (s : Set (Fin d → ℝ)) (I : Set ℝ) : Prop :=
  ∀ x ∈ s, ∀ t ∈ I, ∃ qt : Fin nc → ℝ, IsBalanceLawAt A h g q x t qt

section IsBalanceLawOnAPI

variable {d nc nd : ℕ} {A : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Matrix (Fin nc) (Fin nd) ℝ}
  {h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nd → ℝ}
  {g : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
  {q : (Fin d → ℝ) → ℝ → Fin nc → ℝ}

/-- Definitional unfolding of `IsBalanceLawOn`. -/
@[grind =]
theorem isBalanceLawOn_iff {s : Set (Fin d → ℝ)} {I : Set ℝ} :
    IsBalanceLawOn A h g q s I ↔
      ∀ x ∈ s, ∀ t ∈ I, ∃ qt : Fin nc → ℝ, IsBalanceLawAt A h g q x t qt := Iff.rfl

/-- Domain monotonicity for `IsBalanceLawOn`. -/
theorem IsBalanceLawOn.mono {s₁ s₂ : Set (Fin d → ℝ)} {I₁ I₂ : Set ℝ}
    (hb : IsBalanceLawOn A h g q s₂ I₂) (hs : s₁ ⊆ s₂) (hI : I₁ ⊆ I₂) :
    IsBalanceLawOn A h g q s₁ I₁ := fun x hx t ht ↦ hb x (hs hx) t (hI ht)

/-- Pointwise balance-law relation with explicit `deriv` extracted from `IsBalanceLawOn`. -/
theorem IsBalanceLawOn.isBalanceLawAt {s : Set (Fin d → ℝ)} {I : Set ℝ}
    (hb : IsBalanceLawOn A h g q s I) {x : Fin d → ℝ} (hx : x ∈ s) {t : ℝ} (ht : t ∈ I) :
    IsBalanceLawAt A h g q x t (deriv (fun τ ↦ q x τ) t) := by
  obtain ⟨qt, hqt⟩ := hb x hx t ht; rwa [hqt.hasDerivAt.deriv]

end IsBalanceLawOnAPI

/-- Entropy variables predicate at `(q, x)`: `η(·, x)` has state Fréchet derivative
`dotProductCLM (β q x)`, i.e., `∂η/∂q_α = β_α(q, x)`. -/
def IsEntropyVarsAt {d nc : ℕ} (η : (Fin nc → ℝ) → (Fin d → ℝ) → ℝ)
    (β : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ) (q : Fin nc → ℝ) (x : Fin d → ℝ) : Prop :=
  HasFDerivAt (fun q' ↦ η q' x) (dotProductCLM (β q x)) q

section IsEntropyVarsAtAPI

variable {d nc : ℕ} {η : (Fin nc → ℝ) → (Fin d → ℝ) → ℝ}
  {β : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ} {q : Fin nc → ℝ} {x : Fin d → ℝ}

/-- Definitional unfolding of `IsEntropyVarsAt`. -/
@[grind =]
theorem isEntropyVarsAt_iff :
    IsEntropyVarsAt η β q x ↔ HasFDerivAt (fun q' ↦ η q' x) (dotProductCLM (β q x)) q := Iff.rfl

/-- Fréchet derivative extracted from `IsEntropyVarsAt`. -/
theorem IsEntropyVarsAt.hasFDerivAt (hη : IsEntropyVarsAt η β q x) :
    HasFDerivAt (fun q' ↦ η q' x) (dotProductCLM (β q x)) q := hη

/-- Coordinate characterization `(β q x) α = ∂η/∂q_α` of `IsEntropyVarsAt`. -/
theorem IsEntropyVarsAt.coord_eq (hη : IsEntropyVarsAt η β q x) (α : Fin nc) :
    β q x α = fderiv ℝ (fun q' ↦ η q' x) q (Pi.single α 1) := by
  rw [hη.fderiv, dotProductCLM_apply_single]

/-- Converse coordinate characterization of `IsEntropyVarsAt` for differentiable `η(·, x)`. -/
theorem isEntropyVarsAt_of_differentiableAt (hη : DifferentiableAt ℝ (fun q' ↦ η q' x) q)
    (hcoord : ∀ α : Fin nc, β q x α = fderiv ℝ (fun q' ↦ η q' x) q (Pi.single α 1)) :
    IsEntropyVarsAt η β q x := by
  have hclm : dotProductCLM (β q x) = fderiv ℝ (fun q' ↦ η q' x) q :=
    clm_ext_pi_single fun α ↦ by rw [dotProductCLM_apply_single, hcoord α]
  rw [isEntropyVarsAt_iff, hclm]; exact hη.hasFDerivAt

end IsEntropyVarsAtAPI

/-- Entropy-flux compatibility predicate at `(q, x)`: for each spatial direction `j` and state
component `α`, `∂ζ_j/∂q_α = βᵀ A_j ∂h_j/∂q_α` with state differentiability of `ζ_j` and `h_j`. -/
def IsEntropyFluxCompatibleAt {d nc nd : ℕ}
    (β : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ)
    (A : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Matrix (Fin nc) (Fin nd) ℝ)
    (h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nd → ℝ)
    (ζ : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → ℝ) (q : Fin nc → ℝ) (x : Fin d → ℝ) : Prop :=
  ∀ j : Fin d,
    DifferentiableAt ℝ (fun q' ↦ ζ j q' x) q ∧ DifferentiableAt ℝ (fun q' ↦ h j q' x) q ∧
      ∀ α : Fin nc, fderiv ℝ (fun q' ↦ ζ j q' x) q (Pi.single α 1) =
        β q x ⬝ᵥ (A j q x *ᵥ fderiv ℝ (fun q' ↦ h j q' x) q (Pi.single α 1))

/-- Definitional unfolding of `IsEntropyFluxCompatibleAt`. -/
@[grind =]
theorem isEntropyFluxCompatibleAt_iff {d nc nd : ℕ}
    {β : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
    {A : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Matrix (Fin nc) (Fin nd) ℝ}
    {h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nd → ℝ}
    {ζ : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → ℝ} {q : Fin nc → ℝ} {x : Fin d → ℝ} :
    IsEntropyFluxCompatibleAt β A h ζ q x ↔
      ∀ j : Fin d,
        DifferentiableAt ℝ (fun q' ↦ ζ j q' x) q ∧ DifferentiableAt ℝ (fun q' ↦ h j q' x) q ∧
          ∀ α : Fin nc, fderiv ℝ (fun q' ↦ ζ j q' x) q (Pi.single α 1) =
            β q x ⬝ᵥ (A j q x *ᵥ fderiv ℝ (fun q' ↦ h j q' x) q (Pi.single α 1)) :=
  Iff.rfl

/-- Equivalence between componentwise `IsEntropyFluxCompatibleAt` and the full Fréchet
derivative composition `Dqζ j = (dotProductCLM (β q x)).comp ((mulVecCLM (A j q x)).comp (Dqh j))`.
-/
theorem isEntropyFluxCompatibleAt_iff_clm {d nc nd : ℕ}
    {β : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
    {A : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Matrix (Fin nc) (Fin nd) ℝ}
    {h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nd → ℝ}
    {ζ : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → ℝ} {q : Fin nc → ℝ} {x : Fin d → ℝ}
    {Dqζ : Fin d → (Fin nc → ℝ) →L[ℝ] ℝ} {Dqh : Fin d → (Fin nc → ℝ) →L[ℝ] (Fin nd → ℝ)}
    (hζ : ∀ j : Fin d, HasFDerivAt (fun q' ↦ ζ j q' x) (Dqζ j) q)
    (hh : ∀ j : Fin d, HasFDerivAt (fun q' ↦ h j q' x) (Dqh j) q) :
    IsEntropyFluxCompatibleAt β A h ζ q x ↔
      ∀ j : Fin d, Dqζ j = (dotProductCLM (β q x)).comp ((mulVecCLM (A j q x)).comp (Dqh j)) := by
  constructor
  · intro hcomp j; refine clm_ext_pi_single fun α ↦ ?_
    have hc := (hcomp j).2.2 α; rw [(hζ j).fderiv, (hh j).fderiv] at hc; simpa using hc
  · intro hclm j; refine ⟨(hζ j).differentiableAt, (hh j).differentiableAt, fun α ↦ ?_⟩
    rw [(hζ j).fderiv, (hh j).fderiv]
    simpa using congrArg (fun L : (Fin nc → ℝ) →L[ℝ] ℝ ↦ L (Pi.single α (1 : ℝ))) (hclm j)

/-- Spatial entropy residual `∑ i, (∂ζ_i/∂x_i - βᵀ A_i ∂h_i/∂x_i)` arising from explicit spatial
dependence in the fluxes. -/
def spatialEntropyResidual {d nc nd : ℕ} (β : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ)
    (A : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Matrix (Fin nc) (Fin nd) ℝ)
    (h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nd → ℝ)
    (ζ : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → ℝ) (q : Fin nc → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (fderiv ℝ (fun y ↦ ζ i q y) x (Pi.single i 1) -
    β q x ⬝ᵥ (A i q x *ᵥ fderiv ℝ (fun y ↦ h i q y) x (Pi.single i 1)))

/-- Definitional expansion of `spatialEntropyResidual`. -/
theorem spatialEntropyResidual_def {d nc nd : ℕ}
    (β : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ)
    (A : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Matrix (Fin nc) (Fin nd) ℝ)
    (h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nd → ℝ)
    (ζ : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → ℝ) (q : Fin nc → ℝ) (x : Fin d → ℝ) :
    spatialEntropyResidual β A h ζ q x =
      ∑ i : Fin d, (fderiv ℝ (fun y ↦ ζ i q y) x (Pi.single i 1) -
        β q x ⬝ᵥ (A i q x *ᵥ fderiv ℝ (fun y ↦ h i q y) x (Pi.single i 1))) := rfl

/-- When `h` and `ζ` have no explicit spatial dependence, `spatialEntropyResidual` vanishes. -/
theorem spatialEntropyResidual_eq_zero_of_autonomous {d nc nd : ℕ}
    (β : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ)
    (A : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Matrix (Fin nc) (Fin nd) ℝ)
    (h₀ : Fin d → (Fin nc → ℝ) → Fin nd → ℝ) (ζ₀ : Fin d → (Fin nc → ℝ) → ℝ)
    (q : Fin nc → ℝ) (x : Fin d → ℝ) :
    spatialEntropyResidual β A (fun i q' _ ↦ h₀ i q') (fun i q' _ ↦ ζ₀ i q') q x = 0 := by
  simp [spatialEntropyResidual_def]

/-- Total entropy production rate
`P(q, x) = β(q, x) ⬝ᵥ g(q, x) + spatialEntropyResidual β A h ζ q x`. -/
def entropyProduction {d nc nd : ℕ} (β : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ)
    (A : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Matrix (Fin nc) (Fin nd) ℝ)
    (h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nd → ℝ)
    (g : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ)
    (ζ : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → ℝ) (q : Fin nc → ℝ) (x : Fin d → ℝ) : ℝ :=
  β q x ⬝ᵥ g q x + spatialEntropyResidual β A h ζ q x

/-- Definitional expansion of `entropyProduction`. -/
theorem entropyProduction_def {d nc nd : ℕ} (β : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ)
    (A : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Matrix (Fin nc) (Fin nd) ℝ)
    (h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nd → ℝ)
    (g : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ)
    (ζ : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → ℝ) (q : Fin nc → ℝ) (x : Fin d → ℝ) :
    entropyProduction β A h g ζ q x = β q x ⬝ᵥ g q x + spatialEntropyResidual β A h ζ q x := rfl

/-- Simplification of `entropyProduction` when `spatialEntropyResidual` vanishes. -/
theorem entropyProduction_eq_dotProduct_of_residual_zero {d nc nd : ℕ}
    {β : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
    {A : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Matrix (Fin nc) (Fin nd) ℝ}
    {h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nd → ℝ}
    {g : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
    {ζ : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → ℝ} {q : Fin nc → ℝ} {x : Fin d → ℝ}
    (hres : spatialEntropyResidual β A h ζ q x = 0) :
    entropyProduction β A h g ζ q x = β q x ⬝ᵥ g q x := by
  rw [entropyProduction_def, hres, add_zero]

/-- Conservation-law specialization of `IsBalanceLawAt`: when `nd = nc` and `A_i = 1`, the
non-conservative balance law reduces to `q_t + ∑ i, ∂_{x_i} h_i(q(x, t), x) = g(q, x)`. -/
theorem isBalanceLawAt_conservation_iff {d nc : ℕ}
    {h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
    {g : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
    {q : (Fin d → ℝ) → ℝ → Fin nc → ℝ} {x : Fin d → ℝ} {t : ℝ} {qt : Fin nc → ℝ} :
    IsBalanceLawAt (fun _ _ _ ↦ (1 : Matrix (Fin nc) (Fin nc) ℝ)) h g q x t qt ↔
      HasDerivAt (fun τ ↦ q x τ) qt t ∧
        (∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ h i (q y t) y) x) ∧
        qt + ∑ i : Fin d, fderiv ℝ (fun y ↦ h i (q y t) y) x (Pi.single i 1) = g (q x t) x := by
  simp [isBalanceLawAt_iff]

/-- Conservation-law specialization of `IsEntropyFluxCompatibleAt`: when `nd = nc` and
`A_j = 1`, entropy-flux compatibility reduces to `∂ζ_j/∂q_α = βᵀ ∂h_j/∂q_α`. -/
theorem isEntropyFluxCompatibleAt_conservation_iff {d nc : ℕ}
    {β : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
    {h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
    {ζ : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → ℝ} {q : Fin nc → ℝ} {x : Fin d → ℝ} :
    IsEntropyFluxCompatibleAt β (fun _ _ _ ↦ (1 : Matrix (Fin nc) (Fin nc) ℝ)) h ζ q x ↔
      ∀ j : Fin d,
        DifferentiableAt ℝ (fun q' ↦ ζ j q' x) q ∧ DifferentiableAt ℝ (fun q' ↦ h j q' x) q ∧
          ∀ α : Fin nc, fderiv ℝ (fun q' ↦ ζ j q' x) q (Pi.single α 1) =
            β q x ⬝ᵥ fderiv ℝ (fun q' ↦ h j q' x) q (Pi.single α 1) := by
  simp [isEntropyFluxCompatibleAt_iff]

/-- Conservation-law specialization of `spatialEntropyResidual` when `nd = nc` and `A_i = 1`. -/
theorem spatialEntropyResidual_conservation_eq {d nc : ℕ}
    (β : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ)
    (h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ)
    (ζ : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → ℝ) (q : Fin nc → ℝ) (x : Fin d → ℝ) :
    spatialEntropyResidual β (fun _ _ _ ↦ (1 : Matrix (Fin nc) (Fin nc) ℝ)) h ζ q x =
      ∑ i : Fin d, (fderiv ℝ (fun y ↦ ζ i q y) x (Pi.single i 1) -
        β q x ⬝ᵥ fderiv ℝ (fun y ↦ h i q y) x (Pi.single i 1)) := by
  simp [spatialEntropyResidual_def]

end BalanceLawDefinitions

/-! ### 3. Classical Companion Balance Law Theorems -/

section CompanionBalanceLaw

section EtaContract

variable {d nc nd : ℕ} {A : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Matrix (Fin nc) (Fin nd) ℝ}
  {h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nd → ℝ}
  {g : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
  {η : (Fin nc → ℝ) → (Fin d → ℝ) → ℝ} {β : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
  {q : (Fin d → ℝ) → ℝ → Fin nc → ℝ} {x : Fin d → ℝ} {t : ℝ} {qt : Fin nc → ℝ}

/-- Entropy contraction of the balance law (`beta_dot_gov`): contracting `IsBalanceLawAt A h g`
with the entropy variables `β` yields the time derivative of `η(q(x, ·), x)` as
`βᵀ g - ∑ i, βᵀ A_i ∂_{x_i} h_i`. -/
theorem hasDerivAt_eta_contract (hbal : IsBalanceLawAt A h g q x t qt)
    (hη : IsEntropyVarsAt η β (q x t) x) :
    HasDerivAt (fun τ ↦ η (q x τ) x)
      (β (q x t) x ⬝ᵥ g (q x t) x - ∑ i : Fin d, β (q x t) x ⬝ᵥ
        (A i (q x t) x *ᵥ fderiv ℝ (fun y ↦ h i (q y t) y) x (Pi.single i 1))) t := by
  have hcomp : HasFDerivAt (fun τ ↦ η (q x τ) x)
      ((dotProductCLM (β (q x t) x)).comp (ContinuousLinearMap.toSpanSingleton ℝ qt)) t :=
    HasFDerivAt.comp (g := fun q' ↦ η q' x) t hη.hasFDerivAt hbal.hasDerivAt.hasFDerivAt
  have hη_t : HasDerivAt (fun τ ↦ η (q x τ) x) (β (q x t) x ⬝ᵥ qt) t := by
    simpa [ContinuousLinearMap.toSpanSingleton_apply] using hcomp.hasDerivAt
  have hcontract : β (q x t) x ⬝ᵥ qt + ∑ i : Fin d, β (q x t) x ⬝ᵥ
      (A i (q x t) x *ᵥ fderiv ℝ (fun y ↦ h i (q y t) y) x (Pi.single i 1)) =
      β (q x t) x ⬝ᵥ g (q x t) x := by
    have hdot := congrArg (fun v ↦ β (q x t) x ⬝ᵥ v) hbal.eq
    rwa [dotProduct_add, dotProduct_sum] at hdot
  exact hη_t.congr_deriv (eq_sub_of_add_eq hcontract)

/-- Additive form of the entropy contraction of the balance law:
`∂_t η(q(x, t), x) + ∑ i, βᵀ A_i ∂_{x_i} h_i = βᵀ g`. -/
theorem deriv_eta_add_contract_eq (hbal : IsBalanceLawAt A h g q x t qt)
    (hη : IsEntropyVarsAt η β (q x t) x) :
    deriv (fun τ ↦ η (q x τ) x) t + ∑ i : Fin d, β (q x t) x ⬝ᵥ
        (A i (q x t) x *ᵥ fderiv ℝ (fun y ↦ h i (q y t) y) x (Pi.single i 1)) =
      β (q x t) x ⬝ᵥ g (q x t) x := by
  rw [(hasDerivAt_eta_contract hbal hη).deriv, sub_add_cancel]

end EtaContract

section PointwiseCompanion

variable {d nc nd : ℕ} {A : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Matrix (Fin nc) (Fin nd) ℝ}
  {h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nd → ℝ}
  {g : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
  {η : (Fin nc → ℝ) → (Fin d → ℝ) → ℝ} {β : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
  {ζ : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → ℝ}
  {q : (Fin d → ℝ) → ℝ → Fin nc → ℝ} {x : Fin d → ℝ} {t : ℝ} {qt : Fin nc → ℝ}
  {Dqx : (Fin d → ℝ) →L[ℝ] (Fin nc → ℝ)}

/-- Classical companion balance law: a pointwise solution `q` of `IsBalanceLawAt A h g`
with entropy `η`, entropy variables `β`, and compatible entropy fluxes `ζ` satisfies
`η_t + ∑ j, ∂_{x_j}(ζ_j(q(x, t), x)) = entropyProduction β A h g ζ (q x t) x`. -/
theorem companion_balance_law_of_isBalanceLawAt (hbal : IsBalanceLawAt A h g q x t qt)
    (hη : IsEntropyVarsAt η β (q x t) x) (hqx : HasFDerivAt (fun y ↦ q y t) Dqx x)
    (hh_diff : ∀ i : Fin d,
      DifferentiableAt ℝ (fun p : (Fin nc → ℝ) × (Fin d → ℝ) ↦ h i p.1 p.2) (q x t, x))
    (hζ_diff : ∀ i : Fin d,
      DifferentiableAt ℝ (fun p : (Fin nc → ℝ) × (Fin d → ℝ) ↦ ζ i p.1 p.2) (q x t, x))
    (hcomp : IsEntropyFluxCompatibleAt β A h ζ (q x t) x) :
    HasDerivAt (fun τ ↦ η (q x τ) x)
      (entropyProduction β A h g ζ (q x t) x -
        ∑ j : Fin d, fderiv ℝ (fun y ↦ ζ j (q y t) y) x (Pi.single j 1)) t := by
  have hclm := (isEntropyFluxCompatibleAt_iff_clm
    (fun i ↦ (fderiv_uncurry_inl (hζ_diff i)).differentiableAt.hasFDerivAt)
    (fun i ↦ (fderiv_uncurry_inl (hh_diff i)).differentiableAt.hasFDerivAt)).mp hcomp
  have hdh : ∀ i : Fin d, fderiv ℝ (fun y ↦ h i (q y t) y) x (Pi.single i 1) =
      fderiv ℝ (fun q' ↦ h i q' x) (q x t) (Dqx (Pi.single i 1)) +
        fderiv ℝ (fun y ↦ h i (q x t) y) x (Pi.single i 1) := fun i ↦ by
    simp [(hasFDerivAt_comp_diag_of_differentiableAt (hh_diff i) hqx).fderiv]
  have hdζ : ∀ i : Fin d, fderiv ℝ (fun y ↦ ζ i (q y t) y) x (Pi.single i 1) =
      β (q x t) x ⬝ᵥ
          (A i (q x t) x *ᵥ fderiv ℝ (fun q' ↦ h i q' x) (q x t) (Dqx (Pi.single i 1))) +
        fderiv ℝ (fun y ↦ ζ i (q x t) y) x (Pi.single i 1) := fun i ↦ by
    rw [(hasFDerivAt_comp_diag_of_differentiableAt (hζ_diff i) hqx).fderiv]; simp [hclm i]
  refine (hasDerivAt_eta_contract hbal hη).congr_deriv ?_
  rw [entropyProduction_def, spatialEntropyResidual_def]
  simp_rw [hdζ, hdh, Matrix.mulVec_add, dotProduct_add, Finset.sum_add_distrib]
  linarith [Finset.sum_sub_distrib (s := (Finset.univ : Finset (Fin d)))
    (f := fun i : Fin d ↦ fderiv ℝ (fun y ↦ ζ i (q x t) y) x (Pi.single i 1))
    (g := fun i : Fin d ↦
      β (q x t) x ⬝ᵥ (A i (q x t) x *ᵥ fderiv ℝ (fun y ↦ h i (q x t) y) x (Pi.single i 1)))]

/-- Companion balance law corollary when `spatialEntropyResidual` vanishes. -/
theorem companion_balance_law_of_residual_zero (hbal : IsBalanceLawAt A h g q x t qt)
    (hη : IsEntropyVarsAt η β (q x t) x) (hqx : HasFDerivAt (fun y ↦ q y t) Dqx x)
    (hh_diff : ∀ i : Fin d,
      DifferentiableAt ℝ (fun p : (Fin nc → ℝ) × (Fin d → ℝ) ↦ h i p.1 p.2) (q x t, x))
    (hζ_diff : ∀ i : Fin d,
      DifferentiableAt ℝ (fun p : (Fin nc → ℝ) × (Fin d → ℝ) ↦ ζ i p.1 p.2) (q x t, x))
    (hcomp : IsEntropyFluxCompatibleAt β A h ζ (q x t) x)
    (hres : spatialEntropyResidual β A h ζ (q x t) x = 0) :
    HasDerivAt (fun τ ↦ η (q x τ) x)
      (β (q x t) x ⬝ᵥ g (q x t) x -
        ∑ j : Fin d, fderiv ℝ (fun y ↦ ζ j (q y t) y) x (Pi.single j 1)) t := by
  simpa only [entropyProduction_eq_dotProduct_of_residual_zero hres] using
    companion_balance_law_of_isBalanceLawAt hbal hη hqx hh_diff hζ_diff hcomp

end PointwiseCompanion

/-- Conservation-law specialization of the classical companion balance law when `nd = nc` and
`A_i = 1`. -/
theorem companion_balance_law_conservation {d nc : ℕ}
    {h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
    {g : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
    {η : (Fin nc → ℝ) → (Fin d → ℝ) → ℝ} {β : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
    {ζ : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → ℝ}
    {q : (Fin d → ℝ) → ℝ → Fin nc → ℝ} {x : Fin d → ℝ} {t : ℝ} {qt : Fin nc → ℝ}
    {Dqx : (Fin d → ℝ) →L[ℝ] (Fin nc → ℝ)}
    (hqt : HasDerivAt (fun τ ↦ q x τ) qt t)
    (hpde : qt + ∑ i : Fin d, fderiv ℝ (fun y ↦ h i (q y t) y) x (Pi.single i 1) = g (q x t) x)
    (hη : IsEntropyVarsAt η β (q x t) x) (hqx : HasFDerivAt (fun y ↦ q y t) Dqx x)
    (hh_diff : ∀ i : Fin d,
      DifferentiableAt ℝ (fun p : (Fin nc → ℝ) × (Fin d → ℝ) ↦ h i p.1 p.2) (q x t, x))
    (hζ_diff : ∀ i : Fin d,
      DifferentiableAt ℝ (fun p : (Fin nc → ℝ) × (Fin d → ℝ) ↦ ζ i p.1 p.2) (q x t, x))
    (hcomp : ∀ j : Fin d, ∀ α : Fin nc,
      fderiv ℝ (fun q' ↦ ζ j q' x) (q x t) (Pi.single α 1) =
        β (q x t) x ⬝ᵥ fderiv ℝ (fun q' ↦ h j q' x) (q x t) (Pi.single α 1)) :
    HasDerivAt (fun τ ↦ η (q x τ) x)
      (β (q x t) x ⬝ᵥ g (q x t) x +
        ∑ i : Fin d, (fderiv ℝ (fun y ↦ ζ i (q x t) y) x (Pi.single i 1) -
          β (q x t) x ⬝ᵥ fderiv ℝ (fun y ↦ h i (q x t) y) x (Pi.single i 1)) -
        ∑ j : Fin d, fderiv ℝ (fun y ↦ ζ j (q y t) y) x (Pi.single j 1)) t := by
  have hh_x : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ h i (q y t) y) x := fun i ↦
    (hasFDerivAt_comp_diag_of_differentiableAt (hh_diff i) hqx).differentiableAt
  have hbal : IsBalanceLawAt (fun _ _ _ ↦ (1 : Matrix (Fin nc) (Fin nc) ℝ)) h g q x t qt :=
    isBalanceLawAt_conservation_iff.mpr ⟨hqt, hh_x, hpde⟩
  have hcomp' : IsEntropyFluxCompatibleAt β
      (fun _ _ _ ↦ (1 : Matrix (Fin nc) (Fin nc) ℝ)) h ζ (q x t) x :=
    isEntropyFluxCompatibleAt_conservation_iff.mpr fun j ↦
      ⟨(fderiv_uncurry_inl (hζ_diff j)).differentiableAt,
        (fderiv_uncurry_inl (hh_diff j)).differentiableAt, hcomp j⟩
  simpa only [entropyProduction_def, spatialEntropyResidual_conservation_eq] using
    companion_balance_law_of_isBalanceLawAt hbal hη hqx hh_diff hζ_diff hcomp'

section AeCompanion

variable {d nc nd : ℕ} {A : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Matrix (Fin nc) (Fin nd) ℝ}
  {h : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → Fin nd → ℝ}
  {g : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
  {η : (Fin nc → ℝ) → (Fin d → ℝ) → ℝ} {β : (Fin nc → ℝ) → (Fin d → ℝ) → Fin nc → ℝ}
  {ζ : Fin d → (Fin nc → ℝ) → (Fin d → ℝ) → ℝ}
  {q : (Fin d → ℝ) → ℝ → Fin nc → ℝ} {Ω : Set (Fin d → ℝ)} {t : ℝ}

/-- Almost-everywhere companion balance law on a spatial domain `Ω` at time `t`. -/
theorem companion_balance_law_ae
    (hbal : ∀ᵐ x ∂(volume.restrict Ω), ∃ qt : Fin nc → ℝ, IsBalanceLawAt A h g q x t qt)
    (hη : ∀ᵐ x ∂(volume.restrict Ω), IsEntropyVarsAt η β (q x t) x)
    (hqx : ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ (fun y ↦ q y t) x)
    (hh_diff : ∀ᵐ x ∂(volume.restrict Ω), ∀ i : Fin d,
      DifferentiableAt ℝ (fun p : (Fin nc → ℝ) × (Fin d → ℝ) ↦ h i p.1 p.2) (q x t, x))
    (hζ_diff : ∀ᵐ x ∂(volume.restrict Ω), ∀ i : Fin d,
      DifferentiableAt ℝ (fun p : (Fin nc → ℝ) × (Fin d → ℝ) ↦ ζ i p.1 p.2) (q x t, x))
    (hcomp : ∀ᵐ x ∂(volume.restrict Ω), IsEntropyFluxCompatibleAt β A h ζ (q x t) x) :
    ∀ᵐ x ∂(volume.restrict Ω), HasDerivAt (fun τ ↦ η (q x τ) x)
      (entropyProduction β A h g ζ (q x t) x -
        ∑ j : Fin d, fderiv ℝ (fun y ↦ ζ j (q y t) y) x (Pi.single j 1)) t := by
  filter_upwards [hbal, hη, hqx, hh_diff, hζ_diff, hcomp] with x h1 h2 h3 h4 h5 h6
  obtain ⟨qt, hqt⟩ := h1
  exact companion_balance_law_of_isBalanceLawAt hqt h2 h3.hasFDerivAt h4 h5 h6

/-- Almost-everywhere companion balance law on an open spatial domain `Ω` for spatially
Lipschitz-continuous solutions, via Rademacher's theorem. -/
theorem companion_balance_law_of_lipschitzOn_ae {C : NNReal} (hΩ : IsOpen Ω)
    (hlip : LipschitzOnWith C (fun y ↦ q y t) Ω)
    (hbal : ∀ᵐ x ∂(volume.restrict Ω), ∃ qt : Fin nc → ℝ, IsBalanceLawAt A h g q x t qt)
    (hη : ∀ᵐ x ∂(volume.restrict Ω), IsEntropyVarsAt η β (q x t) x)
    (hh_diff : ∀ᵐ x ∂(volume.restrict Ω), ∀ i : Fin d,
      DifferentiableAt ℝ (fun p : (Fin nc → ℝ) × (Fin d → ℝ) ↦ h i p.1 p.2) (q x t, x))
    (hζ_diff : ∀ᵐ x ∂(volume.restrict Ω), ∀ i : Fin d,
      DifferentiableAt ℝ (fun p : (Fin nc → ℝ) × (Fin d → ℝ) ↦ ζ i p.1 p.2) (q x t, x))
    (hcomp : ∀ᵐ x ∂(volume.restrict Ω), IsEntropyFluxCompatibleAt β A h ζ (q x t) x) :
    ∀ᵐ x ∂(volume.restrict Ω), HasDerivAt (fun τ ↦ η (q x τ) x)
      (entropyProduction β A h g ζ (q x t) x -
        ∑ j : Fin d, fderiv ℝ (fun y ↦ ζ j (q y t) y) x (Pi.single j 1)) t := by
  have hqx_ae : ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ (fun y ↦ q y t) x := by
    filter_upwards [hlip.ae_differentiableWithinAt (μ := volume) hΩ.measurableSet,
      ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
    exact hx.differentiableAt (hΩ.mem_nhds hxΩ)
  exact companion_balance_law_ae hbal hη hqx_ae hh_diff hζ_diff hcomp

end AeCompanion

end CompanionBalanceLaw

/-! ### 4. Integral Entropy Balance Equality and Distributional Admissibility -/

section IntegralAndDistributional

/-- Net outward boundary entropy flux across the faces of the rectangular box `Set.Icc a b` in
`Fin (n + 1) → ℝ` at time `t`. -/
def boxBoundaryEntropyFlux {n nc : ℕ} (ζ : Fin (n + 1) → (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → ℝ)
    (q : (Fin (n + 1) → ℝ) → ℝ → Fin nc → ℝ) (a b : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin (n + 1),
    ((∫ y in Set.Icc (a ∘ Fin.succAbove j) (b ∘ Fin.succAbove j),
        ζ j (q (Fin.insertNth j (b j) y) t) (Fin.insertNth j (b j) y)) -
      ∫ y in Set.Icc (a ∘ Fin.succAbove j) (b ∘ Fin.succAbove j),
        ζ j (q (Fin.insertNth j (a j) y) t) (Fin.insertNth j (a j) y))

/-- Definitional expansion of `boxBoundaryEntropyFlux`. -/
theorem boxBoundaryEntropyFlux_def {n nc : ℕ}
    (ζ : Fin (n + 1) → (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → ℝ)
    (q : (Fin (n + 1) → ℝ) → ℝ → Fin nc → ℝ) (a b : Fin (n + 1) → ℝ) (t : ℝ) :
    boxBoundaryEntropyFlux ζ q a b t = ∑ j : Fin (n + 1),
      ((∫ y in Set.Icc (a ∘ Fin.succAbove j) (b ∘ Fin.succAbove j),
          ζ j (q (Fin.insertNth j (b j) y) t) (Fin.insertNth j (b j) y)) -
        ∫ y in Set.Icc (a ∘ Fin.succAbove j) (b ∘ Fin.succAbove j),
          ζ j (q (Fin.insertNth j (a j) y) t) (Fin.insertNth j (a j) y)) := rfl

private lemma ae_mem_interior_diff_of_countable {n : ℕ} {a b : Fin (n + 1) → ℝ}
    {s : Set (Fin (n + 1) → ℝ)} (hs : s.Countable) :
    ∀ᵐ x ∂(volume.restrict (Set.Icc a b)),
      x ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ s := by
  have h1 : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)),
      x ∈ Set.pi Set.univ fun i : Fin (n + 1) ↦ Set.Ioo (a i) (b i) := by
    have h_ae :
        (Set.pi Set.univ fun i : Fin (n + 1) ↦ Set.Ioo (a i) (b i)) =ᵐ[volume] Set.Icc a b :=
      Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin (n + 1) ↦ (volume : Measure ℝ))
    rw [Measure.restrict_congr_set h_ae.symm]
    exact ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
  filter_upwards [h1, ae_restrict_of_ae (hs.ae_notMem volume)] with x hx1 hx2 using ⟨hx1, hx2⟩

/-- Divergence-theorem bridge expressing `boxBoundaryEntropyFlux` as the box integral of the
spatial divergence of `y ↦ ζ j (q y t) y`. -/
theorem boxBoundaryEntropyFlux_eq_integral_div {n nc : ℕ}
    {ζ : Fin (n + 1) → (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → ℝ}
    {q : (Fin (n + 1) → ℝ) → ℝ → Fin nc → ℝ}
    {Dζ : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    {a b : Fin (n + 1) → ℝ} (hle : a ≤ b) (t : ℝ) {s : Set (Fin (n + 1) → ℝ)} (hs : s.Countable)
    (Hζ_cont : ∀ j : Fin (n + 1), ContinuousOn (fun y ↦ ζ j (q y t) y) (Set.Icc a b))
    (Hζ_diff : ∀ x ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ s,
      ∀ j : Fin (n + 1), HasFDerivAt (fun y ↦ ζ j (q y t) y) (Dζ j x) x)
    (Hi_div : IntegrableOn (fun x ↦ ∑ j : Fin (n + 1), Dζ j x (Pi.single j 1)) (Set.Icc a b)) :
    boxBoundaryEntropyFlux ζ q a b t =
      ∫ x in Set.Icc a b, ∑ j : Fin (n + 1), Dζ j x (Pi.single j 1) := by
  simpa only [boxBoundaryEntropyFlux_def] using
    (MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hle
      (fun j y ↦ ζ j (q y t) y) Dζ s hs Hζ_cont Hζ_diff Hi_div).symm

/-- Integral entropy balance equality on a box `Set.Icc a b` assuming the companion balance law
holds almost everywhere on `Set.Icc a b`. -/
theorem integral_entropy_balance_box_of_ae {n nc nd : ℕ}
    {A : Fin (n + 1) → (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → Matrix (Fin nc) (Fin nd) ℝ}
    {h : Fin (n + 1) → (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → Fin nd → ℝ}
    {g : (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → Fin nc → ℝ}
    {β : (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → Fin nc → ℝ}
    {ζ : Fin (n + 1) → (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → ℝ}
    {q : (Fin (n + 1) → ℝ) → ℝ → Fin nc → ℝ} {ηt : (Fin (n + 1) → ℝ) → ℝ}
    {Dζ : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    {a b : Fin (n + 1) → ℝ} (hle : a ≤ b) (t : ℝ) {s : Set (Fin (n + 1) → ℝ)} (hs : s.Countable)
    (Hζ_cont : ∀ j : Fin (n + 1), ContinuousOn (fun y ↦ ζ j (q y t) y) (Set.Icc a b))
    (Hζ_diff : ∀ x ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ s,
      ∀ j : Fin (n + 1), HasFDerivAt (fun y ↦ ζ j (q y t) y) (Dζ j x) x)
    (Hi_ηt : IntegrableOn ηt (Set.Icc a b))
    (Hi_div : IntegrableOn (fun x ↦ ∑ j : Fin (n + 1), Dζ j x (Pi.single j 1)) (Set.Icc a b))
    (hcomp_ae : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)),
      ηt x + ∑ j : Fin (n + 1), Dζ j x (Pi.single j 1) =
        entropyProduction β A h g ζ (q x t) x) :
    (∫ x in Set.Icc a b, ηt x) + boxBoundaryEntropyFlux ζ q a b t =
      ∫ x in Set.Icc a b, entropyProduction β A h g ζ (q x t) x := by
  rw [boxBoundaryEntropyFlux_eq_integral_div hle t hs Hζ_cont Hζ_diff Hi_div,
    ← integral_add Hi_ηt Hi_div]
  exact integral_congr_ae hcomp_ae

/-- Continuous integral entropy balance equality on a rectangular box
`Set.Icc a b` for a classical solution of the balance law off a countable interior set `s`. -/
theorem integral_entropy_balance_box {n nc nd : ℕ}
    {A : Fin (n + 1) → (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → Matrix (Fin nc) (Fin nd) ℝ}
    {h : Fin (n + 1) → (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → Fin nd → ℝ}
    {g : (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → Fin nc → ℝ}
    {η : (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → ℝ}
    {β : (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → Fin nc → ℝ}
    {ζ : Fin (n + 1) → (Fin nc → ℝ) → (Fin (n + 1) → ℝ) → ℝ}
    {q : (Fin (n + 1) → ℝ) → ℝ → Fin nc → ℝ}
    {a b : Fin (n + 1) → ℝ} (hle : a ≤ b) (t : ℝ) {s : Set (Fin (n + 1) → ℝ)} (hs : s.Countable)
    (hbal : ∀ x ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ s,
      ∃ qt : Fin nc → ℝ, IsBalanceLawAt A h g q x t qt)
    (hη : ∀ x ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ s,
      IsEntropyVarsAt η β (q x t) x)
    (hqx : ∀ x ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ s,
      DifferentiableAt ℝ (fun y ↦ q y t) x)
    (hh_diff : ∀ x ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ s, ∀ i : Fin (n + 1),
      DifferentiableAt ℝ (fun p : (Fin nc → ℝ) × (Fin (n + 1) → ℝ) ↦ h i p.1 p.2) (q x t, x))
    (hζ_diff : ∀ x ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ s, ∀ i : Fin (n + 1),
      DifferentiableAt ℝ (fun p : (Fin nc → ℝ) × (Fin (n + 1) → ℝ) ↦ ζ i p.1 p.2) (q x t, x))
    (hcomp : ∀ x ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ s,
      IsEntropyFluxCompatibleAt β A h ζ (q x t) x)
    (Hζ_cont : ∀ j : Fin (n + 1), ContinuousOn (fun y ↦ ζ j (q y t) y) (Set.Icc a b))
    (Hi_ηt : IntegrableOn (fun x ↦ deriv (fun τ ↦ η (q x τ) x) t) (Set.Icc a b))
    (Hi_div : IntegrableOn
      (fun x ↦ ∑ j : Fin (n + 1), fderiv ℝ (fun y ↦ ζ j (q y t) y) x (Pi.single j 1))
      (Set.Icc a b)) :
    (∫ x in Set.Icc a b, deriv (fun τ ↦ η (q x τ) x) t) + boxBoundaryEntropyFlux ζ q a b t =
      ∫ x in Set.Icc a b, entropyProduction β A h g ζ (q x t) x := by
  have Hζ_fderiv : ∀ x ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ s, ∀ j : Fin (n + 1),
      HasFDerivAt (fun y ↦ ζ j (q y t) y) (fderiv ℝ (fun y ↦ ζ j (q y t) y) x) x := fun x hx j ↦
    (hasFDerivAt_comp_diag_of_differentiableAt (hζ_diff x hx j)
      (hqx x hx).hasFDerivAt).differentiableAt.hasFDerivAt
  have hcomp_ae : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)),
      deriv (fun τ ↦ η (q x τ) x) t +
          ∑ j : Fin (n + 1), fderiv ℝ (fun y ↦ ζ j (q y t) y) x (Pi.single j 1) =
        entropyProduction β A h g ζ (q x t) x := by
    filter_upwards [ae_mem_interior_diff_of_countable hs] with x hx
    obtain ⟨qt, hqt⟩ := hbal x hx
    have hlaw := companion_balance_law_of_isBalanceLawAt hqt (hη x hx)
      (hqx x hx).hasFDerivAt (hh_diff x hx) (hζ_diff x hx) (hcomp x hx)
    rw [hlaw.deriv]; ring
  exact integral_entropy_balance_box_of_ae hle t hs Hζ_cont Hζ_fderiv Hi_ηt Hi_div hcomp_ae


end IntegralAndDistributional

end

end Papers.arxiv_2110_15920
