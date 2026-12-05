module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Silva Botelho, "A convex dual
   formulation for a large class of non-convex models in variational optimization",
   arXiv:2110.00994 (v2), https://arxiv.org/abs/2110.00994. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Embedding
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart

/-!
# Primal and Dual Variational Functionals for Ginzburg–Landau Optimization (`v2`)

This module formalizes the primal and dual variational functionals, admissible stability and sign
sets, finite-dimensional subspace operators, and stationarity predicates from Section 1 and
Section 2 of Fabio Silva Botelho, *"A convex dual formulation for a large class of non-convex
models in variational optimization"* (`arXiv:2110.00994v2`).

## Main declarations

- `Papers.arxiv_2110_00994.Euclidean3`: ambient space $\mathbb{R}^3$.
- `Papers.arxiv_2110_00994.PrimalSpace`: primal Sobolev space $U = W_0^{1,2}(\Omega)$.
- `Papers.arxiv_2110_00994.DualSpace`: dual and auxiliary space $Y = Y^* = L^2(\Omega)$.
- `Papers.arxiv_2110_00994.primalJ`, `Papers.arxiv_2110_00994.primalG`,
  `Papers.arxiv_2110_00994.quadF`: primal functional $J : U \to \mathbb{R}$, quartic-quadratic
  functional $G : U \to \mathbb{R}$, and quadratic functional $F : U \to \mathbb{R}$ satisfying
  $J(u) = -F(u) + G(u)$ (`primalJ_eq_neg_quadF_add_primalG`).
- `Papers.arxiv_2110_00994.firstVarJ` and `Papers.arxiv_2110_00994.secondVarJ`:
  first and second variation forms $\delta J(u)$ and $\delta^2 J(u)$ on $U = W_0^{1,2}(\Omega)$.
- `Papers.arxiv_2110_00994.stabilitySetAPlus`, `stabilitySetAPlusInterior`,
  `admissibleCPlus`, `admissibleEPlus` (and finite-dimensional subspace counterparts `*Sub` on
  $U_h \subseteq W_0^{1,2}(\Omega)$): $A^+$, $(A^+)^0$, $C^+$, and $E^+ = A^+ \cap C^+$.
- `Papers.arxiv_2110_00994.quadFBilin` and `Papers.arxiv_2110_00994.HasPosDefQuadF`:
  bilinear form of $\gamma\nabla^2 + K$ and positive-definiteness $\gamma\nabla^2 + K > \mathbf{0}$
  on a finite-dimensional FEM/FD subspace $U_h \subseteq W_0^{1,2}(\Omega)$.
- `Papers.arxiv_2110_00994.conjugateGStar`, `conjugateFStar`, `dualJStar`, and
  `lagrangianG2`: dual functionals $G^*$, $F^*$, $J^* = F^* - G^*$, and multiplier Lagrangian
  $G_2(v_1^*, u, \lambda)$.
- `Papers.arxiv_2110_00994.IsQuadFResolvent` and `IsDualCriticalPoint`: resolvent primal state
  $u_0 = (\gamma\nabla^2 + K)^{-1}(v_1^* - f)$ and dual stationarity $\delta J^*(\hat{v}_1^*) = 0$.

## Source correspondence

- `main.tex`, lines 52--105 (Section 1 definitions) and
  lines 187--195 (Section 2 Theorem 2.1 hypotheses).
-/

public section

namespace Papers.arxiv_2110_00994

open MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal

/-- Ambient three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev Euclidean3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Restricted Lebesgue measure on an open domain $\Omega \subset \mathbb{R}^3$. -/
noncomputable abbrev domainMeasure (Omega : Opens Euclidean3) : Measure Euclidean3 :=
  (volume : Measure Euclidean3).restrict (Omega : Set Euclidean3)

theorem domainMeasure_def (Omega : Opens Euclidean3) :
    domainMeasure Omega = (volume : Measure Euclidean3).restrict (Omega : Set Euclidean3) := by
  rfl

/-- Primal variational space $U = W_0^{1,2}(\Omega)$ on an open domain
$\Omega \subset \mathbb{R}^3$. -/
abbrev PrimalSpace (Omega : Opens Euclidean3) : Type :=
  W1p0 (volume : Measure Euclidean3) Omega 2

/-- Dual and auxiliary Lebesgue space $Y = Y^* = L^2(\Omega)$ on an open domain
$\Omega \subset \mathbb{R}^3$. -/
abbrev DualSpace (Omega : Opens Euclidean3) : Type :=
  Lp ℝ 2 (domainMeasure Omega)

/-- The $L^2(\Omega)$ value representative of a Sobolev function $u \in W_0^{1,2}(\Omega)$. -/
noncomputable def primalValue {Omega : Opens Euclidean3} (u : PrimalSpace Omega) :
    DualSpace Omega :=
  W1p0.valueL u

theorem primalValue_def {Omega : Opens Euclidean3} (u : PrimalSpace Omega) :
    primalValue u = W1p.value (u : W1p (volume : Measure Euclidean3) Omega 2) :=
  W1p0.valueL_apply u

@[simp]
theorem primalValue_zero (Omega : Opens Euclidean3) :
    primalValue (0 : PrimalSpace Omega) = 0 :=
  map_zero W1p0.valueL

@[simp]
theorem primalValue_add {Omega : Opens Euclidean3} (u w : PrimalSpace Omega) :
    primalValue (u + w) = primalValue u + primalValue w :=
  map_add W1p0.valueL u w

@[simp]
theorem primalValue_sub {Omega : Opens Euclidean3} (u w : PrimalSpace Omega) :
    primalValue (u - w) = primalValue u - primalValue w :=
  map_sub W1p0.valueL u w

@[simp]
theorem primalValue_neg {Omega : Opens Euclidean3} (u : PrimalSpace Omega) :
    primalValue (-u) = -primalValue u :=
  map_neg W1p0.valueL u

@[simp]
theorem primalValue_smul {Omega : Opens Euclidean3} (c : ℝ) (u : PrimalSpace Omega) :
    primalValue (c • u) = c • primalValue u :=
  map_smul W1p0.valueL c u

/-- Weak gradient $\nabla u \in L^2(\Omega, \mathbb{R}^3)$ of a Sobolev function
$u \in W_0^{1,2}(\Omega)$. -/
noncomputable def primalGradient {Omega : Opens Euclidean3} (u : PrimalSpace Omega) :
    Lp Euclidean3 2 (domainMeasure Omega) :=
  W1p.gradient (u : W1p (volume : Measure Euclidean3) Omega 2)

theorem primalGradient_def {Omega : Opens Euclidean3} (u : PrimalSpace Omega) :
    primalGradient u = W1p.gradient (u : W1p (volume : Measure Euclidean3) Omega 2) := by
  rfl

@[simp]
theorem primalGradient_zero (Omega : Opens Euclidean3) :
    primalGradient (0 : PrimalSpace Omega) = 0 := by
  rw [primalGradient_def, ← W1p.gradientL_apply, ZeroMemClass.coe_zero, map_zero]

@[simp]
theorem primalGradient_add {Omega : Opens Euclidean3} (u w : PrimalSpace Omega) :
    primalGradient (u + w) = primalGradient u + primalGradient w :=
  W1p.gradient_add (u : W1p (volume : Measure Euclidean3) Omega 2)
    (w : W1p (volume : Measure Euclidean3) Omega 2)

@[simp]
theorem primalGradient_sub {Omega : Opens Euclidean3} (u w : PrimalSpace Omega) :
    primalGradient (u - w) = primalGradient u - primalGradient w :=
  W1p.gradient_sub (u : W1p (volume : Measure Euclidean3) Omega 2)
    (w : W1p (volume : Measure Euclidean3) Omega 2)

@[simp]
theorem primalGradient_neg {Omega : Opens Euclidean3} (u : PrimalSpace Omega) :
    primalGradient (-u) = -primalGradient u :=
  W1p.gradient_neg (u : W1p (volume : Measure Euclidean3) Omega 2)

@[simp]
theorem primalGradient_smul {Omega : Opens Euclidean3} (c : ℝ) (u : PrimalSpace Omega) :
    primalGradient (c • u) = c • primalGradient u := by
  rw [primalGradient_def, primalGradient_def, ← W1p.gradientL_apply, ← W1p.gradientL_apply,
    SetLike.val_smul, map_smul]

/-- Standing regularity assumptions on the spatial domain $\Omega \subset \mathbb{R}^3$:
$\Omega$ is an open, bounded, connected set with a Lipschitz boundary. -/
structure IsRegularDomain (Omega : Opens Euclidean3) : Prop where
  /-- The domain $\Omega$ is bounded with a Lipschitz boundary. -/
  isBoundedLipschitz : IsBoundedLipschitzDomain (Omega : Set Euclidean3)
  /-- The domain $\Omega$ is connected. -/
  isConnected : IsConnected (Omega : Set Euclidean3)

theorem IsRegularDomain.isBounded {Omega : Opens Euclidean3} (hOmega : IsRegularDomain Omega) :
    Bornology.IsBounded (Omega : Set Euclidean3) :=
  (isBoundedLipschitzDomain_iff.mp hOmega.isBoundedLipschitz).1

theorem IsRegularDomain.nonempty {Omega : Opens Euclidean3} (hOmega : IsRegularDomain Omega) :
    (Omega : Set Euclidean3).Nonempty :=
  hOmega.isConnected.nonempty

theorem isFiniteMeasure_domainMeasure_of_isBounded {Omega : Opens Euclidean3}
    (hOmega : Bornology.IsBounded (Omega : Set Euclidean3)) :
    IsFiniteMeasure (domainMeasure Omega) :=
  isFiniteMeasure_restrict.mpr hOmega.measure_lt_top.ne

/-- Primal Ginzburg–Landau variational functional $J : U \to \mathbb{R}$ (`main.tex`, lines 55--57):
$$J(u) = \frac{\gamma}{2}\int_\Omega |\nabla u|^2\,dx
  + \frac{\alpha}{2}\int_\Omega (u^2 - \beta)^2\,dx - \langle u, f\rangle_{L^2}.$$ -/
noncomputable def primalJ {Omega : Opens Euclidean3} (γ α β : ℝ) (f : DualSpace Omega)
    (u : PrimalSpace Omega) : ℝ :=
  (γ / 2) * ∫ x, ‖primalGradient u x‖ ^ 2 ∂(domainMeasure Omega) +
    (α / 2) * ∫ x, ((primalValue u x) ^ 2 - β) ^ 2 ∂(domainMeasure Omega) -
    inner ℝ (primalValue u) f

theorem primalJ_def {Omega : Opens Euclidean3} (γ α β : ℝ) (f : DualSpace Omega)
    (u : PrimalSpace Omega) :
    primalJ γ α β f u =
      (γ / 2) * ∫ x, ‖primalGradient u x‖ ^ 2 ∂(domainMeasure Omega) +
        (α / 2) * ∫ x, ((primalValue u x) ^ 2 - β) ^ 2 ∂(domainMeasure Omega) -
        inner ℝ (primalValue u) f := by
  rfl

/-- Auxiliary quartic-quadratic functional $G : U \to \mathbb{R}$ (`main.tex`, line 63):
$$G(u) = \frac{\alpha}{2}\int_\Omega (u^2 - \beta)^2\,dx + \frac{K}{2}\int_\Omega u^2\,dx.$$ -/
noncomputable def primalG {Omega : Opens Euclidean3} (α β K : ℝ)
    (u : PrimalSpace Omega) : ℝ :=
  (α / 2) * ∫ x, ((primalValue u x) ^ 2 - β) ^ 2 ∂(domainMeasure Omega) +
    (K / 2) * ∫ x, (primalValue u x) ^ 2 ∂(domainMeasure Omega)

theorem primalG_def {Omega : Opens Euclidean3} (α β K : ℝ) (u : PrimalSpace Omega) :
    primalG α β K u =
      (α / 2) * ∫ x, ((primalValue u x) ^ 2 - β) ^ 2 ∂(domainMeasure Omega) +
        (K / 2) * ∫ x, (primalValue u x) ^ 2 ∂(domainMeasure Omega) := by
  rfl

/-- Quadratic regularized functional $F : U \to \mathbb{R}$ (`main.tex`, line 66):
$$F(u) = -\frac{\gamma}{2}\int_\Omega |\nabla u|^2\,dx
  + \frac{K}{2}\int_\Omega u^2\,dx + \langle u, f\rangle_{L^2}.$$ -/
noncomputable def quadF {Omega : Opens Euclidean3} (γ K : ℝ) (f : DualSpace Omega)
    (u : PrimalSpace Omega) : ℝ :=
  -(γ / 2) * ∫ x, ‖primalGradient u x‖ ^ 2 ∂(domainMeasure Omega) +
    (K / 2) * ∫ x, (primalValue u x) ^ 2 ∂(domainMeasure Omega) +
    inner ℝ (primalValue u) f

theorem quadF_def {Omega : Opens Euclidean3} (γ K : ℝ) (f : DualSpace Omega)
    (u : PrimalSpace Omega) :
    quadF γ K f u =
      -(γ / 2) * ∫ x, ‖primalGradient u x‖ ^ 2 ∂(domainMeasure Omega) +
        (K / 2) * ∫ x, (primalValue u x) ^ 2 ∂(domainMeasure Omega) +
        inner ℝ (primalValue u) f := by
  rfl

/-- Difference-of-convex decomposition identity (`main.tex`, line 70):
$$J(u) = -F(u) + G(u), \quad \forall u \in U.$$ -/
theorem primalJ_eq_neg_quadF_add_primalG {Omega : Opens Euclidean3} (γ α β K : ℝ)
    (f : DualSpace Omega) (u : PrimalSpace Omega) :
    primalJ γ α β f u = -quadF γ K f u + primalG α β K u := by
  rw [primalJ_def, quadF_def, primalG_def]
  ring

/-- First variation $\delta J(u)(\phi)$ of the primal functional $J$ at $u \in W_0^{1,2}(\Omega)$
along a test direction $\phi \in W_0^{1,2}(\Omega)$:
$$\langle \delta J(u), \phi\rangle = \gamma\int_\Omega \nabla u \cdot \nabla \phi\,dx
  + 2\alpha\int_\Omega ((u^2 - \beta) u)\phi\,dx - \langle \phi, f\rangle_{L^2}.$$ -/
noncomputable def firstVarJ {Omega : Opens Euclidean3} (γ α β : ℝ) (f : DualSpace Omega)
    (u φ : PrimalSpace Omega) : ℝ :=
  γ * inner ℝ (primalGradient u) (primalGradient φ) +
    2 * α * ∫ x, ((primalValue u x) ^ 2 - β) * primalValue u x * primalValue φ x
      ∂(domainMeasure Omega) -
    inner ℝ (primalValue φ) f

theorem firstVarJ_def {Omega : Opens Euclidean3} (γ α β : ℝ) (f : DualSpace Omega)
    (u φ : PrimalSpace Omega) :
    firstVarJ γ α β f u φ =
      γ * inner ℝ (primalGradient u) (primalGradient φ) +
        2 * α * ∫ x, ((primalValue u x) ^ 2 - β) * primalValue u x * primalValue φ x
          ∂(domainMeasure Omega) -
        inner ℝ (primalValue φ) f := by
  rfl

/-- Second variation quadratic form $\langle \delta^2 J(u)\phi, \phi\rangle$ of $J$ at
$u \in W_0^{1,2}(\Omega)$ evaluated on $\phi \in W_0^{1,2}(\Omega)$:
$$\langle \delta^2 J(u)\phi, \phi\rangle = \gamma\int_\Omega |\nabla \phi|^2\,dx
  + \int_\Omega (6\alpha u^2 - 2\alpha\beta)\phi^2\,dx.$$ -/
noncomputable def secondVarJ {Omega : Opens Euclidean3} (γ α β : ℝ)
    (u φ : PrimalSpace Omega) : ℝ :=
  γ * ∫ x, ‖primalGradient φ x‖ ^ 2 ∂(domainMeasure Omega) +
    ∫ x, (6 * α * (primalValue u x) ^ 2 - 2 * α * β) * (primalValue φ x) ^ 2
      ∂(domainMeasure Omega)

theorem secondVarJ_def {Omega : Opens Euclidean3} (γ α β : ℝ)
    (u φ : PrimalSpace Omega) :
    secondVarJ γ α β u φ =
      γ * ∫ x, ‖primalGradient φ x‖ ^ 2 ∂(domainMeasure Omega) +
        ∫ x, (6 * α * (primalValue u x) ^ 2 - 2 * α * β) * (primalValue φ x) ^ 2
          ∂(domainMeasure Omega) := by
  rfl

@[simp]
theorem secondVarJ_zero_right {Omega : Opens Euclidean3} (γ α β : ℝ) (u : PrimalSpace Omega) :
    secondVarJ γ α β u 0 = 0 := by
  rw [secondVarJ_def, primalGradient_zero, primalValue_zero]
  have hgrad : ∫ x, ‖(0 : Lp Euclidean3 2 (domainMeasure Omega)) x‖ ^ 2 ∂(domainMeasure Omega) =
      0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero Euclidean3 2 (domainMeasure Omega)] with x hx
    change ‖(0 : Lp Euclidean3 2 (domainMeasure Omega)) x‖ ^ 2 = 0
    rw [hx, Pi.zero_apply, norm_zero]
    ring
  have hval : ∫ x, (6 * α * (primalValue u x) ^ 2 - 2 * α * β) *
      ((0 : DualSpace Omega) x) ^ 2 ∂(domainMeasure Omega) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (domainMeasure Omega)] with x hx
    change (6 * α * (primalValue u x) ^ 2 - 2 * α * β) * ((0 : DualSpace Omega) x) ^ 2 = 0
    rw [hx, Pi.zero_apply]
    ring
  rw [hgrad, hval, mul_zero, add_zero]

/-- Stability domain $A^+ = \{u \in U : \delta^2 J(u) \ge \mathbf{0}\}$ (`main.tex`, line 76). -/
def stabilitySetAPlus {Omega : Opens Euclidean3} (γ α β : ℝ) : Set (PrimalSpace Omega) :=
  {u : PrimalSpace Omega | ∀ φ : PrimalSpace Omega, 0 ≤ secondVarJ γ α β u φ}

@[simp]
theorem mem_stabilitySetAPlus_iff {Omega : Opens Euclidean3} {γ α β : ℝ} {u : PrimalSpace Omega} :
    u ∈ stabilitySetAPlus γ α β ↔ ∀ φ : PrimalSpace Omega, 0 ≤ secondVarJ γ α β u φ := by
  rfl

/-- Strict stability domain $(A^+)^0 = \{u \in U : \delta^2 J(u) > \mathbf{0}\}$ (`main.tex`,
line 77). -/
def stabilitySetAPlusInterior {Omega : Opens Euclidean3} (γ α β : ℝ) : Set (PrimalSpace Omega) :=
  {u : PrimalSpace Omega | ∀ φ : PrimalSpace Omega, φ ≠ 0 → 0 < secondVarJ γ α β u φ}

@[simp]
theorem mem_stabilitySetAPlusInterior_iff {Omega : Opens Euclidean3} {γ α β : ℝ}
    {u : PrimalSpace Omega} :
    u ∈ stabilitySetAPlusInterior γ α β ↔
      ∀ φ : PrimalSpace Omega, φ ≠ 0 → 0 < secondVarJ γ α β u φ := by
  rfl

/-- Every element of $(A^+)^0$ belongs to $A^+$. -/
theorem stabilitySetAPlusInterior_subset_stabilitySetAPlus {Omega : Opens Euclidean3}
    (γ α β : ℝ) :
    stabilitySetAPlusInterior (Omega := Omega) γ α β ⊆ stabilitySetAPlus γ α β := by
  intro u hu φ
  by_cases hφ : φ = 0
  · subst hφ
    simp
  · exact le_of_lt (hu φ hφ)

/-- Sign-compatibility domain $C^+ = \{u \in U : u f \ge 0 \text{ a.e. in } \Omega\}$
(`main.tex`, line 78). -/
def admissibleCPlus {Omega : Opens Euclidean3} (f : DualSpace Omega) : Set (PrimalSpace Omega) :=
  {u : PrimalSpace Omega | ∀ᵐ x ∂(domainMeasure Omega), 0 ≤ primalValue u x * f x}

@[simp]
theorem mem_admissibleCPlus_iff {Omega : Opens Euclidean3} {f : DualSpace Omega}
    {u : PrimalSpace Omega} :
    u ∈ admissibleCPlus f ↔
      ∀ᵐ x ∂(domainMeasure Omega), 0 ≤ primalValue u x * f x := by
  rfl

/-- Constrained primal domain $E^+ = A^+ \cap C^+$ (`main.tex`, line 79). -/
def admissibleEPlus {Omega : Opens Euclidean3} (γ α β : ℝ) (f : DualSpace Omega) :
    Set (PrimalSpace Omega) :=
  stabilitySetAPlus γ α β ∩ admissibleCPlus f

@[simp]
theorem mem_admissibleEPlus_iff {Omega : Opens Euclidean3} {γ α β : ℝ} {f : DualSpace Omega}
    {u : PrimalSpace Omega} :
    u ∈ admissibleEPlus γ α β f ↔
      u ∈ stabilitySetAPlus γ α β ∧ u ∈ admissibleCPlus f := by
  rfl

/-- Symmetric bilinear form associated with the operator $\gamma\nabla^2 + K$ on $U$:
$$\langle (\gamma\nabla^2 + K)u, \phi\rangle_{L^2}
  = K \langle u, \phi\rangle_{L^2} - \gamma\langle \nabla u, \nabla \phi\rangle_{L^2}.$$ -/
noncomputable def quadFBilin {Omega : Opens Euclidean3} (γ K : ℝ)
    (u φ : PrimalSpace Omega) : ℝ :=
  K * inner ℝ (primalValue u) (primalValue φ) -
    γ * inner ℝ (primalGradient u) (primalGradient φ)

theorem quadFBilin_def {Omega : Opens Euclidean3} (γ K : ℝ) (u φ : PrimalSpace Omega) :
    quadFBilin γ K u φ =
      K * inner ℝ (primalValue u) (primalValue φ) -
        γ * inner ℝ (primalGradient u) (primalGradient φ) := by
  rfl

theorem quadFBilin_symm {Omega : Opens Euclidean3} (γ K : ℝ) (u φ : PrimalSpace Omega) :
    quadFBilin γ K u φ = quadFBilin γ K φ u := by
  rw [quadFBilin_def, quadFBilin_def, real_inner_comm (primalValue u),
    real_inner_comm (primalGradient u)]

/-- Positive-definiteness assumption $\gamma\nabla^2 + K > \mathbf{0}$ on a finite-dimensional
subspace $U_h \subseteq W_0^{1,2}(\Omega)$ (`main.tex`, lines 72--74). -/
def HasPosDefQuadF {Omega : Opens Euclidean3} (γ K : ℝ)
    (Uh : Submodule ℝ (PrimalSpace Omega)) : Prop :=
  ∀ u : Uh, u ≠ 0 → 0 < quadFBilin γ K u.1 u.1

@[simp]
theorem hasPosDefQuadF_iff {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} :
    HasPosDefQuadF γ K Uh ↔ ∀ u : Uh, u ≠ 0 → 0 < quadFBilin γ K u.1 u.1 := by
  rfl

/-- Subspace stability set $A_h^+ = \{u \in U_h : \forall \phi \in U_h, \delta^2 J(u)(\phi, \phi)
\ge 0\}$ in the finite-dimensional FEM/FD model (`main.tex`, lines 72--76). -/
def stabilitySetAPlusSub {Omega : Opens Euclidean3} (γ α β : ℝ)
    (Uh : Submodule ℝ (PrimalSpace Omega)) : Set Uh :=
  {u : Uh | ∀ φ : Uh, 0 ≤ secondVarJ γ α β u.1 φ.1}

@[simp]
theorem mem_stabilitySetAPlusSub_iff {Omega : Opens Euclidean3} {γ α β : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} {u : Uh} :
    u ∈ stabilitySetAPlusSub γ α β Uh ↔ ∀ φ : Uh, 0 ≤ secondVarJ γ α β u.1 φ.1 := by
  rfl

/-- Strict subspace stability set $(A_h^+)^0 = \{u \in U_h : \forall \phi \in U_h \setminus \{0\},
\delta^2 J(u)(\phi, \phi) > 0\}$ (`main.tex`, lines 72--77). -/
def stabilitySetAPlusInteriorSub {Omega : Opens Euclidean3} (γ α β : ℝ)
    (Uh : Submodule ℝ (PrimalSpace Omega)) : Set Uh :=
  {u : Uh | ∀ φ : Uh, φ ≠ 0 → 0 < secondVarJ γ α β u.1 φ.1}

@[simp]
theorem mem_stabilitySetAPlusInteriorSub_iff {Omega : Opens Euclidean3} {γ α β : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} {u : Uh} :
    u ∈ stabilitySetAPlusInteriorSub γ α β Uh ↔
      ∀ φ : Uh, φ ≠ 0 → 0 < secondVarJ γ α β u.1 φ.1 := by
  rfl

theorem stabilitySetAPlusInteriorSub_subset {Omega : Opens Euclidean3} (γ α β : ℝ)
    (Uh : Submodule ℝ (PrimalSpace Omega)) :
    stabilitySetAPlusInteriorSub γ α β Uh ⊆ stabilitySetAPlusSub γ α β Uh := by
  intro u hu φ
  by_cases hφ : φ = 0
  · subst hφ
    simp
  · exact le_of_lt (hu φ hφ)

/-- Subspace sign-compatibility set $C_h^+ = \{u \in U_h : u f \ge 0 \text{ a.e. in } \Omega\}$
(`main.tex`, line 78). -/
def admissibleCPlusSub {Omega : Opens Euclidean3} (f : DualSpace Omega)
    (Uh : Submodule ℝ (PrimalSpace Omega)) : Set Uh :=
  {u : Uh | u.1 ∈ admissibleCPlus f}

@[simp]
theorem mem_admissibleCPlusSub_iff {Omega : Opens Euclidean3} {f : DualSpace Omega}
    {Uh : Submodule ℝ (PrimalSpace Omega)} {u : Uh} :
    u ∈ admissibleCPlusSub f Uh ↔ u.1 ∈ admissibleCPlus f := by
  rfl

/-- Constrained primal domain $E_h^+ = A_h^+ \cap C_h^+$ on the finite-dimensional subspace $U_h$
(`main.tex`, line 79). -/
def admissibleEPlusSub {Omega : Opens Euclidean3} (γ α β : ℝ) (f : DualSpace Omega)
    (Uh : Submodule ℝ (PrimalSpace Omega)) : Set Uh :=
  stabilitySetAPlusSub γ α β Uh ∩ admissibleCPlusSub f Uh

@[simp]
theorem mem_admissibleEPlusSub_iff {Omega : Opens Euclidean3} {γ α β : ℝ}
    {f : DualSpace Omega} {Uh : Submodule ℝ (PrimalSpace Omega)} {u : Uh} :
    u ∈ admissibleEPlusSub γ α β f Uh ↔
      u ∈ stabilitySetAPlusSub γ α β Uh ∧ u ∈ admissibleCPlusSub f Uh := by
  rfl

/-- Stability-constrained Legendre conjugate $G^*(v_1^*) = \sup_{u \in A_h^+} \{\langle u, v_1^*
\rangle_{L^2} - G(u)\}$ (`main.tex`, line 82). -/
noncomputable def conjugateGStar {Omega : Opens Euclidean3} (γ α β K : ℝ)
    (Uh : Submodule ℝ (PrimalSpace Omega)) (v1Star : DualSpace Omega) : ℝ :=
  sSup ((fun u : Uh ↦ inner ℝ (primalValue u.1) v1Star - primalG α β K u.1) ''
    stabilitySetAPlusSub γ α β Uh)

theorem conjugateGStar_def {Omega : Opens Euclidean3} (γ α β K : ℝ)
    (Uh : Submodule ℝ (PrimalSpace Omega)) (v1Star : DualSpace Omega) :
    conjugateGStar γ α β K Uh v1Star =
      sSup ((fun u : Uh ↦ inner ℝ (primalValue u.1) v1Star - primalG α β K u.1) ''
        stabilitySetAPlusSub γ α β Uh) := by
  rfl

/-- Legendre conjugate $F^*(v_1^*) = \sup_{u \in U_h} \{\langle u, v_1^* \rangle_{L^2} - F(u)\}$
(`main.tex`, line 85). -/
noncomputable def conjugateFStar {Omega : Opens Euclidean3} (γ K : ℝ) (f : DualSpace Omega)
    (Uh : Submodule ℝ (PrimalSpace Omega)) (v1Star : DualSpace Omega) : ℝ :=
  sSup (Set.range fun u : Uh ↦ inner ℝ (primalValue u.1) v1Star - quadF γ K f u.1)

theorem conjugateFStar_def {Omega : Opens Euclidean3} (γ K : ℝ) (f : DualSpace Omega)
    (Uh : Submodule ℝ (PrimalSpace Omega)) (v1Star : DualSpace Omega) :
    conjugateFStar γ K f Uh v1Star =
      sSup (Set.range fun u : Uh ↦ inner ℝ (primalValue u.1) v1Star - quadF γ K f u.1) := by
  rfl

/-- Dual variational functional $J^*(v_1^*) = F^*(v_1^*) - G^*(v_1^*)$ (`main.tex`, line 92). -/
noncomputable def dualJStar {Omega : Opens Euclidean3} (γ α β K : ℝ) (f : DualSpace Omega)
    (Uh : Submodule ℝ (PrimalSpace Omega)) (v1Star : DualSpace Omega) : ℝ :=
  conjugateFStar γ K f Uh v1Star - conjugateGStar γ α β K Uh v1Star

theorem dualJStar_def {Omega : Opens Euclidean3} (γ α β K : ℝ) (f : DualSpace Omega)
    (Uh : Submodule ℝ (PrimalSpace Omega)) (v1Star : DualSpace Omega) :
    dualJStar γ α β K f Uh v1Star =
      conjugateFStar γ K f Uh v1Star - conjugateGStar γ α β K Uh v1Star := by
  rfl

/-- Lagrangian $G_2(v_1^*, u, \lambda) = \langle u, v_1^*\rangle_{L^2} - G(u)
+ \frac{1}{2}\langle \delta^2 J(u)\lambda, \lambda\rangle$ (`main.tex`, line 102). -/
noncomputable def lagrangianG2 {Omega : Opens Euclidean3} (γ α β K : ℝ)
    (v1Star : DualSpace Omega) (u lam : PrimalSpace Omega) : ℝ :=
  inner ℝ (primalValue u) v1Star - primalG α β K u + (1 / 2) * secondVarJ γ α β u lam

theorem lagrangianG2_def {Omega : Opens Euclidean3} (γ α β K : ℝ)
    (v1Star : DualSpace Omega) (u lam : PrimalSpace Omega) :
    lagrangianG2 γ α β K v1Star u lam =
      inner ℝ (primalValue u) v1Star - primalG α β K u + (1 / 2) * secondVarJ γ α β u lam := by
  rfl

/-- Weak/Galerkin solution predicate for $(\gamma\nabla^2 + K) u = g$ on $U_h$:
$$\forall \phi \in U_h,\quad K\langle u, \phi\rangle_{L^2} - \gamma\langle\nabla u, \nabla\phi
\rangle_{L^2} = \langle g, \phi\rangle_{L^2}.$$ -/
def IsQuadFResolvent {Omega : Opens Euclidean3} (γ K : ℝ)
    (Uh : Submodule ℝ (PrimalSpace Omega)) (g : DualSpace Omega) (u : Uh) : Prop :=
  ∀ φ : Uh, quadFBilin γ K u.1 φ.1 = inner ℝ g (primalValue φ.1)

@[simp]
theorem isQuadFResolvent_iff {Omega : Opens Euclidean3} {γ K : ℝ}
    {Uh : Submodule ℝ (PrimalSpace Omega)} {g : DualSpace Omega} {u : Uh} :
    IsQuadFResolvent γ K Uh g u ↔
      ∀ φ : Uh, quadFBilin γ K u.1 φ.1 = inner ℝ g (primalValue φ.1) := by
  rfl

/-- Stationarity condition for Theorem 2.1 (`main.tex`, lines 187--188):
1. $u_0 = \frac{\partial F^*(\hat{v}_1^*)}{\partial v_1^*}$, i.e.,
   $(\gamma\nabla^2 + K) u_0 = \hat{v}_1^* - f$ on $U_h$;
2. $\delta J^*(\hat{v}_1^*) = \mathbf{0}$ in $L^2(\Omega)$ (every directional derivative of $J^*$
   at $\hat{v}_1^*$ vanishes). -/
structure IsDualCriticalPoint {Omega : Opens Euclidean3} (γ α β K : ℝ) (f : DualSpace Omega)
    (Uh : Submodule ℝ (PrimalSpace Omega)) (v1Hat : DualSpace Omega) (u0 : Uh) : Prop where
  /-- Resolvent relation $u_0 = (\gamma\nabla^2 + K)^{-1}(\hat{v}_1^* - f)$ on $U_h$. -/
  resolvent_u0 : IsQuadFResolvent γ K Uh (v1Hat - f) u0
  /-- Directional Gateaux stationarity $\delta J^*(\hat{v}_1^*) = \mathbf{0}$ on $L^2(\Omega)$. -/
  hasDerivAt_dualJStar_zero :
    ∀ ψ : DualSpace Omega,
      HasDerivAt (fun t : ℝ ↦ dualJStar γ α β K f Uh (v1Hat + t • ψ)) 0 0

/-- $L^2(\Omega)$ inner product expressed as the integral of the pointwise product. -/
theorem inner_dualSpace_eq_integral {Omega : Opens Euclidean3} (v w : DualSpace Omega) :
    inner ℝ v w = ∫ x, v x * w x ∂(domainMeasure Omega) := by
  rw [L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change inner ℝ (v x) (w x) = v x * w x
  rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]

/-- Squared $L^2(\Omega)$ norm of `primalGradient u` as an integral. -/
theorem integral_norm_primalGradient_sq {Omega : Opens Euclidean3} (u : PrimalSpace Omega) :
    ∫ x, ‖primalGradient u x‖ ^ 2 ∂(domainMeasure Omega) = ‖primalGradient u‖ ^ 2 := by
  rw [primalGradient_def]
  exact W1p.integral_norm_gradient_sq_eq_norm_gradient_sq
    (u : W1p (volume : Measure Euclidean3) Omega 2)

/-- Squared $L^2(\Omega)$ norm of `primalValue u` as an integral. -/
theorem integral_primalValue_sq {Omega : Opens Euclidean3} (u : PrimalSpace Omega) :
    ∫ x, (primalValue u x) ^ 2 ∂(domainMeasure Omega) = ‖primalValue u‖ ^ 2 := by
  rw [primalValue_def]
  exact W1p.integral_value_sq_eq_norm_value_sq
    (u : W1p (volume : Measure Euclidean3) Omega 2)

/-- Open Euclidean ball $B(x_0, R) \subset \mathbb{R}^3$ viewed as an element of
`Opens Euclidean3`. -/
noncomputable def ballDomain (x0 : Euclidean3) (R : ℝ) : Opens Euclidean3 :=
  ⟨Metric.ball x0 R, Metric.isOpen_ball⟩

@[simp]
theorem coe_ballDomain (x0 : Euclidean3) (R : ℝ) :
    (ballDomain x0 R : Set Euclidean3) = Metric.ball x0 R := by
  rfl

/-- Every open ball $B(x_0, R) \subset \mathbb{R}^3$ of positive radius $R > 0$ is a bounded,
connected domain with a Lipschitz boundary (`IsRegularDomain`). -/
theorem isRegularDomain_ballDomain (x0 : Euclidean3) {R : ℝ} (hR : 0 < R) :
    IsRegularDomain (ballDomain x0 R) :=
  ⟨isBoundedLipschitzDomain_ball3 x0 hR,
    (convex_ball x0 R).isConnected (Metric.nonempty_ball.mpr hR)⟩

end Papers.arxiv_2110_00994
