module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Keil, Mario Ohlberger, "Model Reduction
   for Large Scale Systems", arXiv:2105.01433, https://arxiv.org/abs/2105.01433. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01433.OptimalitySystem
public import PaperLib.Analysis.PolyhedralSteklovRegularity.TraceSpectrum
public import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain

/-!
# Stationary Robin Heat Equation Weak Formulation on $H^1(\Omega)$

Formalizes the genuine Sobolev $H^1(\Omega)$ (`TauCeti.W1p volume Ω 2`) weak formulation of the
parameterized stationary heat equation with Robin boundary conditions (`Eq. (14)`,
Section 3.1 of Keil and Ohlberger, `arXiv:2105.01433v1`):
$$-\nabla \cdot (\kappa_\mu \nabla u_\mu) = f_\mu \text{ in } \Omega, \qquad
  c_\mu (\kappa_\mu \nabla u_\mu \cdot n) = u_{\mathrm{out}} - u_\mu \text{ on } \partial\Omega.$$
Integrating by parts against $v \in H^1(\Omega)$ yields $a_\mu(u_\mu, v) = l_\mu(v)$, where:
$$a_\mu(u, v) = \int_\Omega \kappa_\mu \nabla u \cdot \nabla v \, dx +
  \int_{\partial\Omega} c_\mu^{-1} \gamma(u) \gamma(v) \, ds, \qquad
  l_\mu(v) = \int_\Omega f_\mu v \, dx +
  \int_{\partial\Omega} c_\mu^{-1} u_{\mathrm{out}} \gamma(v) \, ds.$$

## Main declarations

- `Papers.arxiv_2105_01433.robinBoundaryFormL`, `robinBoundaryFormL_def`,
  `robinBoundaryFormL_apply`, `robinBoundaryFormL_self_nonneg`: boundary trace form
  $\langle \gamma u, \gamma v \rangle_{L^2(\partial\Omega)}$ on $H^1(\Omega)$.
- `Papers.arxiv_2105_01433.robinHeatBilinear`, `robinHeatBilinear_def`,
  `robinHeatBilinear_apply`, `robinHeatBilinear_symm`, `robinHeatBilinear_self_eq`,
  `robinHeatBilinear_eq_integral`, `isCoercive_robinHeatBilinear`: parameterized Robin heat
  bilinear form $a_\mu$ and coercivity for $\kappa > 0$, $c > 0$.
- `Papers.arxiv_2105_01433.robinHeatRhs`, `robinHeatRhs_def`, `robinHeatRhs_apply`,
  `robinHeatRhs_eq_integral`: continuous linear load functional $l_\mu$.
- `Papers.arxiv_2105_01433.existsUnique_robinHeat_primalSolution`,
  `Papers.arxiv_2105_01433.existsUnique_robinHeat_dualSolution`,
  `Papers.arxiv_2105_01433.unitDisc_robinHeat_witness`: Lax–Milgram well-posedness and
  non-degenerate witness on `TauCeti.W1p volume TauCeti.unitDisc 2` with $u_{\mathrm{out}} = 5$.
- `Papers.arxiv_2105_01433.robinHeatVarBilinear`, `robinHeatVarBilinear_apply`,
  `robinHeatVarBilinear_symm`, `isCoercive_robinHeatVarBilinear`, `robinHeatVarRhs`,
  `robinHeatVarRhs_apply`, `existsUnique_robinHeatVar_primalSolution`,
  `existsUnique_robinHeatVar_dualSolution`, `unitDisc_robinHeatVar_witness`: variable-coefficient
  Robin heat formulation for measurable bounded $\kappa_\mu$ on $\Omega$ and $c_\mu$ on
  $\partial\Omega$.
- `Papers.arxiv_2105_01433.blueprintRect`, `mem_blueprintRect_iff`, `blueprintRect_nonempty`,
  `blueprintRect_convex`, `blueprintRect_isBounded`,
  `blueprintRect_exists_isLipschitzDomainWith`, `blueprintRect_robinHeatVar_witness`: rectangular
  blueprint computational domain $\Omega_{\mathrm{rect}} = (0, 2) \times (0, 1) \subset
  \mathbb{R}^2$,
  its bounded convex Lipschitz-domain property, and a variable-coefficient Lax–Milgram primal and
  dual solvability witness on `TauCeti.W1p volume blueprintRect 2`.

## Source correspondence

- `paper.tex` (`arXiv:2105.01433v1`), Section 3.1
  (`paper.tex:362–406`), `Eq. (14)` (lines 374–381) and lines 400–402.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_01433

open Bornology MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

private lemma l2_real_inner_eq_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (f g : Lp ℝ 2 ν) : ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-! ### 1. Boundary Trace Bilinear Form on $H^1(\Omega)$ -/

section BoundaryForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}

/-- Continuous boundary trace bilinear form
$(u, v) \mapsto \langle \gamma_\Omega u, \gamma_\Omega v \rangle_{L^2(\partial\Omega)}$ on
`TauCeti.W1p volume Ω 2` for a bounded Lipschitz domain `\Omega`. -/
noncomputable def robinBoundaryFormL
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
  TauCeti.robinSteklovFormL hΩ hb 1 - TauCeti.dirichletGradFormL Ω

/-- Definitional formula for `robinBoundaryFormL`. -/
theorem robinBoundaryFormL_def (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    robinBoundaryFormL hΩ hb =
      TauCeti.robinSteklovFormL hΩ hb 1 - TauCeti.dirichletGradFormL Ω := by rfl

/-- Evaluation of `robinBoundaryFormL` as the $L^2(\partial\Omega)$ inner product of frontier
traces. -/
@[simp, grind =]
lemma robinBoundaryFormL_apply (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (u v : TauCeti.W1p volume Ω 2) :
    robinBoundaryFormL hΩ hb u v =
      ⟪TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u,
        TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ := by
  simp only [robinBoundaryFormL_def, sub_apply, TauCeti.robinSteklovFormL_apply,
    TauCeti.dirichletGradFormL_apply, one_mul, add_sub_cancel_left]

/-- Symmetry of `robinBoundaryFormL`. -/
theorem robinBoundaryFormL_symm (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (u v : TauCeti.W1p volume Ω 2) :
    robinBoundaryFormL hΩ hb u v = robinBoundaryFormL hΩ hb v u := by
  rw [robinBoundaryFormL_apply hΩ hb u v, robinBoundaryFormL_apply hΩ hb v u, real_inner_comm]

/-- Diagonal evaluation of `robinBoundaryFormL` as the squared $L^2(\partial\Omega)$ trace norm. -/
theorem robinBoundaryFormL_self_eq (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (u : TauCeti.W1p volume Ω 2) :
    robinBoundaryFormL hΩ hb u u =
      ‖TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u‖ ^ 2 := by
  rw [robinBoundaryFormL_apply hΩ hb u u, real_inner_self_eq_norm_sq]

/-- Nonnegativity of `robinBoundaryFormL` along the diagonal on `TauCeti.W1p volume Ω 2`. -/
theorem robinBoundaryFormL_self_nonneg (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (u : TauCeti.W1p volume Ω 2) :
    0 ≤ robinBoundaryFormL hΩ hb u u := by
  rw [robinBoundaryFormL_self_eq hΩ hb u]
  exact sq_nonneg _

end BoundaryForm

/-! ### 2. Parameterized Robin Heat Bilinear Form and Coercivity -/

section RobinHeatVariational

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}

/-- Continuous bilinear form of the stationary Robin heat equation (`Eq. (14)`):
$a_\mu(u, v) = \int_\Omega \kappa \nabla u \cdot \nabla v \, dx +
\int_{\partial\Omega} c^{-1} \gamma(u) \gamma(v) \, ds$ on `TauCeti.W1p volume Ω 2`. -/
noncomputable def robinHeatBilinear (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (κ c : ℝ) :
    TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
  κ • TauCeti.dirichletGradFormL Ω + c⁻¹ • robinBoundaryFormL hΩ hb

/-- Definitional formula for `robinHeatBilinear`. -/
theorem robinHeatBilinear_def (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (κ c : ℝ) :
    robinHeatBilinear hΩ hb κ c =
      κ • TauCeti.dirichletGradFormL Ω + c⁻¹ • robinBoundaryFormL hΩ hb := by rfl

/-- Evaluation of `robinHeatBilinear` in terms of $L^2(\Omega)$ gradient and $L^2(\partial\Omega)$
frontier-trace inner products. -/
@[simp, grind =]
lemma robinHeatBilinear_apply (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (κ c : ℝ) (u v : TauCeti.W1p volume Ω 2) :
    robinHeatBilinear hΩ hb κ c u v =
      κ * ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient v⟫_ℝ +
        c⁻¹ * ⟪TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u,
          TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ := by
  simp only [robinHeatBilinear_def, add_apply, smul_apply, smul_eq_mul,
    TauCeti.dirichletGradFormL_apply, robinBoundaryFormL_apply]

/-- Symmetry of `robinHeatBilinear`. -/
theorem robinHeatBilinear_symm (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (κ c : ℝ) (u v : TauCeti.W1p volume Ω 2) :
    robinHeatBilinear hΩ hb κ c u v = robinHeatBilinear hΩ hb κ c v u := by
  rw [robinHeatBilinear_apply hΩ hb κ c u v, robinHeatBilinear_apply hΩ hb κ c v u,
    real_inner_comm (TauCeti.W1p.gradient u),
    real_inner_comm (TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u)]

/-- Diagonal evaluation of `robinHeatBilinear` in terms of squared $L^2$ gradient and trace
norms. -/
theorem robinHeatBilinear_self_eq (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (κ c : ℝ) (u : TauCeti.W1p volume Ω 2) :
    robinHeatBilinear hΩ hb κ c u u =
      κ * ‖TauCeti.W1p.gradient u‖ ^ 2 +
        c⁻¹ * ‖TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u‖ ^ 2 := by
  rw [robinHeatBilinear_apply hΩ hb κ c u u, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Integral representation of `robinHeatBilinear` matching `Eq. (14)`. -/
theorem robinHeatBilinear_eq_integral (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (κ c : ℝ) (u v : TauCeti.W1p volume Ω 2) :
    robinHeatBilinear hΩ hb κ c u v =
      κ * (∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ) +
        c⁻¹ * ∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
          TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x *
            TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v x
              ∂(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))) := by
  rw [robinHeatBilinear_apply hΩ hb κ c u v, L2.inner_def, l2_real_inner_eq_integral]

private lemma mul_robinSteklovFormL_one_le_robinHeatBilinear
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {κ c : ℝ} (u : TauCeti.W1p volume Ω 2) :
    min κ c⁻¹ * TauCeti.robinSteklovFormL hΩ hb 1 u u ≤
      robinHeatBilinear hΩ hb κ c u u := by
  rw [TauCeti.robinSteklovFormL_self_eq hΩ hb 1 u, one_mul,
    robinHeatBilinear_self_eq hΩ hb κ c u, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (min_le_left κ c⁻¹) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right κ c⁻¹) (sq_nonneg _))

/-- Coercivity of `robinHeatBilinear` on `TauCeti.W1p volume Ω 2` for every nonempty bounded
preconnected Lipschitz domain `\Omega` and positive parameters `0 < κ` and `0 < c`. -/
theorem isCoercive_robinHeatBilinear (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty) {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) :
    IsCoercive (robinHeatBilinear hΩ hb κ c) := by
  obtain ⟨C, hC, hcoerc⟩ := TauCeti.isCoercive_robinSteklovFormL hΩ hb hconn hne one_pos
  have hm : 0 < min κ c⁻¹ := lt_min hκ (inv_pos.2 hc)
  refine ⟨min κ c⁻¹ * C, mul_pos hm hC, fun u ↦ ?_⟩
  calc (min κ c⁻¹ * C) * ‖u‖ * ‖u‖
      = min κ c⁻¹ * (C * ‖u‖ * ‖u‖) := by ring
    _ ≤ min κ c⁻¹ * TauCeti.robinSteklovFormL hΩ hb 1 u u :=
        mul_le_mul_of_nonneg_left (hcoerc u) hm.le
    _ ≤ robinHeatBilinear hΩ hb κ c u u :=
        mul_robinSteklovFormL_one_le_robinHeatBilinear hΩ hb u

/-! ### 3. Parameterized Robin Heat Right-Hand Side Functional -/

/-- Continuous linear right-hand side functional of the stationary Robin heat equation
(`Eq. (14)`):
$l_\mu(v) = \int_\Omega f v \, dx + \int_{\partial\Omega} c^{-1} u_{\mathrm{out}} \gamma(v) \, ds$
on `TauCeti.W1p volume Ω 2`. -/
noncomputable def robinHeatRhs (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (c : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (uOut : Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))))) :
    TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ _ f).comp
      (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) +
    c⁻¹ • (InnerProductSpace.toDual ℝ _ uOut).comp
      (TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb)

/-- Definitional formula for `robinHeatRhs`. -/
theorem robinHeatRhs_def (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (c : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (uOut : Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))))) :
    robinHeatRhs hΩ hb c f uOut =
      (InnerProductSpace.toDual ℝ _ f).comp
          (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) +
        c⁻¹ • (InnerProductSpace.toDual ℝ _ uOut).comp
          (TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb) := by rfl

/-- Evaluation of `robinHeatRhs` in terms of $L^2(\Omega)$ and $L^2(\partial\Omega)$ inner
products. -/
@[simp, grind =]
lemma robinHeatRhs_apply (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (c : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (uOut : Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))))) (v : TauCeti.W1p volume Ω 2) :
    robinHeatRhs hΩ hb c f uOut v =
      ⟪f, TauCeti.W1p.value v⟫_ℝ +
        c⁻¹ * ⟪uOut, TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ := by
  simp only [robinHeatRhs_def, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, InnerProductSpace.toDual_apply_apply, TauCeti.W1p.valueL_apply]

/-- Integral representation of `robinHeatRhs` matching `Eq. (14)`:
$l_\mu(v) = \int_\Omega f v \, dx +
\int_{\partial\Omega} c^{-1} u_{\mathrm{out}} \gamma(v) \, ds$. -/
theorem robinHeatRhs_eq_integral (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (c : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (uOut : Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))))) (v : TauCeti.W1p volume Ω 2) :
    robinHeatRhs hΩ hb c f uOut v =
      (∫ x in (Ω : Set (WithLp 2 (ℝ × E))), f x * TauCeti.W1p.value v x) +
        c⁻¹ * ∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
          uOut x * TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v x
            ∂(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))) := by
  rw [robinHeatRhs_apply hΩ hb c f uOut v, l2_real_inner_eq_integral, l2_real_inner_eq_integral]

/-! ### 4. Lax–Milgram Well-Posedness of Primal and Dual Robin Heat Problems -/

/-- Existence and uniqueness of the weak primal solution $u_\mu \in H^1(\Omega)$ to the stationary
Robin heat equation (`Eq. (14)`) when `0 < κ` and `0 < c`. -/
theorem existsUnique_robinHeat_primalSolution
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty) {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (uOut : Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))))) :
    ∃! u : TauCeti.W1p volume Ω 2,
      IsPrimalSolution (robinHeatBilinear hΩ hb κ c) (robinHeatRhs hΩ hb c f uOut) u :=
  existsUnique_primalSolution_of_isCoercive
    (isCoercive_robinHeatBilinear hΩ hb hconn hne hκ hc) (robinHeatRhs hΩ hb c f uOut)

/-- Existence and uniqueness of the weak dual/adjoint solution $p_\mu \in H^1(\Omega)$ associated
with the stationary Robin heat bilinear form when `0 < κ` and `0 < c`. -/
theorem existsUnique_robinHeat_dualSolution
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty) {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (j : TauCeti.W1p volume Ω 2 →L[ℝ] ℝ)
    (k : TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume Ω 2 →L[ℝ] ℝ)
    (u : TauCeti.W1p volume Ω 2) :
    ∃! p : TauCeti.W1p volume Ω 2, IsDualSolution (robinHeatBilinear hΩ hb κ c) j k u p :=
  existsUnique_dualSolution_of_isCoercive
    (isCoercive_robinHeatBilinear hΩ hb hconn hne hκ hc) j k u

end RobinHeatVariational

/-! ### 5. Concrete Non-Degenerate Witness on the Euclidean Unit Disc -/

section UnitDiscWitness

private lemma eq_zero_of_ae_eq_const_of_lp_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : 0 < μ s) {f : Lp ℝ 2 (μ.restrict s)} (hf : f = 0)
    {c : ℝ} (hc : (f : α → ℝ) =ᵐ[μ.restrict s] fun _ ↦ c) : c = 0 := by
  by_contra hne
  have hae : ∀ᵐ _x ∂(μ.restrict s), False := by
    filter_upwards [hc.symm, (Lp.ext_iff.1 hf).trans (Lp.coeFn_zero ℝ 2 _)] with _ h1 h2
    exact hne (h1.trans h2)
  have hbot : μ.restrict s univ = 0 := measure_mono_null (fun _ _ ↦ not_false) (ae_iff.1 hae)
  rw [Measure.restrict_apply_univ] at hbot
  exact hs.ne' hbot

/-- Concrete non-degenerate intended-domain witness for the stationary Robin heat equation on
the infinite-dimensional Sobolev Hilbert space `TauCeti.W1p volume TauCeti.unitDisc 2` with
`κ = 2 > 0`, `c = 1 / 2 > 0`, nonzero interior source `f`, and nonzero boundary temperature
`uOut` corresponding to $u_{\mathrm{out}} = 5$. -/
theorem unitDisc_robinHeat_witness :
    let hΩ := TauCeti.isLipschitzDomainWith_unitDisc (L := 1) one_pos
    let hb := TauCeti.isBounded_unitDisc
    ¬ FiniteDimensional ℝ (TauCeti.W1p volume TauCeti.unitDisc 2) ∧
      IsCoercive (robinHeatBilinear hΩ hb 2 (1 / 2)) ∧
      ∃ (f : Lp ℝ 2 (volume.restrict (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ)))))
        (uOut : Lp ℝ 2 ((μHE[finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
          (frontier (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ)))))),
        f ≠ 0 ∧ uOut ≠ 0 ∧
          (∃! u : TauCeti.W1p volume TauCeti.unitDisc 2,
            IsPrimalSolution (robinHeatBilinear hΩ hb 2 (1 / 2))
              (robinHeatRhs hΩ hb (1 / 2) f uOut) u) ∧
          (∀ (j : TauCeti.W1p volume TauCeti.unitDisc 2 →L[ℝ] ℝ)
            (k : TauCeti.W1p volume TauCeti.unitDisc 2 →L[ℝ]
              TauCeti.W1p volume TauCeti.unitDisc 2 →L[ℝ] ℝ)
            (u : TauCeti.W1p volume TauCeti.unitDisc 2),
            ∃! p : TauCeti.W1p volume TauCeti.unitDisc 2,
              IsDualSolution (robinHeatBilinear hΩ hb 2 (1 / 2)) j k u p) := by
  intro hΩ hb
  have hne : (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ))).Nonempty :=
    ⟨0, by rw [TauCeti.coe_unitDisc, mem_ball_zero_iff, norm_zero]; exact one_pos⟩
  have hconn : IsPreconnected (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ))) :=
    TauCeti.coe_unitDisc ▸ (convex_ball (0 : WithLp 2 (ℝ × ℝ)) 1).isPreconnected
  have hinf : ¬ FiniteDimensional ℝ (TauCeti.W1p volume TauCeti.unitDisc 2) :=
    TauCeti.W1p.not_finiteDimensional (mu := volume) (Omega := TauCeti.unitDisc) (p := 2) hne
  have hcoerc : IsCoercive (robinHeatBilinear hΩ hb 2 (1 / 2)) :=
    isCoercive_robinHeatBilinear hΩ hb hconn hne (by norm_num) (by norm_num)
  have hfin : IsFiniteMeasure (volume.restrict (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ)))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  let μΩ := volume.restrict (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ)))
  let u1 : TauCeti.W1p volume TauCeti.unitDisc 2 :=
    TauCeti.W1p.const (mu := volume) (Omega := TauCeti.unitDisc) (p := 2) 1
  let f : Lp ℝ 2 μΩ := TauCeti.W1p.value u1
  have hf_ae : (f : WithLp 2 (ℝ × ℝ) → ℝ) =ᵐ[μΩ] fun _ ↦ (1 : ℝ) := by
    dsimp only [f, u1]
    rw [TauCeti.W1p.value_const]
    exact Lp.coeFn_const 2 μΩ (1 : ℝ)
  have hf_ne : f ≠ 0 := fun hf0 ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) <| eq_zero_of_ae_eq_const_of_lp_eq_zero
      (TauCeti.unitDisc.isOpen.measure_pos volume hne) hf0 hf_ae
  let u5 : TauCeti.W1p volume TauCeti.unitDisc 2 :=
    TauCeti.W1p.const (mu := volume) (Omega := TauCeti.unitDisc) (p := 2) 5
  let uOut : Lp ℝ 2 ((μHE[finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
      (frontier (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ))))) :=
    TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u5
  have hu5_ae : TauCeti.W1p.value u5 =ᵐ[μΩ] fun _ ↦ (5 : ℝ) := by
    dsimp only [u5]
    rw [TauCeti.W1p.value_const]
    exact Lp.coeFn_const 2 μΩ (5 : ℝ)
  have huOut_ae : (uOut : WithLp 2 (ℝ × ℝ) → ℝ) =ᵐ[
      (μHE[finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
        (frontier (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ))))] fun _ ↦ (5 : ℝ) :=
    TauCeti.W1p.frontierTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top hΩ hb
      continuousOn_const hu5_ae
  have hpos_bd := (TauCeti.frontier_nonempty_and_euclideanHausdorffMeasure_pos hΩ hb hne).2
  have huOut_ne : uOut ≠ 0 := fun hu0 ↦
    (by norm_num : (5 : ℝ) ≠ 0) <| eq_zero_of_ae_eq_const_of_lp_eq_zero hpos_bd hu0 huOut_ae
  refine ⟨hinf, hcoerc, f, uOut, hf_ne, huOut_ne,
    existsUnique_robinHeat_primalSolution hΩ hb hconn hne (by norm_num) (by norm_num) f uOut,
    fun j k u ↦ existsUnique_robinHeat_dualSolution hΩ hb hconn hne
      (by norm_num) (by norm_num) j k u⟩

end UnitDiscWitness

/-! ### 6. Variable-Coefficient Stationary Robin Heat Equation on $H^1(\Omega)$ -/

section RobinHeatVariableCoeff

private lemma weightedL2_integrable
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : Measure α) {φ : α → ℝ} (hφ : Measurable φ) {M : ℝ} (hB : ∀ᵐ x ∂μ, |φ x| ≤ M)
    (g h : Lp F 2 μ) : Integrable (fun x ↦ φ x * ⟪g x, h x⟫_ℝ) μ := by
  refine (((Lp.memLp g).norm.integrable_mul (Lp.memLp h).norm).const_mul M).mono'
    (hφ.aestronglyMeasurable.mul (L2.integrable_inner g h).aestronglyMeasurable) ?_
  filter_upwards [hB] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hx (abs_real_inner_le_norm (g x) (h x)) (abs_nonneg _)
    ((abs_nonneg (φ x)).trans hx)

private lemma abs_weightedL2_le
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : Measure α) {φ : α → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ᵐ x ∂μ, |φ x| ≤ M) (g h : Lp F 2 μ) :
    |∫ x, φ x * ⟪g x, h x⟫_ℝ ∂μ| ≤ M * ‖g‖ * ‖h‖ := by
  let ag : Lp ℝ 2 μ := MemLp.toLp (fun x ↦ ‖g x‖) (Lp.memLp g).norm
  let ah : Lp ℝ 2 μ := MemLp.toLp (fun x ↦ ‖h x‖) (Lp.memLp h).norm
  have hag : ‖ag‖ = ‖g‖ := by
    rw [Lp.norm_toLp _ (Lp.memLp g).norm, eLpNorm_norm _ (Lp.aestronglyMeasurable g), ← Lp.norm_def]
  have hah : ‖ah‖ = ‖h‖ := by
    rw [Lp.norm_toLp _ (Lp.memLp h).norm, eLpNorm_norm _ (Lp.aestronglyMeasurable h), ← Lp.norm_def]
  have hae : (fun x ↦ ‖g x‖ * ‖h x‖) =ᵐ[μ] fun x ↦ ag x * ah x := by
    filter_upwards [(Lp.memLp g).norm.coeFn_toLp, (Lp.memLp h).norm.coeFn_toLp] with x hxg xhh
    rw [hxg, xhh]
  calc |∫ x, φ x * ⟪g x, h x⟫_ℝ ∂μ|
      ≤ ∫ x, |φ x * ⟪g x, h x⟫_ℝ| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, M * (‖g x‖ * ‖h x‖) ∂μ := by
        refine integral_mono_ae (weightedL2_integrable μ hφ hB g h).norm
          (((Lp.memLp g).norm.integrable_mul (Lp.memLp h).norm).const_mul M) ?_
        filter_upwards [hB] with x hx
        rw [abs_mul]
        exact mul_le_mul hx (abs_real_inner_le_norm (g x) (h x)) (abs_nonneg _) hM
    _ = M * ∫ x, ‖g x‖ * ‖h x‖ ∂μ := integral_const_mul M _
    _ ≤ M * ‖g‖ * ‖h‖ := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hM
        calc ∫ x, ‖g x‖ * ‖h x‖ ∂μ = ∫ x, ag x * ah x ∂μ := integral_congr_ae hae
          _ = ⟪ag, ah⟫_ℝ := (l2_real_inner_eq_integral ag ah).symm
          _ ≤ ‖ag‖ * ‖ah‖ := real_inner_le_norm ag ah
          _ = ‖g‖ * ‖h‖ := by rw [hag, hah]

private noncomputable def weightedL2Bilinear
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : Measure α) (φ : α → ℝ) (hφ : Measurable φ) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ᵐ x ∂μ, |φ x| ≤ M) : Lp F 2 μ →L[ℝ] Lp F 2 μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun g ↦
        { toFun := fun h ↦ ∫ x, φ x * ⟪g x, h x⟫_ℝ ∂μ
          map_add' := fun h₁ h₂ ↦ by
            have hae : (fun x ↦ φ x * ⟪g x, (h₁ + h₂) x⟫_ℝ) =ᵐ[μ]
                fun x ↦ φ x * ⟪g x, h₁ x⟫_ℝ + φ x * ⟪g x, h₂ x⟫_ℝ := by
              filter_upwards [Lp.coeFn_add h₁ h₂] with x hx
              rw [hx, Pi.add_apply, inner_add_right, mul_add]
            rw [integral_congr_ae hae, integral_add (weightedL2_integrable μ hφ hB g h₁)
              (weightedL2_integrable μ hφ hB g h₂)]
          map_smul' := fun r h ↦ by
            have hae : (fun x ↦ φ x * ⟪g x, (r • h) x⟫_ℝ) =ᵐ[μ]
                fun x ↦ r * (φ x * ⟪g x, h x⟫_ℝ) := by
              filter_upwards [Lp.coeFn_smul r h] with x hx
              rw [hx, Pi.smul_apply, inner_smul_right]; ring
            rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun g₁ g₂ ↦ by
        ext h; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        have hae : (fun x ↦ φ x * ⟪(g₁ + g₂) x, h x⟫_ℝ) =ᵐ[μ]
            fun x ↦ φ x * ⟪g₁ x, h x⟫_ℝ + φ x * ⟪g₂ x, h x⟫_ℝ := by
          filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
          rw [hx, Pi.add_apply, inner_add_left, mul_add]
        rw [integral_congr_ae hae, integral_add (weightedL2_integrable μ hφ hB g₁ h)
          (weightedL2_integrable μ hφ hB g₂ h)]
      map_smul' := fun r g ↦ by
        ext h; simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          smul_eq_mul]
        have hae : (fun x ↦ φ x * ⟪(r • g) x, h x⟫_ℝ) =ᵐ[μ]
            fun x ↦ r * (φ x * ⟪g x, h x⟫_ℝ) := by
          filter_upwards [Lp.coeFn_smul r g] with x hx
          rw [hx, Pi.smul_apply, inner_smul_left, conj_trivial]; ring
        rw [integral_congr_ae hae, integral_const_mul] }
    M (abs_weightedL2_le μ hφ hM hB)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}

private lemma ae_abs_kappa_le {κ : WithLp 2 (ℝ × E) → ℝ} {κMin κMax : ℝ}
    (hκ_min : ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))), κMin ≤ κ x)
    (hκ_max : ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))), κ x ≤ κMax) (hκMin : 0 < κMin) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))), |κ x| ≤ max κMin κMax := by
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [abs_le]
  exact ⟨by linarith [hκMin, hκ_min x hx, le_max_left κMin κMax],
    (hκ_max x hx).trans (le_max_right κMin κMax)⟩

private lemma ae_abs_inv_c_le {c : WithLp 2 (ℝ × E) → ℝ} {cMin cMax : ℝ}
    (hc_min : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), cMin ≤ c x)
    (hc_max : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), c x ≤ cMax) (hcMin : 0 < cMin) :
    ∀ᵐ x ∂((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))), |(c x)⁻¹| ≤ max |cMax⁻¹| |cMin⁻¹| := by
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  have h1 : cMax⁻¹ ≤ (c x)⁻¹ := inv_anti₀ (hcMin.trans_le (hc_min x hx)) (hc_max x hx)
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le cMax⁻¹, le_max_left |cMax⁻¹| |cMin⁻¹|],
    (inv_anti₀ hcMin (hc_min x hx)).trans ((le_abs_self cMin⁻¹).trans (le_max_right _ _))⟩

private lemma ae_abs_inv_c_le_min {c : WithLp 2 (ℝ × E) → ℝ} {cMin : ℝ}
    (hc_min : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), cMin ≤ c x) (hcMin : 0 < cMin) :
    ∀ᵐ x ∂((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))), |(c x)⁻¹| ≤ cMin⁻¹ := by
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  rw [abs_of_pos (inv_pos.2 (hcMin.trans_le (hc_min x hx)))]
  exact inv_anti₀ hcMin (hc_min x hx)

/-- Continuous bilinear form of the variable-coefficient stationary Robin heat equation
(`Eq. (14)`):
$a_\mu(u, v) = \int_\Omega \kappa_\mu(x) \langle \nabla u(x), \nabla v(x) \rangle \, dx +
\int_{\partial\Omega} c_\mu(x)^{-1} \gamma(u)(x) \gamma(v)(x) \, ds(x)$
on `TauCeti.W1p volume Ω 2` for measurable bounded $\kappa_\mu$ and $c_\mu$. -/
noncomputable def robinHeatVarBilinear
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (κ : WithLp 2 (ℝ × E) → ℝ) {κMin κMax : ℝ} (hκ_meas : Measurable κ)
    (hκ_min : ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))), κMin ≤ κ x)
    (hκ_max : ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))), κ x ≤ κMax) (hκMin : 0 < κMin)
    (c : WithLp 2 (ℝ × E) → ℝ) {cMin cMax : ℝ} (hc_meas : Measurable c)
    (hc_min : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), cMin ≤ c x)
    (hc_max : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), c x ≤ cMax) (hcMin : 0 < cMin) :
    TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
  (weightedL2Bilinear (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) κ hκ_meas
      (le_trans hκMin.le (le_max_left κMin κMax))
      (ae_abs_kappa_le hκ_min hκ_max hκMin)).bilinearComp
      (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
      (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)) +
    (weightedL2Bilinear
        ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × E)))))
        (fun x ↦ (c x)⁻¹) hc_meas.inv
        (le_trans (abs_nonneg _) (le_max_right |cMax⁻¹| |cMin⁻¹|))
        (ae_abs_inv_c_le hc_min hc_max hcMin)).bilinearComp
      (TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb)
      (TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb)

/-- Integral evaluation of `robinHeatVarBilinear` matching `Eq. (14)`. -/
@[simp, grind =]
lemma robinHeatVarBilinear_apply
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (κ : WithLp 2 (ℝ × E) → ℝ) {κMin κMax : ℝ} (hκ_meas : Measurable κ)
    (hκ_min : ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))), κMin ≤ κ x)
    (hκ_max : ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))), κ x ≤ κMax) (hκMin : 0 < κMin)
    (c : WithLp 2 (ℝ × E) → ℝ) {cMin cMax : ℝ} (hc_meas : Measurable c)
    (hc_min : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), cMin ≤ c x)
    (hc_max : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), c x ≤ cMax) (hcMin : 0 < cMin)
    (u v : TauCeti.W1p volume Ω 2) :
    robinHeatVarBilinear hΩ hb κ hκ_meas hκ_min hκ_max hκMin
        c hc_meas hc_min hc_max hcMin u v =
      (∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        κ x * ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ) +
        ∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
          (c x)⁻¹ *
            (TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x *
              TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v x)
            ∂(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))) := by
  simp only [robinHeatVarBilinear, add_apply, ContinuousLinearMap.bilinearComp_apply,
    weightedL2Bilinear, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
    TauCeti.W1p.gradientL_apply]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial]; ring

/-- Symmetry of `robinHeatVarBilinear`. -/
theorem robinHeatVarBilinear_symm
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (κ : WithLp 2 (ℝ × E) → ℝ) {κMin κMax : ℝ} (hκ_meas : Measurable κ)
    (hκ_min : ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))), κMin ≤ κ x)
    (hκ_max : ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))), κ x ≤ κMax) (hκMin : 0 < κMin)
    (c : WithLp 2 (ℝ × E) → ℝ) {cMin cMax : ℝ} (hc_meas : Measurable c)
    (hc_min : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), cMin ≤ c x)
    (hc_max : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), c x ≤ cMax) (hcMin : 0 < cMin)
    (u v : TauCeti.W1p volume Ω 2) :
    robinHeatVarBilinear hΩ hb κ hκ_meas hκ_min hκ_max hκMin
        c hc_meas hc_min hc_max hcMin u v =
      robinHeatVarBilinear hΩ hb κ hκ_meas hκ_min hκ_max hκMin
        c hc_meas hc_min hc_max hcMin v u := by
  rw [robinHeatVarBilinear_apply, robinHeatVarBilinear_apply]
  congr 1
  · exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [real_inner_comm])
  · exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)

/-- Coercivity of `robinHeatVarBilinear` on `TauCeti.W1p volume Ω 2` with explicit coercivity
constant `min κMin cMax⁻¹ * C` via `TauCeti.isCoercive_robinSteklovFormL`. -/
theorem isCoercive_robinHeatVarBilinear
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty)
    (κ : WithLp 2 (ℝ × E) → ℝ) {κMin κMax : ℝ} (hκ_meas : Measurable κ)
    (hκ_min : ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))), κMin ≤ κ x)
    (hκ_max : ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))), κ x ≤ κMax) (hκMin : 0 < κMin)
    (c : WithLp 2 (ℝ × E) → ℝ) {cMin cMax : ℝ} (hc_meas : Measurable c)
    (hc_min : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), cMin ≤ c x)
    (hc_max : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), c x ≤ cMax) (hcMin : 0 < cMin) :
    IsCoercive (robinHeatVarBilinear hΩ hb κ hκ_meas hκ_min hκ_max hκMin
      c hc_meas hc_min hc_max hcMin) := by
  obtain ⟨x₀, hx₀⟩ := (TauCeti.frontier_nonempty_and_euclideanHausdorffMeasure_pos hΩ hb hne).1
  have hcMax : 0 < cMax := hcMin.trans_le ((hc_min x₀ hx₀).trans (hc_max x₀ hx₀))
  obtain ⟨C, hC, hcoerc⟩ := TauCeti.isCoercive_robinSteklovFormL hΩ hb hconn hne one_pos
  have hm : 0 < min κMin cMax⁻¹ := lt_min hκMin (inv_pos.2 hcMax)
  refine ⟨min κMin cMax⁻¹ * C, mul_pos hm hC, fun u ↦ ?_⟩
  let g := TauCeti.W1p.gradient u
  let γu := TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u
  let μBd := (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
    (frontier (Ω : Set (WithLp 2 (ℝ × E))))
  have hΩ_le : κMin * ‖g‖ ^ 2 ≤
      ∫ x in (Ω : Set (WithLp 2 (ℝ × E))), κ x * ⟪g x, g x⟫_ℝ := by
    calc κMin * ‖g‖ ^ 2
        = ∫ x in (Ω : Set (WithLp 2 (ℝ × E))), κMin * ⟪g x, g x⟫_ℝ := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_const_mul]
      _ ≤ ∫ x in (Ω : Set (WithLp 2 (ℝ × E))), κ x * ⟪g x, g x⟫_ℝ := by
          refine integral_mono_ae ((L2.integrable_inner g g).const_mul κMin)
            (weightedL2_integrable _ hκ_meas (ae_abs_kappa_le hκ_min hκ_max hκMin) g g) ?_
          filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
          exact mul_le_mul_of_nonneg_right (hκ_min x hx) real_inner_self_nonneg
  have hbd_le : cMax⁻¹ * ‖γu‖ ^ 2 ≤ ∫ x, (c x)⁻¹ * (γu x * γu x) ∂μBd := by
    calc cMax⁻¹ * ‖γu‖ ^ 2
        = ∫ x, cMax⁻¹ * (γu x * γu x) ∂μBd := by
            rw [← real_inner_self_eq_norm_sq, l2_real_inner_eq_integral, integral_const_mul]
      _ ≤ ∫ x, (c x)⁻¹ * (γu x * γu x) ∂μBd := by
          refine integral_mono_ae (((Lp.memLp γu).integrable_mul (Lp.memLp γu)).const_mul cMax⁻¹)
            ((weightedL2_integrable μBd hc_meas.inv
              (ae_abs_inv_c_le hc_min hc_max hcMin) γu γu).congr
              (Filter.Eventually.of_forall fun x ↦ by
                dsimp only; rw [RCLike.inner_apply, conj_trivial]; rfl)) ?_
          filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
          exact mul_le_mul_of_nonneg_right
            (inv_anti₀ (hcMin.trans_le (hc_min x hx)) (hc_max x hx)) (mul_self_nonneg _)
  calc (min κMin cMax⁻¹ * C) * ‖u‖ * ‖u‖
      = min κMin cMax⁻¹ * (C * ‖u‖ * ‖u‖) := by ring
    _ ≤ min κMin cMax⁻¹ * TauCeti.robinSteklovFormL hΩ hb 1 u u :=
        mul_le_mul_of_nonneg_left (hcoerc u) hm.le
    _ = min κMin cMax⁻¹ * ‖g‖ ^ 2 + min κMin cMax⁻¹ * ‖γu‖ ^ 2 := by
        rw [TauCeti.robinSteklovFormL_self_eq hΩ hb 1 u, one_mul, mul_add]
    _ ≤ κMin * ‖g‖ ^ 2 + cMax⁻¹ * ‖γu‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    _ ≤ robinHeatVarBilinear hΩ hb κ hκ_meas hκ_min hκ_max hκMin
          c hc_meas hc_min hc_max hcMin u u := by
        rw [robinHeatVarBilinear_apply]; exact add_le_add hΩ_le hbd_le

/-- Continuous linear right-hand side functional of the variable-coefficient stationary Robin
heat equation (`Eq. (14)`):
$l_\mu(v) = \int_\Omega f(x) v(x) \, dx +
\int_{\partial\Omega} c_\mu(x)^{-1} u_{\mathrm{out}}(x) \gamma(v)(x) \, ds(x)$
on `TauCeti.W1p volume Ω 2`. -/
noncomputable def robinHeatVarRhs
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (c : WithLp 2 (ℝ × E) → ℝ) {cMin : ℝ} (hc_meas : Measurable c)
    (hc_min : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), cMin ≤ c x) (hcMin : 0 < cMin)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (uOut : Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))))) :
    TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ _ f).comp
      (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) +
    (weightedL2Bilinear
        ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × E)))))
        (fun x ↦ (c x)⁻¹) hc_meas.inv (inv_nonneg.2 hcMin.le)
        (ae_abs_inv_c_le_min hc_min hcMin) uOut).comp
      (TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb)

/-- Integral evaluation of `robinHeatVarRhs` matching `Eq. (14)`. -/
@[simp, grind =]
lemma robinHeatVarRhs_apply
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (c : WithLp 2 (ℝ × E) → ℝ) {cMin : ℝ} (hc_meas : Measurable c)
    (hc_min : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), cMin ≤ c x) (hcMin : 0 < cMin)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (uOut : Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))))) (v : TauCeti.W1p volume Ω 2) :
    robinHeatVarRhs hΩ hb c hc_meas hc_min hcMin f uOut v =
      (∫ x in (Ω : Set (WithLp 2 (ℝ × E))), f x * TauCeti.W1p.value v x) +
        ∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
          (c x)⁻¹ *
            (uOut x * TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v x)
            ∂(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))) := by
  simp only [robinHeatVarRhs, add_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, TauCeti.W1p.valueL_apply, weightedL2Bilinear,
    LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [l2_real_inner_eq_integral]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial]; ring

/-- Existence and uniqueness of the weak primal solution $u_\mu \in H^1(\Omega)$ to the
variable-coefficient stationary Robin heat equation (`Eq. (14)`). -/
theorem existsUnique_robinHeatVar_primalSolution
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty)
    (κ : WithLp 2 (ℝ × E) → ℝ) {κMin κMax : ℝ} (hκ_meas : Measurable κ)
    (hκ_min : ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))), κMin ≤ κ x)
    (hκ_max : ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))), κ x ≤ κMax) (hκMin : 0 < κMin)
    (c : WithLp 2 (ℝ × E) → ℝ) {cMin cMax : ℝ} (hc_meas : Measurable c)
    (hc_min : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), cMin ≤ c x)
    (hc_max : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), c x ≤ cMax) (hcMin : 0 < cMin)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (uOut : Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))))) :
    ∃! u : TauCeti.W1p volume Ω 2,
      IsPrimalSolution
        (robinHeatVarBilinear hΩ hb κ hκ_meas hκ_min hκ_max hκMin
          c hc_meas hc_min hc_max hcMin)
        (robinHeatVarRhs hΩ hb c hc_meas hc_min hcMin f uOut) u :=
  existsUnique_primalSolution_of_isCoercive
    (isCoercive_robinHeatVarBilinear hΩ hb hconn hne κ hκ_meas hκ_min hκ_max hκMin
      c hc_meas hc_min hc_max hcMin)
    (robinHeatVarRhs hΩ hb c hc_meas hc_min hcMin f uOut)

/-- Existence and uniqueness of the weak dual/adjoint solution $p_\mu \in H^1(\Omega)$ associated
with the variable-coefficient stationary Robin heat bilinear form. -/
theorem existsUnique_robinHeatVar_dualSolution
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty)
    (κ : WithLp 2 (ℝ × E) → ℝ) {κMin κMax : ℝ} (hκ_meas : Measurable κ)
    (hκ_min : ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))), κMin ≤ κ x)
    (hκ_max : ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))), κ x ≤ κMax) (hκMin : 0 < κMin)
    (c : WithLp 2 (ℝ × E) → ℝ) {cMin cMax : ℝ} (hc_meas : Measurable c)
    (hc_min : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), cMin ≤ c x)
    (hc_max : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), c x ≤ cMax) (hcMin : 0 < cMin)
    (j : TauCeti.W1p volume Ω 2 →L[ℝ] ℝ)
    (k : TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume Ω 2 →L[ℝ] ℝ)
    (u : TauCeti.W1p volume Ω 2) :
    ∃! p : TauCeti.W1p volume Ω 2,
      IsDualSolution
        (robinHeatVarBilinear hΩ hb κ hκ_meas hκ_min hκ_max hκMin
          c hc_meas hc_min hc_max hcMin)
        j k u p :=
  existsUnique_dualSolution_of_isCoercive
    (isCoercive_robinHeatVarBilinear hΩ hb hconn hne κ hκ_meas hκ_min hκ_max hκMin
      c hc_meas hc_min hc_max hcMin)
    j k u

/-- Non-degenerate variable-coefficient witness on `TauCeti.W1p volume TauCeti.unitDisc 2`
with spatially varying diffusion $\kappa(x) = 2 + (1 + \|x\|^2)^{-1} \in [2, 3]$ and Robin
coefficient $c(x) = \frac{1}{2} + (1 + \|x\|^2)^{-1} \in [\frac{1}{2}, \frac{3}{2}]$. -/
theorem unitDisc_robinHeatVar_witness :
    let hΩ := TauCeti.isLipschitzDomainWith_unitDisc (L := 1) one_pos
    let hb := TauCeti.isBounded_unitDisc
    let κ : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦ 2 + (1 + ‖x‖ ^ 2)⁻¹
    let c : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) + (1 + ‖x‖ ^ 2)⁻¹
    have hκ_meas : Measurable κ := by
      refine Continuous.measurable (continuous_const.add (Continuous.inv₀ (by fun_prop) fun x ↦ ?_))
      positivity
    have hc_meas : Measurable c := by
      refine Continuous.measurable (continuous_const.add (Continuous.inv₀ (by fun_prop) fun x ↦ ?_))
      positivity
    have hκ_min : ∀ x ∈ (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ))), (2 : ℝ) ≤ κ x := fun x _ ↦
      by dsimp only [κ]; linarith [inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 1 + ‖x‖ ^ 2)]
    have hκ_max : ∀ x ∈ (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ))), κ x ≤ 3 := fun x _ ↦ by
      dsimp only [κ]
      have h1 : (1 + ‖x‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x‖])
      linarith
    have hc_min : ∀ x ∈ frontier (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ))),
        (1 / 2 : ℝ) ≤ c x := fun x _ ↦
      by dsimp only [c]; linarith [inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 1 + ‖x‖ ^ 2)]
    have hc_max : ∀ x ∈ frontier (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ))),
        c x ≤ 3 / 2 := fun x _ ↦ by
      dsimp only [c]
      have h1 : (1 + ‖x‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x‖])
      linarith
    IsCoercive (robinHeatVarBilinear hΩ hb κ hκ_meas hκ_min hκ_max (by norm_num)
      c hc_meas hc_min hc_max (by norm_num)) ∧
      ∀ (f : Lp ℝ 2 (volume.restrict (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ)))))
        (uOut : Lp ℝ 2 ((μHE[finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
          (frontier (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ)))))),
        ∃! u : TauCeti.W1p volume TauCeti.unitDisc 2,
          IsPrimalSolution
            (robinHeatVarBilinear hΩ hb κ hκ_meas hκ_min hκ_max (by norm_num)
              c hc_meas hc_min hc_max (by norm_num))
            (robinHeatVarRhs hΩ hb c hc_meas hc_min (by norm_num) f uOut) u := by
  intro hΩ hb κ c hκ_meas hc_meas hκ_min hκ_max hc_min hc_max
  have hne : (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ))).Nonempty :=
    ⟨0, by rw [TauCeti.coe_unitDisc, mem_ball_zero_iff, norm_zero]; exact one_pos⟩
  have hconn : IsPreconnected (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ))) :=
    TauCeti.coe_unitDisc ▸ (convex_ball (0 : WithLp 2 (ℝ × ℝ)) 1).isPreconnected
  exact ⟨isCoercive_robinHeatVarBilinear hΩ hb hconn hne κ hκ_meas hκ_min hκ_max (by norm_num)
      c hc_meas hc_min hc_max (by norm_num),
    fun f uOut ↦ existsUnique_robinHeatVar_primalSolution hΩ hb hconn hne
      κ hκ_meas hκ_min hκ_max (by norm_num) c hc_meas hc_min hc_max (by norm_num) f uOut⟩

end RobinHeatVariableCoeff

/-! ### 7. Blueprint Rectangular Domain $\Omega_{\mathrm{rect}} = (0, 2) \times (0, 1)$ -/

section BlueprintRectDomain

/-- The open rectangular computational domain $\Omega_{\mathrm{rect}} = (0, 2) \times (0, 1)
\subset \mathbb{R}^2$ corresponding to the interior of the building blueprint domain. -/
def blueprintRect : Opens (WithLp 2 (ℝ × ℝ)) where
  carrier := {x : WithLp 2 (ℝ × ℝ) | 0 < x.fst ∧ x.fst < 2 ∧ 0 < x.snd ∧ x.snd < 1}
  is_open' := by
    have hfst : Continuous fun x : WithLp 2 (ℝ × ℝ) ↦ x.fst :=
      continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ)
    have hsnd : Continuous fun x : WithLp 2 (ℝ × ℝ) ↦ x.snd :=
      continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ)
    exact (isOpen_lt continuous_const hfst).inter <|
      (isOpen_lt hfst continuous_const).inter <|
      (isOpen_lt continuous_const hsnd).inter (isOpen_lt hsnd continuous_const)

/-- Membership characterization for `blueprintRect`. -/
@[simp, grind =]
lemma mem_blueprintRect_iff (x : WithLp 2 (ℝ × ℝ)) :
    x ∈ blueprintRect ↔ 0 < x.fst ∧ x.fst < 2 ∧ 0 < x.snd ∧ x.snd < 1 :=
  Iff.rfl

/-- The rectangular blueprint domain `blueprintRect` is nonempty. -/
theorem blueprintRect_nonempty : (blueprintRect : Set (WithLp 2 (ℝ × ℝ))).Nonempty :=
  ⟨WithLp.toLp 2 ((1 : ℝ), (1 / 2 : ℝ)), by
    change (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    norm_num⟩

/-- The rectangular blueprint domain `blueprintRect` is convex. -/
theorem blueprintRect_convex : Convex ℝ (blueprintRect : Set (WithLp 2 (ℝ × ℝ))) := by
  intro x hx y hy a b ha hb hab
  rw [SetLike.mem_coe, mem_blueprintRect_iff] at hx hy ⊢
  simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp only [zero_mul, one_mul, zero_add]
    exact hy
  · refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The rectangular blueprint domain `blueprintRect` is bounded (contained in `ball 0 3`). -/
theorem blueprintRect_isBounded : IsBounded (blueprintRect : Set (WithLp 2 (ℝ × ℝ))) := by
  refine (isBounded_ball (x := (0 : WithLp 2 (ℝ × ℝ))) (r := 3)).subset fun x hx ↦ ?_
  rw [SetLike.mem_coe, mem_blueprintRect_iff] at hx
  rw [mem_ball_zero_iff]
  have hsq : ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hsq
  have hlt : ‖x‖ ^ 2 < 3 ^ 2 := by nlinarith
  nlinarith [norm_nonneg x]

/-- The rectangular blueprint domain `blueprintRect` is a bounded Lipschitz domain. -/
theorem blueprintRect_exists_isLipschitzDomainWith :
    ∃ L : ℝ≥0, (blueprintRect : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L :=
  blueprintRect_convex.exists_isLipschitzDomainWith_of_isBounded blueprintRect.isOpen
    blueprintRect_isBounded

/-- Non-degenerate variable-coefficient witness on `TauCeti.W1p volume blueprintRect 2` with
spatially varying diffusion $\kappa(x) = 2 + (1 + \|x\|^2)^{-1} \in [2, 3]$ and Robin coefficient
$c(x) = \frac{1}{2} + (1 + \|x\|^2)^{-1} \in [\frac{1}{2}, \frac{3}{2}]$, establishing
infinite-dimensionality, coercivity, and unique Lax–Milgram primal and dual solvability. -/
theorem blueprintRect_robinHeatVar_witness :
    let hb := blueprintRect_isBounded
    let κ : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦ 2 + (1 + ‖x‖ ^ 2)⁻¹
    let c : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) + (1 + ‖x‖ ^ 2)⁻¹
    have hκ_meas : Measurable κ := by
      refine Continuous.measurable (continuous_const.add (Continuous.inv₀ (by fun_prop) fun x ↦ ?_))
      positivity
    have hc_meas : Measurable c := by
      refine Continuous.measurable (continuous_const.add (Continuous.inv₀ (by fun_prop) fun x ↦ ?_))
      positivity
    have hκ_min : ∀ x ∈ (blueprintRect : Set (WithLp 2 (ℝ × ℝ))), (2 : ℝ) ≤ κ x := fun x _ ↦
      by dsimp only [κ]; linarith [inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 1 + ‖x‖ ^ 2)]
    have hκ_max : ∀ x ∈ (blueprintRect : Set (WithLp 2 (ℝ × ℝ))), κ x ≤ 3 := fun x _ ↦ by
      dsimp only [κ]
      have h1 : (1 + ‖x‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x‖])
      linarith
    have hc_min : ∀ x ∈ frontier (blueprintRect : Set (WithLp 2 (ℝ × ℝ))),
        (1 / 2 : ℝ) ≤ c x := fun x _ ↦
      by dsimp only [c]; linarith [inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 1 + ‖x‖ ^ 2)]
    have hc_max : ∀ x ∈ frontier (blueprintRect : Set (WithLp 2 (ℝ × ℝ))),
        c x ≤ 3 / 2 := fun x _ ↦ by
      dsimp only [c]
      have h1 : (1 + ‖x‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x‖])
      linarith
    ¬ FiniteDimensional ℝ (TauCeti.W1p volume blueprintRect 2) ∧
      ∃ (L : ℝ≥0) (hΩ : (blueprintRect : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L),
        IsCoercive (robinHeatVarBilinear hΩ hb κ hκ_meas hκ_min hκ_max (by norm_num)
          c hc_meas hc_min hc_max (by norm_num)) ∧
        (∀ (f : Lp ℝ 2 (volume.restrict (blueprintRect : Set (WithLp 2 (ℝ × ℝ)))))
          (uOut : Lp ℝ 2 ((μHE[finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
            (frontier (blueprintRect : Set (WithLp 2 (ℝ × ℝ)))))),
          ∃! u : TauCeti.W1p volume blueprintRect 2,
            IsPrimalSolution
              (robinHeatVarBilinear hΩ hb κ hκ_meas hκ_min hκ_max (by norm_num)
                c hc_meas hc_min hc_max (by norm_num))
              (robinHeatVarRhs hΩ hb c hc_meas hc_min (by norm_num) f uOut) u) ∧
        (∀ (j : TauCeti.W1p volume blueprintRect 2 →L[ℝ] ℝ)
          (k : TauCeti.W1p volume blueprintRect 2 →L[ℝ]
            TauCeti.W1p volume blueprintRect 2 →L[ℝ] ℝ)
          (u : TauCeti.W1p volume blueprintRect 2),
          ∃! p : TauCeti.W1p volume blueprintRect 2,
            IsDualSolution
              (robinHeatVarBilinear hΩ hb κ hκ_meas hκ_min hκ_max (by norm_num)
                c hc_meas hc_min hc_max (by norm_num))
              j k u p) := by
  intro hb κ c hκ_meas hc_meas hκ_min hκ_max hc_min hc_max
  have hne := blueprintRect_nonempty
  have hconn := blueprintRect_convex.isPreconnected
  have hinf : ¬ FiniteDimensional ℝ (TauCeti.W1p volume blueprintRect 2) :=
    TauCeti.W1p.not_finiteDimensional (mu := volume) (Omega := blueprintRect) (p := 2) hne
  obtain ⟨L, hΩ⟩ := blueprintRect_exists_isLipschitzDomainWith
  exact ⟨hinf, L, hΩ,
    isCoercive_robinHeatVarBilinear hΩ hb hconn hne κ hκ_meas hκ_min hκ_max (by norm_num)
      c hc_meas hc_min hc_max (by norm_num),
    fun f uOut ↦ existsUnique_robinHeatVar_primalSolution hΩ hb hconn hne
      κ hκ_meas hκ_min hκ_max (by norm_num) c hc_meas hc_min hc_max (by norm_num) f uOut,
    fun j k u ↦ existsUnique_robinHeatVar_dualSolution hΩ hb hconn hne
      κ hκ_meas hκ_min hκ_max (by norm_num) c hc_meas hc_min hc_max (by norm_num) j k u⟩

end BlueprintRectDomain

end Papers.arxiv_2105_01433
