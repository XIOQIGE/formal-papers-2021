module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iva Dokuzova, "Curvature properties of
   Riemannian manifolds with skew-circulant structures", arXiv:2108.04569,
   https://arxiv.org/abs/2108.04569. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04569.SBasisAngles
public import Papers.arxiv_2108_04569.SkewCirculantManifold
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

/-!
# Sectional Curvatures of Two-Planes Spanned by `S`-Bases

This module formalizes Section 4 (``) of Iva Dokuzova, *Curvature properties of
Riemannian manifolds with skew-circulant structures* (`arXiv:2108.04569v1`).

## Main declarations

* `Papers.arxiv_2108_04569.planeCurvature` and `planeCurvature_eq_neg_sectionalCurvature`:
  the sectional curvature `k(x, y) = R(x, y, x, y) / (g(x, x) g(y, y) - g(x, y)²)` (`\eqref{3.3}`)
  and its sign bridge `-CovariantDerivative.sectionalCurvature`.
* `Papers.arxiv_2108_04569.planeCurvature_sBasis_eq`: invariance of the six basic `2`-plane
  curvatures `k(x, Sx) = k(Sx, S²x) = k(S²x, S³x) = k(S³x, x)` and `k(x, S²x) = k(Sx, S³x)`
  under full `S`-invariance `\eqref{R}` (Theorem 4.1, ``).
* `Papers.arxiv_2108_04569.planeCurvature_orthonormalSBasis_formula`: angular relation
  expressing `2(1 - cos² φ) k(u, Su) + k(u, S²u)` relative to an orthonormal `S`-basis
  `{S³x, S²x, Sx, x}` (Theorem 4.2, ``, `\eqref{mu+mu}`).
* `Papers.arxiv_2108_04569.planeCurvature_angle_pi_div_three_two_pi_div_three`: expression of
  `2(1 - cos² φ) k(u, Su) + k(u, S²u)` in terms of `S`-bases at angles `π / 3` and `2π / 3`
  (Theorem 4.3, `\eqref{mu-r2}`).
* `Papers.arxiv_2108_04569.planeCurvature_sBasis_of_hasPartialCurvatureInvarianceAt`:
  relation `k(x, S²x) = k(Sx, S³x) = 2(1 - cos² φ) k(x, Sx)` under partial curvature invariance
  `\eqref{R1}` (Proposition 4.4, ``, `\eqref{3.21*}`).
* `Papers.arxiv_2108_04569.planeCurvature_orthonormalSBasis_of_hasPartialCurvatureInvarianceAt`:
  angular formula for `k(u, Su)` under `\eqref{R1}` in terms of `k(x, Sx)` and `k(v, Sv)` at
  angle `π / 3` (Theorem 4.5, ``, `\eqref{mu-r4}`).

## Source correspondence

* Section `sec:3` (`\eqref{3.3}`, Theorem `predl`, `\eqref{3.21}`, `\eqref{3.31}`, Theorem `th4`,
  `\eqref{mu+mu}`, Theorem 4.3 `\eqref{mu-r2}`, Proposition `pred_L1` `\eqref{3.21*}`, and
  Theorem `th6` `\eqref{mu-r4}`).

## Formalization Notes

None.
-/

public section

open Bundle CovariantDerivative InnerProductGeometry Matrix
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2108_04569

section SectionalCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]

/-! ### Sectional curvature of a `2`-plane (`\eqref{3.3}`) and Theorem 4.1 -/

section BasicPlane

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Sectional curvature `k(x, y) = R(x, y, x, y) / (g(x, x) g(y, y) - g(x, y)²)` of the
`2`-plane spanned by `x, y` (`\eqref{3.3}`). -/
def planeCurvature (p : M) (x y : TangentSpace I p) : ℝ :=
  cov.riemannCurvatureTensor p x y x y / (Matrix.gram ℝ ![x, y]).det

/-- Unfolded definition of `planeCurvature`. -/
theorem planeCurvature_def (p : M) (x y : TangentSpace I p) :
    planeCurvature cov p x y =
      cov.riemannCurvatureTensor p x y x y / (⟪x, x⟫_ℝ * ⟪y, y⟫_ℝ - ⟪x, y⟫_ℝ ^ 2) := by
  rw [planeCurvature, Matrix.real_det_gram_fin_two]

end BasicPlane

section Theorems

variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞]

/-- Sign bridge comparing `planeCurvature` (`\eqref{3.3}`, using `R(x, y, x, y)`) with
`CovariantDerivative.sectionalCurvature` (using `⟪R(x, y)y, x⟫`). -/
theorem planeCurvature_eq_neg_sectionalCurvature
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (p : M) (x y : TangentSpace I p) :
    planeCurvature cov p x y = -cov.sectionalCurvature hcov p x y := by
  rw [planeCurvature, cov.sectionalCurvature_apply, cov.riemannCurvatureTensor_apply,
    hcov.inner_curvatureTensor_eq_neg p x y x y, real_inner_comm, neg_div]

private lemma planeCurvature_smul_left (p : M) {c : ℝ} (hc : c ≠ 0)
    (x y : TangentSpace I p) :
    planeCurvature cov p (c • x) y = planeCurvature cov p x y := by
  rw [planeCurvature_def, planeCurvature_def]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, real_inner_smul_left, inner_smul_right]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hnum : c * (c * cov.riemannCurvatureTensor p x y x y) =
      c ^ 2 * cov.riemannCurvatureTensor p x y x y := by ring
  have hden : c * (c * ⟪x, x⟫_ℝ) * ⟪y, y⟫_ℝ - (c * ⟪x, y⟫_ℝ) ^ 2 =
      c ^ 2 * (⟪x, x⟫_ℝ * ⟪y, y⟫_ℝ - ⟪x, y⟫_ℝ ^ 2) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hc2]

private lemma planeCurvature_smul_right (p : M) {c : ℝ} (hc : c ≠ 0)
    (x y : TangentSpace I p) :
    planeCurvature cov p x (c • y) = planeCurvature cov p x y := by
  rw [planeCurvature_def, planeCurvature_def]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, real_inner_smul_left, inner_smul_right]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hnum : c * (c * cov.riemannCurvatureTensor p x y x y) =
      c ^ 2 * cov.riemannCurvatureTensor p x y x y := by ring
  have hden : ⟪x, x⟫_ℝ * (c * (c * ⟪y, y⟫_ℝ)) - (c * ⟪x, y⟫_ℝ) ^ 2 =
      c ^ 2 * (⟪x, x⟫_ℝ * ⟪y, y⟫_ℝ - ⟪x, y⟫_ℝ ^ 2) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hc2]

private lemma planeCurvature_map_map {S : SmoothSkewCirculantStructure I M} {p : M}
    (hR : HasCurvatureInvarianceAt cov S p) (x y : TangentSpace I p) :
    planeCurvature cov p (S p x) (S p y) = planeCurvature cov p x y := by
  rw [hasCurvatureInvarianceAt_iff] at hR
  rw [planeCurvature_def, planeCurvature_def, hR x y x y, S.inner_apply_eq, S.inner_apply_eq,
    S.inner_apply_eq]

/-- **Theorem 4.1** (``): if `(M, g, S)` satisfies full curvature invariance
`\eqref{R}` at `p`, then the six basic `2`-planes spanned by an `S`-basis satisfy
`k(x, Sx) = k(Sx, S²x) = k(S²x, S³x) = k(S³x, x)` and `k(x, S²x) = k(Sx, S³x)`. -/
theorem planeCurvature_sBasis_eq {S : SmoothSkewCirculantStructure I M} {p : M}
    (hR : HasCurvatureInvarianceAt cov S p) (x : TangentSpace I p) :
    planeCurvature cov p x (S p x) = planeCurvature cov p (S p x) (S p (S p x)) ∧
    planeCurvature cov p (S p x) (S p (S p x)) =
      planeCurvature cov p (S p (S p x)) (S p (S p (S p x))) ∧
    planeCurvature cov p (S p (S p x)) (S p (S p (S p x))) =
      planeCurvature cov p (S p (S p (S p x))) x ∧
    planeCurvature cov p x (S p (S p x)) =
      planeCurvature cov p (S p x) (S p (S p (S p x))) := by
  have e1 := (planeCurvature_map_map hR x (S p x)).symm
  have e2 := (planeCurvature_map_map hR (S p x) (S p (S p x))).symm
  have e3 : planeCurvature cov p (S p (S p x)) (S p (S p (S p x))) =
      planeCurvature cov p (S p (S p (S p x))) x := by
    calc
      planeCurvature cov p (S p (S p x)) (S p (S p (S p x)))
        = planeCurvature cov p (S p (S p (S p x))) (S p (S p (S p (S p x)))) :=
            (planeCurvature_map_map hR _ _).symm
      _ = planeCurvature cov p (S p (S p (S p x))) (-x) := by rw [S.apply_four]
      _ = planeCurvature cov p (S p (S p (S p x))) x := by
            simpa using planeCurvature_smul_right p (c := -1) (by norm_num) _ x
  have e4 := (planeCurvature_map_map hR x (S p (S p x))).symm
  exact ⟨e1, e2, e3, e4⟩

/-! ### Curvature identities (`\eqref{dop3}`–`\eqref{dop8}`) and Theorem 4.2 -/

private lemma riemann_swap_pairs
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (ht : cov.torsion = 0) (p : M) (x y z u : TangentSpace I p) :
    cov.riemannCurvatureTensor p z u x y = cov.riemannCurvatureTensor p x y z u :=
  CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_swap_pairs cov hcov ht p z u x y

private lemma riemann_antisymm_left (p : M) (x y z u : TangentSpace I p) :
    cov.riemannCurvatureTensor p y x z u = -cov.riemannCurvatureTensor p x y z u := by
  rw [cov.riemannCurvatureTensor_apply, cov.riemannCurvatureTensor_apply,
    cov.curvatureTensor_antisymm]
  simp

private lemma riemann_antisymm_right
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (p : M) (x y z u : TangentSpace I p) :
    cov.riemannCurvatureTensor p x y u z = -cov.riemannCurvatureTensor p x y z u := by
  rw [cov.riemannCurvatureTensor_apply, cov.riemannCurvatureTensor_apply,
    hcov.inner_curvatureTensor_eq_neg p x y u z, real_inner_comm]

private lemma riemann_self_left (p : M) (x z u : TangentSpace I p) :
    cov.riemannCurvatureTensor p x x z u = 0 := by
  rw [cov.riemannCurvatureTensor_apply, cov.curvatureTensor_self]
  simp

private lemma riemann_self_right
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (p : M) (x y z : TangentSpace I p) :
    cov.riemannCurvatureTensor p x y z z = 0 := by
  have h := riemann_antisymm_right hcov p x y z z
  linarith

private lemma riemann_bianchi (ht : cov.torsion = 0) (p : M) (x y z u : TangentSpace I p) :
    cov.riemannCurvatureTensor p x y z u + cov.riemannCurvatureTensor p y z x u +
      cov.riemannCurvatureTensor p z x y u = 0 := by
  simp only [cov.riemannCurvatureTensor_apply, ← inner_add_left]
  rw [cov.curvatureTensor_cyclic_eq_zero ht p x y z, inner_zero_left]

private lemma riemann_u_S2u_basis
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (ht : cov.torsion = 0) {S : SmoothSkewCirculantStructure I M} {p : M}
    (hR : HasCurvatureInvarianceAt cov S p)
    {b : Module.Basis (Fin 4) ℝ (TangentSpace I p)}
    (hb : IsSkewCirculantFrame (S p) b)
    (u : TangentSpace I p) :
    let α := b.repr u 0; let β := b.repr u 1; let γ := b.repr u 2; let δ := b.repr u 3
    let R₁ := cov.riemannCurvatureTensor p (b 1) (b 3) (b 1) (b 3)
    let R₂ := cov.riemannCurvatureTensor p (b 2) (b 3) (b 2) (b 3)
    let R₃ := cov.riemannCurvatureTensor p (b 1) (b 2) (b 2) (b 3)
    let R₄ := cov.riemannCurvatureTensor p (b 0) (b 1) (b 2) (b 3)
    let R₅ := cov.riemannCurvatureTensor p (b 1) (b 3) (b 2) (b 3)
    let R₆ := cov.riemannCurvatureTensor p (b 0) (b 2) (b 2) (b 3)
    cov.riemannCurvatureTensor p u (S p (S p u)) u (S p (S p u)) =
      (δ ^ 4 + γ ^ 4 + 2 * β ^ 2 * δ ^ 2 + β ^ 4 + 2 * α ^ 2 * γ ^ 2 + α ^ 4) * R₁ +
        (2 * γ ^ 2 * δ ^ 2 + 2 * β ^ 2 * γ ^ 2 + 2 * α ^ 2 * δ ^ 2 + 2 * α ^ 2 * β ^ 2) * R₂ +
        (8 * β * γ ^ 2 * δ - 8 * α * γ * δ ^ 2 + 8 * α * β ^ 2 * γ - 8 * α ^ 2 * β * δ) * R₃ +
        (6 * γ ^ 2 * δ ^ 2 + 6 * β ^ 2 * γ ^ 2 + 6 * α ^ 2 * δ ^ 2 + 6 * α ^ 2 * β ^ 2) * R₄ +
        (4 * γ ^ 3 * δ + 4 * β * γ * δ ^ 2 + 4 * β ^ 3 * γ - 4 * α * δ ^ 3 +
          4 * α * β * γ ^ 2 - 4 * α * β ^ 2 * δ + 4 * α ^ 2 * γ * δ + 4 * α ^ 3 * β) * R₅ +
        (4 * γ * δ ^ 3 + 4 * β * γ ^ 3 + 4 * β ^ 2 * γ * δ - 4 * α * γ ^ 2 * δ +
          4 * α * β * δ ^ 2 + 4 * α * β ^ 3 + 4 * α ^ 2 * β * γ - 4 * α ^ 3 * δ) * R₆ := by
  obtain ⟨hSb0, hSb1, hSb2, hSb3⟩ := (isSkewCirculantFrame_iff (S p) b).mp hb
  let α := b.repr u 0; let β := b.repr u 1; let γ := b.repr u 2; let δ := b.repr u 3
  have hu_eq : u = α • b 0 + β • b 1 + γ • b 2 + δ • b 3 := by
    conv_lhs => rw [← b.sum_repr u]
    simp only [Fin.sum_univ_four, Fin.isValue, α, β, γ, δ, add_assoc]
  have hSu_eq : S p u = β • b 0 + γ • b 1 + δ • b 2 - α • b 3 := by
    rw [hu_eq]; simp only [map_add, map_smul, hSb0, hSb1, hSb2, hSb3]; module
  have hS2u_eq : S p (S p u) = γ • b 0 + δ • b 1 - α • b 2 - β • b 3 := by
    rw [hSu_eq]; simp only [map_sub, map_add, map_smul, hSb0, hSb1, hSb2, hSb3]; module
  let R (i j k h : Fin 4) : ℝ := cov.riemannCurvatureTensor p (b i) (b j) (b k) (b h)
  have sym_l (i j k l : Fin 4) : R j i k l = -R i j k l :=
    riemann_antisymm_left p (b i) (b j) (b k) (b l)
  have sym_r (i j k l : Fin 4) : R i j l k = -R i j k l :=
    riemann_antisymm_right hcov p (b i) (b j) (b k) (b l)
  have sym_p (i j k l : Fin 4) : R k l i j = R i j k l :=
    riemann_swap_pairs hcov ht p (b i) (b j) (b k) (b l)
  have inv_step (i j k l : Fin 4) :
      cov.riemannCurvatureTensor p (S p (b i)) (S p (b j)) (S p (b k)) (S p (b l)) = R i j k l :=
    (hasCurvatureInvarianceAt_iff cov S p).mp hR (b i) (b j) (b k) (b l)
  have e_0202 : R 0 2 0 2 = R 1 3 1 3 := by
    have e := inv_step 0 2 0 2; simp only [hSb0, hSb2, map_neg, LinearMap.neg_apply, neg_neg] at e
    change R 3 1 3 1 = R 0 2 0 2 at e; rw [sym_l 1 3 3 1, sym_r 1 3 1 3] at e; linarith
  have e_0101 : R 0 1 0 1 = R 2 3 2 3 := by
    have e1 := inv_step 1 2 1 2; simp only [hSb1, hSb2] at e1
    have e2 := inv_step 2 3 2 3; simp only [hSb2, hSb3] at e2
    change R 0 1 0 1 = R 1 2 1 2 at e1; change R 1 2 1 2 = R 2 3 2 3 at e2; exact e1.trans e2
  have e_0112 : R 0 1 1 2 = R 1 2 2 3 := by
    have e1 := inv_step 1 2 2 3; simp only [hSb1, hSb2, hSb3] at e1; exact e1
  have e_0303 : R 0 3 0 3 = R 0 1 0 1 := by
    have e := inv_step 0 1 0 1; simp only [hSb0, hSb1, map_neg, LinearMap.neg_apply, neg_neg] at e
    change R 3 0 3 0 = R 0 1 0 1 at e; rw [sym_l 0 3 3 0, sym_r 0 3 0 3] at e; linarith
  have e_1212 : R 1 2 1 2 = R 0 1 0 1 := by
    have e := inv_step 1 2 1 2; simp only [hSb1, hSb2] at e; exact e.symm
  have e_0313 : R 0 3 1 3 = R 0 1 0 2 := by
    have e := inv_step 0 1 0 2
    simp only [hSb0, hSb1, hSb2, map_neg, LinearMap.neg_apply, neg_neg] at e
    change R 3 0 3 1 = R 0 1 0 2 at e; rw [sym_l 0 3 3 1, sym_r 0 3 1 3] at e; linarith
  have e_1213 : R 1 2 1 3 = R 0 1 0 2 := by
    have e := inv_step 1 2 1 3; simp only [hSb1, hSb2, hSb3] at e; exact e.symm
  have e_0223 : R 0 2 2 3 = R 0 1 0 2 := by
    have e := inv_step 0 2 2 3; simp only [hSb0, hSb2, hSb3, map_neg, LinearMap.neg_apply] at e
    change -R 3 1 1 2 = R 0 2 2 3 at e
    rw [sym_l 1 3 1 2, sym_p 1 2 1 3, e_1213] at e; linarith
  have e_2302 : R 2 3 0 2 = R 0 1 0 2 := (sym_p 2 3 0 2).symm.trans e_0223
  have e_0312 : R 0 3 1 2 = R 0 1 2 3 := by
    have e := inv_step 0 1 2 3
    simp only [hSb0, hSb1, hSb2, hSb3, map_neg, LinearMap.neg_apply] at e
    change -R 3 0 1 2 = R 0 1 2 3 at e; rw [sym_l 0 3 1 2] at e; linarith
  have e_0213 : R 0 2 1 3 = 2 * R 0 1 2 3 := by
    have hb1 := riemann_bianchi ht p (b 0) (b 1) (b 2) (b 3)
    change R 0 1 2 3 + R 1 2 0 3 + R 2 0 1 3 = 0 at hb1
    rw [sym_p 0 3 1 2, sym_l 0 2 1 3, e_0312] at hb1; linarith
  have e_0103 : R 0 1 0 3 = R 0 1 1 2 := by
    have e := inv_step 0 1 1 2; simp only [hSb0, hSb1, hSb2, map_neg, LinearMap.neg_apply] at e
    change -R 3 0 0 1 = R 0 1 1 2 at e; rw [sym_l 0 3 0 1, sym_p 0 1 0 3] at e; linarith
  have e_0323 : R 0 3 2 3 = R 0 1 1 2 := by
    have e := inv_step 0 3 2 3; simp only [hSb0, hSb2, hSb3, map_neg, LinearMap.neg_apply] at e
    change -R 3 2 1 2 = R 0 3 2 3 at e
    rw [sym_l 2 3 1 2, sym_p 1 2 2 3, ← e_0112] at e; linarith
  have e_0203 : R 0 2 0 3 = R 0 1 1 3 := by
    have e := inv_step 0 1 1 3; simp only [hSb0, hSb1, hSb3, map_neg, LinearMap.neg_apply] at e
    change -R 3 0 0 2 = R 0 1 1 3 at e; rw [sym_l 0 3 0 2, sym_p 0 2 0 3] at e; linarith
  have e_2313 : R 2 3 1 3 = R 0 1 1 3 := by
    have e := inv_step 0 3 0 2
    simp only [hSb0, hSb2, hSb3, map_neg, LinearMap.neg_apply, neg_neg] at e
    change R 3 2 3 1 = R 0 3 0 2 at e
    rw [sym_l 2 3 3 1, sym_r 2 3 1 3, sym_p 0 2 0 3, e_0203] at e; linarith
  have e_0212 : R 0 2 1 2 = R 0 1 1 3 := by
    have e := inv_step 2 3 1 3; simp only [hSb1, hSb2, hSb3] at e
    change R 1 2 0 2 = R 2 3 1 3 at e; rw [sym_p 0 2 1 2, e_2313] at e; exact e
  have sym_p_02_23 : R 0 2 2 3 = R 2 3 0 2 := sym_p 2 3 0 2
  have sym_p_13_23 : R 1 3 2 3 = R 2 3 1 3 := sym_p 2 3 1 3
  have hfold (i j k l : Fin 4) :
      cov.riemannCurvatureTensor p (b i) (b j) (b k) (b l) = R i j k l := rfl
  have r_diag_l (i k l : Fin 4) : R i i k l = 0 := riemann_self_left p (b i) (b k) (b l)
  have r_diag_r (i j k : Fin 4) : R i j k k = 0 := riemann_self_right hcov p (b i) (b j) (b k)
  have r_anti_l (i j k l : Fin 4) (_ : j < i) : R i j k l = -R j i k l := sym_l j i k l
  have r_anti_r (i j k l : Fin 4) (_ : l < k) : R i j k l = -R i j l k := sym_r i j l k
  have sym_p' (i j k l : Fin 4) (_ : k < i ∨ (k = i ∧ l < j)) : R i j k l = R k l i j :=
    sym_p k l i j
  dsimp only
  change cov.riemannCurvatureTensor p u (S p (S p u)) u (S p (S p u)) =
    (δ ^ 4 + γ ^ 4 + 2 * β ^ 2 * δ ^ 2 + β ^ 4 + 2 * α ^ 2 * γ ^ 2 + α ^ 4) * R 1 3 1 3 +
      (2 * γ ^ 2 * δ ^ 2 + 2 * β ^ 2 * γ ^ 2 + 2 * α ^ 2 * δ ^ 2 + 2 * α ^ 2 * β ^ 2) * R 2 3 2 3 +
      (8 * β * γ ^ 2 * δ - 8 * α * γ * δ ^ 2 + 8 * α * β ^ 2 * γ - 8 * α ^ 2 * β * δ) * R 1 2 2 3 +
      (6 * γ ^ 2 * δ ^ 2 + 6 * β ^ 2 * γ ^ 2 + 6 * α ^ 2 * δ ^ 2 + 6 * α ^ 2 * β ^ 2) * R 0 1 2 3 +
      (4 * γ ^ 3 * δ + 4 * β * γ * δ ^ 2 + 4 * β ^ 3 * γ - 4 * α * δ ^ 3 +
        4 * α * β * γ ^ 2 - 4 * α * β ^ 2 * δ + 4 * α ^ 2 * γ * δ + 4 * α ^ 3 * β) * R 1 3 2 3 +
      (4 * γ * δ ^ 3 + 4 * β * γ ^ 3 + 4 * β ^ 2 * γ * δ - 4 * α * γ ^ 2 * δ +
        4 * α * β * δ ^ 2 + 4 * α * β ^ 3 + 4 * α ^ 2 * β * γ - 4 * α ^ 3 * δ) * R 0 2 2 3
  rw [hS2u_eq, hu_eq]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hfold, r_diag_l, r_diag_r, mul_zero,
    add_zero, zero_add, sub_zero]
  simp (config := { zeta := false }) (discharger := decide) only [r_anti_l, r_anti_r]
  simp (config := { zeta := false }) (discharger := decide) only [sym_p']
  simp only [sym_p_02_23, sym_p_13_23, e_0202.symm, e_0101.symm, e_0112.symm,
    e_0303, e_1212, e_0313, e_1213, e_2302, e_0312, e_0213, e_0103, e_0323, e_0203, e_2313, e_0212]
  generalize R 0 2 0 2 = K1, R 0 1 0 1 = K2, R 0 1 0 2 = K3,
    R 0 1 2 3 = K4, R 0 1 1 2 = K5, R 0 1 1 3 = K6
  ring

private lemma riemann_u_Su_basis
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (ht : cov.torsion = 0) {S : SmoothSkewCirculantStructure I M} {p : M}
    (hR : HasCurvatureInvarianceAt cov S p)
    {b : Module.Basis (Fin 4) ℝ (TangentSpace I p)}
    (hb : IsSkewCirculantFrame (S p) b)
    (u : TangentSpace I p) :
    let α := b.repr u 0; let β := b.repr u 1; let γ := b.repr u 2; let δ := b.repr u 3
    let R₁ := cov.riemannCurvatureTensor p (b 1) (b 3) (b 1) (b 3)
    let R₂ := cov.riemannCurvatureTensor p (b 2) (b 3) (b 2) (b 3)
    let R₃ := cov.riemannCurvatureTensor p (b 1) (b 2) (b 2) (b 3)
    let R₄ := cov.riemannCurvatureTensor p (b 0) (b 1) (b 2) (b 3)
    let R₅ := cov.riemannCurvatureTensor p (b 1) (b 3) (b 2) (b 3)
    let R₆ := cov.riemannCurvatureTensor p (b 0) (b 2) (b 2) (b 3)
    cov.riemannCurvatureTensor p u (S p u) u (S p u) =
      (γ ^ 2 * δ ^ 2 + β ^ 2 * γ ^ 2 + α ^ 2 * δ ^ 2 + α ^ 2 * β ^ 2) * R₁ +
        (δ ^ 4 + γ ^ 4 - 2 * β * γ ^ 2 * δ + 2 * β ^ 2 * δ ^ 2 + β ^ 4 +
          2 * α * γ * δ ^ 2 - 2 * α * β ^ 2 * γ + 2 * α ^ 2 * γ ^ 2 +
          2 * α ^ 2 * β * δ + α ^ 4) * R₂ +
        (2 * γ ^ 2 * δ ^ 2 + 2 * β ^ 2 * γ ^ 2 + 2 * α ^ 2 * δ ^ 2 + 2 * α ^ 2 * β ^ 2) * R₃ +
        (6 * β * γ ^ 2 * δ - 6 * α * γ * δ ^ 2 + 6 * α * β ^ 2 * γ - 6 * α ^ 2 * β * δ) * R₄ +
        (2 * γ * δ ^ 3 + 2 * β * γ ^ 3 + 2 * β ^ 2 * γ * δ - 2 * α * γ ^ 2 * δ +
          2 * α * β * δ ^ 2 + 2 * α * β ^ 3 + 2 * α ^ 2 * β * γ - 2 * α ^ 3 * δ) * R₅ +
        (2 * γ ^ 3 * δ + 2 * β * γ * δ ^ 2 + 2 * β ^ 3 * γ - 2 * α * δ ^ 3 +
          2 * α * β * γ ^ 2 - 2 * α * β ^ 2 * δ + 2 * α ^ 2 * γ * δ + 2 * α ^ 3 * β) * R₆ := by
  obtain ⟨hSb0, hSb1, hSb2, hSb3⟩ := (isSkewCirculantFrame_iff (S p) b).mp hb
  let α := b.repr u 0; let β := b.repr u 1; let γ := b.repr u 2; let δ := b.repr u 3
  have hu_eq : u = α • b 0 + β • b 1 + γ • b 2 + δ • b 3 := by
    conv_lhs => rw [← b.sum_repr u]
    simp only [Fin.sum_univ_four, Fin.isValue, α, β, γ, δ, add_assoc]
  have hSu_eq : S p u = β • b 0 + γ • b 1 + δ • b 2 - α • b 3 := by
    rw [hu_eq]; simp only [map_add, map_smul, hSb0, hSb1, hSb2, hSb3]; module
  let R (i j k h : Fin 4) : ℝ := cov.riemannCurvatureTensor p (b i) (b j) (b k) (b h)
  have sym_l (i j k l : Fin 4) : R j i k l = -R i j k l :=
    riemann_antisymm_left p (b i) (b j) (b k) (b l)
  have sym_r (i j k l : Fin 4) : R i j l k = -R i j k l :=
    riemann_antisymm_right hcov p (b i) (b j) (b k) (b l)
  have sym_p (i j k l : Fin 4) : R k l i j = R i j k l :=
    riemann_swap_pairs hcov ht p (b i) (b j) (b k) (b l)
  have inv_step (i j k l : Fin 4) :
      cov.riemannCurvatureTensor p (S p (b i)) (S p (b j)) (S p (b k)) (S p (b l)) = R i j k l :=
    (hasCurvatureInvarianceAt_iff cov S p).mp hR (b i) (b j) (b k) (b l)
  have e_0202 : R 0 2 0 2 = R 1 3 1 3 := by
    have e := inv_step 0 2 0 2; simp only [hSb0, hSb2, map_neg, LinearMap.neg_apply, neg_neg] at e
    change R 3 1 3 1 = R 0 2 0 2 at e; rw [sym_l 1 3 3 1, sym_r 1 3 1 3] at e; linarith
  have e_0101 : R 0 1 0 1 = R 2 3 2 3 := by
    have e1 := inv_step 1 2 1 2; simp only [hSb1, hSb2] at e1
    have e2 := inv_step 2 3 2 3; simp only [hSb2, hSb3] at e2
    change R 0 1 0 1 = R 1 2 1 2 at e1; change R 1 2 1 2 = R 2 3 2 3 at e2; exact e1.trans e2
  have e_0112 : R 0 1 1 2 = R 1 2 2 3 := by
    have e1 := inv_step 1 2 2 3; simp only [hSb1, hSb2, hSb3] at e1; exact e1
  have e_0303 : R 0 3 0 3 = R 0 1 0 1 := by
    have e := inv_step 0 1 0 1; simp only [hSb0, hSb1, map_neg, LinearMap.neg_apply, neg_neg] at e
    change R 3 0 3 0 = R 0 1 0 1 at e; rw [sym_l 0 3 3 0, sym_r 0 3 0 3] at e; linarith
  have e_1212 : R 1 2 1 2 = R 0 1 0 1 := by
    have e := inv_step 1 2 1 2; simp only [hSb1, hSb2] at e; exact e.symm
  have e_0313 : R 0 3 1 3 = R 0 1 0 2 := by
    have e := inv_step 0 1 0 2
    simp only [hSb0, hSb1, hSb2, map_neg, LinearMap.neg_apply, neg_neg] at e
    change R 3 0 3 1 = R 0 1 0 2 at e; rw [sym_l 0 3 3 1, sym_r 0 3 1 3] at e; linarith
  have e_1213 : R 1 2 1 3 = R 0 1 0 2 := by
    have e := inv_step 1 2 1 3; simp only [hSb1, hSb2, hSb3] at e; exact e.symm
  have e_0223 : R 0 2 2 3 = R 0 1 0 2 := by
    have e := inv_step 0 2 2 3; simp only [hSb0, hSb2, hSb3, map_neg, LinearMap.neg_apply] at e
    change -R 3 1 1 2 = R 0 2 2 3 at e
    rw [sym_l 1 3 1 2, sym_p 1 2 1 3, e_1213] at e; linarith
  have e_2302 : R 2 3 0 2 = R 0 1 0 2 := (sym_p 2 3 0 2).symm.trans e_0223
  have e_0312 : R 0 3 1 2 = R 0 1 2 3 := by
    have e := inv_step 0 1 2 3
    simp only [hSb0, hSb1, hSb2, hSb3, map_neg, LinearMap.neg_apply] at e
    change -R 3 0 1 2 = R 0 1 2 3 at e; rw [sym_l 0 3 1 2] at e; linarith
  have e_0213 : R 0 2 1 3 = 2 * R 0 1 2 3 := by
    have hb1 := riemann_bianchi ht p (b 0) (b 1) (b 2) (b 3)
    change R 0 1 2 3 + R 1 2 0 3 + R 2 0 1 3 = 0 at hb1
    rw [sym_p 0 3 1 2, sym_l 0 2 1 3, e_0312] at hb1; linarith
  have e_0103 : R 0 1 0 3 = R 0 1 1 2 := by
    have e := inv_step 0 1 1 2; simp only [hSb0, hSb1, hSb2, map_neg, LinearMap.neg_apply] at e
    change -R 3 0 0 1 = R 0 1 1 2 at e; rw [sym_l 0 3 0 1, sym_p 0 1 0 3] at e; linarith
  have e_0323 : R 0 3 2 3 = R 0 1 1 2 := by
    have e := inv_step 0 3 2 3; simp only [hSb0, hSb2, hSb3, map_neg, LinearMap.neg_apply] at e
    change -R 3 2 1 2 = R 0 3 2 3 at e
    rw [sym_l 2 3 1 2, sym_p 1 2 2 3, ← e_0112] at e; linarith
  have e_0203 : R 0 2 0 3 = R 0 1 1 3 := by
    have e := inv_step 0 1 1 3; simp only [hSb0, hSb1, hSb3, map_neg, LinearMap.neg_apply] at e
    change -R 3 0 0 2 = R 0 1 1 3 at e; rw [sym_l 0 3 0 2, sym_p 0 2 0 3] at e; linarith
  have e_2313 : R 2 3 1 3 = R 0 1 1 3 := by
    have e := inv_step 0 3 0 2
    simp only [hSb0, hSb2, hSb3, map_neg, LinearMap.neg_apply, neg_neg] at e
    change R 3 2 3 1 = R 0 3 0 2 at e
    rw [sym_l 2 3 3 1, sym_r 2 3 1 3, sym_p 0 2 0 3, e_0203] at e; linarith
  have e_0212 : R 0 2 1 2 = R 0 1 1 3 := by
    have e := inv_step 2 3 1 3; simp only [hSb1, hSb2, hSb3] at e
    change R 1 2 0 2 = R 2 3 1 3 at e; rw [sym_p 0 2 1 2, e_2313] at e; exact e
  have sym_p_02_23 : R 0 2 2 3 = R 2 3 0 2 := sym_p 2 3 0 2
  have sym_p_13_23 : R 1 3 2 3 = R 2 3 1 3 := sym_p 2 3 1 3
  have hfold (i j k l : Fin 4) :
      cov.riemannCurvatureTensor p (b i) (b j) (b k) (b l) = R i j k l := rfl
  have r_diag_l (i k l : Fin 4) : R i i k l = 0 := riemann_self_left p (b i) (b k) (b l)
  have r_diag_r (i j k : Fin 4) : R i j k k = 0 := riemann_self_right hcov p (b i) (b j) (b k)
  have r_anti_l (i j k l : Fin 4) (_ : j < i) : R i j k l = -R j i k l := sym_l j i k l
  have r_anti_r (i j k l : Fin 4) (_ : l < k) : R i j k l = -R i j l k := sym_r i j l k
  have sym_p' (i j k l : Fin 4) (_ : k < i ∨ (k = i ∧ l < j)) : R i j k l = R k l i j :=
    sym_p k l i j
  dsimp only
  change cov.riemannCurvatureTensor p u (S p u) u (S p u) =
    (γ ^ 2 * δ ^ 2 + β ^ 2 * γ ^ 2 + α ^ 2 * δ ^ 2 + α ^ 2 * β ^ 2) * R 1 3 1 3 +
      (δ ^ 4 + γ ^ 4 - 2 * β * γ ^ 2 * δ + 2 * β ^ 2 * δ ^ 2 + β ^ 4 +
        2 * α * γ * δ ^ 2 - 2 * α * β ^ 2 * γ + 2 * α ^ 2 * γ ^ 2 +
        2 * α ^ 2 * β * δ + α ^ 4) * R 2 3 2 3 +
      (2 * γ ^ 2 * δ ^ 2 + 2 * β ^ 2 * γ ^ 2 + 2 * α ^ 2 * δ ^ 2 + 2 * α ^ 2 * β ^ 2) * R 1 2 2 3 +
      (6 * β * γ ^ 2 * δ - 6 * α * γ * δ ^ 2 + 6 * α * β ^ 2 * γ - 6 * α ^ 2 * β * δ) * R 0 1 2 3 +
      (2 * γ * δ ^ 3 + 2 * β * γ ^ 3 + 2 * β ^ 2 * γ * δ - 2 * α * γ ^ 2 * δ +
        2 * α * β * δ ^ 2 + 2 * α * β ^ 3 + 2 * α ^ 2 * β * γ - 2 * α ^ 3 * δ) * R 1 3 2 3 +
      (2 * γ ^ 3 * δ + 2 * β * γ * δ ^ 2 + 2 * β ^ 3 * γ - 2 * α * δ ^ 3 +
        2 * α * β * γ ^ 2 - 2 * α * β ^ 2 * δ + 2 * α ^ 2 * γ * δ + 2 * α ^ 3 * β) * R 0 2 2 3
  rw [hSu_eq, hu_eq]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hfold, r_diag_l, r_diag_r, mul_zero,
    add_zero, zero_add, sub_zero]
  simp (config := { zeta := false }) (discharger := decide) only [r_anti_l, r_anti_r]
  simp (config := { zeta := false }) (discharger := decide) only [sym_p']
  simp only [sym_p_02_23, sym_p_13_23, e_0202.symm, e_0101.symm, e_0112.symm,
    e_0303, e_1212, e_0313, e_1213, e_2302, e_0312, e_0213, e_0103, e_0323, e_0203, e_2313, e_0212]
  generalize R 0 2 0 2 = K1, R 0 1 0 1 = K2, R 0 1 0 2 = K3,
    R 0 1 2 3 = K4, R 0 1 1 2 = K5, R 0 1 1 3 = K6
  ring

private lemma curvature_sum_unit_vector
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (ht : cov.torsion = 0) {S : SmoothSkewCirculantStructure I M} {p : M}
    (hR : HasCurvatureInvarianceAt cov S p)
    {x : TangentSpace I p} (horth : Orthonormal ℝ ![S p (S p (S p x)), S p (S p x), S p x, x])
    (u : TangentSpace I p) :
    let R₁ := cov.riemannCurvatureTensor p x (S p (S p x)) x (S p (S p x))
    let R₂ := cov.riemannCurvatureTensor p x (S p x) x (S p x)
    let R₃ := cov.riemannCurvatureTensor p x (S p x) (S p x) (S p (S p x))
    let R₄ := cov.riemannCurvatureTensor p x (S p x) (S p (S p x)) (S p (S p (S p x)))
    let R₅ := cov.riemannCurvatureTensor p x (S p x) x (S p (S p x))
    let R₆ := cov.riemannCurvatureTensor p x (S p x) (S p x) (S p (S p (S p x)))
    2 * cov.riemannCurvatureTensor p u (S p u) u (S p u) +
        cov.riemannCurvatureTensor p u (S p (S p u)) u (S p (S p u)) =
      ⟪u, u⟫_ℝ ^ 2 * R₁ +
        2 * (⟪u, u⟫_ℝ ^ 2 - ⟪u, S p u⟫_ℝ ^ 2) * R₂ +
        ⟪u, S p u⟫_ℝ ^ 2 * (4 * R₃ + 6 * R₄) +
        4 * ⟪u, S p u⟫_ℝ * ⟪u, u⟫_ℝ * (R₅ + R₆) := by
  obtain ⟨b, hb0, hb1, hb2, hb3⟩ :
      ∃ b : OrthonormalBasis (Fin 4) ℝ (TangentSpace I p),
        b 0 = S p (S p (S p x)) ∧ b 1 = S p (S p x) ∧ b 2 = S p x ∧ b 3 = x :=
    ⟨orthonormalSBasis horth (S.finrank_tangentSpace_eq_four p),
      by simp, by simp, by simp, by simp⟩
  have hSb0 : S p (b 0) = -b 3 := by rw [hb0, hb3, S.apply_four]
  have hSb1 : S p (b 1) = b 0 := by rw [hb1, hb0]
  have hSb2 : S p (b 2) = b 1 := by rw [hb2, hb1]
  have hSb3 : S p (b 3) = b 2 := by rw [hb3, hb2]
  have hb_frame : IsSkewCirculantFrame (S p) b.toBasis :=
    (isSkewCirculantFrame_iff (S p) b.toBasis).mpr ⟨hSb0, hSb1, hSb2, hSb3⟩
  let α := b.toBasis.repr u 0; let β := b.toBasis.repr u 1
  let γ := b.toBasis.repr u 2; let δ := b.toBasis.repr u 3
  have hu_eq : u = α • b 0 + β • b 1 + γ • b 2 + δ • b 3 := by
    conv_lhs => rw [← b.toBasis.sum_repr u]
    simp only [Fin.sum_univ_four, Fin.isValue, OrthonormalBasis.coe_toBasis, α, β, γ, δ, add_assoc]
  have hSu_eq : S p u = β • b 0 + γ • b 1 + δ • b 2 - α • b 3 := by
    rw [hu_eq]; simp only [map_add, map_smul, hSb0, hSb1, hSb2, hSb3]; module
  have hpair := orthonormal_iff_ite.mp b.orthonormal
  have huu : ⟪u, u⟫_ℝ = α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 := by
    rw [hu_eq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right, hpair]
    simp; ring
  have huSu : ⟪u, S p u⟫_ℝ = α * β + β * γ + δ * γ - α * δ := by
    calc
      ⟪u, S p u⟫_ℝ = ⟪α • b 0 + β • b 1 + γ • b 2 + δ • b 3,
          β • b 0 + γ • b 1 + δ • b 2 - α • b 3⟫_ℝ := by rw [← hu_eq, ← hSu_eq]
      _ = α * β + β * γ + δ * γ - α * δ := by
          simp only [inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
            inner_smul_right, hpair]
          simp; ring
  have hR1_eq : cov.riemannCurvatureTensor p x (S p (S p x)) x (S p (S p x)) =
      cov.riemannCurvatureTensor p (b 1) (b 3) (b 1) (b 3) := by
    rw [← hb1, ← hb3]
    exact (riemann_antisymm_left p (b 1) (b 3) (b 3) (b 1)).trans
      (by rw [riemann_antisymm_right hcov p (b 1) (b 3) (b 1) (b 3)]; ring)
  have hR2_eq : cov.riemannCurvatureTensor p x (S p x) x (S p x) =
      cov.riemannCurvatureTensor p (b 2) (b 3) (b 2) (b 3) := by
    rw [← hb2, ← hb3]
    exact (riemann_antisymm_left p (b 2) (b 3) (b 3) (b 2)).trans
      (by rw [riemann_antisymm_right hcov p (b 2) (b 3) (b 2) (b 3)]; ring)
  have hR3_eq : cov.riemannCurvatureTensor p x (S p x) (S p x) (S p (S p x)) =
      cov.riemannCurvatureTensor p (b 1) (b 2) (b 2) (b 3) := by
    rw [← hb1, ← hb2, ← hb3]
    rw [riemann_antisymm_left p (b 2) (b 3) (b 2) (b 1),
      riemann_antisymm_right hcov p (b 2) (b 3) (b 1) (b 2),
      riemann_swap_pairs hcov ht p (b 1) (b 2) (b 2) (b 3)]; ring
  have hR4_eq : cov.riemannCurvatureTensor p x (S p x) (S p (S p x)) (S p (S p (S p x))) =
      cov.riemannCurvatureTensor p (b 0) (b 1) (b 2) (b 3) := by
    rw [← hb0, ← hb1, ← hb2, ← hb3]
    rw [riemann_antisymm_left p (b 2) (b 3) (b 1) (b 0),
      riemann_antisymm_right hcov p (b 2) (b 3) (b 0) (b 1),
      riemann_swap_pairs hcov ht p (b 0) (b 1) (b 2) (b 3)]; ring
  have hR5_eq : cov.riemannCurvatureTensor p x (S p x) x (S p (S p x)) =
      cov.riemannCurvatureTensor p (b 1) (b 3) (b 2) (b 3) := by
    rw [← hb1, ← hb2, ← hb3]
    rw [riemann_antisymm_left p (b 2) (b 3) (b 3) (b 1),
      riemann_antisymm_right hcov p (b 2) (b 3) (b 1) (b 3),
      riemann_swap_pairs hcov ht p (b 1) (b 3) (b 2) (b 3)]; ring
  have hR6_eq : cov.riemannCurvatureTensor p x (S p x) (S p x) (S p (S p (S p x))) =
      cov.riemannCurvatureTensor p (b 0) (b 2) (b 2) (b 3) := by
    rw [← hb0, ← hb2, ← hb3]
    rw [riemann_antisymm_left p (b 2) (b 3) (b 2) (b 0),
      riemann_antisymm_right hcov p (b 2) (b 3) (b 0) (b 2),
      riemann_swap_pairs hcov ht p (b 0) (b 2) (b 2) (b 3)]; ring
  have hterm1 := riemann_u_Su_basis hcov ht hR hb_frame u
  have hterm2 := riemann_u_S2u_basis hcov ht hR hb_frame u
  dsimp only
  simp only [← OrthonormalBasis.coe_toBasis] at hR1_eq hR2_eq hR3_eq hR4_eq hR5_eq hR6_eq
  rw [hR1_eq, hR2_eq, hR3_eq, hR4_eq, hR5_eq, hR6_eq, huu, huSu]
  generalize
    cov.riemannCurvatureTensor p (b.toBasis 1) (b.toBasis 3) (b.toBasis 1) (b.toBasis 3) = k1,
    cov.riemannCurvatureTensor p (b.toBasis 2) (b.toBasis 3) (b.toBasis 2) (b.toBasis 3) = k2,
    cov.riemannCurvatureTensor p (b.toBasis 1) (b.toBasis 2) (b.toBasis 2) (b.toBasis 3) = k3,
    cov.riemannCurvatureTensor p (b.toBasis 0) (b.toBasis 1) (b.toBasis 2) (b.toBasis 3) = k4,
    cov.riemannCurvatureTensor p (b.toBasis 1) (b.toBasis 3) (b.toBasis 2) (b.toBasis 3) = k5,
    cov.riemannCurvatureTensor p (b.toBasis 0) (b.toBasis 2) (b.toBasis 2) (b.toBasis 3) = k6
      at hterm1 hterm2 ⊢
  rw [hterm1, hterm2]
  dsimp only [α, β, γ, δ]
  generalize b.toBasis.repr u 0 = c0, b.toBasis.repr u 1 = c1,
    b.toBasis.repr u 2 = c2, b.toBasis.repr u 3 = c3
  ring

/-- **Theorem 4.2** (``): if `(M, g, S)` satisfies full curvature invariance
`\eqref{R}` at `p`, `x` induces an orthonormal `S`-basis, and `u` induces an `S`-basis with
`φ = angle u (S u)`, then `\eqref{mu+mu}` holds. -/
theorem planeCurvature_orthonormalSBasis_formula
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (ht : cov.torsion = 0) {S : SmoothSkewCirculantStructure I M} {p : M}
    (hR : HasCurvatureInvarianceAt cov S p)
    {x u : TangentSpace I p}
    (horth : Orthonormal ℝ ![S p (S p (S p x)), S p (S p x), S p x, x])
    (hu : InducesSBasis (S p) u) :
    let φ := angle u (S p u)
    2 * (1 - Real.cos φ ^ 2) * planeCurvature cov p u (S p u) +
        planeCurvature cov p u (S p (S p u)) =
      planeCurvature cov p x (S p (S p x)) +
        2 * (1 - Real.cos φ ^ 2) * planeCurvature cov p x (S p x) +
        Real.cos φ ^ 2 *
          (4 * cov.riemannCurvatureTensor p x (S p x) (S p x) (S p (S p x)) +
            6 * cov.riemannCurvatureTensor p x (S p x) (S p (S p x)) (S p (S p (S p x)))) +
        4 * Real.cos φ *
          (cov.riemannCurvatureTensor p x (S p x) x (S p (S p x)) +
            cov.riemannCurvatureTensor p x (S p x) (S p x) (S p (S p (S p x)))) := by
  have hiso := S.inner_apply_eq p
  have hS4 := S.apply_four p
  obtain ⟨hxx, hxS⟩ := (orthonormal_sBasis_iff hS4 hiso x).mp horth
  have hxS2 : ⟪x, S p (S p x)⟫_ℝ = 0 := inner_apply_sq_self hS4 hiso x
  have hkx1 : planeCurvature cov p x (S p x) =
      cov.riemannCurvatureTensor p x (S p x) x (S p x) := by
    rw [planeCurvature_def, hiso x x, hxx, hxS]; norm_num
  have hkx2 : planeCurvature cov p x (S p (S p x)) =
      cov.riemannCurvatureTensor p x (S p (S p x)) x (S p (S p x)) := by
    rw [planeCurvature_def, hiso (S p x) (S p x), hiso x x, hxx, hxS2]; norm_num
  have hu_ne : u ≠ 0 := hu.ne_zero
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let u₀ : TangentSpace I p := ‖u‖⁻¹ • u
  have hu₀_inner : ⟪u₀, u₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne', one_pow]
  have hang_u₀ : angle u₀ (S p u₀) = angle u (S p u) := by
    change Real.arccos (⟪u₀, S p u₀⟫_ℝ / (‖u₀‖ * ‖S p u₀‖)) =
      Real.arccos (⟪u, S p u⟫_ℝ / (‖u‖ * ‖S p u‖))
    congr 1
    simp only [u₀, map_smul, real_inner_smul_left, inner_smul_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
    field_simp [hnorm_pos.ne']
  have hk_u1 : planeCurvature cov p u (S p u) = planeCurvature cov p u₀ (S p u₀) := by
    simp only [u₀, map_smul]
    rw [planeCurvature_smul_left p (inv_ne_zero hnorm_pos.ne'),
      planeCurvature_smul_right p (inv_ne_zero hnorm_pos.ne')]
  have hk_u2 : planeCurvature cov p u (S p (S p u)) = planeCurvature cov p u₀ (S p (S p u₀)) := by
    simp only [u₀, map_smul]
    rw [planeCurvature_smul_left p (inv_ne_zero hnorm_pos.ne'),
      planeCurvature_smul_right p (inv_ne_zero hnorm_pos.ne')]
  have hden1_ne : 1 - Real.cos (angle u (S p u)) ^ 2 ≠ 0 :=
    (hu.one_sub_cos_angle_sq_pos hS4 hiso).ne'
  have hku₀1 : (1 - Real.cos (angle u (S p u)) ^ 2) * planeCurvature cov p u₀ (S p u₀) =
      cov.riemannCurvatureTensor p u₀ (S p u₀) u₀ (S p u₀) := by
    rw [planeCurvature_def, hiso u₀ u₀, hu₀_inner, inner_apply_self_eq_mul_cos_angle hiso u₀,
      hu₀_inner, hang_u₀]
    have hden : 1 * 1 - (1 * Real.cos (angle u (S p u))) ^ 2 =
        1 - Real.cos (angle u (S p u)) ^ 2 := by ring
    rw [hden, mul_div_cancel₀ _ hden1_ne]
  have hku₀2 : planeCurvature cov p u₀ (S p (S p u₀)) =
      cov.riemannCurvatureTensor p u₀ (S p (S p u₀)) u₀ (S p (S p u₀)) := by
    rw [planeCurvature_def, hiso (S p u₀) (S p u₀), hiso u₀ u₀, hu₀_inner,
      inner_apply_sq_self hS4 hiso u₀]
    norm_num
  have hsum := curvature_sum_unit_vector hcov ht hR horth u₀
  dsimp only at hsum
  rw [hu₀_inner, inner_apply_self_eq_mul_cos_angle hiso u₀, hu₀_inner, hang_u₀] at hsum
  dsimp only
  rw [hk_u1, hk_u2, mul_assoc 2, hku₀1, hku₀2, hkx1, hkx2, hsum]
  ring

/-- **Theorem 4.3**: under full curvature invariance `\eqref{R}` at `p`, the curvature
combination `2(1 - cos² φ) k(u, Su) + k(u, S²u)` is determined by an orthonormal `S`-basis at `x`
and `S`-basis generators `v, w` with angles `π / 3` and `2π / 3` (`\eqref{mu-r2}`). -/
theorem planeCurvature_angle_pi_div_three_two_pi_div_three
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (ht : cov.torsion = 0) {S : SmoothSkewCirculantStructure I M} {p : M}
    (hR : HasCurvatureInvarianceAt cov S p)
    {x u v w : TangentSpace I p}
    (horth : Orthonormal ℝ ![S p (S p (S p x)), S p (S p x), S p x, x])
    (hu : InducesSBasis (S p) u) (hv : InducesSBasis (S p) v) (hw : InducesSBasis (S p) w)
    (hang_v : angle v (S p v) = Real.pi / 3)
    (hang_w : angle w (S p w) = 2 * Real.pi / 3) :
    let φ := angle u (S p u)
    2 * (1 - Real.cos φ ^ 2) * planeCurvature cov p u (S p u) +
        planeCurvature cov p u (S p (S p u)) =
      (1 - 4 * Real.cos φ ^ 2) *
          (2 * planeCurvature cov p x (S p x) + planeCurvature cov p x (S p (S p x))) +
        (2 * Real.cos φ ^ 2 + Real.cos φ) *
          ((3 / 2 : ℝ) * planeCurvature cov p v (S p v) + planeCurvature cov p v (S p (S p v))) +
        (2 * Real.cos φ ^ 2 - Real.cos φ) *
          ((3 / 2 : ℝ) * planeCurvature cov p w (S p w) +
            planeCurvature cov p w (S p (S p w))) := by
  have hcos_v : Real.cos (angle v (S p v)) = 1 / 2 := by rw [hang_v, Real.cos_pi_div_three]
  have hcos_w : Real.cos (angle w (S p w)) = -(1 / 2) := by
    rw [hang_w, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have eq_u := planeCurvature_orthonormalSBasis_formula hcov ht hR horth hu
  have eq_v := planeCurvature_orthonormalSBasis_formula hcov ht hR horth hv
  have eq_w := planeCurvature_orthonormalSBasis_formula hcov ht hR horth hw
  dsimp only at eq_u eq_v eq_w
  rw [hcos_v] at eq_v
  rw [hcos_w] at eq_w
  linear_combination eq_u -
    (2 * Real.cos (angle u (S p u)) ^ 2 + Real.cos (angle u (S p u))) * eq_v -
    (2 * Real.cos (angle u (S p u)) ^ 2 - Real.cos (angle u (S p u))) * eq_w

/-! ### Partial curvature invariance (`\eqref{R1}`) specialization
(Proposition 4.4 & Theorem 4.5) -/

/-- **Proposition 4.4** (``): if `(M, g, S)` satisfies partial curvature invariance
`\eqref{R1}` at `p` and `x` induces an `S`-basis with `φ = angle x (S x)`, then
`k(x, S²x) = k(Sx, S³x) = 2(1 - cos² φ) k(x, Sx)` (`\eqref{3.21*}`). -/
theorem planeCurvature_sBasis_of_hasPartialCurvatureInvarianceAt
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (ht : cov.torsion = 0) {S : SmoothSkewCirculantStructure I M} {p : M}
    (hR1 : HasPartialCurvatureInvarianceAt cov S p) {x : TangentSpace I p}
    (hx : InducesSBasis (S p) x) :
    let φ := angle x (S p x)
    planeCurvature cov p x (S p x) = planeCurvature cov p (S p x) (S p (S p x)) ∧
    planeCurvature cov p (S p x) (S p (S p x)) =
      planeCurvature cov p (S p (S p x)) (S p (S p (S p x))) ∧
    planeCurvature cov p (S p (S p x)) (S p (S p (S p x))) =
      planeCurvature cov p (S p (S p (S p x))) x ∧
    planeCurvature cov p x (S p (S p x)) = planeCurvature cov p (S p x) (S p (S p (S p x))) ∧
    planeCurvature cov p x (S p (S p x)) =
      2 * (1 - Real.cos φ ^ 2) * planeCurvature cov p x (S p x) := by
  have hR := hR1.hasCurvatureInvarianceAt hcov ht
  rw [hasPartialCurvatureInvarianceAt_iff] at hR1
  obtain ⟨e1, e2, e3, e4⟩ := planeCurvature_sBasis_eq hR x
  have hiso := S.inner_apply_eq p
  have hS4 := S.apply_four p
  have hR1_eq : cov.riemannCurvatureTensor p x (S p (S p x)) x (S p (S p x)) =
      2 * cov.riemannCurvatureTensor p x (S p x) x (S p x) := by
    have t1 : cov.riemannCurvatureTensor p x (S p x) (S p (S p x)) (S p (S p (S p x))) =
        cov.riemannCurvatureTensor p x (S p x) x (S p x) := by
      rw [hR1 x (S p x) (S p x) (S p (S p x)), hR1 x (S p x) x (S p x)]
    have t2 : cov.riemannCurvatureTensor p (S p x) (S p (S p x)) x (S p (S p (S p x))) =
        cov.riemannCurvatureTensor p x (S p x) x (S p x) := by
      rw [← riemann_swap_pairs hcov ht p (S p x) (S p (S p x)) x (S p (S p (S p x))),
        hR1 x (S p (S p (S p x))) x (S p x),
        ← riemann_swap_pairs hcov ht p x (S p (S p (S p x))) x (S p x)]
      have h1 := hR1 x (S p x) (S p (S p (S p x))) (S p (S p x))
      rw [hS4 x, map_neg, LinearMap.neg_apply] at h1
      rw [riemann_antisymm_right hcov p x (S p x) (S p (S p x)) (S p (S p (S p x))),
        hR1 x (S p x) (S p x) (S p (S p x)), hR1 x (S p x) x (S p x)] at h1
      linarith
    have t3 : cov.riemannCurvatureTensor p (S p (S p x)) x (S p x) (S p (S p (S p x))) =
        -cov.riemannCurvatureTensor p x (S p (S p x)) x (S p (S p x)) := by
      rw [riemann_antisymm_left p x (S p (S p x)),
        hR1 x (S p (S p x)) x (S p (S p x))]
    have hb := riemann_bianchi ht p x (S p x) (S p (S p x)) (S p (S p (S p x)))
    linarith
  have hxx_ne : ⟪x, x⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hx.ne_zero).ne'
  have hden_ne : 1 - Real.cos (angle x (S p x)) ^ 2 ≠ 0 :=
    (hx.one_sub_cos_angle_sq_pos hS4 hiso).ne'
  have hkx2 : planeCurvature cov p x (S p (S p x)) =
      2 * (1 - Real.cos (angle x (S p x)) ^ 2) * planeCurvature cov p x (S p x) := by
    rw [planeCurvature_def, planeCurvature_def, hR1_eq, hiso (S p x) (S p x), hiso x x,
      inner_apply_sq_self hS4 hiso x, inner_apply_self_eq_mul_cos_angle hiso x]
    have hd1 : ⟪x, x⟫_ℝ * ⟪x, x⟫_ℝ - (⟪x, x⟫_ℝ * Real.cos (angle x (S p x))) ^ 2 =
        ⟪x, x⟫_ℝ ^ 2 * (1 - Real.cos (angle x (S p x)) ^ 2) := by ring
    have hd2 : ⟪x, x⟫_ℝ * ⟪x, x⟫_ℝ - (0 : ℝ) ^ 2 = ⟪x, x⟫_ℝ ^ 2 := by ring
    rw [hd1, hd2]
    field_simp [hxx_ne, hden_ne]
  exact ⟨e1, e2, e3, e4, hkx2⟩

/-- **Theorem 4.5** (``): if `(M, g, S)` satisfies partial curvature invariance
`\eqref{R1}` at `p`, `x` induces an orthonormal `S`-basis, and `u, v` induce `S`-bases with
`φ = angle u (S u)` and `angle v (S v) = π / 3`, then `\eqref{mu-r4}` holds. -/
theorem planeCurvature_orthonormalSBasis_of_hasPartialCurvatureInvarianceAt
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (ht : cov.torsion = 0) {S : SmoothSkewCirculantStructure I M} {p : M}
    (hR1 : HasPartialCurvatureInvarianceAt cov S p)
    {x u v : TangentSpace I p}
    (horth : Orthonormal ℝ ![S p (S p (S p x)), S p (S p x), S p x, x])
    (hu : InducesSBasis (S p) u) (hv : InducesSBasis (S p) v)
    (hang_v : angle v (S p v) = Real.pi / 3) :
    let φ := angle u (S p u)
    planeCurvature cov p u (S p u) =
      (1 / (1 - Real.cos φ ^ 2)) * (1 + 2 * Real.cos φ ^ 2 - 3 * Real.cos φ) *
          planeCurvature cov p x (S p x) +
        (3 * Real.cos φ / (2 * (1 - Real.cos φ ^ 2))) * planeCurvature cov p v (S p v) := by
  have hR := hR1.hasCurvatureInvarianceAt hcov ht
  have hiso := S.inner_apply_eq p
  have hS4 := S.apply_four p
  have hx : InducesSBasis (S p) x := (inducesSBasis_iff (S p) x).mpr horth.linearIndependent
  obtain ⟨_, _, _, _, hkx2⟩ :=
    planeCurvature_sBasis_of_hasPartialCurvatureInvarianceAt hcov ht hR1 hx
  obtain ⟨_, _, _, _, hku2⟩ :=
    planeCurvature_sBasis_of_hasPartialCurvatureInvarianceAt hcov ht hR1 hu
  obtain ⟨_, _, _, _, hkv2⟩ :=
    planeCurvature_sBasis_of_hasPartialCurvatureInvarianceAt hcov ht hR1 hv
  rw [hasPartialCurvatureInvarianceAt_iff] at hR1
  have hang_x : Real.cos (angle x (S p x)) = 0 := by
    obtain ⟨hxx, hxS⟩ := (orthonormal_sBasis_iff hS4 hiso x).mp horth
    rw [inner_apply_self_eq_mul_cos_angle hiso x, hxx, one_mul] at hxS; exact hxS
  rw [hang_x] at hkx2
  have hcos_v : Real.cos (angle v (S p v)) = 1 / 2 := by rw [hang_v, Real.cos_pi_div_three]
  -- Under `\eqref{R1}`, `R₃ = R₄ = R₂ = k(x, S x)` and `R₅ = R₆`.
  have hR3_eq : cov.riemannCurvatureTensor p x (S p x) (S p x) (S p (S p x)) =
      planeCurvature cov p x (S p x) := by
    obtain ⟨hxx, hxS⟩ := (orthonormal_sBasis_iff hS4 hiso x).mp horth
    rw [hR1 x (S p x) x (S p x), planeCurvature_def, hiso x x, hxx, hxS]; norm_num
  have hR4_eq : cov.riemannCurvatureTensor p x (S p x) (S p (S p x)) (S p (S p (S p x))) =
      planeCurvature cov p x (S p x) := by
    rw [hR1 x (S p x) (S p x) (S p (S p x)), hR3_eq]
  have hR56 : cov.riemannCurvatureTensor p x (S p x) (S p x) (S p (S p (S p x))) =
      cov.riemannCurvatureTensor p x (S p x) x (S p (S p x)) := by
    calc
      cov.riemannCurvatureTensor p x (S p x) (S p x) (S p (S p (S p x)))
        = cov.riemannCurvatureTensor p x (S p x) (S p (S p x)) (S p (S p (S p (S p x)))) :=
            (hR1 x (S p x) (S p x) (S p (S p (S p x)))).symm
      _ = cov.riemannCurvatureTensor p x (S p x) (S p (S p x)) (-x) := by rw [hS4]
      _ = cov.riemannCurvatureTensor p x (S p x) x (S p (S p x)) := by
            rw [riemann_antisymm_right hcov p x (S p x) (-x) (S p (S p x))]
            simp [cov.riemannCurvatureTensor_apply]
  have eq_u := planeCurvature_orthonormalSBasis_formula hcov ht hR horth hu
  have eq_v := planeCurvature_orthonormalSBasis_formula hcov ht hR horth hv
  dsimp only at eq_u eq_v
  rw [hku2, hkx2, hR3_eq, hR4_eq, hR56] at eq_u
  rw [hkv2, hkx2, hR3_eq, hR4_eq, hR56, hcos_v] at eq_v
  have hden_ne : 1 - Real.cos (angle u (S p u)) ^ 2 ≠ 0 :=
    (hu.one_sub_cos_angle_sq_pos hS4 hiso).ne'
  have hlin : 4 * (1 - Real.cos (angle u (S p u)) ^ 2) * planeCurvature cov p u (S p u) =
      4 * (1 + 2 * Real.cos (angle u (S p u)) ^ 2 - 3 * Real.cos (angle u (S p u))) *
          planeCurvature cov p x (S p x) +
        6 * Real.cos (angle u (S p u)) * planeCurvature cov p v (S p v) := by
    linear_combination eq_u - 2 * Real.cos (angle u (S p u)) * eq_v
  field_simp [hden_ne]
  linarith

end Theorems

end SectionalCurvature

end Papers.arxiv_2108_04569

end
