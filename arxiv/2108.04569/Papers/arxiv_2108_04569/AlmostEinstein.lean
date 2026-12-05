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
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar

/-!
# Almost Einstein Property and Ricci Curvatures of Skew-Circulant Manifolds

This module formalizes Section 3 (``, Subsection 3.0 and Subsection 3.1) of Iva
Dokuzova, *Curvature properties of Riemannian manifolds with skew-circulant structures*
(`arXiv:2108.04569v1`).

## Main declarations

* `Papers.arxiv_2108_04569.HasSkewCirculantCurvatureComponents` and
  `hasCurvatureInvarianceAt_iff_hasSkewCirculantCurvatureComponents`: component characterization of
  full `S`-invariance `\eqref{R}` (Proposition 3.1, ``, with `R₂₃₁₃` placed in its
  true `S`-orbit `R₁₂₂₄ = R₁₄₁₃ = R₂₄₃₄ = R₂₃₁₃`; see `README.md#formalization-notes`).
* `Papers.arxiv_2108_04569.PrintedL2CurvatureComponents`: the literal printed component system of
  `\eqref{L2}` for comparison and refutation.
* `Papers.arxiv_2108_04569.ricciTensor_components_of_hasCurvatureInvarianceAt`: Ricci tensor
  component identities `\eqref{system-rho}` and explicit expressions in terms of `R₁, …, R₆`
  (Proposition 3.2, ``).
* `Papers.arxiv_2108_04569.associatedScalarCurvature`, `IsEinsteinAt`, `IsEinstein`,
  `IsAlmostEinsteinAt`, `IsAlmostEinstein`, `ricciTensor_eq_of_hasCurvatureInvarianceAt`, and
  `isAlmostEinstein_of_hasCurvatureInvariance`: proof that every manifold `(M, g, S)` with
  property `\eqref{R}` is almost Einstein with `\rho = (\tau / 4) g + (\tau* / 4) g̃` (Theorem 3.3,
  ``), and that `\tau* = 0` when `(M, g, S)` is Einstein (Corollary 3.4,
  ``).
* `Papers.arxiv_2108_04569.ricciCurvature`, `ricciCurvature_sBasis_eq`, and
  `ricciCurvature_sBasis_eq_of_isEinsteinAt`: directional Ricci curvature formula
  `r(x) = r(Sx) = r(S²x) = r(S³x) = \tau / 4 + (\tau* / 2) \cos \varphi` along an `S`-basis
  (Theorem 3.5, ``) and its Einstein specialization `\tau / 4` (Corollary 3.6).

## Source correspondence

* Section `sec:2` (`\eqref{L2}`, Proposition `con-l1ll`, `\eqref{system-rho}`, Proposition `the1`,
  `\eqref{E}`, `\eqref{AE}`, Theorem `prop5`, Corollary `prop-enstein`) and Subsection 3.1
  (`\eqref{Ricicurv}`, Theorem `th-ricci`, `\eqref{ricc}`, Corollary 3.6).

## Formalization Notes

* In Proposition 3.1 (``, `\eqref{L2}`), the printed equation groups `R₂₃₁₃` with
  `R₁₂₁₃ = R₂₄₁₄ = R₂₄₂₃ = R₁₃₃₄` rather than with its true `S`-orbit
  `R₁₂₂₄ = R₁₄₁₃ = R₂₄₃₄ = R₂₃₁₃`.
  `hasCurvatureInvarianceAt_iff_hasSkewCirculantCurvatureComponents`
  proves the exact equivalence for the corrected system.
-/

public section

open Bundle CovariantDerivative InnerProductGeometry Matrix
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2108_04569

section RicciAndAlmostEinstein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]

/-! ### Component characterization of curvature invariance (Proposition 3.1) -/

section Components

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Repaired local component conditions (`\eqref{L2}` with `R₂₃₁₃` in the `R₁₂₂₄` orbit)
equivalent to full `S`-invariance `\eqref{R}` in a right skew-circulant frame `b`. Indices
`0, 1, 2, 3` correspond to `1, 2, 3, 4`. -/
@[expose] def HasSkewCirculantCurvatureComponents (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p)) : Prop :=
  let R (i j k h : Fin 4) : ℝ := cov.riemannCurvatureTensor p (b i) (b j) (b k) (b h)
  R 0 2 0 2 = R 1 3 1 3 ∧
  (R 0 1 0 1 = R 0 3 0 3 ∧ R 0 3 0 3 = R 1 2 1 2 ∧ R 1 2 1 2 = R 2 3 2 3) ∧
  (R 0 1 0 2 = R 1 3 0 3 ∧ R 0 1 0 2 = R 1 3 1 2 ∧ R 0 1 0 2 = R 0 2 2 3) ∧
  (R 0 2 1 3 = 2 * R 0 1 2 3 ∧ R 0 1 2 3 = R 0 3 1 2) ∧
  (R 0 1 1 2 = R 0 1 0 3 ∧ R 0 1 1 2 = R 0 3 2 3 ∧ R 0 1 1 2 = R 1 2 2 3) ∧
  (R 0 1 1 3 = R 0 3 0 2 ∧ R 0 1 1 3 = R 1 3 2 3 ∧ R 0 1 1 3 = R 1 2 0 2)

/-- Literal printed component system `\eqref{L2}` in Proposition 3.1 (which groups `R₂₃₁₃` with
`R₁₂₁₃`). -/
@[expose] def PrintedL2CurvatureComponents (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p)) : Prop :=
  let R (i j k h : Fin 4) : ℝ := cov.riemannCurvatureTensor p (b i) (b j) (b k) (b h)
  R 0 2 0 2 = R 1 3 1 3 ∧
  (R 0 1 0 1 = R 0 3 0 3 ∧ R 0 3 0 3 = R 1 2 1 2 ∧ R 1 2 1 2 = R 2 3 2 3) ∧
  (R 0 1 0 2 = R 1 3 0 3 ∧ R 0 1 0 2 = R 1 3 1 2 ∧ R 0 1 0 2 = R 1 2 0 2 ∧
    R 0 1 0 2 = R 0 2 2 3) ∧
  (R 0 2 1 3 = 2 * R 0 1 2 3 ∧ R 0 1 2 3 = R 0 3 1 2) ∧
  (R 0 1 1 2 = R 0 1 0 3 ∧ R 0 1 1 2 = R 0 3 2 3 ∧ R 0 1 1 2 = R 1 2 2 3) ∧
  (R 0 1 1 3 = R 0 3 0 2 ∧ R 0 1 1 3 = R 1 3 2 3)

end Components

section ComponentProofs

variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞]

private lemma riemann_antisymm_left (p : M) (x y z u : TangentSpace I p) :
    cov.riemannCurvatureTensor p y x z u = -cov.riemannCurvatureTensor p x y z u := by
  rw [cov.riemannCurvatureTensor_apply, cov.riemannCurvatureTensor_apply,
    cov.curvatureTensor_antisymm]
  simp

private lemma riemann_self_left (p : M) (x z u : TangentSpace I p) :
    cov.riemannCurvatureTensor p x x z u = 0 := by
  rw [cov.riemannCurvatureTensor_apply, cov.curvatureTensor_self]
  simp

private lemma riemann_antisymm_right
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (p : M) (x y z u : TangentSpace I p) :
    cov.riemannCurvatureTensor p x y u z = -cov.riemannCurvatureTensor p x y z u := by
  rw [cov.riemannCurvatureTensor_apply, cov.riemannCurvatureTensor_apply,
    hcov.inner_curvatureTensor_eq_neg p x y u z, real_inner_comm]

private lemma riemann_self_right
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (p : M) (x y z : TangentSpace I p) :
    cov.riemannCurvatureTensor p x y z z = 0 := by
  have h := riemann_antisymm_right hcov p x y z z
  linarith

private lemma riemann_swap_pairs
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (ht : cov.torsion = 0) (p : M) (x y z u : TangentSpace I p) :
    cov.riemannCurvatureTensor p z u x y = cov.riemannCurvatureTensor p x y z u :=
  CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_swap_pairs cov hcov ht p z u x y

private lemma riemann_bianchi (ht : cov.torsion = 0) (p : M) (x y z u : TangentSpace I p) :
    cov.riemannCurvatureTensor p x y z u + cov.riemannCurvatureTensor p y z x u +
      cov.riemannCurvatureTensor p z x y u = 0 := by
  simp only [cov.riemannCurvatureTensor_apply, ← inner_add_left]
  rw [cov.curvatureTensor_cyclic_eq_zero ht p x y z, inner_zero_left]

private def bivectorIdx : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (1, 2)
  | 2 => (2, 3)
  | 3 => (0, 3)
  | 4 => (0, 2)
  | 5 => (1, 3)

private def bivectorPerm : Fin 6 → Fin 6
  | 0 => 3
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 5
  | 5 => 4

private def pairSignIdx : ℕ → ℕ → ℝ × Fin 6
  | 0, 1 => (1, 0)
  | 1, 0 => (-1, 0)
  | 1, 2 => (1, 1)
  | 2, 1 => (-1, 1)
  | 2, 3 => (1, 2)
  | 3, 2 => (-1, 2)
  | 0, 3 => (1, 3)
  | 3, 0 => (-1, 3)
  | 0, 2 => (1, 4)
  | 2, 0 => (-1, 4)
  | 1, 3 => (1, 5)
  | 3, 1 => (-1, 5)
  | _, _ => (0, 0)

private lemma riemann_bivector_shift
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    {S : SmoothSkewCirculantStructure I M} {p : M}
    {b : Module.Basis (Fin 4) ℝ (TangentSpace I p)}
    (hb : IsSkewCirculantFrame (S p) b) (α β : Fin 6) :
    cov.riemannCurvatureTensor p
        (S p (b (bivectorIdx α).1)) (S p (b (bivectorIdx α).2))
        (S p (b (bivectorIdx β).1)) (S p (b (bivectorIdx β).2)) =
      cov.riemannCurvatureTensor p
        (b (bivectorIdx (bivectorPerm α)).1) (b (bivectorIdx (bivectorPerm α)).2)
        (b (bivectorIdx (bivectorPerm β)).1) (b (bivectorIdx (bivectorPerm β)).2) := by
  obtain ⟨h0, h1, h2, h3⟩ := (isSkewCirculantFrame_iff (S p) b).mp hb
  have anti_l (u v w z : Fin 4) (_ : v < u) :
      cov.riemannCurvatureTensor p (b u) (b v) (b w) (b z) =
        -cov.riemannCurvatureTensor p (b v) (b u) (b w) (b z) :=
    riemann_antisymm_left p (b v) (b u) (b w) (b z)
  have anti_r (u v w z : Fin 4) (_ : z < w) :
      cov.riemannCurvatureTensor p (b u) (b v) (b w) (b z) =
        -cov.riemannCurvatureTensor p (b u) (b v) (b z) (b w) :=
    riemann_antisymm_right hcov p (b u) (b v) (b z) (b w)
  fin_cases α <;> fin_cases β <;>
    simp only [bivectorIdx, bivectorPerm, h0, h1, h2, h3, map_neg, LinearMap.neg_apply, neg_neg] <;>
    simp (config := { zeta := false }) (discharger := decide) only [anti_l, anti_r] <;>
    ring

private lemma riemann_eq_of_bivector_eq
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    {S : SmoothSkewCirculantStructure I M} {p : M}
    {b : Module.Basis (Fin 4) ℝ (TangentSpace I p)}
    (hb : IsSkewCirculantFrame (S p) b)
    (h6 : ∀ α β : Fin 6,
      cov.riemannCurvatureTensor p
          (b (bivectorIdx (bivectorPerm α)).1) (b (bivectorIdx (bivectorPerm α)).2)
          (b (bivectorIdx (bivectorPerm β)).1) (b (bivectorIdx (bivectorPerm β)).2) =
        cov.riemannCurvatureTensor p
          (b (bivectorIdx α).1) (b (bivectorIdx α).2)
          (b (bivectorIdx β).1) (b (bivectorIdx β).2))
    (i j k l : Fin 4) :
    cov.riemannCurvatureTensor p (S p (b i)) (S p (b j)) (S p (b k)) (S p (b l)) =
      cov.riemannCurvatureTensor p (b i) (b j) (b k) (b l) := by
  have reduce_pair (u v : Fin 4) (x y : TangentSpace I p) :
      cov.riemannCurvatureTensor p (b u) (b v) x y =
        (pairSignIdx u.val v.val).1 *
          cov.riemannCurvatureTensor p
            (b (bivectorIdx (pairSignIdx u.val v.val).2).1)
            (b (bivectorIdx (pairSignIdx u.val v.val).2).2) x y ∧
      cov.riemannCurvatureTensor p (S p (b u)) (S p (b v)) x y =
        (pairSignIdx u.val v.val).1 *
          cov.riemannCurvatureTensor p
            (S p (b (bivectorIdx (pairSignIdx u.val v.val).2).1))
            (S p (b (bivectorIdx (pairSignIdx u.val v.val).2).2)) x y := by
    fin_cases u <;> fin_cases v <;>
      dsimp only [pairSignIdx, bivectorIdx] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, riemann_self_left,
        zero_mul, one_mul, neg_one_mul, and_self]
    all_goals exact ⟨riemann_antisymm_left p _ _ _ _, riemann_antisymm_left p _ _ _ _⟩
  have reduce_right (u v : Fin 4) (x y : TangentSpace I p) :
      cov.riemannCurvatureTensor p x y (b u) (b v) =
        (pairSignIdx u.val v.val).1 *
          cov.riemannCurvatureTensor p x y
            (b (bivectorIdx (pairSignIdx u.val v.val).2).1)
            (b (bivectorIdx (pairSignIdx u.val v.val).2).2) ∧
      cov.riemannCurvatureTensor p x y (S p (b u)) (S p (b v)) =
        (pairSignIdx u.val v.val).1 *
          cov.riemannCurvatureTensor p x y
            (S p (b (bivectorIdx (pairSignIdx u.val v.val).2).1))
            (S p (b (bivectorIdx (pairSignIdx u.val v.val).2).2)) := by
    fin_cases u <;> fin_cases v <;>
      dsimp only [pairSignIdx, bivectorIdx] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, riemann_self_right hcov,
        zero_mul, one_mul, neg_one_mul, and_self]
    all_goals exact ⟨riemann_antisymm_right hcov p _ _ _ _, riemann_antisymm_right hcov p _ _ _ _⟩
  rw [(reduce_pair i j (S p (b k)) (S p (b l))).2,
    (reduce_right k l
      (S p (b (bivectorIdx (pairSignIdx i.val j.val).2).1))
      (S p (b (bivectorIdx (pairSignIdx i.val j.val).2).2))).2,
    riemann_bivector_shift hcov hb (pairSignIdx i.val j.val).2 (pairSignIdx k.val l.val).2,
    h6 (pairSignIdx i.val j.val).2 (pairSignIdx k.val l.val).2,
    (reduce_pair i j (b k) (b l)).1,
    (reduce_right k l
      (b (bivectorIdx (pairSignIdx i.val j.val).2).1)
      (b (bivectorIdx (pairSignIdx i.val j.val).2).2)).1]

/-- **Proposition 3.1** (``, repaired): for a metric-compatible torsion-free
connection on `(M, g, S)` and a right skew-circulant frame `b`, full `S`-invariance `\eqref{R}`
is equivalent to `HasSkewCirculantCurvatureComponents`. -/
theorem hasCurvatureInvarianceAt_iff_hasSkewCirculantCurvatureComponents
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (ht : cov.torsion = 0) {S : SmoothSkewCirculantStructure I M} {p : M}
    {b : Module.Basis (Fin 4) ℝ (TangentSpace I p)}
    (hb : IsSkewCirculantFrame (S p) b) :
    HasCurvatureInvarianceAt cov S p ↔ HasSkewCirculantCurvatureComponents cov p b := by
  let R (i j k h : Fin 4) : ℝ := cov.riemannCurvatureTensor p (b i) (b j) (b k) (b h)
  have sym_p (u v w z : Fin 4) : R w z u v = R u v w z :=
    riemann_swap_pairs hcov ht p (b u) (b v) (b w) (b z)
  have hbianchi0 : R 0 2 1 3 = R 0 1 2 3 + R 0 3 1 2 := by
    have hb1 := riemann_bianchi ht p (b 0) (b 1) (b 2) (b 3)
    have h20 : R 2 0 1 3 = -R 0 2 1 3 := riemann_antisymm_left p (b 0) (b 2) (b 1) (b 3)
    change R 0 1 2 3 + R 1 2 0 3 + R 2 0 1 3 = 0 at hb1
    rw [sym_p 0 3 1 2, h20] at hb1
    linarith
  have h6_iff :
      (∀ α β : Fin 6,
        cov.riemannCurvatureTensor p
            (b (bivectorIdx (bivectorPerm α)).1) (b (bivectorIdx (bivectorPerm α)).2)
            (b (bivectorIdx (bivectorPerm β)).1) (b (bivectorIdx (bivectorPerm β)).2) =
          cov.riemannCurvatureTensor p
            (b (bivectorIdx α).1) (b (bivectorIdx α).2)
            (b (bivectorIdx β).1) (b (bivectorIdx β).2)) ↔
        HasSkewCirculantCurvatureComponents cov p b := by
    constructor
    · intro h6
      have e44 := h6 4 4; have e00 := h6 0 0; have e33 := h6 3 3; have e22 := h6 2 2
      have e04 := h6 0 4; have e35 := h6 3 5; have e24 := h6 2 4
      have e02 := h6 0 2
      have e01 := h6 0 1; have e30 := h6 3 0; have e23 := h6 2 3
      have e05 := h6 0 5; have e34 := h6 3 4; have e25 := h6 2 5
      simp only [bivectorIdx, bivectorPerm] at e44 e00 e33 e22 e04 e35 e24 e02 e01
      simp only [bivectorIdx, bivectorPerm] at e30 e23 e05 e34 e25
      change R 1 3 1 3 = R 0 2 0 2 at e44
      change R 0 3 0 3 = R 0 1 0 1 at e00
      change R 2 3 2 3 = R 0 3 0 3 at e33
      change R 1 2 1 2 = R 2 3 2 3 at e22
      change R 0 3 1 3 = R 0 1 0 2 at e04
      change R 2 3 0 2 = R 0 3 1 3 at e35
      change R 1 2 1 3 = R 2 3 0 2 at e24
      change R 0 3 1 2 = R 0 1 2 3 at e02
      change R 0 3 0 1 = R 0 1 1 2 at e01
      change R 2 3 0 3 = R 0 3 0 1 at e30
      change R 1 2 2 3 = R 2 3 0 3 at e23
      change R 0 3 0 2 = R 0 1 1 3 at e05
      change R 2 3 1 3 = R 0 3 0 2 at e34
      change R 1 2 0 2 = R 2 3 1 3 at e25
      rw [← sym_p 0 3 1 3] at e04
      rw [← sym_p 2 3 0 2, ← sym_p 0 3 1 3] at e35
      rw [← sym_p 1 2 1 3, ← sym_p 2 3 0 2] at e24
      rw [← sym_p 0 3 0 1] at e01
      rw [← sym_p 2 3 0 3, ← sym_p 0 3 0 1] at e30
      rw [← sym_p 2 3 0 3] at e23
      rw [← sym_p 2 3 1 3] at e34
      rw [← sym_p 2 3 1 3] at e25
      dsimp only [HasSkewCirculantCurvatureComponents]
      refine ⟨e44.symm, ⟨e00.symm, by linarith, e22⟩,
        ⟨e04.symm, by linarith, by linarith⟩,
        ⟨by linarith, e02.symm⟩,
        ⟨e01.symm, by linarith, by linarith⟩,
        ⟨e05.symm, by linarith, by linarith⟩⟩
    · rintro ⟨c1, ⟨c2a, c2b, c2c⟩, ⟨c3a, c3b, c3c⟩, ⟨c4a, c4b⟩, ⟨c5a, c5b, c5c⟩, ⟨c6a, c6b, c6c⟩⟩
        α β
      change R 0 2 0 2 = R 1 3 1 3 at c1
      change R 0 1 0 1 = R 0 3 0 3 at c2a
      change R 0 3 0 3 = R 1 2 1 2 at c2b
      change R 1 2 1 2 = R 2 3 2 3 at c2c
      change R 0 1 0 2 = R 1 3 0 3 at c3a
      change R 0 1 0 2 = R 1 3 1 2 at c3b
      change R 0 1 0 2 = R 0 2 2 3 at c3c
      change R 0 2 1 3 = 2 * R 0 1 2 3 at c4a
      change R 0 1 2 3 = R 0 3 1 2 at c4b
      change R 0 1 1 2 = R 0 1 0 3 at c5a
      change R 0 1 1 2 = R 0 3 2 3 at c5b
      change R 0 1 1 2 = R 1 2 2 3 at c5c
      change R 0 1 1 3 = R 0 3 0 2 at c6a
      change R 0 1 1 3 = R 1 3 2 3 at c6b
      change R 0 1 1 3 = R 1 2 0 2 at c6c
      have sym_p' (u v w z : Fin 4) (_ : w < u ∨ (w = u ∧ z < v)) : R u v w z = R w z u v :=
        sym_p w z u v
      simp (config := { zeta := false }) (discharger := decide) only [sym_p'] at c3a c3b c3c c6a c6c
      fin_cases α <;> fin_cases β <;>
        simp only [bivectorIdx, bivectorPerm] <;>
        change R _ _ _ _ = R _ _ _ _ <;>
        (try simp (config := { zeta := false }) (discharger := decide) only [sym_p']) <;>
        linarith
  rw [hasCurvatureInvarianceAt_iff]
  constructor
  · intro hR
    refine h6_iff.mp fun α β ↦ ?_
    rw [← riemann_bivector_shift hcov hb α β]
    exact hR _ _ _ _
  · intro hcomp x y z u
    have h6 := h6_iff.mpr hcomp
    rw [← b.sum_repr x, ← b.sum_repr y, ← b.sum_repr z, ← b.sum_repr u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      riemann_eq_of_bivector_eq hcov hb h6]

end ComponentProofs

/-! ### Ricci tensor components (Proposition 3.2) -/

section RicciComponents

variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞]

/-- Inverse-Gram contraction formula `Ric(y, z) = ∑ i, ∑ j, gⁱʲ R(bᵢ, y, z, bⱼ)` in any basis
`b` of `TₚM`. -/
theorem ricciTensor_eq_sum_inv_gram {ι : Type*} [Fintype ι] [DecidableEq ι] (p : M)
    (b : Module.Basis ι ℝ (TangentSpace I p)) (y z : TangentSpace I p) :
    cov.ricciTensor p y z =
      ∑ i, ∑ j, (Matrix.gram ℝ b)⁻¹ i j * cov.riemannCurvatureTensor p (b i) y z (b j) := by
  rw [cov.ricciTensor_eq_sum p b y z]
  have hcoord (w : TangentSpace I p) (i : ι) :
      b.repr w i = ∑ j, (Matrix.gram ℝ b)⁻¹ i j * ⟪w, b j⟫_ℝ := by
    have hmul : Matrix.gram ℝ b *ᵥ b.repr w = fun k ↦ ⟪w, b k⟫_ℝ := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Matrix.gram_apply]
      calc
        ∑ i, ⟪b k, b i⟫_ℝ * b.repr w i = ∑ i, ⟪b.repr w i • b i, b k⟫_ℝ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_smul_left, real_inner_comm, mul_comm]
        _ = ⟪∑ i, b.repr w i • b i, b k⟫_ℝ := (sum_inner _ _ _).symm
        _ = ⟪w, b k⟫_ℝ := by rw [b.sum_repr]
    have hinv := congrArg ((Matrix.gram ℝ b)⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr
        b.linearIndependent).isUnit, Matrix.one_mulVec] at hinv
    simpa [Matrix.mulVec, dotProduct] using congrFun hinv i
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcoord]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cov.riemannCurvatureTensor_apply]

/-- **Proposition 3.2** (``): if `(M, g, S)` satisfies full curvature invariance
`\eqref{R}` at `p`, then in any right skew-circulant frame `b`, the Ricci tensor components satisfy
`\eqref{system-rho}` and are given explicitly by `\eqref{rho1}`. -/
theorem ricciTensor_components_of_hasCurvatureInvarianceAt
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (ht : cov.torsion = 0) {S : SmoothSkewCirculantStructure I M} {p : M}
    (hR : HasCurvatureInvarianceAt cov S p)
    {b : Module.Basis (Fin 4) ℝ (TangentSpace I p)}
    (hb : IsSkewCirculantFrame (S p) b) :
    let A := ⟪b 0, b 0⟫_ℝ
    let B := ⟪b 0, b 1⟫_ℝ
    let R₁ := cov.riemannCurvatureTensor p (b 0) (b 2) (b 0) (b 2)
    let R₂ := cov.riemannCurvatureTensor p (b 0) (b 1) (b 0) (b 1)
    let R₃ := cov.riemannCurvatureTensor p (b 0) (b 1) (b 1) (b 2)
    let R₄ := cov.riemannCurvatureTensor p (b 0) (b 1) (b 2) (b 3)
    let R₅ := cov.riemannCurvatureTensor p (b 0) (b 1) (b 0) (b 2)
    let R₆ := cov.riemannCurvatureTensor p (b 0) (b 1) (b 1) (b 3)
    let diagVal := (1 / (A ^ 2 - 2 * B ^ 2)) * (2 * B * (R₅ + R₆) - A * (2 * R₂ + R₁))
    let offVal := (1 / (A ^ 2 - 2 * B ^ 2)) * (B * (2 * R₃ - R₂ + 3 * R₄) - A * (R₅ + R₆))
    (cov.ricciTensor p (b 0) (b 0) = diagVal ∧
      cov.ricciTensor p (b 1) (b 1) = diagVal ∧
      cov.ricciTensor p (b 2) (b 2) = diagVal ∧
      cov.ricciTensor p (b 3) (b 3) = diagVal) ∧
    (cov.ricciTensor p (b 0) (b 1) = offVal ∧
      cov.ricciTensor p (b 1) (b 2) = offVal ∧
      cov.ricciTensor p (b 2) (b 3) = offVal ∧
      -cov.ricciTensor p (b 0) (b 3) = offVal) ∧
    (cov.ricciTensor p (b 0) (b 2) = 0 ∧ cov.ricciTensor p (b 1) (b 3) = 0) := by
  obtain ⟨c1, ⟨c2a, c2b, c2c⟩, ⟨c3a, c3b, c3c⟩, ⟨c4a, c4b⟩, ⟨c5a, c5b, c5c⟩, ⟨c6a, c6b, c6c⟩⟩ :=
    (hasCurvatureInvarianceAt_iff_hasSkewCirculantCurvatureComponents hcov ht hb).mp hR
  have hinv := hb.inv_gram_eq (S.inner_apply_eq p)
  have hR_eval (u v : Fin 4) :
      cov.ricciTensor p (b u) (b v) =
        ∑ i : Fin 4, ∑ j : Fin 4,
          skewCirculantGramInv ⟪b 0, b 0⟫_ℝ ⟪b 0, b 1⟫_ℝ i j *
            cov.riemannCurvatureTensor p (b i) (b u) (b v) (b j) := by
    rw [ricciTensor_eq_sum_inv_gram p b, hinv]
  let R (i j k h : Fin 4) : ℝ := cov.riemannCurvatureTensor p (b i) (b j) (b k) (b h)
  have sym_l' (i j k l : Fin 4) (_ : j < i) : R i j k l = -R j i k l :=
    riemann_antisymm_left p (b j) (b i) (b k) (b l)
  have sym_r' (i j k l : Fin 4) (_ : l < k) : R i j k l = -R i j l k :=
    riemann_antisymm_right hcov p (b i) (b j) (b l) (b k)
  have sym_p' (i j k l : Fin 4) (_ : k < i ∨ (k = i ∧ l < j)) : R i j k l = R k l i j :=
    riemann_swap_pairs hcov ht p (b k) (b l) (b i) (b j)
  have zero_l (i k l : Fin 4) : R i i k l = 0 := riemann_self_left p (b i) (b k) (b l)
  have zero_r (i j k : Fin 4) : R i j k k = 0 := riemann_self_right hcov p (b i) (b j) (b k)
  change R 0 2 0 2 = R 1 3 1 3 at c1
  change R 0 1 0 1 = R 0 3 0 3 at c2a
  change R 0 3 0 3 = R 1 2 1 2 at c2b
  change R 1 2 1 2 = R 2 3 2 3 at c2c
  change R 0 1 0 2 = R 1 3 0 3 at c3a
  change R 0 1 0 2 = R 1 3 1 2 at c3b
  change R 0 1 0 2 = R 0 2 2 3 at c3c
  change R 0 2 1 3 = 2 * R 0 1 2 3 at c4a
  change R 0 1 2 3 = R 0 3 1 2 at c4b
  change R 0 1 1 2 = R 0 1 0 3 at c5a
  change R 0 1 1 2 = R 0 3 2 3 at c5b
  change R 0 1 1 2 = R 1 2 2 3 at c5c
  change R 0 1 1 3 = R 0 3 0 2 at c6a
  change R 0 1 1 3 = R 1 3 2 3 at c6b
  change R 0 1 1 3 = R 1 2 0 2 at c6c
  have sym_p (u v w z : Fin 4) : R w z u v = R u v w z :=
    riemann_swap_pairs hcov ht p (b u) (b v) (b w) (b z)
  rw [sym_p 0 3 1 3] at c3a
  rw [sym_p 1 2 1 3] at c3b
  rw [sym_p 0 2 0 3] at c6a
  rw [sym_p 0 2 1 2] at c6c
  have eval_comp (u v : Fin 4) :
      cov.ricciTensor p (b u) (b v) =
        ∑ i : Fin 4, ∑ j : Fin 4,
          skewCirculantGramInv ⟪b 0, b 0⟫_ℝ ⟪b 0, b 1⟫_ℝ i j * R i u v j := hR_eval u v
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals
    rw [eval_comp]
    simp (config := { zeta := false }) (discharger := decide) only [Fin.sum_univ_four,
      skewCirculantGramInv_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_l, zero_r, sym_l', sym_r', sym_p',
      neg_mul, mul_neg, neg_neg, mul_zero, zero_mul, add_zero, zero_add]
    simp only [c1.symm, c2a.symm, c2b.symm, c2c.symm,
      c3a.symm, c3b.symm, c3c.symm, c4a, c4b.symm, c5a.symm, c5b.symm, c5c.symm,
      c6a.symm, c6b.symm, c6c.symm]
    ring

end RicciComponents

/-! ### Associated scalar curvature, almost Einstein property, and Ricci curvatures -/

section AlmostEinstein

/-- The associated scalar curvature `τ* = g̃ⁱʲ ρ(eᵢ, eⱼ)` of a connection with respect to a
skew-circulant structure `S`. -/
def associatedScalarCurvature
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : SmoothSkewCirculantStructure I M) (p : M) : ℝ :=
  let halfSubCube : TangentSpace I p →ₗ[ℝ] TangentSpace I p :=
    ((1 / 2 : ℝ) • (S p - (S p).comp ((S p).comp (S p)))).toLinearMap
  TauCeti.bilinFormTrace (LinearMap.BilinForm.compLeft (cov.ricciTensor p) halfSubCube)

/-- Pointwise Einstein condition `ρ(x, y) = α g(x, y)` (`\eqref{E}`). -/
@[expose] def IsEinsteinAt
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (p : M) : Prop :=
  ∃ α : ℝ, ∀ x y : TangentSpace I p, cov.ricciTensor p x y = α * ⟪x, y⟫_ℝ

/-- Global Einstein condition `ρ(x, y) = α g(x, y)` with constant `α` (`\eqref{E}`). -/
@[expose] def IsEinstein
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] : Prop :=
  ∃ α : ℝ, ∀ (p : M) (x y : TangentSpace I p), cov.ricciTensor p x y = α * ⟪x, y⟫_ℝ

/-- Pointwise almost Einstein condition `ρ(x, y) = α g(x, y) + β g̃(x, y)` (`\eqref{AE}`). -/
@[expose] def IsAlmostEinsteinAt
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : SmoothSkewCirculantStructure I M) (p : M) : Prop :=
  ∃ α β : ℝ, ∀ x y : TangentSpace I p,
    cov.ricciTensor p x y = α * ⟪x, y⟫_ℝ + β * assocMetric (S p) x y

/-- Global almost Einstein condition `ρ(x, y) = α(p) g(x, y) + β(p) g̃(x, y)` with smooth
functions `α, β : M → ℝ` (`\eqref{AE}`). -/
@[expose] def IsAlmostEinstein
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (S : SmoothSkewCirculantStructure I M) : Prop :=
  ∃ α β : M → ℝ, CMDiff ∞ α ∧ CMDiff ∞ β ∧ ∀ (p : M) (x y : TangentSpace I p),
    cov.ricciTensor p x y = α p * ⟪x, y⟫_ℝ + β p * assocMetric (S p) x y

/-- Directional Ricci curvature `r(x) = ρ(x, x) / g(x, x)` (`\eqref{Ricicurv}`). -/
def ricciCurvature
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (p : M) (x : TangentSpace I p) : ℝ :=
  cov.ricciTensor p x x / ⟪x, x⟫_ℝ

end AlmostEinstein

section MainTheorems

variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞]

/-- Coordinate formula `τ* = ∑ i, ∑ j, g̃ⁱʲ ρ(bᵢ, bⱼ)` in an isometric right skew-circulant
frame `b`. -/
theorem associatedScalarCurvature_eq_sum_inv_assocGram
    {S : SmoothSkewCirculantStructure I M} {p : M}
    {b : Module.Basis (Fin 4) ℝ (TangentSpace I p)}
    (hb : IsSkewCirculantFrame (S p) b) :
    associatedScalarCurvature cov S p =
      ∑ i : Fin 4, ∑ j : Fin 4,
        assocSkewCirculantGramInv ⟪b 0, b 0⟫_ℝ ⟪b 0, b 1⟫_ℝ i j *
          cov.ricciTensor p (b i) (b j) := by
  rw [associatedScalarCurvature, TauCeti.bilinFormTrace_eq_sum_inv_gram _ b,
    hb.inv_gram_eq (S.inner_apply_eq p)]
  obtain ⟨h0, h1, h2, h3⟩ := (isSkewCirculantFrame_iff (S p) b).mp hb
  have hdisc : ⟪b 0, b 0⟫_ℝ ^ 2 - 2 * ⟪b 0, b 1⟫_ℝ ^ 2 ≠ 0 :=
    (hb.sub_two_mul_sq_inner_pos (S.inner_apply_eq p)).ne'
  simp only [LinearMap.BilinForm.compLeft_apply, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, Fin.sum_univ_four, skewCirculantGramInv_apply,
    assocSkewCirculantGramInv_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  simp only [h0, h1, h2, h3, map_sub, map_neg, map_smul,
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.neg_apply, smul_eq_mul]
  field_simp [hdisc]
  ring

/-- Smoothness of `associatedScalarCurvature cov S` when the Riemannian metric is smooth. -/
theorem contMDiff_associatedScalarCurvature
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    (S : SmoothSkewCirculantStructure I M) :
    CMDiff ∞ (associatedScalarCurvature cov S) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro a
  have hnhds : (chartAt H a).source ∈ 𝓝 a :=
    (chartAt H a).open_source.mem_nhds (mem_chart_source H a)
  let X (k : Fin (Module.finrank ℝ E)) : Π y : M, TangentSpace I y :=
    Riemannian.Tensor.chartLocalFrame (I := I) a k
  have hX (k : Fin (Module.finrank ℝ E)) : CMDiffAt ∞ (T% (X k)) a :=
    (Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) a k).contMDiffAt hnhds
  have hS_at {V : Π y : M, TangentSpace I y} (hV : CMDiffAt ∞ (T% V) a) :
      CMDiffAt ∞ (T% (fun y ↦ S y (V y))) a :=
    ((S.toEndomorphism.contMDiff.contMDiffAt).comp a
      ((contMDiffAt_proj (TangentSpace I)).comp a hV)).clm_bundle_apply hV
  let TX (k : Fin (Module.finrank ℝ E)) : Π y : M, TangentSpace I y :=
    fun y ↦ (1 / 2 : ℝ) • (S y (X k y) - S y (S y (S y (X k y))))
  have hTX (k : Fin (Module.finrank ℝ E)) : CMDiffAt ∞ (T% (TX k)) a := by
    have h1 := hS_at (hX k)
    have h2 := hS_at h1
    have h3 := hS_at h2
    exact (contMDiffAt_const (c := (1 / 2 : ℝ))).smul_section (h1.sub_section h3)
  have hGinv (i j : Fin (Module.finrank ℝ E)) :
      ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ Riemannian.Tensor.chartInvGramMatrix (I := I) a y i j) a := by
    have h := Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) a i j
    rw [TangentBundle.trivializationAt_baseSet] at h
    exact h.contMDiffAt hnhds
  have htot : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ ∑ i, ∑ j, Riemannian.Tensor.chartInvGramMatrix (I := I) a y i j *
        cov.ricciTensor y (TX i y) (X j y)) a :=
    contMDiffAt_finsetSum fun i _ ↦ contMDiffAt_finsetSum fun j _ ↦
      (hGinv i j).mul (cov.contMDiffAt_ricciTensor_apply (hTX i) (hX j))
  refine htot.congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with y hy
  have hy' : y ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  let bf := (trivializationAt E (TangentSpace I) a).basisAt (Module.finBasis ℝ E) hy'
  have hbf (k : Fin (Module.finrank ℝ E)) : bf k = X k y :=
    (Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source (I := I) a hy k).symm
  have hgram : Matrix.gram ℝ bf = Riemannian.Tensor.chartGramMatrix (I := I) a y := by
    ext i j
    rw [Matrix.gram_apply, Riemannian.Tensor.chartGramMatrix_apply, hbf, hbf]
  have hinv : (Matrix.gram ℝ bf)⁻¹ = Riemannian.Tensor.chartInvGramMatrix (I := I) a y :=
    Matrix.inv_eq_left_inv
      (hgram ▸ Riemannian.Tensor.chartInvGramMatrix_mul_chartGramMatrix (I := I) a hy)
  rw [associatedScalarCurvature, TauCeti.bilinFormTrace_eq_sum_inv_gram _ bf, hinv]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [LinearMap.BilinForm.compLeft_apply, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, TX, hbf]

/-- Pointwise Ricci identity `ρ(x, y) = (τ / 4) g(x, y) + (τ* / 4) g̃(x, y)` (`\eqref{rho51}`)
when `(M, g, S)` satisfies full curvature invariance `\eqref{R}` at `p`. -/
theorem ricciTensor_eq_of_hasCurvatureInvarianceAt
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (ht : cov.torsion = 0) {S : SmoothSkewCirculantStructure I M} {p : M}
    (hR : HasCurvatureInvarianceAt cov S p) (x y : TangentSpace I p) :
    cov.ricciTensor p x y =
      (cov.scalarCurvature p / 4) * ⟪x, y⟫_ℝ +
        (associatedScalarCurvature cov S p / 4) * assocMetric (S p) x y := by
  obtain ⟨b, hb⟩ := S.exists_frame p
  obtain ⟨⟨hr00, hr11, hr22, hr33⟩, ⟨hr01, hr12, hr23, hr03⟩, ⟨hr02, hr13⟩⟩ :=
    ricciTensor_components_of_hasCurvatureInvarianceAt hcov ht hR hb
  have hsymm : (cov.ricciTensor p).IsSymm :=
    CovariantDerivative.IsMetricCompatible.ricciTensor_isSymm cov hcov ht p
  have hr_comm (u v : TangentSpace I p) : cov.ricciTensor p u v = cov.ricciTensor p v u :=
    hsymm.eq u v
  have h11' : cov.ricciTensor p (b 1) (b 1) = cov.ricciTensor p (b 0) (b 0) := hr11.trans hr00.symm
  have h22' : cov.ricciTensor p (b 2) (b 2) = cov.ricciTensor p (b 0) (b 0) := hr22.trans hr00.symm
  have h33' : cov.ricciTensor p (b 3) (b 3) = cov.ricciTensor p (b 0) (b 0) := hr33.trans hr00.symm
  have h12' : cov.ricciTensor p (b 1) (b 2) = cov.ricciTensor p (b 0) (b 1) := hr12.trans hr01.symm
  have h23' : cov.ricciTensor p (b 2) (b 3) = cov.ricciTensor p (b 0) (b 1) := hr23.trans hr01.symm
  have h03' : cov.ricciTensor p (b 0) (b 3) = -cov.ricciTensor p (b 0) (b 1) := by linarith
  let A := ⟪b 0, b 0⟫_ℝ; let B := ⟪b 0, b 1⟫_ℝ
  have hdisc : A ^ 2 - 2 * B ^ 2 ≠ 0 := (hb.sub_two_mul_sq_inner_pos (S.inner_apply_eq p)).ne'
  have htau : cov.scalarCurvature p =
      (4 / (A ^ 2 - 2 * B ^ 2)) * (A * cov.ricciTensor p (b 0) (b 0) -
        2 * B * cov.ricciTensor p (b 0) (b 1)) := by
    rw [cov.scalarCurvature_apply, TauCeti.bilinFormTrace_eq_sum_inv_gram _ b,
      hb.inv_gram_eq (S.inner_apply_eq p)]
    simp only [Fin.sum_univ_four, skewCirculantGramInv_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      h11', h22', h33', h12', h23', hr02, hr13,
      hr_comm (b 1) (b 0), hr_comm (b 2) (b 1), hr_comm (b 3) (b 2),
      hr_comm (b 3) (b 0), hr_comm (b 2) (b 0), hr_comm (b 3) (b 1)]
    rw [h03']; dsimp only [A, B]; field_simp [hdisc]; ring
  have htaus : associatedScalarCurvature cov S p =
      (4 / (A ^ 2 - 2 * B ^ 2)) * (A * cov.ricciTensor p (b 0) (b 1) -
        B * cov.ricciTensor p (b 0) (b 0)) := by
    rw [associatedScalarCurvature_eq_sum_inv_assocGram hb]
    simp only [Fin.sum_univ_four, assocSkewCirculantGramInv_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      h11', h22', h33', h12', h23', hr02, hr13,
      hr_comm (b 1) (b 0), hr_comm (b 2) (b 1), hr_comm (b 3) (b 2),
      hr_comm (b 3) (b 0), hr_comm (b 2) (b 0), hr_comm (b 3) (b 1)]
    rw [h03']; dsimp only [A, B]; field_simp [hdisc]; ring
  have htau_d : (A ^ 2 - 2 * B ^ 2) * cov.scalarCurvature p =
      4 * (A * cov.ricciTensor p (b 0) (b 0) - 2 * B * cov.ricciTensor p (b 0) (b 1)) := by
    rw [htau, ← mul_assoc, mul_div_cancel₀ _ hdisc]
  have htaus_d : (A ^ 2 - 2 * B ^ 2) * associatedScalarCurvature cov S p =
      4 * (A * cov.ricciTensor p (b 0) (b 1) - B * cov.ricciTensor p (b 0) (b 0)) := by
    rw [htaus, ← mul_assoc, mul_div_cancel₀ _ hdisc]
  have hgram := hb.gram_eq (S.inner_apply_eq p)
  have hmat := hb.matrix_assocMetric (S.inner_apply_eq p)
  have g_entry (i j : Fin 4) : ⟪b i, b j⟫_ℝ = skewCirculantGram A B i j := by
    simpa [Matrix.gram_apply, A, B] using congrFun (congrFun hgram i) j
  have gt_entry (i j : Fin 4) : assocMetric (S p) (b i) (b j) = assocSkewCirculantGram A B i j := by
    simpa [A, B] using congrFun (congrFun hmat i) j
  have hbasis (i j : Fin 4) :
      cov.ricciTensor p (b i) (b j) =
        (cov.scalarCurvature p / 4) * ⟪b i, b j⟫_ℝ +
          (associatedScalarCurvature cov S p / 4) * assocMetric (S p) (b i) (b j) := by
    refine (mul_left_inj' (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hdisc)).mp ?_
    have hrhs :
        ((cov.scalarCurvature p / 4) * ⟪b i, b j⟫_ℝ +
          (associatedScalarCurvature cov S p / 4) * assocMetric (S p) (b i) (b j)) *
        (4 * (A ^ 2 - 2 * B ^ 2)) =
        ((A ^ 2 - 2 * B ^ 2) * cov.scalarCurvature p) * ⟪b i, b j⟫_ℝ +
          ((A ^ 2 - 2 * B ^ 2) * associatedScalarCurvature cov S p) *
            assocMetric (S p) (b i) (b j) := by
      ring
    rw [hrhs, htau_d, htaus_d, g_entry, gt_entry]
    fin_cases i <;> fin_cases j <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, A, B] <;>
      simp only [skewCirculantGram_apply, assocSkewCirculantGram_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      first
      | (rw [h11']; ring)
      | (rw [h22']; ring)
      | (rw [h33']; ring)
      | (rw [h12']; ring)
      | (rw [h23']; ring)
      | (rw [hr02]; ring)
      | (rw [hr13]; ring)
      | (rw [h03']; ring)
      | (rw [hr_comm (b 1) (b 0)]; ring)
      | (rw [hr_comm (b 2) (b 1), h12']; ring)
      | (rw [hr_comm (b 3) (b 2), h23']; ring)
      | (rw [hr_comm (b 3) (b 0), h03']; ring)
      | (rw [hr_comm (b 2) (b 0), hr02]; ring)
      | (rw [hr_comm (b 3) (b 1), hr13]; ring)
      | ring
  rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    sum_inner, inner_sum, real_inner_smul_left, inner_smul_right, hbasis]
  simp only [Fin.sum_univ_four]
  ring

/-- Pointwise almost Einstein consequence of `HasCurvatureInvarianceAt`. -/
theorem isAlmostEinsteinAt_of_hasCurvatureInvarianceAt
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (ht : cov.torsion = 0) {S : SmoothSkewCirculantStructure I M} {p : M}
    (hR : HasCurvatureInvarianceAt cov S p) :
    IsAlmostEinsteinAt cov S p :=
  ⟨cov.scalarCurvature p / 4, associatedScalarCurvature cov S p / 4,
    ricciTensor_eq_of_hasCurvatureInvarianceAt hcov ht hR⟩

/-- **Theorem 3.3** (``): every smooth Riemannian manifold `(M, g, S)` with full
curvature invariance `\eqref{R}` is almost Einstein, with smooth functions `α = τ / 4` and
`β = τ* / 4`. -/
theorem isAlmostEinstein_of_hasCurvatureInvariance
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (ht : cov.torsion = 0) {S : SmoothSkewCirculantStructure I M}
    (hR : HasCurvatureInvariance cov S) :
    IsAlmostEinstein cov S :=
  ⟨fun p ↦ cov.scalarCurvature p / 4, fun p ↦ associatedScalarCurvature cov S p / 4,
    cov.contMDiff_scalarCurvature.div_const 4,
    (contMDiff_associatedScalarCurvature S).div_const 4,
    fun p x y ↦ ricciTensor_eq_of_hasCurvatureInvarianceAt hcov ht
      ((hasCurvatureInvariance_iff cov S).mp hR p) x y⟩

/-- **Corollary 3.4** (``): if `(M, g, S)` satisfies full curvature
invariance `\eqref{R}` at `p` and is Einstein at `p`, then `τ*(p) = 0`. -/
theorem associatedScalarCurvature_eq_zero_of_isEinsteinAt
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (ht : cov.torsion = 0) {S : SmoothSkewCirculantStructure I M} {p : M}
    (hR : HasCurvatureInvarianceAt cov S p) (hE : IsEinsteinAt cov p) :
    associatedScalarCurvature cov S p = 0 := by
  rcases hE with ⟨α, hα⟩
  obtain ⟨b, hb⟩ := S.exists_frame p
  have hdisc : ⟪b 0, b 0⟫_ℝ ^ 2 - 2 * ⟪b 0, b 1⟫_ℝ ^ 2 ≠ 0 :=
    (hb.sub_two_mul_sq_inner_pos (S.inner_apply_eq p)).ne'
  have h00 := ricciTensor_eq_of_hasCurvatureInvarianceAt hcov ht hR (b 0) (b 0)
  have h01 := ricciTensor_eq_of_hasCurvatureInvarianceAt hcov ht hR (b 0) (b 1)
  rw [hα] at h00 h01
  have hmat := hb.matrix_assocMetric (S.inner_apply_eq p)
  have gt00 : assocMetric (S p) (b 0) (b 0) = 2 * ⟪b 0, b 1⟫_ℝ := by
    simpa [assocSkewCirculantGram_apply] using congrFun (congrFun hmat 0) 0
  have gt01 : assocMetric (S p) (b 0) (b 1) = ⟪b 0, b 0⟫_ℝ := by
    simpa [assocSkewCirculantGram_apply] using congrFun (congrFun hmat 0) 1
  rw [gt00] at h00
  rw [gt01] at h01
  have hkey : (associatedScalarCurvature cov S p / 4) *
      (⟪b 0, b 0⟫_ℝ ^ 2 - 2 * ⟪b 0, b 1⟫_ℝ ^ 2) = 0 := by
    linear_combination ⟪b 0, b 1⟫_ℝ * h00 - ⟪b 0, b 0⟫_ℝ * h01
  have hdiv := (mul_eq_zero.mp hkey).resolve_right hdisc
  linarith

/-- **Theorem 3.5** (``): if `(M, g, S)` satisfies full curvature invariance
`\eqref{R}` at `p` and `x` induces an `S`-basis, then the directional Ricci curvatures along
`x, Sx, S²x, S³x` all equal `τ / 4 + (τ* / 2) cos φ`, where `φ = angle x (S x)`. -/
theorem ricciCurvature_sBasis_eq
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (ht : cov.torsion = 0) {S : SmoothSkewCirculantStructure I M} {p : M}
    (hR : HasCurvatureInvarianceAt cov S p) {x : TangentSpace I p}
    (hx : InducesSBasis (S p) x) :
    ricciCurvature cov p x =
      cov.scalarCurvature p / 4 +
        (associatedScalarCurvature cov S p / 2) * Real.cos (angle x (S p x)) ∧
    ricciCurvature cov p (S p x) = ricciCurvature cov p x ∧
    ricciCurvature cov p (S p (S p x)) = ricciCurvature cov p x ∧
    ricciCurvature cov p (S p (S p (S p x))) = ricciCurvature cov p x := by
  have hiso := S.inner_apply_eq p
  have hxx_ne : ⟪x, x⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hx.ne_zero).ne'
  have hdiag (u : TangentSpace I p) :
      cov.ricciTensor p u u =
        (cov.scalarCurvature p / 4) * ⟪u, u⟫_ℝ +
          (associatedScalarCurvature cov S p / 4) * assocMetric (S p) u u :=
    ricciTensor_eq_of_hasCurvatureInvarianceAt hcov ht hR u u
  have hrx : ricciCurvature cov p x =
      cov.scalarCurvature p / 4 +
        (associatedScalarCurvature cov S p / 2) * Real.cos (angle x (S p x)) := by
    rw [ricciCurvature, hdiag x, assocMetric_self_eq_two_mul_cos_angle hiso x]
    field_simp [hxx_ne]; ring
  have hrS (u : TangentSpace I p) :
      ricciCurvature cov p (S p u) = ricciCurvature cov p u := by
    rw [ricciCurvature, ricciCurvature, hdiag (S p u), hdiag u,
      assocMetric_map_map hiso u u, hiso u u]
  exact ⟨hrx, hrS x, (hrS (S p x)).trans (hrS x),
    (hrS (S p (S p x))).trans ((hrS (S p x)).trans (hrS x))⟩

/-- **Corollary 3.6**: if `(M, g, S)` satisfies full curvature invariance `\eqref{R}` at `p`, is
Einstein at `p`, and `x` induces an `S`-basis, then `r(x) = r(Sx) = r(S²x) = r(S³x) = τ / 4`. -/
theorem ricciCurvature_sBasis_eq_of_isEinsteinAt
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun q : M ↦ TangentSpace I q) cov)
    (ht : cov.torsion = 0) {S : SmoothSkewCirculantStructure I M} {p : M}
    (hR : HasCurvatureInvarianceAt cov S p) (hE : IsEinsteinAt cov p)
    {x : TangentSpace I p} (hx : InducesSBasis (S p) x) :
    ricciCurvature cov p x = cov.scalarCurvature p / 4 ∧
    ricciCurvature cov p (S p x) = cov.scalarCurvature p / 4 ∧
    ricciCurvature cov p (S p (S p x)) = cov.scalarCurvature p / 4 ∧
    ricciCurvature cov p (S p (S p (S p x))) = cov.scalarCurvature p / 4 := by
  obtain ⟨hr0, hr1, hr2, hr3⟩ := ricciCurvature_sBasis_eq hcov ht hR hx
  have htaus := associatedScalarCurvature_eq_zero_of_isEinsteinAt hcov ht hR hE
  rw [htaus, zero_div, zero_mul, add_zero] at hr0
  exact ⟨hr0, hr1.trans hr0, hr2.trans hr0, hr3.trans hr0⟩

end MainTheorems

end RicciAndAlmostEinstein

end Papers.arxiv_2108_04569

end
