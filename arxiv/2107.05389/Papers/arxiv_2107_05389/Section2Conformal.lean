module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tee-How Loo, Avik De, "A classification of
   conformally flat generalized Ricci recurrent pseudo-Riemannian manifolds", arXiv:2107.05389
   (v1), https://arxiv.org/abs/2107.05389, DOI: https://doi.org/10.1142/S0219887822500232.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2107_05389.BianchiIdentities
public import Papers.arxiv_2107_05389.ConformalFlatness
public import Papers.arxiv_2107_05389.Defs

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Conformally Flat Curvature Identities, Preliminary `(GR)_n` Contractions, and Non-Flat Witness

Section 2 preliminary curvature, Cotton, and generalized Ricci recurrence `(GR)_n` identities on
pseudo-Riemannian manifolds of dimension at least `3`, together with a non-flat locally conformally
flat Lorentzian witness on Minkowski 3-space.

## Main declarations

- `Papers.arxiv_2107_05389.IsLocallyConformallyFlat.weylTensor_eq_zero`: vanishing of the Weyl
  tensor on any locally conformally flat pseudo-Riemannian manifold of dimension `≥ 3`.
- `Papers.arxiv_2107_05389.IsLocallyConformallyFlat.cottonTensor_eq_zero`: vanishing of the
  Cotton tensor on any locally conformally flat pseudo-Riemannian manifold of dimension `≥ 3`.
- `Papers.arxiv_2107_05389.curvatureTensor_eq_of_isLocallyConformallyFlat`: Ricci-scalar
  decomposition of the `(1, 3)` curvature tensor on a locally conformally flat pseudo-Riemannian
  manifold of dimension `≥ 3`.
- `Papers.arxiv_2107_05389.derivRicciTensor_sub_eq_of_isLocallyConformallyFlat`: antisymmetrized
  covariant derivative identity for the Ricci tensor on a locally conformally flat
  pseudo-Riemannian manifold of dimension `≥ 3`.
- `Papers.arxiv_2107_05389.curvatureTensor_eq_of_isLocallyConformallyFlat_of_ricciTensor_eq`:
  constant-curvature form of the curvature tensor at an Einstein point of a locally conformally
  flat pseudo-Riemannian manifold.
- `Papers.arxiv_2107_05389.sectionalCurvature_eq_of_isLocallyConformallyFlat_of_ricciTensor_eq`:
  constant sectional curvature `R(x) / (n(n-1))` at an Einstein point.
- `Papers.arxiv_2107_05389.mvfderiv_scalarCurvature_eq_of_isGeneralizedRicciRecurrentEq`,
  `half_mvfderiv_scalarCurvature_eq_of_isGeneralizedRicciRecurrentEq`,
  `two_mul_ricciTensor_sharp_eq_of_isGeneralizedRicciRecurrentEq`,
  `eq_zero_of_apply_eq_zero_of_isGeneralizedRicciRecurrentEq`, and
  `oneForm_ricciTensor_sub_eq_of_isLocallyConformallyFlat`: trace, divergence, index-raised, and
  conformally flat antisymmetrized Ricci identities for `(GR)_n` manifolds.
- `Papers.arxiv_2107_05389.exists_isLocallyConformallyFlat_indefinite_nonflat_fin3`: non-flat
  locally conformally flat metric of signature `(2, 1)` on Minkowski 3-space.

## Source correspondence

- `main.tex` (`arXiv:2107.05389v1`):
  - Section 2, Eq. (2): `curvatureTensor_eq_of_isLocallyConformallyFlat`.
  - Section 2, Eq. (3): `derivRicciTensor_sub_eq_of_isLocallyConformallyFlat`.
  - Section 2, Eq. (4): `mvfderiv_scalarCurvature_eq_of_isGeneralizedRicciRecurrentEq`.
  - Section 2, Eq. (5):
    `half_mvfderiv_scalarCurvature_eq_of_isGeneralizedRicciRecurrentEq`.
  - Section 2, Eq. (6): `two_mul_ricciTensor_sharp_eq_of_isGeneralizedRicciRecurrentEq` and
    `eq_zero_of_apply_eq_zero_of_isGeneralizedRicciRecurrentEq`.
  - Section 2, Eq. (7): `oneForm_ricciTensor_sub_eq_of_isLocallyConformallyFlat`.
  - Section 2, line 304: `curvatureTensor_eq_of_isLocallyConformallyFlat_of_ricciTensor_eq`,
    `sectionalCurvature_eq_of_isLocallyConformallyFlat_of_ricciTensor_eq`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Set TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology Papers.arxiv_2107_05389

noncomputable section

namespace Papers.arxiv_2107_05389

/-! ### 1. Section 2 Curvature and Ricci Identities -/

section ConformallyFlatIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- On a locally conformally flat smooth nondegenerate metric of dimension `n ≥ 3`, the Weyl
curvature tensor vanishes at every point. -/
theorem IsLocallyConformallyFlat.weylTensor_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E) (x : M) :
    weylTensor g x = 0 := by
  obtain ⟨f, hf, hf_pos, hflat⟩ := (isLocallyConformallyFlat_iff g).mp hcf x
  have hWf : weylTensor (Papers.arxiv_2107_05389.rescale g f hf hf_pos) x = 0 :=
    weylTensor_eq_zero_of_curvatureTensor_eq_zero _ x hflat.self_of_nhds
  ext u v w z
  have h := weylTensor_rescale g hf hf_pos hn x u v w z
  rw [hWf, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply]
    at h
  exact (mul_eq_zero.mp h.symm).resolve_left (hf_pos x).ne'

/-- On a locally conformally flat smooth nondegenerate metric of dimension `n ≥ 3`, the Cotton
tensor vanishes at every point. -/
theorem IsLocallyConformallyFlat.cottonTensor_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E) (x : M) :
    cottonTensor g x = 0 := by
  obtain ⟨f, hf, hf_pos, hflat⟩ := (isLocallyConformallyFlat_iff g).mp hcf x
  let φ : M → ℝ := fun y ↦ Real.log (f y) / 2
  have hfφ (y : M) : f y = Real.exp (2 * φ y) := by
    simp only [φ, mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.exp_log (hf_pos y)]
  have hCf : cottonTensor (Papers.arxiv_2107_05389.rescale g f hf hf_pos) x = 0 :=
    cottonTensor_eq_zero_of_eventually_curvatureTensor_eq_zero _ hflat
  have hWg : weylTensor g x = 0 := hcf.weylTensor_eq_zero hn x
  ext u v w
  have h := cottonTensor_rescale g hf hf_pos hfφ hn x u v w
  simp only [hCf, hWg, LinearMap.zero_apply, add_zero] at h
  exact h.symm

/-- **Ricci-scalar decomposition of the `(1, 3)` curvature tensor** on a locally conformally flat
pseudo-Riemannian manifold of dimension `n ≥ 3`:
`R(u, v)w = (n - 2)⁻¹ (Ric(v, w) u - Ric(u, w) v + g(v, w) Q u - g(u, w) Q v) -
  (R / ((n - 1)(n - 2))) (g(v, w) u - g(u, w) v)`. -/
theorem curvatureTensor_eq_of_isLocallyConformallyFlat
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E) (x : M)
    (u v w : TangentSpace I x) :
    let cov := g.leviCivitaConnection
    cov.curvatureTensor x u v w =
      ((Module.finrank ℝ E : ℝ) - 2)⁻¹ •
        (cov.ricciTensor x v w • u - cov.ricciTensor x u w • v +
          g x v w • g.ricciOp cov x u - g x u w • g.ricciOp cov x v) -
      (g.scalarCurvature cov x /
          (((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2))) •
        (g x v w • u - g x u w • v) := by
  dsimp only; let cov := g.leviCivitaConnection
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hn2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by linarith
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by linarith
  have hW0 := hcf.weylTensor_eq_zero hn x
  rw [← sub_eq_zero]
  refine (g.nondegenerate x).1 _ fun z ↦ ?_
  have hz : weylTensor g x u v w z = 0 := by simp [hW0]
  rw [weylTensor_apply, sub_eq_zero, LinearMap.BilinForm.kulkarniNomizu_apply] at hz
  change g x (cov.curvatureTensor x u v w - _) z = 0
  simp only [ContinuousLinearMap.toBilinForm_apply, map_sub, map_add, map_smul, sub_apply,
    add_apply, smul_apply, smul_eq_mul, g.apply_ricciOp_apply] at hz ⊢
  rw [hz]; simp only [schoutenTensor_apply]
  rw [g.apply_comm x u z, g.apply_comm x v z]
  field_simp
  ring

/-- **Antisymmetrized covariant derivative of the Ricci tensor** on a locally conformally flat
pseudo-Riemannian manifold of dimension `n ≥ 3`:
`(∇_u Ric)(v, w) - (∇_v Ric)(u, w) = (2 (n - 1))⁻¹ (dR(u) g(v, w) - dR(v) g(u, w))`.
Recall `derivRicciTensor x v w u = (∇_u Ric)(v, w)` (direction of differentiation is last). -/
theorem derivRicciTensor_sub_eq_of_isLocallyConformallyFlat
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E) (x : M)
    (u v w : TangentSpace I x) :
    let cov := g.leviCivitaConnection
    cov.derivRicciTensor x v w u - cov.derivRicciTensor x u w v =
      (2 * ((Module.finrank ℝ E : ℝ) - 1))⁻¹ *
        (mvfderiv I (g.scalarCurvature cov) x u * g x v w -
          mvfderiv I (g.scalarCurvature cov) x v * g x u w) := by
  dsimp only
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hn2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by linarith
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by linarith
  have hC0 : cottonTensor g x w v u = 0 := by simp [hcf.cottonTensor_eq_zero hn x]
  rw [cottonTensor_apply, derivSchoutenTensor_eq, derivSchoutenTensor_eq] at hC0
  have hsym (p q r : TangentSpace I x) :
      g.leviCivitaConnection.derivRicciTensor x p q r =
        g.leviCivitaConnection.derivRicciTensor x q p r :=
    congr($(derivRicciTensor_comm g x p q) r)
  rw [hsym w v u, hsym w u v, g.apply_comm x w v, g.apply_comm x w u] at hC0
  have hmul : (g.leviCivitaConnection.derivRicciTensor x v w u -
      mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x u /
        (2 * ((Module.finrank ℝ E : ℝ) - 1)) * g x v w) -
      (g.leviCivitaConnection.derivRicciTensor x u w v -
        mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x v /
          (2 * ((Module.finrank ℝ E : ℝ) - 1)) * g x u w) = 0 := by
    rw [← mul_sub] at hC0
    exact (mul_eq_zero.mp hC0).resolve_left (inv_ne_zero hn2)
  field_simp at hmul ⊢
  linarith

/-- **Conformally flat Einstein curvature formula**: on a locally conformally flat pseudo-Riemannian
manifold of dimension `n ≥ 3`, at any point `x` where `Ric_x = c • g_x`, the `(1, 3)` curvature
tensor takes the constant-curvature form
`R(u, v)w = (R(x) / (n (n - 1))) (g(v, w) u - g(u, w) v)`. -/
theorem curvatureTensor_eq_of_isLocallyConformallyFlat_of_ricciTensor_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E) {x : M} {c : ℝ}
    (hRic : ∀ a b : TangentSpace I x, g.leviCivitaConnection.ricciTensor x a b = c * g x a b)
    (u v w : TangentSpace I x) :
    let cov := g.leviCivitaConnection
    cov.curvatureTensor x u v w =
      (g.scalarCurvature cov x /
          ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1))) •
        (g x v w • u - g x u w • v) := by
  dsimp only; let cov := g.leviCivitaConnection
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hn0 : (Module.finrank ℝ E : ℝ) ≠ 0 := by linarith
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by linarith
  have hRic_form : cov.ricciTensor x = c • (g x).toBilinForm := by ext a b; exact hRic a b
  have hScal : g.scalarCurvature cov x = (Module.finrank ℝ E : ℝ) * c := by
    rw [g.scalarCurvature_def, hRic_form, LinearMap.BilinForm.metricTrace_smul,
      LinearMap.BilinForm.metricTrace_self, TauCeti.finrank_tangentSpace]; ring
  have hQ (a : TangentSpace I x) : g.ricciOp cov x a = c • a := by
    rw [← sub_eq_zero]
    refine (g.nondegenerate x).1 _ fun z ↦ ?_
    change g x (g.ricciOp cov x a - c • a) z = 0
    rw [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, g.apply_ricciOp_apply, hRic]; ring
  have heq := curvatureTensor_eq_of_isLocallyConformallyFlat g hcf hn x u v w
  dsimp only at heq; rw [heq, hRic v w, hRic u w, hQ u, hQ v, hScal]
  match_scalars <;> field_simp <;> ring

/-- At an Einstein point `Ric_x = c • g_x` of a locally conformally flat pseudo-Riemannian manifold
of dimension `n ≥ 3`, every non-degenerate tangent 2-plane `(u, v)` has sectional curvature
`R(x) / (n (n - 1))`. -/
theorem sectionalCurvature_eq_of_isLocallyConformallyFlat_of_ricciTensor_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E) {x : M} {c : ℝ}
    (hRic : ∀ a b : TangentSpace I x, g.leviCivitaConnection.ricciTensor x a b = c * g x a b)
    {u v : TangentSpace I x} (hnd : g.IsNonDegeneratePlane x u v) :
    g.sectionalCurvature g.leviCivitaConnection x u v =
      g.scalarCurvature g.leviCivitaConnection x /
        ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1)) :=
  g.sectionalCurvature_eq_of_curvatureTensor g.leviCivitaConnection x _
    (fun w a b ↦ curvatureTensor_eq_of_isLocallyConformallyFlat_of_ricciTensor_eq g hcf hn hRic
      w a b) hnd

end ConformallyFlatIdentities

/-! ### 2. Preliminary Generalized Ricci Recurrence `(GR)_n` Identities -/

section GeneralizedRicciRecurrentIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}

/-- **Differential of scalar curvature under the generalized Ricci recurrence equation**:
if `∇_u Ric = A(u) Ric + B(u) g`, taking the metric trace yields `dR(u) = R A(u) + n B(u)`. -/
theorem mvfderiv_scalarCurvature_eq_of_isGeneralizedRicciRecurrentEq
    (hgr : IsGeneralizedRicciRecurrentEq g A B) (x : M) (u : TangentSpace I x) :
    mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x u =
      g.scalarCurvature g.leviCivitaConnection x * A x u +
        (Module.finrank ℝ E : ℝ) * B x u := by
  have hgr' := (isGeneralizedRicciRecurrentEq_iff g A B).mp hgr
  let β : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun v w ↦ g.leviCivitaConnection.derivRicciTensor x v w u)
      (fun v₁ v₂ w ↦ by simp) (fun c v w ↦ by simp)
      (fun v w₁ w₂ ↦ by simp) (fun c v w ↦ by simp)
  have hβ : β = A x u • g.leviCivitaConnection.ricciTensor x + B x u • (g x).toBilinForm := by
    ext v w
    exact hgr' x u v w
  rw [← metricTrace_derivRicciTensor_eq_mvfderiv_scalarCurvature g x u]
  change (g x).toBilinForm.metricTrace (g.nondegenerate x) β = _
  rw [hβ, LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul, ← ContMDiffNondegenerateMetric.scalarCurvature_def,
    LinearMap.BilinForm.metricTrace_self, TauCeti.finrank_tangentSpace]
  ring

/-- **Divergence contraction of the generalized Ricci recurrence equation**:
if `∇_u Ric = A(u) Ric + B(u) g`, applying the twice-contracted second Bianchi identity gives
`(1 / 2) dR(v) = Ric(A♯, v) + B(v)`. -/
theorem half_mvfderiv_scalarCurvature_eq_of_isGeneralizedRicciRecurrentEq
    (hgr : IsGeneralizedRicciRecurrentEq g A B) (x : M) (v : TangentSpace I x) :
    (1 / 2 : ℝ) * mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x v =
      g.leviCivitaConnection.ricciTensor x (g.sharp x (A x)) v + B x v := by
  have hgr' := (isGeneralizedRicciRecurrentEq_iff g A B).mp hgr
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  let d' := (g x).toBilinForm.dualBasis (g.nondegenerate x) d
  have hbianchi := two_mul_sum_dualBasis_derivRicciTensor_eq_mvfderiv_scalarCurvature g x b v
  change 2 * ∑ i, g.leviCivitaConnection.derivRicciTensor x (b i) v (d i) =
    mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x v at hbianchi
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      g.leviCivitaConnection.derivRicciTensor x (b i) v (d i) =
        A x (d i) * g.leviCivitaConnection.ricciTensor x (b i) v + B x (d i) * g x (b i) v :=
    hgr' x (d i) (b i) v
  have hexpA : g.sharp x (A x) = ∑ i, A x (d i) • b i := by
    have hd' (i : Fin (Module.finrank ℝ (TangentSpace I x))) : d' i = b i := by
      simp only [d', d, LinearMap.BilinForm.dualBasis_dualBasis (g.nondegenerate x) (g.symm x) b]
    conv_lhs => rw [← d'.sum_repr (g.sharp x (A x))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, ContinuousLinearMap.toBilinForm_apply,
      g.apply_sharp_apply, hd' i]
    rfl
  have hexpv : v = ∑ i, g x (b i) v • d i := by
    conv_lhs => rw [← d.sum_repr v]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, ContinuousLinearMap.toBilinForm_apply,
      g.apply_comm x (b i) v]
  have hsumA : ∑ i, A x (d i) * g.leviCivitaConnection.ricciTensor x (b i) v =
      g.leviCivitaConnection.ricciTensor x (g.sharp x (A x)) v := by
    conv_rhs => rw [hexpA]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hsumB : ∑ i, B x (d i) * g x (b i) v = B x v := by
    conv_rhs => rw [hexpv]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hsum : ∑ i, g.leviCivitaConnection.derivRicciTensor x (b i) v (d i) =
      g.leviCivitaConnection.ricciTensor x (g.sharp x (A x)) v + B x v := by
    simp only [hterm, Finset.sum_add_distrib, hsumA, hsumB]
  rw [hsum] at hbianchi
  linarith

/-- **Elimination of `dR` between the two Bianchi contractions of `(GR)_n`**:
`2 Ric(A♯, v) = R A(v) + (n - 2) B(v)`. -/
theorem two_mul_ricciTensor_sharp_eq_of_isGeneralizedRicciRecurrentEq
    (hgr : IsGeneralizedRicciRecurrentEq g A B) (x : M) (v : TangentSpace I x) :
    2 * g.leviCivitaConnection.ricciTensor x (g.sharp x (A x)) v =
      g.scalarCurvature g.leviCivitaConnection x * A x v +
        ((Module.finrank ℝ E : ℝ) - 2) * B x v := by
  have h6 := mvfderiv_scalarCurvature_eq_of_isGeneralizedRicciRecurrentEq hgr x v
  have h7 := half_mvfderiv_scalarCurvature_eq_of_isGeneralizedRicciRecurrentEq hgr x v
  linarith

/-- In dimension `n ≥ 3`, under the generalized Ricci recurrence equation `∇ Ric = A ⊗ Ric + B ⊗ g`,
if `A` vanishes at `x` then `B` also vanishes at `x`. -/
theorem eq_zero_of_apply_eq_zero_of_isGeneralizedRicciRecurrentEq
    (hn : 3 ≤ Module.finrank ℝ E) (hgr : IsGeneralizedRicciRecurrentEq g A B)
    {x : M} (hAx : A x = 0) : B x = 0 := by
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hn2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by linarith
  have hsharp0 : g.sharp x (A x) = 0 :=
    (g.nondegenerate x).1 _ fun w ↦ by
      rw [ContinuousLinearMap.toBilinForm_apply, g.apply_sharp_apply, hAx]; simp
  ext v
  have h8 := two_mul_ricciTensor_sharp_eq_of_isGeneralizedRicciRecurrentEq hgr x v
  rw [hsharp0, hAx] at h8
  simp at h8
  exact h8.resolve_left hn2

/-- **Antisymmetrized Ricci recurrence identity on a locally conformally flat `(GR)_n` manifold**
of dimension `n ≥ 3`:
`2(n - 1)(A(u) Ric(v, w) - A(v) Ric(u, w)) =
  R A(u) g(v, w) - R A(v) g(u, w) - (n - 2) B(u) g(v, w) + (n - 2) B(v) g(u, w)`. -/
theorem oneForm_ricciTensor_sub_eq_of_isLocallyConformallyFlat
    (hcf : IsLocallyConformallyFlat g) (hn : 3 ≤ Module.finrank ℝ E)
    (hgr : IsGeneralizedRicciRecurrentEq g A B) (x : M) (u v w : TangentSpace I x) :
    2 * ((Module.finrank ℝ E : ℝ) - 1) *
        (A x u * g.leviCivitaConnection.ricciTensor x v w -
          A x v * g.leviCivitaConnection.ricciTensor x u w) =
      g.scalarCurvature g.leviCivitaConnection x * A x u * g x v w -
        g.scalarCurvature g.leviCivitaConnection x * A x v * g x u w -
        ((Module.finrank ℝ E : ℝ) - 2) * B x u * g x v w +
        ((Module.finrank ℝ E : ℝ) - 2) * B x v * g x u w := by
  have hgr' := (isGeneralizedRicciRecurrentEq_iff g A B).mp hgr
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by linarith
  have h3 := derivRicciTensor_sub_eq_of_isLocallyConformallyFlat g hcf hn x u v w
  dsimp only at h3
  rw [hgr' x u v w, hgr' x v u w,
    mvfderiv_scalarCurvature_eq_of_isGeneralizedRicciRecurrentEq hgr x u,
    mvfderiv_scalarCurvature_eq_of_isGeneralizedRicciRecurrentEq hgr x v] at h3
  field_simp at h3
  linarith

end GeneralizedRicciRecurrentIdentities

/-! ### 3. Non-Flat Indefinite Locally Conformally Flat Witness on Minkowski 3-Space -/

section NonFlatMinkowskiWitness

private theorem isLeviCivitaConnection_minkowskiMetric3_model :
    minkowskiMetric3.IsLeviCivitaConnection
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))) :=
  ⟨ContMDiffNondegenerateMetric.isMetricCompatible_iff_derivBilinearTensor_eq_zero.mpr
      ((isParallelBilin_iff_derivBilinearTensor_eq_zero _ minkowskiMetric3).mp
        minkowskiMetric3_parallelBilin_witnesses.1),
    torsion_leviCivitaConnection_eq_zero _⟩

/-- Smooth non-constant positive conformal factor `x ↦ exp(2 x₀)` on `EuclideanSpace ℝ (Fin 3)`,
producing a non-flat locally conformally flat Lorentzian metric of signature `(2, 1)`. -/
theorem exists_isLocallyConformallyFlat_indefinite_nonflat_fin3 :
    ∃ g : ContMDiffNondegenerateMetric
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := EuclideanSpace ℝ (Fin 3)),
      IsLocallyConformallyFlat g ∧
      (∀ x, g.signature x = (2, 1)) ∧
      ∃ x, g.leviCivitaConnection.curvatureTensor x ≠ 0 := by
  let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ EuclideanSpace.proj 0 x
  have hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞ φ :=
    ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
      (n := ∞)).contMDiff
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ Real.exp (2 * φ x)
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞ f :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hφ)
  have hf_pos (x : EuclideanSpace ℝ (Fin 3)) : 0 < f x := Real.exp_pos _
  let g := rescale minkowskiMetric3 f hf hf_pos
  have hLC0 := isLeviCivitaConnection_minkowskiMetric3_model
  have hflat0 : ∀ x, minkowskiMetric3.leviCivitaConnection.curvatureTensor x = 0 := fun x ↦
    (CovariantDerivative.curvatureTensor_congr
      (cov := minkowskiMetric3.leviCivitaConnection)
      (fun σ hσ y ↦ ContinuousLinearMap.ext fun v ↦
        minkowskiMetric3.isLeviCivitaConnection_leviCivitaConnection.uniqueness hLC0
          (hσ.mdifferentiable (by simp) y) v) x).trans
      (curvatureTensor_leviCivitaConnection_model_space x)
  have hcf : IsLocallyConformallyFlat g :=
    (isLocallyConformallyFlat_of_curvatureTensor_eq_zero minkowskiMetric3 hflat0).rescale hf hf_pos
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ
  let constTan (c : EuclideanSpace ℝ (Fin 3)) (z : EuclideanSpace ℝ (Fin 3)) :
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) z :=
    (NormedSpace.fromTangentSpace z).symm c
  have hsig : ∀ x, g.signature x = (2, 1) := by
    intro x; rw [signature_rescale]
    let B := (minkowskiMetric3 x).toBilinForm
    let tx (i : Fin 3) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x := constTan (e i) x
    have hB (i j : Fin 3) : B (tx i) (tx j) = minkowskiBilin3CLM (e i) (e j) :=
      minkowskiMetric3_apply x (tx i) (tx j)
    have hpos : 2 ≤ _root_.sigPos B.toQuadraticMap := by
      let b2 : Fin 2 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x := ![tx 0, tx 1]
      have horth : B.iIsOrtho b2 := LinearMap.BilinForm.iIsOrtho_def.mpr
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [b2, e]
      simpa using LinearMap.BilinForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho B
        horth fun i ↦ by fin_cases i <;> simp [b2, hB, e]
    have hneg : 1 ≤ _root_.sigNeg B.toQuadraticMap := by
      let b1 : Fin 1 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x := ![tx 2]
      have horth : B.iIsOrtho b1 := LinearMap.BilinForm.iIsOrtho_def.mpr
        fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij
      simpa using LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho B
        horth fun i ↦ by fin_cases i; simp [b1, hB, e]
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate B.toQuadraticMap
      ((minkowskiMetric3.nondegenerate x).toQuadraticMap
        (LinearMap.BilinForm.isSymm_iff_flip.mp (minkowskiMetric3.symm x)))
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace, Fintype.card_fin] at hsum
    have hpos_eq : _root_.sigPos B.toQuadraticMap = 2 := by omega
    have hneg_eq : _root_.sigNeg B.toQuadraticMap = 1 := by omega
    ext
    · rw [ContMDiffNondegenerateMetric.signature_fst]; exact hpos_eq
    · rw [ContMDiffNondegenerateMetric.signature_snd]; exact hneg_eq
  let x0 : EuclideanSpace ℝ (Fin 3) := 0
  refine ⟨g, hcf, hsig, x0, fun hcurv0 ↦ ?_⟩
  have hcov0 : ∀ (c : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)),
      minkowskiMetric3.leviCivitaConnection (constTan c) y = 0 := by
    intro c y; ext v
    have hs : MDiffAt (T% (constTan c)) y :=
      ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mdifferentiableAt (by simp)
    exact (minkowskiMetric3.isLeviCivitaConnection_leviCivitaConnection.uniqueness hLC0 hs v).trans
      (by rw [show constTan c = fun _ ↦ c from rfl, leviCivitaConnection_const_model_space c y])
  have hdφ (y : EuclideanSpace ℝ (Fin 3)) (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ y u =
        EuclideanSpace.proj (0 : Fin 3) (NormedSpace.fromTangentSpace y u) := by
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).fderiv]
    rfl
  have hgrad : metricGrad minkowskiMetric3 φ = constTan (e 0) := by
    funext y; refine minkowskiMetric3.injective_apply_mdifferentiableAt_vectorField y ?_
    ext Z _; dsimp only
    rw [apply_metricGrad_left, hdφ, minkowskiMetric3_apply y (constTan (e 0) y) (Z y)]
    change EuclideanSpace.proj (0 : Fin 3) (NormedSpace.fromTangentSpace y (Z y)) =
      minkowskiBilin3CLM (e 0) (NormedSpace.fromTangentSpace y (Z y))
    simp [e, EuclideanSpace.proj]
  let t (i : Fin 3) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x0 := constTan (e i) x0
  have ht (i : Fin 3) : NormedSpace.fromTangentSpace x0 (t i) = e i := rfl
  have hHess0 (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x0) :
      metricHessian minkowskiMetric3 φ x0 u v = 0 := by
    rw [metricHessian_def, hgrad, hcov0 (e 0) x0]; simp
  have hnorm0 : metricGradNormSq minkowskiMetric3 φ x0 = 1 := by
    rw [metricGradNormSq_def, hgrad, show constTan (e 0) x0 = t 0 from rfl, hdφ x0 (t 0), ht 0]
    simp [e, EuclideanSpace.proj]
  have hval := curvatureTensor_rescale minkowskiMetric3 hf hf_pos (fun _ ↦ rfl) x0 (t 1) (t 2) (t 2)
  rw [hcurv0, hflat0 x0] at hval
  simp only [LinearMap.zero_apply] at hval
  rw [hgrad, hcov0 (e 0) x0, hHess0, hHess0, hnorm0, show constTan (e 0) x0 = t 0 from rfl] at hval
  have hpair := congrArg (fun w ↦ minkowskiMetric3 x0 w (t 1)) hval
  have hd1 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ x0 (t 1) = 0 := by
    rw [hdφ x0 (t 1), ht 1]; simp [e, EuclideanSpace.proj]
  have hd2 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ x0 (t 2) = 0 := by
    rw [hdφ x0 (t 2), ht 2]; simp [e, EuclideanSpace.proj]
  have hg (i j : Fin 3) : minkowskiMetric3 x0 (t i) (t j) = minkowskiBilin3CLM (e i) (e j) :=
    minkowskiMetric3_apply x0 (t i) (t j)
  simp only [zero_apply, map_zero, map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply,
    smul_eq_mul, hd1, hd2, hg] at hpair
  simp [e] at hpair

end NonFlatMinkowskiWitness

end Papers.arxiv_2107_05389
