module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Whongius, "Geometric Hamiltonian
   matrix on the analogy between geodesic equation and Schr\"{o}dinger equation",
   arXiv:2107.07288 (v1), https://arxiv.org/abs/2107.07288. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2107_07288.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Dual
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual

/-!
# Sound Geospin Formalism, Trace Formula, Geodesic ODE, and Spectrum

Formalizes every sound mathematical result in `arXiv:2107.07288v1` (`main.tex`):
- Symmetry `W_{kj} = W_{jk}` of lowered geospin variables (L147).
- Diagonal/off-diagonal matrix decompositions `W = W^(r) + W^(a)` and
  `\hat{H} = -i \hbar W^(r) - i \hbar W^(a)` (L198-218).
- Theorem 1.1 (`\label{t1}`, L95-99): `H = \mathrm{tr}\,\hat{H} = -i \hbar w^{(r)}`.
- Contracted Christoffel / volume-density formula (L100-104, L128-129):
  `w^{(r)} = ∑ k, (∂_k \ln \sqrt{\det G}) v^k` on the chart frame domain.
- Both covariant derivative identities in `\label{eq4}` (L148-150):
  `\nabla_k v^j = ∂_k v^j + W_k^j` and `\nabla_k v_j = ∂_k v_j - W_{kj}`.
- Geodesic ODE rewrites `\label{a1}` / `dv/dt = -W v` and `\label{a2}` /
  `i \hbar dv/dt - \hat{H} v = 0` (L66-68, L79-80, L152-159).
- Eigenvalue correspondence between `W X = (\lambda^{(s)} + i \lambda^{(im)}) X` and
  `\hat{H} X = (\hbar \lambda^{(im)} - i \hbar \lambda^{(s)}) X` (L184-194).
- Exact `1`-dimensional specialization where `W_0^0 = w^{(r)}`, `w^{(r)}` is the unique eigenvalue
  of `W`, `-i \hbar w^{(r)}` is the unique eigenvalue of `\hat{H}`, and the geodesic ODE reduces to
  `dv^0/dt + w^{(r)} v^0 = 0` (L109-115, L179-182, L195-197).

## Main declarations

* `Papers.arxiv_2107_07288.geospinLower_symm`
* `Papers.arxiv_2107_07288.geospinMatrix_eq_diag_add_offDiag`
* `Papers.arxiv_2107_07288.geomHamiltonianMatrix_eq_diag_add_offDiag`
* `Papers.arxiv_2107_07288.geomHamiltonianFunction_eq`
* `Papers.arxiv_2107_07288.sum_christoffelSymbol_eq_mvfderiv_log_chartVolumeDensity`
* `Papers.arxiv_2107_07288.geospinFunction_eq_mvfderiv_log_chartVolumeDensity`
* `Papers.arxiv_2107_07288.covariantDerivative_localFrame_eq_geospinVar`
* `Papers.arxiv_2107_07288.covariantDerivative_covector_localFrame_eq_geospinLower`
* `Papers.arxiv_2107_07288.inner_covariantDerivative_localFrame_eq_geospinLower`
* `Papers.arxiv_2107_07288.isGeodesicCurveOn_iff_geospinMatrix`
* `Papers.arxiv_2107_07288.isGeodesicCurveOn_iff_geomHamiltonianMatrix`
* `Papers.arxiv_2107_07288.geomHamiltonian_hasEigenvector_of_geospin`
* `Papers.arxiv_2107_07288.geomHamiltonian_hasEigenvector_iff`
* `Papers.arxiv_2107_07288.dim_one_geospinMatrix_eq_geospinFunction`
* `Papers.arxiv_2107_07288.dim_one_geospinMatrix_hasEigenvalue_iff`
* `Papers.arxiv_2107_07288.dim_one_geomHamiltonian_hasEigenvalue_iff`
* `Papers.arxiv_2107_07288.isGeodesicCurveOn_dim_one_iff_geospinFunction`
* `Papers.arxiv_2107_07288.isGeodesicCurveOn_dim_one_iff_geomHamiltonian`

## Source correspondence

* `main.tex` (`arXiv:2107.07288v1`).

## Formalization notes

Corollary 1.1 (`\label{c1}`, L105-108, L223-239) and the multi-dimensional reduced geodesic
equation / diagonal equality `W_i^i = w^(r)` (L109-115, L179-182) are formally refuted in
`Papers/arxiv_2107_07288/Refutations.lean` and discussed in `Papers/arxiv_2107_07288/README.md`
(`## Refuted Key Results` and `## Formalization Notes`).
-/

public noncomputable section

namespace Papers.arxiv_2107_07288

open Bundle CovariantDerivative Manifold Module Riemannian.Tensor Set TauCeti TauCeti.Manifold
open scoped Manifold Matrix

section GeospinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Symmetry `W_{kj} = W_{jk}` of the lowered geospin variable on `(extChartAt I α).source`,
following from torsion-freeness of the Levi-Civita connection (`Γ^l_{kj} = Γ^l_{jk}`). -/
theorem geospinLower_symm (α : M) {x : M} (hx : x ∈ (extChartAt I α).source)
    (v : Fin (Module.finrank ℝ E) → ℝ) (k j : Fin (Module.finrank ℝ E)) :
    geospinLower (I := I) α x v k j = geospinLower (I := I) α x v j k := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have ht : (leviCivitaConnection I M).IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 (isLeviCivitaConnection_leviCivitaConnection I).torsion
  simp only [geospinLower_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [christoffelSymbol_comm ht (Module.finBasis ℝ E) α hx k j l]

/-- Decomposition `W = W^(r) + W^(a)` of the geospin matrix into diagonal and off-diagonal
parts. -/
theorem geospinMatrix_eq_diag_add_offDiag (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ) :
    geospinMatrix (I := I) α x v =
      geospinDiag (I := I) α x v + geospinOffDiag (I := I) α x v := by
  ext i j
  simp only [Matrix.add_apply, geospinMatrix_apply, geospinDiag_apply, geospinOffDiag_apply]
  split_ifs with h
  · subst h; ring
  · ring

/-- Decomposition `\hat{H} = -i \hbar W^(r) - i \hbar W^(a)` of the geometric Hamiltonian matrix
into diagonal and off-diagonal parts. -/
theorem geomHamiltonianMatrix_eq_diag_add_offDiag (ħ : ℝ) (α x : M)
    (v : Fin (Module.finrank ℝ E) → ℝ) :
    geomHamiltonianMatrix (I := I) ħ α x v =
      geomHamiltonianDiag (I := I) ħ α x v +
        (-(Complex.I * (ħ : ℂ))) • (geospinOffDiag (I := I) α x v).map Complex.ofReal := by
  rw [geomHamiltonianMatrix_def, geomHamiltonianDiag_def, geospinMatrix_eq_diag_add_offDiag]
  have hmap : (geospinDiag (I := I) α x v + geospinOffDiag (I := I) α x v).map Complex.ofReal =
      (geospinDiag (I := I) α x v).map Complex.ofReal +
        (geospinOffDiag (I := I) α x v).map Complex.ofReal := by
    ext i j; simp
  rw [hmap, smul_add]

/-- The geometric Hamiltonian function `H = \mathrm{tr}\,\hat{H}` equals `-i \hbar w^{(r)}`,
where `w^{(r)} = \mathrm{tr}\,W` is the geospin function. -/
theorem geomHamiltonianFunction_eq (ħ : ℝ) (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ) :
    geomHamiltonianFunction (I := I) ħ α x v =
      -(Complex.I * (ħ : ℂ)) * (geospinFunction (I := I) α x v : ℂ) := by
  rw [geomHamiltonianFunction_def, geomHamiltonianMatrix_def, Matrix.trace_smul, smul_eq_mul,
    geospinFunction_def]
  congr 1
  simp [Matrix.trace]

/-- Contracted Christoffel / volume-density identity on the tangent trivialization base set:
`\Gamma^j_{j k} = d(\ln \circ \mathrm{chartVolumeDensity}\,α)_x(e_k)`. -/
theorem sum_christoffelSymbol_eq_mvfderiv_log_chartVolumeDensity (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (k : Fin (Module.finrank ℝ E)) :
    ∑ j, christoffelSymbol I (Module.finBasis ℝ E) (trivializationAt E (TangentSpace I) α)
        (leviCivitaConnection I M) j k j x =
      mvfderiv I (fun z ↦ Real.log (chartVolumeDensity (I := I) α z)) x
        (chartLocalFrame (I := I) α k x) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have hρ_pos : chartVolumeDensity (I := I) α x ≠ 0 :=
    (chartVolumeDensity_pos (I := I) α hx).ne'
  have hρ_diff : MDifferentiableAt I 𝓘(ℝ) (chartVolumeDensity (I := I) α) x :=
    ((contMDiffOn_chartVolumeDensity (n := 1) α).contMDiffAt
      ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hx)).mdifferentiableAt
      one_ne_zero
  have hcomp := mvfderiv_comp_apply_of_differentiableAt (φ := Real.log)
    (g := chartVolumeDensity (I := I) α) (Real.differentiableAt_log hρ_pos) hρ_diff
    (chartLocalFrame (I := I) α k x)
  have hfunc : (Real.log ∘ chartVolumeDensity (I := I) α) =
      fun z ↦ Real.log (chartVolumeDensity (I := I) α z) := rfl
  rw [← hfunc, hcomp, fderiv_eq_smul_deriv, Real.deriv_log, smul_eq_mul,
    mvfderiv_chartVolumeDensity_chartLocalFrame α hx k]
  field_simp [hρ_pos]

/-- Coordinate volume-density formula for the geospin function on the tangent trivialization
base set: `w^{(r)} = ∑ k, (d(\ln \circ \mathrm{chartVolumeDensity}\,α)_x(e_k)) v^k`. -/
theorem geospinFunction_eq_mvfderiv_log_chartVolumeDensity (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (v : Fin (Module.finrank ℝ E) → ℝ) :
    geospinFunction (I := I) α x v =
      ∑ k, mvfderiv I (fun z ↦ Real.log (chartVolumeDensity (I := I) α z)) x
        (chartLocalFrame (I := I) α k x) * v k := by
  simp only [geospinFunction_eq_sum, geospinVar_def,
    ← sum_christoffelSymbol_eq_mvfderiv_log_chartVolumeDensity α hx, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Contravariant component formula for the covariant derivative of a vector field in the chart
local frame via the `(1,1)` geospin variables: `\nabla_k v^j = ∂_k v^j + W_k^j`. -/
theorem covariantDerivative_localFrame_eq_geospinVar (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    {X : Π y : M, TangentSpace I y} (hX : MDiffAt (T% X) x)
    (i : Fin (Module.finrank ℝ E)) :
    leviCivitaConnection I M X x (chartLocalFrame (I := I) α i x) =
      ∑ j, (mvfderiv I ((LinearMap.piApply ((trivializationAt E (TangentSpace I) α).localFrameCoeff
          I (Module.finBasis ℝ E) j)) X) x (chartLocalFrame (I := I) α i x) +
        geospinVar (I := I) α x
          (fun k ↦ (trivializationAt E (TangentSpace I) α).localFrameCoeff I
            (Module.finBasis ℝ E) k x (X x)) i j) •
        chartLocalFrame (I := I) α j x := by
  have h := covariantDerivative_apply_localFrame_eq_sum (I := I) (Module.finBasis ℝ E)
    ((leviCivitaConnection I M).isCovariantDerivativeOn
      (s := (trivializationAt E (TangentSpace I) α).baseSet))
    hx hX i
  simp only [← chartLocalFrame_def] at h
  refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  congr 2
  rw [geospinVar_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Covector-component formula for the covariant derivative of the metric-dual `1`-form of a
vector field in the chart local frame via the `(0,2)` lowered geospin variables:
`\nabla_k v_j = ∂_k v_j - W_{kj}`. -/
theorem covariantDerivative_covector_localFrame_eq_geospinLower (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    {X : Π y : M, TangentSpace I y} (hX : MDiffAt (T% X) x)
    (k j : Fin (Module.finrank ℝ E)) :
    ((leviCivitaConnection I M).hom (CovariantDerivative.trivial (I := I) ℝ)
        (fun y ↦ innerSL ℝ (X y)) x (chartLocalFrame (I := I) α k x))
        (chartLocalFrame (I := I) α j x) =
      mvfderiv I (fun y ↦ inner ℝ (X y) (chartLocalFrame (I := I) α j y)) x
        (chartLocalFrame (I := I) α k x) -
      geospinLower (I := I) α x
        (fun l ↦ (trivializationAt E (TangentSpace I) α).localFrameCoeff I
          (Module.finBasis ℝ E) l x (X x)) k j := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  let e := trivializationAt E (TangentSpace I) α
  have hXdual : MDiffAt
      (fun y ↦ Bundle.TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (innerSL ℝ (X y))) x :=
    MDifferentiableAt.innerSL_bundle (I := I) (F := E) (V := fun z ↦ TangentSpace I z) hX
  have hej : MDiffAt (T% (chartLocalFrame (I := I) α j)) x :=
    ((contMDiffOn_chartLocalFrame (I := I) (n := 1) α j).contMDiffAt
      (e.open_baseSet.mem_nhds hx)).mdifferentiableAt one_ne_zero
  rw [CovariantDerivative.hom_apply _ _ hXdual hej, CovariantDerivative.trivial_apply]
  simp only [innerSL_apply_apply]
  congr 1
  have hnabla : leviCivitaConnection I M (chartLocalFrame (I := I) α j) x
      (chartLocalFrame (I := I) α k x) =
      ∑ m, christoffelSymbol I (Module.finBasis ℝ E) e (leviCivitaConnection I M) k j m x •
        chartLocalFrame (I := I) α m x := by
    simpa only [chartLocalFrame_def] using
      covariantDerivative_localFrame_eq_sum_christoffelSymbol (I := I) (Module.finBasis ℝ E)
        (cov := leviCivitaConnection I M) k j
  have hXexp : X x = ∑ l, e.localFrameCoeff I (Module.finBasis ℝ E) l x (X x) •
      chartLocalFrame (I := I) α l x := by
    simpa only [chartLocalFrame_def] using
      (e.eq_sum_localFrameCoeff_smul (I := I) (b := Module.finBasis ℝ E) (s := X) hx)
  rw [hnabla, inner_sum, geospinLower_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [real_inner_smul_right]
  congr 1
  calc inner ℝ (X x) (chartLocalFrame (I := I) α m x)
      = inner ℝ (chartLocalFrame (I := I) α m x) (X x) := real_inner_comm _ _
    _ = (innerSL ℝ (chartLocalFrame (I := I) α m x)) (X x) := rfl
    _ = (innerSL ℝ (chartLocalFrame (I := I) α m x))
          (∑ l, e.localFrameCoeff I (Module.finBasis ℝ E) l x (X x) •
            chartLocalFrame (I := I) α l x) := by rw [← hXexp]
    _ = ∑ l, e.localFrameCoeff I (Module.finBasis ℝ E) l x (X x) *
          chartGramMatrix (I := I) α x m l := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [map_smul, smul_eq_mul, innerSL_apply_apply, chartGramMatrix_apply]
    _ = ∑ l, chartGramMatrix (I := I) α x m l *
          e.localFrameCoeff I (Module.finBasis ℝ E) l x (X x) := by
          refine Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- Lowered inner-product form of the covariant derivative identity in the chart local frame:
`⟪\nabla_{e_k} X, e_j⟫ = ∂_k ⟪X, e_j⟫ - W_{kj}`. -/
theorem inner_covariantDerivative_localFrame_eq_geospinLower (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    {X : Π y : M, TangentSpace I y} (hX : MDiffAt (T% X) x)
    (k j : Fin (Module.finrank ℝ E)) :
    inner ℝ (leviCivitaConnection I M X x (chartLocalFrame (I := I) α k x))
        (chartLocalFrame (I := I) α j x) =
      mvfderiv I (fun y ↦ inner ℝ (X y) (chartLocalFrame (I := I) α j y)) x
        (chartLocalFrame (I := I) α k x) -
      geospinLower (I := I) α x
        (fun l ↦ (trivializationAt E (TangentSpace I) α).localFrameCoeff I
          (Module.finBasis ℝ E) l x (X x)) k j := by
  have hm := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).hom_trivial_innerSL
    hX (chartLocalFrame (I := I) α k x)
  have hdual : inner ℝ (leviCivitaConnection I M X x (chartLocalFrame (I := I) α k x))
      (chartLocalFrame (I := I) α j x) =
      ((leviCivitaConnection I M).hom (CovariantDerivative.trivial (I := I) ℝ)
        (fun y ↦ innerSL ℝ (X y)) x (chartLocalFrame (I := I) α k x))
        (chartLocalFrame (I := I) α j x) := by
    rw [hm, innerSL_apply_apply]
  rw [hdual]
  exact covariantDerivative_covector_localFrame_eq_geospinLower α hx hX k j

end GeospinAlgebra

section GeodesicEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Geodesic ODE in geospin matrix form: reading a `C²` curve `γ` in the extended chart
centred at `γ r` with coordinate velocity
`v r i = (Module.finBasis ℝ E).repr (derivWithin (extChartAt I (γ r) ∘ γ) s r) i`, the geodesic
equation on `s` holds if and only if `a_i(r) + (W(γ r, v r) *ᵥ v r)_i = 0` (`dv/dt = -W v`). -/
theorem isGeodesicCurveOn_iff_geospinMatrix {γ : ℝ → M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    IsGeodesicCurveOn I γ s ↔ ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s ∧ ∀ r ∈ s,
      let b := Module.finBasis ℝ E
      let u := derivWithin (extChartAt I (γ r) ∘ γ) s r
      let a := derivWithin (derivWithin (extChartAt I (γ r) ∘ γ) s) s r
      ∀ i : Fin (Module.finrank ℝ E),
        b.repr a i +
          (geospinMatrix (I := I) (γ r) (γ r) (b.repr u) *ᵥ b.repr u) i = 0 := by
  rw [isGeodesicCurveOn_iff_chart hs]
  refine and_congr_right fun _ ↦ forall₂_congr fun r _ ↦ ?_
  dsimp only
  let b := Module.finBasis ℝ E
  let e := trivializationAt E (TangentSpace I) (γ r)
  let hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := e.baseSet)
  have hmem : γ r ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ r)
  let u : E := derivWithin (extChartAt I (γ r) ∘ γ) s r
  have hchris_coord (j : Fin (Module.finrank ℝ E)) :
      b.repr (christoffelMap b hcov (γ r) u u) j =
        (geospinMatrix (I := I) (γ r) (γ r) (b.repr u) *ᵥ b.repr u) j := by
    have hu_exp : u = ∑ m, b.repr u m • b m := (b.sum_repr u).symm
    have hbilin : christoffelMap b hcov (γ r) u u =
        ∑ m, ∑ k, (b.repr u m * b.repr u k) • christoffelMap b hcov (γ r) (b k) (b m) := by
      conv_lhs => rw [hu_exp]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_smul, Finset.smul_sum]
    have hterm : ∀ m k, b.coord j (christoffelMap b hcov (γ r) (b k) (b m)) =
        christoffelSymbol I b e (leviCivitaConnection I M) m k j (γ r) := fun m k ↦
      coord_christoffelMap_apply_basis b hcov hmem m k j
    rw [← b.coord_apply, hbilin, map_sum]
    simp only [map_sum, map_smul, smul_eq_mul, hterm, Matrix.mulVec, dotProduct,
      geospinMatrix_apply, geospinVar_def, Finset.sum_mul, mul_assoc]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  constructor
  · intro h j
    have hj := congrArg (fun z : E ↦ b.repr z j) h
    rw [map_add, map_zero, Finsupp.coe_add, Finsupp.coe_zero, Pi.add_apply, Pi.zero_apply,
      hchris_coord j] at hj
    exact hj
  · intro h
    apply b.repr.injective
    ext j
    rw [map_add, map_zero, Finsupp.coe_add, Finsupp.coe_zero, Pi.add_apply, Pi.zero_apply,
      hchris_coord j]
    exact h j

/-- Scaled Schrödinger-analogy form of the geodesic ODE for nonzero `ħ`: `γ` is a geodesic on `s`
if and only if `i \hbar a_i(r) - (\hat{H}(\hbar, γ r, v r) v(r))_i = 0`. -/
theorem isGeodesicCurveOn_iff_geomHamiltonianMatrix {ħ : ℝ} (hħ : ħ ≠ 0) {γ : ℝ → M}
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    IsGeodesicCurveOn I γ s ↔ ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s ∧ ∀ r ∈ s,
      let b := Module.finBasis ℝ E
      let u := derivWithin (extChartAt I (γ r) ∘ γ) s r
      let a := derivWithin (derivWithin (extChartAt I (γ r) ∘ γ) s) s r
      ∀ i : Fin (Module.finrank ℝ E),
        Complex.I * (ħ : ℂ) * (b.repr a i : ℂ) -
          (geomHamiltonianMatrix (I := I) ħ (γ r) (γ r) (b.repr u) *ᵥ
            fun k ↦ (b.repr u k : ℂ)) i = 0 := by
  rw [isGeodesicCurveOn_iff_geospinMatrix hs]
  refine and_congr_right fun _ ↦ forall₂_congr fun r _ ↦ forall_congr' fun i ↦ ?_
  let b := Module.finBasis ℝ E
  let u := derivWithin (extChartAt I (γ r) ∘ γ) s r
  let a := derivWithin (derivWithin (extChartAt I (γ r) ∘ γ) s) s r
  have hiħ : Complex.I * (ħ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hħ)
  have hmul : (geomHamiltonianMatrix (I := I) ħ (γ r) (γ r) (b.repr u) *ᵥ
        fun k ↦ (b.repr u k : ℂ)) i =
      -(Complex.I * (ħ : ℂ)) *
        ((geospinMatrix (I := I) (γ r) (γ r) (b.repr u) *ᵥ b.repr u) i : ℂ) := by
    simp only [Matrix.mulVec, dotProduct, geomHamiltonianMatrix_apply, geospinMatrix_apply,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hmul, neg_mul, sub_neg_eq_add]
  change (b.repr a i + (geospinMatrix (γ r) (γ r) (b.repr u) *ᵥ b.repr u) i = 0) ↔
    Complex.I * (ħ : ℂ) * (b.repr a i : ℂ) +
      Complex.I * (ħ : ℂ) * ((geospinMatrix (γ r) (γ r) (b.repr u) *ᵥ b.repr u) i : ℂ) = 0
  rw [← mul_add, mul_eq_zero_iff_left hiħ, ← Complex.ofReal_add, Complex.ofReal_eq_zero]

end GeodesicEquation

section SpectrumAndDimOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Unconditional forward eigenvalue correspondence between the complexified geospin matrix `W`
and the geometric Hamiltonian matrix `\hat{H} = -i \hbar W`: if `X` is an eigenvector of `W` with
geometric frequency `\lambda = \lambda^{(s)} + i \lambda^{(im)}`, then `X` is an eigenvector of
`\hat{H}` with energy eigenvalue `\lambda^{(re)} = \hbar \lambda^{(im)} - i \hbar \lambda^{(s)}`. -/
theorem geomHamiltonian_hasEigenvector_of_geospin (ħ : ℝ) (α x : M)
    (v : Fin (Module.finrank ℝ E) → ℝ) (lamS lamIm : ℝ)
    {X : Fin (Module.finrank ℝ E) → ℂ}
    (hX : Module.End.HasEigenvector
      (((geospinMatrix (I := I) α x v).map Complex.ofReal).toLin')
      (geospinEigenFreq lamS lamIm) X) :
    Module.End.HasEigenvector
      ((geomHamiltonianMatrix (I := I) ħ α x v).toLin')
      (geomHamiltonianEigen ħ lamS lamIm) X := by
  have hlin : (geomHamiltonianMatrix (I := I) ħ α x v).toLin' =
      (-(Complex.I * (ħ : ℂ))) •
        ((geospinMatrix (I := I) α x v).map Complex.ofReal).toLin' := by
    rw [geomHamiltonianMatrix_def, map_smul]
  have heig : geomHamiltonianEigen ħ lamS lamIm =
      (-(Complex.I * (ħ : ℂ))) * geospinEigenFreq lamS lamIm := by
    rw [geomHamiltonianEigen_def, geospinEigenFreq_def]
    calc (ħ : ℂ) * (lamIm : ℂ) - Complex.I * (ħ : ℂ) * (lamS : ℂ)
        = -(Complex.I ^ 2) * (ħ : ℂ) * (lamIm : ℂ) - Complex.I * (ħ : ℂ) * (lamS : ℂ) := by
          rw [Complex.I_sq]; ring
      _ = -(Complex.I * (ħ : ℂ)) * ((lamS : ℂ) + Complex.I * (lamIm : ℂ)) := by ring
  simp only [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, hlin,
    LinearMap.smul_apply, heig, mul_smul] at hX ⊢
  exact ⟨by rw [hX.1], hX.2⟩

/-- Eigenvalue correspondence between the complexified geospin matrix `W` and the geometric
Hamiltonian matrix `\hat{H} = -i \hbar W`: for `ħ ≠ 0`, `X` is an eigenvector of `W` with
geometric frequency `\lambda = \lambda^{(s)} + i \lambda^{(im)}` if and only if `X` is an
eigenvector of `\hat{H}` with energy eigenvalue
`\lambda^{(re)} = \hbar \lambda^{(im)} - i \hbar \lambda^{(s)}`. -/
theorem geomHamiltonian_hasEigenvector_iff {ħ : ℝ} (hħ : ħ ≠ 0) (α x : M)
    (v : Fin (Module.finrank ℝ E) → ℝ) (lamS lamIm : ℝ)
    (X : Fin (Module.finrank ℝ E) → ℂ) :
    Module.End.HasEigenvector
        ((geomHamiltonianMatrix (I := I) ħ α x v).toLin')
        (geomHamiltonianEigen ħ lamS lamIm) X ↔
      Module.End.HasEigenvector
        (((geospinMatrix (I := I) α x v).map Complex.ofReal).toLin')
        (geospinEigenFreq lamS lamIm) X := by
  have hiħ : -(Complex.I * (ħ : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hħ))
  have hlin : (geomHamiltonianMatrix (I := I) ħ α x v).toLin' =
      (-(Complex.I * (ħ : ℂ))) •
        ((geospinMatrix (I := I) α x v).map Complex.ofReal).toLin' := by
    rw [geomHamiltonianMatrix_def, map_smul]
  have heig : geomHamiltonianEigen ħ lamS lamIm =
      (-(Complex.I * (ħ : ℂ))) * geospinEigenFreq lamS lamIm := by
    rw [geomHamiltonianEigen_def, geospinEigenFreq_def]
    calc (ħ : ℂ) * (lamIm : ℂ) - Complex.I * (ħ : ℂ) * (lamS : ℂ)
        = -(Complex.I ^ 2) * (ħ : ℂ) * (lamIm : ℂ) - Complex.I * (ħ : ℂ) * (lamS : ℂ) := by
          rw [Complex.I_sq]; ring
      _ = -(Complex.I * (ħ : ℂ)) * ((lamS : ℂ) + Complex.I * (lamIm : ℂ)) := by ring
  simp only [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, hlin,
    LinearMap.smul_apply, heig, mul_smul]
  refine and_congr_left fun _ ↦ ?_
  constructor <;> intro h
  · exact smul_right_injective (Fin (Module.finrank ℝ E) → ℂ) hiħ h
  · rw [h]

/-- Exact `1 × 1` diagonal identity: when `Module.finrank ℝ E = 1`, the single entry of the
geospin matrix `W` equals the geospin function `w^{(r)}`. -/
theorem dim_one_geospinMatrix_eq_geospinFunction (hdim : Module.finrank ℝ E = 1)
    (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ) (i j : Fin (Module.finrank ℝ E)) :
    geospinMatrix (I := I) α x v i j = geospinFunction (I := I) α x v := by
  have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
  have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
  subst hi hj
  have hsum : geospinFunction (I := I) α x v =
      ∑ k : Fin (Module.finrank ℝ E), geospinVar (I := I) α x v k k :=
    geospinFunction_eq_sum α x v
  rw [hsum]
  have hfin : (Finset.univ : Finset (Fin (Module.finrank ℝ E))) = {⟨0, by omega⟩} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by omega)
  rw [hfin, Finset.sum_singleton, geospinMatrix_apply]

/-- When `Module.finrank ℝ E = 1`, `μ` is an eigenvalue of the complexified geospin matrix `W`
if and only if `μ = w^{(r)}`. -/
theorem dim_one_geospinMatrix_hasEigenvalue_iff (hdim : Module.finrank ℝ E = 1)
    (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue
        (((geospinMatrix (I := I) α x v).map Complex.ofReal).toLin') μ ↔
      μ = (geospinFunction (I := I) α x v : ℂ) := by
  constructor
  · intro hμ
    obtain ⟨X, hX⟩ := hμ.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hX
    have hX_nz : ∃ i : Fin (Module.finrank ℝ E), X i ≠ 0 := by
      by_contra h
      push Not at h
      exact hX.2 (funext h)
    obtain ⟨i, hi⟩ := hX_nz
    have hentry := congrFun hX.1 i
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Pi.smul_apply, smul_eq_mul] at hentry
    have hfin : (Finset.univ : Finset (Fin (Module.finrank ℝ E))) = {i} := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (by omega)
    rw [hfin, Finset.sum_singleton,
      dim_one_geospinMatrix_eq_geospinFunction (I := I) hdim α x v i i] at hentry
    exact (mul_left_injective₀ hi hentry).symm
  · intro hμ
    subst hμ
    let e₀ : Fin (Module.finrank ℝ E) → ℂ := fun _ ↦ 1
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := e₀) ?_
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    refine ⟨?_, ?_⟩
    · ext i
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, e₀, mul_one,
        Pi.smul_apply, smul_eq_mul]
      have hfin : (Finset.univ : Finset (Fin (Module.finrank ℝ E))) = {i} := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (by omega)
      rw [hfin, Finset.sum_singleton,
        dim_one_geospinMatrix_eq_geospinFunction (I := I) hdim α x v i i]
    · intro h0
      have h1 := congrFun h0 ⟨0, by omega⟩
      simp [e₀] at h1

/-- When `Module.finrank ℝ E = 1`, `μ` is an eigenvalue of the geometric Hamiltonian matrix
`\hat{H}` if and only if `μ = -i \hbar w^{(r)}`. -/
theorem dim_one_geomHamiltonian_hasEigenvalue_iff (hdim : Module.finrank ℝ E = 1) (ħ : ℝ)
    (α x : M) (v : Fin (Module.finrank ℝ E) → ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue
        ((geomHamiltonianMatrix (I := I) ħ α x v).toLin') μ ↔
      μ = -(Complex.I * (ħ : ℂ)) * (geospinFunction (I := I) α x v : ℂ) := by
  constructor
  · intro hμ
    obtain ⟨X, hX⟩ := hμ.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hX
    have hX_nz : ∃ i : Fin (Module.finrank ℝ E), X i ≠ 0 := by
      by_contra h
      push Not at h
      exact hX.2 (funext h)
    obtain ⟨i, hi⟩ := hX_nz
    have hentry := congrFun hX.1 i
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, geomHamiltonianMatrix_apply,
      Pi.smul_apply, smul_eq_mul] at hentry
    have hfin : (Finset.univ : Finset (Fin (Module.finrank ℝ E))) = {i} := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (by omega)
    rw [hfin, Finset.sum_singleton] at hentry
    have hii := dim_one_geospinMatrix_eq_geospinFunction (I := I) hdim α x v i i
    rw [geospinMatrix_apply] at hii
    rw [hii] at hentry
    exact (mul_left_injective₀ hi hentry).symm
  · intro hμ
    subst hμ
    let e₀ : Fin (Module.finrank ℝ E) → ℂ := fun _ ↦ 1
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := e₀) ?_
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    refine ⟨?_, ?_⟩
    · ext i
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, geomHamiltonianMatrix_apply,
        e₀, mul_one, Pi.smul_apply, smul_eq_mul]
      have hfin : (Finset.univ : Finset (Fin (Module.finrank ℝ E))) = {i} := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (by omega)
      rw [hfin, Finset.sum_singleton]
      have hii := dim_one_geospinMatrix_eq_geospinFunction (I := I) hdim α x v i i
      rw [geospinMatrix_apply] at hii
      rw [hii]
    · intro h0
      have h1 := congrFun h0 ⟨0, by omega⟩
      simp [e₀] at h1

/-- On a `1`-dimensional Riemannian manifold (`Module.finrank ℝ E = 1`), the geodesic equation
reduces faithfully to `a_i + w^{(r)} v^i = 0`. -/
theorem isGeodesicCurveOn_dim_one_iff_geospinFunction (hdim : Module.finrank ℝ E = 1)
    {γ : ℝ → M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    IsGeodesicCurveOn I γ s ↔ ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s ∧ ∀ r ∈ s,
      let b := Module.finBasis ℝ E
      let u := derivWithin (extChartAt I (γ r) ∘ γ) s r
      let a := derivWithin (derivWithin (extChartAt I (γ r) ∘ γ) s) s r
      ∀ i : Fin (Module.finrank ℝ E),
        b.repr a i + geospinFunction (I := I) (γ r) (γ r) (b.repr u) * b.repr u i = 0 := by
  rw [isGeodesicCurveOn_iff_geospinMatrix hs]
  refine and_congr_right fun _ ↦ forall₂_congr fun r _ ↦ forall_congr' fun i ↦ ?_
  let b := Module.finBasis ℝ E
  let u := derivWithin (extChartAt I (γ r) ∘ γ) s r
  have hfin : (Finset.univ : Finset (Fin (Module.finrank ℝ E))) = {i} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by omega)
  have hmul : (geospinMatrix (I := I) (γ r) (γ r) (b.repr u) *ᵥ b.repr u) i =
      geospinFunction (I := I) (γ r) (γ r) (b.repr u) * b.repr u i := by
    simp only [Matrix.mulVec, dotProduct, hfin, Finset.sum_singleton]
    rw [dim_one_geospinMatrix_eq_geospinFunction (I := I) hdim (γ r) (γ r) (b.repr u) i i]
  rw [hmul]

/-- Scaled `1`-dimensional Schrödinger-analogy geodesic equation for nonzero `ħ`:
`i \hbar a_i + i \hbar w^{(r)} v^i = 0`. -/
theorem isGeodesicCurveOn_dim_one_iff_geomHamiltonian (hdim : Module.finrank ℝ E = 1)
    {ħ : ℝ} (hħ : ħ ≠ 0) {γ : ℝ → M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    IsGeodesicCurveOn I γ s ↔ ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s ∧ ∀ r ∈ s,
      let b := Module.finBasis ℝ E
      let u := derivWithin (extChartAt I (γ r) ∘ γ) s r
      let a := derivWithin (derivWithin (extChartAt I (γ r) ∘ γ) s) s r
      ∀ i : Fin (Module.finrank ℝ E),
        Complex.I * (ħ : ℂ) * (b.repr a i : ℂ) +
          Complex.I * (ħ : ℂ) * (geospinFunction (I := I) (γ r) (γ r) (b.repr u) : ℂ) *
            (b.repr u i : ℂ) = 0 := by
  rw [isGeodesicCurveOn_dim_one_iff_geospinFunction hdim hs]
  refine and_congr_right fun _ ↦ forall₂_congr fun r _ ↦ forall_congr' fun i ↦ ?_
  let b := Module.finBasis ℝ E
  let u := derivWithin (extChartAt I (γ r) ∘ γ) s r
  let a := derivWithin (derivWithin (extChartAt I (γ r) ∘ γ) s) s r
  have hiħ : Complex.I * (ħ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hħ)
  change (b.repr a i + geospinFunction (I := I) (γ r) (γ r) (b.repr u) * b.repr u i = 0) ↔
    Complex.I * (ħ : ℂ) * (b.repr a i : ℂ) +
      Complex.I * (ħ : ℂ) * (geospinFunction (I := I) (γ r) (γ r) (b.repr u) : ℂ) *
        (b.repr u i : ℂ) = 0
  rw [mul_assoc (Complex.I * (ħ : ℂ)), ← mul_add, mul_eq_zero_iff_left hiħ, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.ofReal_eq_zero]

end SpectrumAndDimOne

end Papers.arxiv_2107_07288

end
