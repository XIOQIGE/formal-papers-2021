module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher L Duston, "Metrics on End-Periodic Manifolds as Models for Dark Matter",
arXiv:2109.00477 (v1), https://arxiv.org/abs/2109.00477.
Original paper copyright (c) 2021 Christopher L Duston, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2109_00477.ExoticFLRW
public import PaperLib.Geometry.PseudoRiemannian.Geodesic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exotic FLRW Null Photon Geodesics, Conserved Quantities, and Lensing Deflection

Formalization of the static (`ȧ = 0`) photon geodesic dynamics and gravitational lensing deflection
in Section 4 (``, L148–154, ``) of `arXiv:2109.00477v1` under
standard Lean axioms:

* **Conserved constants of motion**: along any equatorial (`θ ≡ π / 2`) geodesic `γ` of the static
  exotic FLRW spacetime (`a(t) = a₀ > 0`) on a connected open parameter set `s`, the Levi-Civita
  geodesic equations (`IsPseudoGeodesicCurveOn`) imply that both the energy `E = -t'(τ)` and the
  angular momentum `L = a₀² r(τ)² φ'(τ)` are constant along `s`
  (`exoticFLRW_null_geodesic_conserved_EL`).
* **Null Lagrangian & deflection ODE**: any null geodesic starting with `g p v v = 0` satisfies
  `-t'² + ½ a₀² r'² + a₀² r² (θ'² + sin² θ φ'²) = 0` (`exoticFLRW_null_geodesic_lagrangian`) and
  reduces in the equatorial plane (`θ ≡ π/2`) to the lensing ODE
  `(r² φ')² (2 a₀² E² / L² - 2 / r²) = r'²` (`exoticFLRW_null_geodesic_deflection`).
* **Deflection angle**: exact evaluation of the half-trajectory integral `π / (2 √2)` and full
  azimuthal sweep `π / √2` (`exoticFLRW_deflection_integral`, `exoticFLRW_total_deflection_angle`).

## Main declarations

* `Papers.arxiv_2109_00477.exoticFLRW_null_geodesic_conserved_EL`
* `Papers.arxiv_2109_00477.exoticFLRW_null_geodesic_conserved_EL_from`
* `Papers.arxiv_2109_00477.exoticFLRW_null_geodesic_lagrangian`
* `Papers.arxiv_2109_00477.exoticFLRW_null_geodesic_deflection`
* `Papers.arxiv_2109_00477.exoticFLRW_deflection_integral`
* `Papers.arxiv_2109_00477.exoticFLRW_total_deflection_angle`

## Source correspondence

Corresponds to Section 4 (``, L148–154) of
`MetricsonEndPeriodicManifolds.tex` (`arXiv:2109.00477v1`).
-/

public section

namespace Papers.arxiv_2109_00477

open Bundle CovariantDerivative Filter LinearMap Manifold MeasureTheory Metric Set
  TopologicalSpace
open scoped ContDiff Interval Manifold Real Topology

noncomputable section

private abbrev photonProj4 (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i

private lemma extChartAt_flrw_apply (x₀ y : flrwDomain) :
    extChartAt 𝓘(ℝ, Fin 4 → ℝ) x₀ y = y.1 := by
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, TopologicalSpace.Opens.chartAt_eq]
  rfl

/-- **Conservation of `E = -t'(τ)` and `L = a₀² r(τ)² φ'(τ)`**: along any equatorial
(`θ ≡ π / 2`) geodesic `γ` of the static exotic FLRW metric (`a(t) = a₀ > 0`) on a connected open
parameter set `s`, the Levi-Civita geodesic equations guarantee that both `E = -t'(τ)` and
`L = a₀² r(τ)² φ'(τ)` are constant along `s`. -/
theorem exoticFLRW_null_geodesic_conserved_EL {a₀ : ℝ} (ha₀ : 0 < a₀)
    {γ : ℝ → flrwDomain} {s : Set ℝ} (hs : IsOpen s) (hconn : IsPreconnected s)
    (hγ : (exoticFLRWMetric (fun _ ↦ a₀) contDiffOn_const
      (fun _ _ ↦ ha₀)).IsPseudoGeodesicCurveOn γ s)
    (heq : ∀ u ∈ s, (γ u).1 2 = Real.pi / 2) :
    (∃ E : ℝ, ∀ τ ∈ s, -deriv (fun u ↦ (γ u).1 0) τ = E) ∧
      (∃ L : ℝ, ∀ τ ∈ s, a₀ ^ 2 * ((γ τ).1 1) ^ 2 * deriv (fun u ↦ (γ u).1 3) τ = L) := by
  set g := exoticFLRWMetric (fun _ ↦ a₀) contDiffOn_const (fun _ _ ↦ ha₀)
  obtain ⟨hcmd, hchart⟩ :=
    (TauCeti.Manifold.ContMDiffNondegenerateMetric.isPseudoGeodesicCurveOn_iff_chart
      hs.uniqueDiffOn).mp hγ
  have hval_cmd : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 4 → ℝ) 2 (Subtype.val ∘ γ) s :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, Fin 4 → ℝ)) (U := flrwDomain) (n := 2)).comp_contMDiffOn
      hcmd
  have hcd2 : ContDiffOn ℝ 2 (Subtype.val ∘ γ) s := contMDiffOn_iff_contDiffOn.mp hval_cmd
  have hdiff_on : ∀ τ ∈ s, DifferentiableAt ℝ (Subtype.val ∘ γ) τ := fun τ hτ ↦
    ((hcd2.contDiffAt (hs.mem_nhds hτ)).differentiableAt (by norm_num))
  have hcd1_deriv : ContDiffOn ℝ 1 (deriv (Subtype.val ∘ γ)) s := by
    have hd : ContDiffOn ℝ (1 + 1 : ℕ) (Subtype.val ∘ γ) s := hcd2
    exact hd.deriv_of_isOpen hs (by norm_num)
  have hdiff_deriv : ∀ τ ∈ s, DifferentiableAt ℝ (deriv (Subtype.val ∘ γ)) τ := fun τ hτ ↦
    ((hcd1_deriv.contDiffAt (hs.mem_nhds hτ)).differentiableAt (by norm_num))
  have hcoord_eq (i : Fin 4) {r : ℝ} (hr : r ∈ s) :
      deriv (fun u ↦ (γ u).1 i) r = deriv (Subtype.val ∘ γ) r i :=
    ((photonProj4 i).hasFDerivAt.comp_hasDerivAt r (hdiff_on r hr).hasDerivAt).deriv
  have hcoord_deriv_eq (i : Fin 4) {τ : ℝ} (hτ : τ ∈ s) :
      deriv (fun u ↦ deriv (fun q ↦ (γ q).1 i) u) τ =
        deriv (deriv (Subtype.val ∘ γ)) τ i := by
    have hev : (fun u ↦ deriv (fun q ↦ (γ q).1 i) u) =ᶠ[𝓝 τ]
        fun u ↦ (photonProj4 i) (deriv (Subtype.val ∘ γ) u) := by
      filter_upwards [hs.mem_nhds hτ] with u hu
      exact hcoord_eq i hu
    rw [hev.deriv_eq]
    exact ((photonProj4 i).hasFDerivAt.comp_hasDerivAt τ (hdiff_deriv τ hτ).hasDerivAt).deriv
  have hgeod_coord (τ : ℝ) (hτ : τ ∈ s) (m : Fin 4) :
      deriv (fun u ↦ deriv (fun q ↦ (γ q).1 m) u) τ +
        ∑ j : Fin 4, ∑ k : Fin 4,
          deriv (fun q ↦ (γ q).1 j) τ * deriv (fun q ↦ (γ q).1 k) τ *
            flrwChristoffelVal (fun _ ↦ a₀) (1 / 2) (γ τ).1 j k m = 0 := by
    have hτ_ode := hchart τ hτ
    have hcomp_eq : extChartAt 𝓘(ℝ, Fin 4 → ℝ) (γ τ) ∘ γ = Subtype.val ∘ γ :=
      funext fun u ↦ extChartAt_flrw_apply (γ τ) (γ u)
    have hdw_eq : derivWithin (extChartAt 𝓘(ℝ, Fin 4 → ℝ) (γ τ) ∘ γ) s =ᶠ[𝓝 τ]
        deriv (Subtype.val ∘ γ) := by
      filter_upwards [hs.mem_nhds hτ] with u hu
      rw [hcomp_eq, derivWithin_of_isOpen hs hu]
    have hd1_val : derivWithin (extChartAt 𝓘(ℝ, Fin 4 → ℝ) (γ τ) ∘ γ) s τ =
        deriv (Subtype.val ∘ γ) τ :=
      hdw_eq.eq_of_nhds
    have hd2_val : derivWithin (derivWithin (extChartAt 𝓘(ℝ, Fin 4 → ℝ) (γ τ) ∘ γ) s) s τ =
        deriv (deriv (Subtype.val ∘ γ)) τ := by
      rw [derivWithin_of_isOpen hs hτ, hdw_eq.deriv_eq]
    let u : Fin 4 → ℝ := deriv (Subtype.val ∘ γ) τ
    have hy : γ τ ∈ (extChartAt 𝓘(ℝ, Fin 4 → ℝ) (γ τ)).source := mem_extChartAt_source (γ τ)
    have hint : extChartAt 𝓘(ℝ, Fin 4 → ℝ) (γ τ) (γ τ) ∈
        interior (Set.range (𝓘(ℝ, Fin 4 → ℝ))) := by
      rw [modelWithCornersSelf_coe, Set.range_id, interior_univ]; trivial
    let b := Pi.basisFun ℝ (Fin 4)
    have hcm_eq : TauCeti.Manifold.christoffelMap (Module.finBasis ℝ (Fin 4 → ℝ))
          (g.leviCivitaConnection.isCovariantDerivativeOn
            (s := (trivializationAt (Fin 4 → ℝ)
              (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) (γ τ)).baseSet))
          (γ τ) u u =
        TauCeti.Manifold.christoffelMap b
          (g.leviCivitaConnection.isCovariantDerivativeOn
            (s := (trivializationAt (Fin 4 → ℝ)
              (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) (γ τ)).baseSet))
          (γ τ) u u := by
      have hlc := g.isLeviCivitaConnection_leviCivitaConnection
      rw [hlc.christoffelMap_apply_eq_christoffelSecondKind (b := Module.finBasis ℝ (Fin 4 → ℝ))
            hy hint u u,
          hlc.christoffelMap_apply_eq_christoffelSecondKind (b := b) hy hint u u]
    have hg : g = coordMetric flrwDomain
        (fun y ↦ Matrix.diagonal (flrwDiag (fun _ ↦ a₀) (1 / 2) y))
        (contDiffOn_diag_matrix flrwDomain (flrwDiag (fun _ ↦ a₀) (1 / 2))
          (contDiffOn_flrwDiag contDiffOn_const (1 / 2)))
        (fun _ _ ↦ Matrix.isSymm_diagonal _)
        (fun y hy ↦ det_diag_ne_zero _
          (flrwDiag_ne_zero (fun _ _ ↦ ha₀) (by norm_num) y hy)) :=
      (exoticFLRWMetric_def (fun _ ↦ a₀) contDiffOn_const (fun _ _ ↦ ha₀)).trans
        (anisotropicFLRWMetric_eq_coordMetric (fun _ ↦ a₀) contDiffOn_const (fun _ _ ↦ ha₀)
          (1 / 2) (by norm_num))
    have hbase : γ τ ∈ (trivializationAt (Fin 4 → ℝ)
        (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) (γ τ)).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt' (γ τ)
    have hsym (j k l : Fin 4) :
        TauCeti.Manifold.christoffelSymbol 𝓘(ℝ, Fin 4 → ℝ) b
          (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) (γ τ))
          g.leviCivitaConnection j k l (γ τ) =
          flrwChristoffelVal (fun _ ↦ a₀) (1 / 2) (γ τ).1 j k l := by
      have hc1 : TauCeti.Manifold.christoffelSymbol 𝓘(ℝ, Fin 4 → ℝ) b
          (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) (γ τ))
          g.leviCivitaConnection j k l (γ τ) =
          TauCeti.Manifold.christoffelOfJet
            (Matrix.diagonal (flrwDiag (fun _ ↦ a₀) (1 / 2) (γ τ).1))
            (matJetD1 (fun y ↦ Matrix.diagonal (flrwDiag (fun _ ↦ a₀) (1 / 2) y)) (γ τ).1)
            j k l := by
        rw [hg]
        exact christoffelSymbol_coordMetric_eq flrwDomain
          (fun y ↦ Matrix.diagonal (flrwDiag (fun _ ↦ a₀) (1 / 2) y))
          (contDiffOn_diag_matrix flrwDomain (flrwDiag (fun _ ↦ a₀) (1 / 2))
            (contDiffOn_flrwDiag contDiffOn_const (1 / 2)))
          (fun _ _ ↦ Matrix.isSymm_diagonal _)
          (fun y hy ↦ det_diag_ne_zero _
            (flrwDiag_ne_zero (fun _ _ ↦ ha₀) (by norm_num) y hy))
          (γ τ) j k l
      exact hc1.trans (flrwChristoffelOfJet_eq contDiffOn_const (fun _ _ ↦ ha₀) (by norm_num)
        (γ τ).2 j k l)
    have hu_sum : u = ∑ j : Fin 4, u j • b j := by
      simpa [b] using (b.sum_repr u).symm
    have hcm_exp : TauCeti.Manifold.christoffelMap b
          (g.leviCivitaConnection.isCovariantDerivativeOn
            (s := (trivializationAt (Fin 4 → ℝ)
              (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) (γ τ)).baseSet))
          (γ τ) u u =
        ∑ j : Fin 4, ∑ k : Fin 4, (u j * u k) •
          ∑ l : Fin 4, flrwChristoffelVal (fun _ ↦ a₀) (1 / 2) (γ τ).1 j k l • b l := by
      conv_lhs => rw [hu_sum]
      simp only [map_sum, map_smul, sum_apply, smul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [TauCeti.Manifold.christoffelMap_apply_basis b _ hbase j k]
      simp_rw [hsym]
      rw [smul_smul]
    rw [hd1_val, hd2_val] at hτ_ode
    change deriv (deriv (Subtype.val ∘ γ)) τ +
        TauCeti.Manifold.christoffelMap (Module.finBasis ℝ (Fin 4 → ℝ))
          (g.leviCivitaConnection.isCovariantDerivativeOn
            (s := (trivializationAt (Fin 4 → ℝ)
              (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) (γ τ)).baseSet))
          (γ τ) u u = 0 at hτ_ode
    rw [hcm_eq, hcm_exp] at hτ_ode
    have hm := congrFun hτ_ode m
    rw [Pi.add_apply, Pi.zero_apply, ← hcoord_deriv_eq m hτ] at hm
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b, Pi.basisFun_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      at hm
    convert hm using 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [u]
    rw [hcoord_eq j hτ, hcoord_eq k hτ]
  have hd_E : ∀ τ ∈ s, deriv (fun u ↦ -deriv (fun q ↦ (γ q).1 0) u) τ = 0 := by
    intro τ hτ
    have h0 := hgeod_coord τ hτ 0
    have ha' : deriv (fun _ : ℝ ↦ a₀) ((γ τ).1 0) = 0 := deriv_const _ a₀
    have hsum0 : (∑ j : Fin 4, ∑ k : Fin 4,
        deriv (fun q ↦ (γ q).1 j) τ * deriv (fun q ↦ (γ q).1 k) τ *
          flrwChristoffelVal (fun _ ↦ a₀) (1 / 2) (γ τ).1 j k 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      fin_cases j <;> fin_cases k <;>
        simp [flrwChristoffelVal_apply, ha']
    rw [hsum0, add_zero] at h0
    have hneg_fn : (fun u ↦ -deriv (fun q ↦ (γ q).1 0) u) =
        -(fun u ↦ deriv (fun q ↦ (γ q).1 0) u) := rfl
    rw [hneg_fn, deriv.neg, h0, neg_zero]
  have hd_L : ∀ τ ∈ s,
      deriv (fun u ↦ a₀ ^ 2 * ((γ u).1 1) ^ 2 * deriv (fun q ↦ (γ q).1 3) u) τ = 0 := by
    intro τ hτ
    have h3 := hgeod_coord τ hτ 3
    have ha' : deriv (fun _ : ℝ ↦ a₀) ((γ τ).1 0) = 0 := deriv_const _ a₀
    have hcos : Real.cos ((γ τ).1 2) = 0 := by rw [heq τ hτ, Real.cos_pi_div_two]
    have hsin : Real.sin ((γ τ).1 2) = 1 := by rw [heq τ hτ, Real.sin_pi_div_two]
    have hr_ne : (γ τ).1 1 ≠ 0 := (γ τ).2.2.1.ne'
    have hsum3 : (∑ j : Fin 4, ∑ k : Fin 4,
        deriv (fun q ↦ (γ q).1 j) τ * deriv (fun q ↦ (γ q).1 k) τ *
          flrwChristoffelVal (fun _ ↦ a₀) (1 / 2) (γ τ).1 j k 3) =
        2 * (((γ τ).1 1)⁻¹ *
          deriv (fun q ↦ (γ q).1 1) τ * deriv (fun q ↦ (γ q).1 3) τ) := by
      simp only [Fin.sum_univ_four, flrwChristoffelVal_apply, Matrix.cons_val, ha', hcos, hsin]
      ring
    rw [hsum3] at h3
    have hr_diff : DifferentiableAt ℝ (fun u ↦ (γ u).1 1) τ :=
      (photonProj4 1).differentiableAt.comp τ (hdiff_on τ hτ)
    have hφ'_diff : DifferentiableAt ℝ (fun u ↦ deriv (fun q ↦ (γ q).1 3) u) τ := by
      have hev : (fun u ↦ deriv (fun q ↦ (γ q).1 3) u) =ᶠ[𝓝 τ]
          fun u ↦ (photonProj4 3) (deriv (Subtype.val ∘ γ) u) := by
        filter_upwards [hs.mem_nhds hτ] with u hu
        exact hcoord_eq 3 hu
      exact hev.differentiableAt_iff.mpr
        ((photonProj4 3).differentiableAt.comp τ (hdiff_deriv τ hτ))
    have hprod := ((hr_diff.hasDerivAt.pow 2).const_mul (a₀ ^ 2)).mul hφ'_diff.hasDerivAt
    have hderiv_raw : deriv (fun u ↦ a₀ ^ 2 * ((γ u).1 1) ^ 2 *
        deriv (fun q ↦ (γ q).1 3) u) τ =
        a₀ ^ 2 * (↑2 * (γ τ).1 1 ^ (2 - 1) * deriv (fun u ↦ (γ u).1 1) τ) *
            deriv (fun q ↦ (γ q).1 3) τ +
          a₀ ^ 2 * (γ τ).1 1 ^ 2 * deriv (fun u ↦ deriv (fun q ↦ (γ q).1 3) u) τ :=
      hprod.deriv
    have hderiv_eq : deriv (fun u ↦ a₀ ^ 2 * ((γ u).1 1) ^ 2 *
        deriv (fun q ↦ (γ q).1 3) u) τ =
        a₀ ^ 2 * ((γ τ).1 1) ^ 2 *
          (deriv (fun u ↦ deriv (fun q ↦ (γ q).1 3) u) τ +
            2 * (((γ τ).1 1)⁻¹ *
              deriv (fun q ↦ (γ q).1 1) τ * deriv (fun q ↦ (γ q).1 3) τ)) := by
      rw [hderiv_raw]; field_simp [hr_ne]; ring
    rw [hderiv_eq, h3, mul_zero]
  have hE_diffOn : DifferentiableOn ℝ (fun u ↦ -deriv (fun q ↦ (γ q).1 0) u) s := by
    intro τ hτ
    have hev : (fun u ↦ -deriv (fun q ↦ (γ q).1 0) u) =ᶠ[𝓝 τ]
        fun u ↦ -(photonProj4 0) (deriv (Subtype.val ∘ γ) u) := by
      filter_upwards [hs.mem_nhds hτ] with u hu
      rw [hcoord_eq 0 hu]; rfl
    exact (hev.differentiableAt_iff.mpr
      ((photonProj4 0).differentiableAt.comp τ (hdiff_deriv τ hτ)).neg).differentiableWithinAt
  have hL_diffOn : DifferentiableOn ℝ
      (fun u ↦ a₀ ^ 2 * ((γ u).1 1) ^ 2 * deriv (fun q ↦ (γ q).1 3) u) s := by
    intro τ hτ
    have hr_diff : DifferentiableAt ℝ (fun u ↦ (γ u).1 1) τ :=
      (photonProj4 1).differentiableAt.comp τ (hdiff_on τ hτ)
    have hev : (fun u ↦ deriv (fun q ↦ (γ q).1 3) u) =ᶠ[𝓝 τ]
        fun u ↦ (photonProj4 3) (deriv (Subtype.val ∘ γ) u) := by
      filter_upwards [hs.mem_nhds hτ] with u hu
      exact hcoord_eq 3 hu
    have hφ'_diff : DifferentiableAt ℝ (fun u ↦ deriv (fun q ↦ (γ q).1 3) u) τ :=
      hev.differentiableAt_iff.mpr
        ((photonProj4 3).differentiableAt.comp τ (hdiff_deriv τ hτ))
    exact (((hr_diff.pow 2).const_mul (a₀ ^ 2)).mul hφ'_diff).differentiableWithinAt
  refine ⟨?_, ?_⟩
  · by_cases hne : s.Nonempty
    · obtain ⟨τ₀, hτ₀⟩ := hne
      refine ⟨-deriv (fun q ↦ (γ q).1 0) τ₀, fun τ hτ ↦ ?_⟩
      exact hs.is_const_of_deriv_eq_zero hconn hE_diffOn hd_E hτ hτ₀
    · exact ⟨0, fun τ hτ ↦ absurd ⟨τ, hτ⟩ hne⟩
  · by_cases hne : s.Nonempty
    · obtain ⟨τ₀, hτ₀⟩ := hne
      refine ⟨a₀ ^ 2 * ((γ τ₀).1 1) ^ 2 * deriv (fun q ↦ (γ q).1 3) τ₀, fun τ hτ ↦ ?_⟩
      exact hs.is_const_of_deriv_eq_zero hconn hL_diffOn hd_L hτ hτ₀
    · exact ⟨0, fun τ hτ ↦ absurd ⟨τ, hτ⟩ hne⟩

/-- Initial-value specialization of `exoticFLRW_null_geodesic_conserved_EL` for
`IsPseudoGeodesicCurveOnFrom`: both `E(τ)` and `L(τ)` stay identically equal to their initial
values `E(0)` and `L(0)` across any connected open interval `s` around `0`. -/
theorem exoticFLRW_null_geodesic_conserved_EL_from {a₀ : ℝ} (ha₀ : 0 < a₀)
    {γ : ℝ → flrwDomain} {s : Set ℝ} {p : flrwDomain}
    {v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p}
    (hs : IsOpen s) (hconn : IsPreconnected s)
    (hγ : (exoticFLRWMetric (fun _ ↦ a₀) contDiffOn_const
      (fun _ _ ↦ ha₀)).IsPseudoGeodesicCurveOnFrom γ s p v)
    (heq : ∀ u ∈ s, (γ u).1 2 = Real.pi / 2) :
    ∀ τ ∈ s,
      -deriv (fun u ↦ (γ u).1 0) τ = -deriv (fun u ↦ (γ u).1 0) 0 ∧
        a₀ ^ 2 * ((γ τ).1 1) ^ 2 * deriv (fun u ↦ (γ u).1 3) τ =
          a₀ ^ 2 * ((γ 0).1 1) ^ 2 * deriv (fun u ↦ (γ u).1 3) 0 := by
  obtain ⟨⟨E, hE⟩, ⟨L, hL⟩⟩ :=
    exoticFLRW_null_geodesic_conserved_EL ha₀ hs hconn hγ.isPseudoGeodesicCurveOn heq
  intro τ hτ
  exact ⟨(hE τ hτ).trans (hE 0 hγ.zero_mem).symm, (hL τ hτ).trans (hL 0 hγ.zero_mem).symm⟩

/-- Along any geodesic `γ` of the static exotic FLRW metric (`a(t) = a₀ > 0`) on a preconnected
parameter set `s` starting with null initial velocity `g p v v = 0`, at every interior parameter
`τ ∈ s` (`s ∈ 𝓝 τ`), the coordinate derivatives satisfy the **null photon Lagrangian identity**
`-t'(τ)² + ½ a₀² r'(τ)² + a₀² r(τ)² (θ'(τ)² + sin²(θ(τ)) φ'(τ)²) = 0`. -/
theorem exoticFLRW_null_geodesic_lagrangian {a₀ : ℝ} (ha₀ : 0 < a₀)
    {γ : ℝ → flrwDomain} {s : Set ℝ} {p : flrwDomain}
    {v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p}
    (hγ : (exoticFLRWMetric (fun _ ↦ a₀) contDiffOn_const
      (fun _ _ ↦ ha₀)).IsPseudoGeodesicCurveOnFrom γ s p v)
    (hconn : IsPreconnected s)
    (hnull : exoticFLRWMetric (fun _ ↦ a₀) contDiffOn_const (fun _ _ ↦ ha₀) p v v = 0)
    {τ : ℝ} (hτ : τ ∈ s) (hnhds : s ∈ 𝓝 τ) :
    let t' := deriv (fun u ↦ (γ u).1 0) τ
    let r' := deriv (fun u ↦ (γ u).1 1) τ
    let θ' := deriv (fun u ↦ (γ u).1 2) τ
    let φ' := deriv (fun u ↦ (γ u).1 3) τ;
    -t' ^ 2 + (1 / 2 : ℝ) * a₀ ^ 2 * r' ^ 2 +
      a₀ ^ 2 * ((γ τ).1 1) ^ 2 * (θ' ^ 2 + Real.sin ((γ τ).1 2) ^ 2 * φ' ^ 2) = 0 := by
  have hzero := hγ.apply_curveVelocityWithin_eq_zero_of_isNull hconn hnull hτ
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 4 → ℝ) γ τ :=
    (hγ.isPseudoGeodesicCurveOn.contMDiffOn.contMDiffAt hnhds).mdifferentiableAt two_ne_zero
  have hsub : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) Subtype.val (γ τ) :=
    (contMDiff_subtype_val (n := ∞) (γ τ)).mdifferentiableAt (by simp)
  have hvel : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) (γ τ)
      (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, Fin 4 → ℝ) γ s τ) : Fin 4 → ℝ) =
      fun i : Fin 4 ↦ deriv (fun u ↦ (γ u).1 i) τ := by
    rw [TauCeti.Manifold.curveVelocityWithin_of_mem_nhds hnhds,
      ← ContinuousLinearEquiv.coe_coe, ← TauCeti.Manifold.mfderiv_subtype_val,
      ← TauCeti.Manifold.curveVelocityWithin_univ,
      ← TauCeti.Manifold.curveVelocityWithin_map hsub uniqueDiffWithinAt_univ
        hmd.mdifferentiableWithinAt,
      TauCeti.Manifold.curveVelocityWithin_univ, TauCeti.Manifold.curveVelocity_eq_deriv]
    have hdiff : DifferentiableAt ℝ (Subtype.val ∘ γ : ℝ → Fin 4 → ℝ) τ :=
      (hsub.comp τ hmd).differentiableAt
    change (deriv (Subtype.val ∘ γ : ℝ → Fin 4 → ℝ) τ : Fin 4 → ℝ) = _
    ext i
    exact ((photonProj4 i).hasFDerivAt.comp_hasDerivAt τ hdiff.hasDerivAt).deriv.symm
  rw [exoticFLRWMetric_def, anisotropicFLRWMetric_def, coordDiagMetric_apply] at hzero
  dsimp only at hzero ⊢
  rw [hvel] at hzero
  simp only [flrwDiag_zero, flrwDiag_one, flrwDiag_two, flrwDiag_three] at hzero
  linear_combination hzero

/-- **Equatorial null geodesic deflection ODE**: along an equatorial (`θ ≡ π / 2`) null geodesic
of the static exotic FLRW metric (`a(t) = a₀ > 0`), with energy `E = -t'(τ)` and angular momentum
`L = a₀² r(τ)² φ'(τ)` (`L ≠ 0`), the radial and angular velocities satisfy
`r'(τ)² = (2 L² / a₀⁴) (a₀² E² / L² - 1 / r(τ)²)` and
`(r(τ)² φ'(τ))² (2 a₀² E² / L² - 2 / r(τ)²) = r'(τ)²`. -/
theorem exoticFLRW_null_geodesic_deflection {a₀ : ℝ} (ha₀ : 0 < a₀)
    {γ : ℝ → flrwDomain} {s : Set ℝ} {p : flrwDomain}
    {v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p}
    (hγ : (exoticFLRWMetric (fun _ ↦ a₀) contDiffOn_const
      (fun _ _ ↦ ha₀)).IsPseudoGeodesicCurveOnFrom γ s p v)
    (hconn : IsPreconnected s)
    (hnull : exoticFLRWMetric (fun _ ↦ a₀) contDiffOn_const (fun _ _ ↦ ha₀) p v v = 0)
    (heq : ∀ u ∈ s, (γ u).1 2 = Real.pi / 2)
    {τ : ℝ} (hτ : τ ∈ s) (hnhds : s ∈ 𝓝 τ) :
    let t' := deriv (fun u ↦ (γ u).1 0) τ
    let r' := deriv (fun u ↦ (γ u).1 1) τ
    let φ' := deriv (fun u ↦ (γ u).1 3) τ
    let r := (γ τ).1 1
    let E := -t'
    let L := a₀ ^ 2 * r ^ 2 * φ';
    -t' ^ 2 + (1 / 2 : ℝ) * a₀ ^ 2 * r' ^ 2 + a₀ ^ 2 * r ^ 2 * φ' ^ 2 = 0 ∧
      (L ≠ 0 →
        r' ^ 2 = (2 * L ^ 2 / a₀ ^ 4) * (a₀ ^ 2 * E ^ 2 / L ^ 2 - 1 / r ^ 2) ∧
        (r ^ 2 * φ') ^ 2 * (2 * a₀ ^ 2 * E ^ 2 / L ^ 2 - 2 / r ^ 2) = r' ^ 2) := by
  have hlag := exoticFLRW_null_geodesic_lagrangian ha₀ hγ hconn hnull hτ hnhds
  have hθ_ev : (fun u ↦ (γ u).1 2) =ᶠ[𝓝 τ] fun _ ↦ Real.pi / 2 :=
    Filter.eventually_of_mem hnhds heq
  have hθ' : deriv (fun u ↦ (γ u).1 2) τ = 0 := by rw [hθ_ev.deriv_eq, deriv_const]
  have hsin : Real.sin ((γ τ).1 2) = 1 := by rw [heq τ hτ, Real.sin_pi_div_two]
  dsimp only at hlag ⊢
  rw [hθ', hsin] at hlag
  have hlag' : -(deriv (fun u ↦ (γ u).1 0) τ) ^ 2 +
      1 / 2 * a₀ ^ 2 * (deriv (fun u ↦ (γ u).1 1) τ) ^ 2 +
      a₀ ^ 2 * (γ τ).1 1 ^ 2 * (deriv (fun u ↦ (γ u).1 3) τ) ^ 2 = 0 := by linarith
  refine ⟨hlag', fun hL ↦ ?_⟩
  have ha₀_ne : a₀ ≠ 0 := ha₀.ne'
  have hr_ne : (γ τ).1 1 ≠ 0 := (γ τ).2.2.1.ne'
  have hφ'_ne : deriv (fun u ↦ (γ u).1 3) τ ≠ 0 := right_ne_zero_of_mul hL
  have hr'2 : (deriv (fun u ↦ (γ u).1 1) τ) ^ 2 =
      2 / a₀ ^ 2 * (deriv (fun u ↦ (γ u).1 0) τ) ^ 2 -
        2 * (γ τ).1 1 ^ 2 * (deriv (fun u ↦ (γ u).1 3) τ) ^ 2 := by
    field_simp [ha₀_ne]
    linear_combination 2 * hlag'
  constructor
  · rw [hr'2]; field_simp [ha₀_ne, hr_ne, hφ'_ne]
  · rw [hr'2]; field_simp [ha₀_ne, hr_ne, hφ'_ne]

/-- **Half-trajectory deflection integral** under `u = b / r` (`b = L / (a₀ E)`):
`∫₀¹ 1 / (√2 √(1 - u²)) du = π / (2 √2)`. -/
theorem exoticFLRW_deflection_integral :
    (∫ u in (0 : ℝ)..1, 1 / (Real.sqrt 2 * Real.sqrt (1 - u ^ 2))) =
      Real.pi / (2 * Real.sqrt 2) := by
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt Real.arcsin (1 / Real.sqrt (1 - u ^ 2)) u :=
    fun u hu ↦ Real.hasDerivAt_arcsin (by linarith [hu.1]) (by linarith [hu.2])
  have hint : IntervalIntegrable (fun u : ℝ ↦ 1 / Real.sqrt (1 - u ^ 2)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_deriv_of_nonneg Real.continuous_arcsin.continuousOn
      (fun u hu ↦ by
        rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hu
        exact hderiv u hu)
      (fun u _ ↦ by positivity)
  have harcsin : (∫ u in (0 : ℝ)..1, 1 / Real.sqrt (1 - u ^ 2)) = Real.pi / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      Real.continuous_arcsin.continuousOn hderiv hint, Real.arcsin_one, Real.arcsin_zero, sub_zero]
  have hfactor : (fun u : ℝ ↦ 1 / (Real.sqrt 2 * Real.sqrt (1 - u ^ 2))) =
      fun u : ℝ ↦ (Real.sqrt 2)⁻¹ * (1 / Real.sqrt (1 - u ^ 2)) := by
    ext u; field_simp
  rw [hfactor, intervalIntegral.integral_const_mul, harcsin]
  ring

/-- **Total photon azimuthal sweep** `2 ∫₀¹ du / (√2 √(1 - u²)) = π / √2` (contrasting with the
flat-space value `π`, yielding a non-zero deficit deflection angle `π (1 / √2 - 1)`). -/
theorem exoticFLRW_total_deflection_angle :
    2 * (∫ u in (0 : ℝ)..1, 1 / (Real.sqrt 2 * Real.sqrt (1 - u ^ 2))) =
      Real.pi / Real.sqrt 2 := by
  rw [exoticFLRW_deflection_integral]
  have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hsq]

end

end Papers.arxiv_2109_00477
