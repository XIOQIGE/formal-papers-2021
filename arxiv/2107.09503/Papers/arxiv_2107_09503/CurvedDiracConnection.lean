module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Özlem Yeşiltaş, "Spin 1/2 Particle Dynamics
   Near Reissner-Nordstrom Black Holes: Extremal and Non-Extremal Cases", arXiv:2107.09503 (v1),
   https://arxiv.org/abs/2107.09503. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09503.ReissnerNordstromMetric
public import Papers.arxiv_2107_09503.DiracRadialSystem
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Curved-Spacetime Dirac Spin Connection on Reissner–Nordström Spacetime

Formalizes the Levi-Civita Christoffel symbols, tetrad covariant derivatives `(z3)`, spin
connection matrices `Γ_μ`, and curved Dirac operator `(z2)` on
`(rnExteriorDomain M Q, rnLorentzianMetric M Q)`, proving exact equivalence with
`diracSphericalOp` `(z5)` in Section 2 of Yeşiltaş (`arXiv:2107.09503v1`) under standard Lean
axioms.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Matrix Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2107_09503

/-! ### 1. Christoffel Symbols and Intrinsic Levi-Civita Connection -/

/-- Closed-form Christoffel symbols `Γᵏᵢⱼ` of the Reissner–Nordström metric `(z1)` at
`x = (t, r, θ, φ) ∈ rnExteriorDomain M Q` (with `i, j` lower indices and `k` upper index). -/
def rnChristoffel (M Q : ℝ) (x : rnExteriorDomain M Q) (i j k : Fin 4) : ℝ :=
  match i.1, j.1, k.1 with
  | 0, 1, 0 | 1, 0, 0 => deriv (rnLambda M Q) (x.1 1) / (2 * rnLambda M Q (x.1 1))
  | 0, 0, 1 => rnLambda M Q (x.1 1) * deriv (rnLambda M Q) (x.1 1) / 2
  | 1, 1, 1 => -deriv (rnLambda M Q) (x.1 1) / (2 * rnLambda M Q (x.1 1))
  | 2, 2, 1 => -(x.1 1) * rnLambda M Q (x.1 1)
  | 3, 3, 1 => -(x.1 1) * rnLambda M Q (x.1 1) * Real.sin (x.1 2) ^ 2
  | 1, 2, 2 | 2, 1, 2 | 1, 3, 3 | 3, 1, 3 => 1 / (x.1 1)
  | 3, 3, 2 => -Real.sin (x.1 2) * Real.cos (x.1 2)
  | 2, 3, 3 | 3, 2, 3 => Real.cos (x.1 2) / Real.sin (x.1 2)
  | _, _, _ => 0

theorem rnChristoffel_def (M Q : ℝ) (x : rnExteriorDomain M Q) (i j k : Fin 4) :
    rnChristoffel M Q x i j k =
      match i.1, j.1, k.1 with
      | 0, 1, 0 | 1, 0, 0 => deriv (rnLambda M Q) (x.1 1) / (2 * rnLambda M Q (x.1 1))
      | 0, 0, 1 => rnLambda M Q (x.1 1) * deriv (rnLambda M Q) (x.1 1) / 2
      | 1, 1, 1 => -deriv (rnLambda M Q) (x.1 1) / (2 * rnLambda M Q (x.1 1))
      | 2, 2, 1 => -(x.1 1) * rnLambda M Q (x.1 1)
      | 3, 3, 1 => -(x.1 1) * rnLambda M Q (x.1 1) * Real.sin (x.1 2) ^ 2
      | 1, 2, 2 | 2, 1, 2 | 1, 3, 3 | 3, 1, 3 => 1 / (x.1 1)
      | 3, 3, 2 => -Real.sin (x.1 2) * Real.cos (x.1 2)
      | 2, 3, 3 | 3, 2, 3 => Real.cos (x.1 2) / Real.sin (x.1 2)
      | _, _, _ => 0 := by rfl

theorem rnChristoffel_comm (M Q : ℝ) (x : rnExteriorDomain M Q) (i j k : Fin 4) :
    rnChristoffel M Q x i j k = rnChristoffel M Q x j i k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

@[simp] theorem rnChristoffel_010 (M Q : ℝ) (x : rnExteriorDomain M Q) :
    rnChristoffel M Q x 0 1 0 = deriv (rnLambda M Q) (x.1 1) / (2 * rnLambda M Q (x.1 1)) := by rfl
@[simp] theorem rnChristoffel_100 (M Q : ℝ) (x : rnExteriorDomain M Q) :
    rnChristoffel M Q x 1 0 0 = deriv (rnLambda M Q) (x.1 1) / (2 * rnLambda M Q (x.1 1)) := by rfl
@[simp] theorem rnChristoffel_001 (M Q : ℝ) (x : rnExteriorDomain M Q) :
    rnChristoffel M Q x 0 0 1 = rnLambda M Q (x.1 1) * deriv (rnLambda M Q) (x.1 1) / 2 := by rfl
@[simp] theorem rnChristoffel_111 (M Q : ℝ) (x : rnExteriorDomain M Q) :
    rnChristoffel M Q x 1 1 1 = -deriv (rnLambda M Q) (x.1 1) / (2 * rnLambda M Q (x.1 1)) := by rfl
@[simp] theorem rnChristoffel_221 (M Q : ℝ) (x : rnExteriorDomain M Q) :
    rnChristoffel M Q x 2 2 1 = -(x.1 1) * rnLambda M Q (x.1 1) := by rfl
@[simp] theorem rnChristoffel_331 (M Q : ℝ) (x : rnExteriorDomain M Q) :
    rnChristoffel M Q x 3 3 1 = -(x.1 1) * rnLambda M Q (x.1 1) * Real.sin (x.1 2) ^ 2 := by rfl
@[simp] theorem rnChristoffel_122 (M Q : ℝ) (x : rnExteriorDomain M Q) :
    rnChristoffel M Q x 1 2 2 = 1 / (x.1 1) := by rfl
@[simp] theorem rnChristoffel_212 (M Q : ℝ) (x : rnExteriorDomain M Q) :
    rnChristoffel M Q x 2 1 2 = 1 / (x.1 1) := by rfl
@[simp] theorem rnChristoffel_332 (M Q : ℝ) (x : rnExteriorDomain M Q) :
    rnChristoffel M Q x 3 3 2 = -Real.sin (x.1 2) * Real.cos (x.1 2) := by rfl
@[simp] theorem rnChristoffel_133 (M Q : ℝ) (x : rnExteriorDomain M Q) :
    rnChristoffel M Q x 1 3 3 = 1 / (x.1 1) := by rfl
@[simp] theorem rnChristoffel_313 (M Q : ℝ) (x : rnExteriorDomain M Q) :
    rnChristoffel M Q x 3 1 3 = 1 / (x.1 1) := by rfl
@[simp] theorem rnChristoffel_233 (M Q : ℝ) (x : rnExteriorDomain M Q) :
    rnChristoffel M Q x 2 3 3 = Real.cos (x.1 2) / Real.sin (x.1 2) := by rfl
@[simp] theorem rnChristoffel_323 (M Q : ℝ) (x : rnExteriorDomain M Q) :
    rnChristoffel M Q x 3 2 3 = Real.cos (x.1 2) / Real.sin (x.1 2) := by rfl

theorem rnChristoffel_eq_zero {M Q : ℝ} {x : rnExteriorDomain M Q} {i j k : Fin 4}
    (h : (i.1, j.1, k.1) ∉ ({(0, 1, 0), (1, 0, 0), (0, 0, 1), (1, 1, 1), (2, 2, 1), (3, 3, 1),
        (1, 2, 2), (2, 1, 2), (3, 3, 2), (1, 3, 3), (3, 1, 3), (2, 3, 3), (3, 2, 3)} :
      Finset (ℕ × ℕ × ℕ))) :
    rnChristoffel M Q x i j k = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | exact absurd (by decide) h

private lemma extChartAt_rnExteriorDomain_self (M Q : ℝ) (x : rnExteriorDomain M Q) :
    extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x x = x.1 := by
  simp [extChartAt, TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq]

private lemma extChartAt_rnExteriorDomain_symm_coe (M Q : ℝ) (x : rnExteriorDomain M Q)
    {z : EuclideanSpace ℝ (Fin 4)}
    (hz : z ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x).target) :
    ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x).symm z : EuclideanSpace ℝ (Fin 4)) = z := by
  simpa [extChartAt, TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq] using
    (chartAt (EuclideanSpace ℝ (Fin 4)) x.1).subtypeRestr_symm_apply ⟨x⟩
      (by simpa [extChartAt, TopologicalSpace.Opens.chartAt_eq] using hz)

private lemma forall_fin4 {P : Fin 4 → Prop} : (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma chartMetric_rnLorentzianMetric_eventuallyEq (M Q : ℝ)
    (x : rnExteriorDomain M Q) :
    (rnLorentzianMetric M Q).chartMetric x =ᶠ[𝓝 (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x x)]
      rnMetricBilin M Q := by
  let E4 := EuclideanSpace ℝ (Fin 4)
  let e₀ := extChartAt 𝓘(ℝ, E4) x
  let triv := trivializationAt E4 (TangentSpace 𝓘(ℝ, E4)) x
  have htarget : e₀.target ∈ 𝓝 (e₀ x) := by
    have hr : 𝓝[Set.range 𝓘(ℝ, E4)] (e₀ x) = 𝓝 (e₀ x) :=
      nhdsWithin_eq_nhds.2 (by rw [ModelWithCorners.range_eq_univ]; exact Filter.univ_mem)
    exact hr ▸ extChartAt_target_mem_nhdsWithin' (mem_extChartAt_source x)
  have htend : Tendsto e₀.symm (𝓝 (e₀ x)) (𝓝 x) := by
    have ht := ((continuousOn_extChartAt_symm x (e₀ x)
      (e₀.map_source (mem_extChartAt_source x))).continuousAt htarget).tendsto
    rwa [e₀.left_inv (mem_extChartAt_source x)] at ht
  have hbase := triv.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)
  filter_upwards [htarget, htend.eventually hbase,
    htend.eventually (TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := 𝓘(ℝ, E4)) x)] with z hzT hyBase hsymm
  ext u w
  rw [(rnLorentzianMetric M Q).chartMetric_apply hzT u w, rnLorentzianMetric_apply]
  have htriv (v : E4) : NormedSpace.fromTangentSpace (𝕜 := ℝ) (e₀.symm z).1
      (triv.symm (e₀.symm z) v) = v := by
    have h1 := hsymm v
    rw [TangentBundle.symmL_model_space, triv.symmL_apply (R := ℝ) hyBase v] at h1
    have h3 := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e₀.symm z).1) h1
    rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at h3
    exact h3.trans ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (e₀.symm z).1).apply_symm_apply v)
  rw [htriv u, htriv w, extChartAt_rnExteriorDomain_symm_coe M Q x hzT, rnMetricBilin_apply]

private lemma differentiableAt_rnMetricBilin (M Q : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ rnExteriorDomain M Q) : DifferentiableAt ℝ (rnMetricBilin M Q) x := by
  rcases (mem_rnExteriorDomain_iff M Q x).mp hx with ⟨hx1, hlam, -, -⟩
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).differentiableAt (x := x)
  have hc := ((contDiffAt_rnLambda (M := M) (Q := Q) (n := 1) hx1.ne').differentiableAt
    one_ne_zero).comp x hp1
  rw [rnMetricBilin_def]
  exact (((hc.neg.smul_const _).add ((hc.inv hlam.ne').smul_const _)).add
    ((hp1.pow 2).smul_const _)).add (((hp1.pow 2).mul ((Real.differentiableAt_sin.comp x
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).differentiableAt).pow 2)).smul_const _)

private lemma rnMetricBilin_basis (M Q : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (j l : Fin 4) :
    rnMetricBilin M Q x ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j)
        ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis l) =
      if j ≠ l then 0 else match j.1 with
        | 0 => -rnLambda M Q (x 1) | 1 => (rnLambda M Q (x 1))⁻¹
        | 2 => x 1 ^ 2 | 3 => x 1 ^ 2 * Real.sin (x 2) ^ 2 | _ => 0 := by
  fin_cases j <;> fin_cases l <;> simp [rnMetricBilin_apply, EuclideanSpace.basisFun_apply]

private lemma fderiv_rnMetricBilin_apply_basis (M Q : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ rnExteriorDomain M Q) (i j l : Fin 4) :
    fderiv ℝ (rnMetricBilin M Q) x ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i)
        ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j)
        ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis l) =
      if j ≠ l then 0 else
        match j.1 with
        | 0 => if i = 1 then -deriv (rnLambda M Q) (x 1) else 0
        | 1 => if i = 1 then -deriv (rnLambda M Q) (x 1) / rnLambda M Q (x 1) ^ 2 else 0
        | 2 => if i = 1 then 2 * x 1 else 0
        | 3 => if i = 1 then 2 * x 1 * Real.sin (x 2) ^ 2
               else if i = 2 then 2 * x 1 ^ 2 * Real.sin (x 2) * Real.cos (x 2) else 0
        | _ => 0 := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  change fderiv ℝ (rnMetricBilin M Q) x (b i) (b j) (b l) = _
  rcases (mem_rnExteriorDomain_iff M Q x).mp hx with ⟨hx1, hlam, -, -⟩
  have hcomp : fderiv ℝ (rnMetricBilin M Q) x (b i) (b j) (b l) =
      fderiv ℝ (fun y ↦ rnMetricBilin M Q y (b j) (b l)) x (b i) := by
    have hclm := (((differentiableAt_rnMetricBilin M Q hx).hasFDerivAt.clm_apply
      (hasFDerivAt_const (b j) x)).clm_apply (hasFDerivAt_const (b l) x)).fderiv
    simpa only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] using
      (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ ↦ L (b i)) hclm).symm
  rw [hcomp]; clear hcomp
  by_cases hjl : j ≠ l
  · have hfn : (fun y ↦ rnMetricBilin M Q y (b j) (b l)) = 0 := by
      funext y; dsimp only [b]; rw [rnMetricBilin_basis]; simp [hjl]
    rw [hfn]; simp [hjl]
  push Not at hjl; subst hjl
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 1 : ℝ))
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt
  have hp2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 2 : ℝ))
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt
  have hlamd : HasDerivAt (rnLambda M Q) (deriv (rnLambda M Q) (x 1)) (x 1) := by
    rw [deriv_rnLambda hx1.ne']; exact hasDerivAt_rnLambda hx1.ne'
  have hb_eval (u v : Fin 4) : (b u) v = if u = v then 1 else 0 := by
    simp [b, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
  revert j; rw [forall_fin4]; refine ⟨?_, ?_, ?_, ?_⟩
  · have hfn : (fun y ↦ rnMetricBilin M Q y (b 0) (b 0)) =
        -rnLambda M Q ∘ fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 1 : ℝ) := by
      funext y; dsimp only [b]; rw [rnMetricBilin_basis]; simp
    rw [hfn, (hlamd.comp_hasFDerivAt x hp1).neg.fderiv]
    simp [-rnLambda_apply, hb_eval]; split_ifs <;> simp
  · have hfn : (fun y ↦ rnMetricBilin M Q y (b 1) (b 1)) =
        (fun s : ℝ ↦ s⁻¹) ∘ rnLambda M Q ∘ fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 1 : ℝ) := by
      funext y; dsimp only [b]; rw [rnMetricBilin_basis]; simp
    have hinvF := (hasDerivAt_inv hlam.ne').comp_hasFDerivAt x (hlamd.comp_hasFDerivAt x hp1)
    rw [hfn, hinvF.fderiv]; simp [-rnLambda_apply, hb_eval, div_eq_mul_inv]
    split_ifs <;> simp [-rnLambda_apply]; ring
  · have hfn : (fun y ↦ rnMetricBilin M Q y (b 2) (b 2)) = fun y ↦ y 1 ^ 2 := by
      funext y; dsimp only [b]; rw [rnMetricBilin_basis]; simp
    rw [hfn, (hp1.pow 2).fderiv]; simp [hb_eval]
  · have hfn : (fun y ↦ rnMetricBilin M Q y (b 3) (b 3)) = (fun y ↦ y 1 ^ 2) *
        fun y ↦ (Real.sin ∘ fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 2 : ℝ)) y ^ 2 := by
      funext y; dsimp only [b]; rw [rnMetricBilin_basis]; simp
    have hsin1 := HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_sin (x 2)) hp2
    rw [hfn, ((hp1.pow 2).mul (hsin1.pow 2)).fderiv]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_apply, smul_apply,
      EuclideanSpace.coe_proj, smul_eq_mul, hb_eval, Function.comp_apply]
    fin_cases i <;> simp <;> ring

/-- **Intrinsic Levi-Civita Christoffel symbols**: the Christoffel symbols of
`(rnLorentzianMetric M Q).leviCivitaConnection` in the canonical chart frame match
`rnChristoffel M Q x i j k`. -/
theorem christoffelSymbol_rnLorentzianMetric (M Q : ℝ) (x : rnExteriorDomain M Q)
    (i j k : Fin 4) :
    TauCeti.Manifold.christoffelSymbol 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (trivializationAt (EuclideanSpace ℝ (Fin 4))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x)
        (rnLorentzianMetric M Q).leviCivitaConnection i j k x =
      rnChristoffel M Q x i j k := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hev := chartMetric_rnLorentzianMetric_eventuallyEq M Q x
  have hchart_val : (rnLorentzianMetric M Q).chartMetric x
      (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x x) = rnMetricBilin M Q x.1 := by
    simpa only [extChartAt_rnExteriorDomain_self] using hev.eq_of_nhds
  have hfderiv_eq : fderiv ℝ ((rnLorentzianMetric M Q).chartMetric x)
      (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x x) = fderiv ℝ (rnMetricBilin M Q) x.1 := by
    simpa only [extChartAt_rnExteriorDomain_self] using hev.fderiv_eq
  rw [(rnLorentzianMetric M Q).isLeviCivitaConnection_leviCivitaConnection.christoffelSymbol_eq
    b (mem_extChartAt_source x) (by simp) i j k, hchart_val, hfderiv_eq]
  rcases (mem_rnExteriorDomain_iff M Q x.1).mp x.2 with ⟨hx1, hlam, hx2, hx2pi⟩
  have hsin : Real.sin (x.1 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx2 hx2pi).ne'
  let d : Fin 4 → ℝ := ![-rnLambda M Q (x.1 1), (rnLambda M Q (x.1 1))⁻¹,
    x.1 1 ^ 2, x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2]
  let dInv : Fin 4 → ℝ := ![-(rnLambda M Q (x.1 1))⁻¹, rnLambda M Q (x.1 1),
    (x.1 1 ^ 2)⁻¹, (x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2)⁻¹]
  have hmat : LinearMap.toMatrix₂ b b (rnMetricBilin M Q x.1).toBilinForm = Matrix.diagonal d := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [rnMetricBilin_apply, b, d]
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal dInv := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext p
    fin_cases p <;> simp [-rnLambda_apply, d, dInv] <;> field_simp [hlam.ne', hx1.ne', hsin]
  have hsum (f : Fin 4 → ℝ) : ∑ l : Fin 4, Matrix.diagonal dInv k l * f l = dInv k * f k := by
    rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [hl.symm])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp
  rw [hmat, hinv, hsum, fderiv_rnMetricBilin_apply_basis M Q x.2 i j k,
    fderiv_rnMetricBilin_apply_basis M Q x.2 j i k,
    fderiv_rnMetricBilin_apply_basis M Q x.2 k i j, rnChristoffel_def]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [-rnLambda_apply, dInv] <;> field_simp [hlam.ne', hx1.ne', hsin]

/-- **Levi-Civita connection on coordinate basis vectors**:
`∇_{∂_i} ∂_j = ∑_k Γᵏᵢⱼ ∂_k` on `rnExteriorDomain M Q`. -/
theorem leviCivitaConnection_rnCoordVector (M Q : ℝ) (x : rnExteriorDomain M Q)
    (i j : Fin 4) :
    (rnLorentzianMetric M Q).leviCivitaConnection (rnCoordVector M Q j) x
        (rnCoordVector M Q i x) =
      ∑ k : Fin 4, rnChristoffel M Q x i j k • rnCoordVector M Q k x := by
  let E4 := EuclideanSpace ℝ (Fin 4)
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let e := trivializationAt E4 (TangentSpace 𝓘(ℝ, E4)) x
  have hcoord_local (l : Fin 4) : rnCoordVector M Q l =ᶠ[𝓝 x] e.localFrame b l := by
    filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x),
      TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
        (I := 𝓘(ℝ, E4)) x] with y hyBase hsymm
    have h1 := hsymm (b l)
    rw [TangentBundle.symmL_model_space,
      TauCeti.Manifold.symmL_basis_eq_localFrame b hyBase l] at h1
    have h2 : NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E4)) y (rnCoordVector M Q l y)) =
        b l := by
      rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply, rnCoordVector_apply]
      ext k; simp [b, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
    exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E4)) y).injective
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1).injective (h2.trans (by rw [h1]; rfl)))
  have hl_self (l : Fin 4) : rnCoordVector M Q l x = e.localFrame b l x :=
    (hcoord_local l).self_of_nhds
  have hdiff_coord : MDiffAt (T% (rnCoordVector M Q j)) x :=
    ((contMDiff_rnCoordVector M Q j).mdifferentiable (by simp)).mdifferentiableAt
  have hdiff_frame : MDiffAt (T% (e.localFrame b j)) x :=
    ((e.contMDiffOn_localFrame_baseSet (I := 𝓘(ℝ, E4)) 1 b j).contMDiffAt
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x))).mdifferentiableAt
      one_ne_zero
  have hexp :
      (rnLorentzianMetric M Q).leviCivitaConnection (e.localFrame b j) x (e.localFrame b i x) =
        ∑ k : Fin 4,
          TauCeti.Manifold.christoffelSymbol 𝓘(ℝ, E4) b e
            (rnLorentzianMetric M Q).leviCivitaConnection i j k x • e.localFrame b k x := by
    simp only [TauCeti.Manifold.christoffelSymbol_apply]
    exact e.eq_sum_localFrameCoeff_smul (I := 𝓘(ℝ, E4)) (b := b)
      (s := fun _ ↦ (rnLorentzianMetric M Q).leviCivitaConnection
        (e.localFrame b j) x (e.localFrame b i x))
      (FiberBundle.mem_baseSet_trivializationAt' x)
  rw [(rnLorentzianMetric M Q).leviCivitaConnection.isCovariantDerivativeOnUniv
    |>.congr_of_eventuallyEq hdiff_coord hdiff_frame Filter.univ_mem (hcoord_local j), hl_self i,
    hexp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [christoffelSymbol_rnLorentzianMetric M Q x i j k, hl_self k]

/-! ### 2. Tetrad Vector Fields, Covariant Derivative `(z3)`, and Signature Factor -/

/-- The orthonormal tetrad vector field `e_{(a)} = e_{(a)}^μ ∂_μ` on `rnExteriorDomain M Q`. -/
def rnTetradVectorField (M Q : ℝ) (a : Fin 4) (y : rnExteriorDomain M Q) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
  ∑ μ : Fin 4, rnTetradInv M Q (y.1 1) (y.1 2) μ a • rnCoordVector M Q μ y

theorem rnTetradVectorField_def (M Q : ℝ) (a : Fin 4) :
    rnTetradVectorField M Q a = fun y ↦
      ∑ μ : Fin 4, rnTetradInv M Q (y.1 1) (y.1 2) μ a • rnCoordVector M Q μ y := by rfl

@[simp]
theorem rnTetradVectorField_eq_smul (M Q : ℝ) (a : Fin 4) (y : rnExteriorDomain M Q) :
    rnTetradVectorField M Q a y =
      rnTetradInv M Q (y.1 1) (y.1 2) a a • rnCoordVector M Q a y := by
  rw [rnTetradVectorField]
  exact Finset.sum_eq_single a (fun μ _ hμ ↦ by simp [rnTetradInv_apply, hμ])
    (fun ha ↦ absurd (Finset.mem_univ a) ha)

private lemma contMDiff_rnTetradInv_diag (M Q : ℝ) (a : Fin 4) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) ∞
      (fun y : rnExteriorDomain M Q ↦ rnTetradInv M Q (y.1 1) (y.1 2) a a) := by
  intro y
  rcases (mem_rnExteriorDomain_iff M Q y.1).mp y.2 with ⟨hy1, hlam, hy2, hy2pi⟩
  have hp1 : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) ↦ (z 1 : ℝ)) y.1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffAt
  have hp2 : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) ↦ (z 2 : ℝ)) y.1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.contDiffAt
  have hcd_sqrt : ContDiffAt ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin 4) ↦ Real.sqrt (rnLambda M Q (z 1))) y.1 :=
    ((contDiffAt_rnLambda (M := M) (Q := Q) hy1.ne').comp y.1 hp1).sqrt hlam.ne'
  have hs := contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (n := ∞) y
  revert a; rw [forall_fin4]; refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((hcd_sqrt.inv (Real.sqrt_pos.mpr hlam).ne').contMDiffAt.comp y
      hs).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by simp [rnTetradInv_apply])
  · exact (hcd_sqrt.contMDiffAt.comp y hs).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp [rnTetradInv_apply])
  · exact ((hp1.inv hy1.ne').contMDiffAt.comp y hs).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp [rnTetradInv_apply])
  · exact (((hp1.mul (Real.contDiff_sin.contDiffAt.comp y.1 hp2)).inv
      (mul_pos hy1 (Real.sin_pos_of_pos_of_lt_pi hy2 hy2pi)).ne').contMDiffAt.comp y
      hs).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by simp [rnTetradInv_apply])

/-- Smoothness of each tetrad vector field `rnTetradVectorField M Q a`. -/
theorem contMDiff_rnTetradVectorField (M Q : ℝ) (a : Fin 4) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).tangent ∞
      (fun y : rnExteriorDomain M Q ↦
        (⟨y, rnTetradVectorField M Q a y⟩ :
          TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (rnExteriorDomain M Q))) := by
  rw [show (fun y : rnExteriorDomain M Q ↦ (⟨y, rnTetradVectorField M Q a y⟩ :
      TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (rnExteriorDomain M Q))) =
      fun y ↦ ⟨y, rnTetradInv M Q (y.1 1) (y.1 2) a a • rnCoordVector M Q a y⟩ from
    funext fun y ↦ by simp [rnTetradVectorField_eq_smul]]
  exact (contMDiff_rnTetradInv_diag M Q a).smul_section (contMDiff_rnCoordVector M Q a)

/-- Metric pairing `g(e_{(b)}, ∂_ν) = η_b e^{(b)}_ν` in the `(-, +, +, +)` signature. -/
theorem rnLorentzianMetric_tetrad_coordVector (M Q : ℝ) (b ν : Fin 4)
    (x : rnExteriorDomain M Q) :
    rnLorentzianMetric M Q x (rnTetradVectorField M Q b x) (rnCoordVector M Q ν x) =
      minkowskiSign b * rnTetrad M Q (x.1 1) (x.1 2) b ν := by
  rw [rnTetradVectorField_eq_smul, ContinuousLinearMap.map_smul₂, smul_eq_mul,
    rnLorentzianMetric_basis_eq_sum_tetrad]
  rcases (mem_rnExteriorDomain_iff M Q x.1).mp x.2 with ⟨hx1, hlam, hx2, hx2pi⟩
  have hsin := (Real.sin_pos_of_pos_of_lt_pi hx2 hx2pi).ne'
  have hsqrt := (Real.sqrt_pos.mpr hlam).ne'
  fin_cases b <;> fin_cases ν <;>
    simp [-rnLambda_apply, minkowskiSign_apply, rnTetrad_apply, rnTetradInv_apply,
      Matrix.diagonal_apply] <;> field_simp [hsqrt, hx1.ne', hsin]

/-- Covariant derivative components `g(∇_{∂_μ} e_{(b)}, ∂_ν)` of the orthonormal tetrad fields
with respect to the `(-, +, +, +)` Levi-Civita connection of `rnLorentzianMetric M Q`. -/
def rnTetradCovDerivMetric (M Q : ℝ) (b ν μ : Fin 4) (x : rnExteriorDomain M Q) : ℝ :=
  rnLorentzianMetric M Q x
    ((rnLorentzianMetric M Q).leviCivitaConnection (rnTetradVectorField M Q b) x
      (rnCoordVector M Q μ x))
    (rnCoordVector M Q ν x)

theorem rnTetradCovDerivMetric_def (M Q : ℝ) (b ν μ : Fin 4) (x : rnExteriorDomain M Q) :
    rnTetradCovDerivMetric M Q b ν μ x = rnLorentzianMetric M Q x
      ((rnLorentzianMetric M Q).leviCivitaConnection (rnTetradVectorField M Q b) x
        (rnCoordVector M Q μ x)) (rnCoordVector M Q ν x) := by rfl

private lemma hasFDerivAt_rnTetrad (M Q : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ rnExteriorDomain M Q) (b ν : Fin 4) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ rnTetrad M Q (z 1) (z 2) b ν)
      (if b ≠ ν then 0 else
        match b.1 with
        | 0 => (deriv (rnLambda M Q) (x 1) / (2 * Real.sqrt (rnLambda M Q (x 1)))) •
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
        | 1 => (-(deriv (rnLambda M Q) (x 1) / (2 * Real.sqrt (rnLambda M Q (x 1)))) /
            rnLambda M Q (x 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
        | 2 => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
        | 3 => Real.sin (x 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) +
            (x 1 * Real.cos (x 2)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
        | _ => 0) x := by
  by_cases hbv : b ≠ ν
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbv h),
      show (fun z : EuclideanSpace ℝ (Fin 4) ↦ rnTetrad M Q (z 1) (z 2) b ν) = 0 from
        funext fun z ↦ by simp [rnTetrad_apply, hbv]]
    exact hasFDerivAt_const (0 : ℝ) x
  push Not at hbv; subst hbv
  rcases (mem_rnExteriorDomain_iff M Q x).mp hx with ⟨hx1, hlam, -, -⟩
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 1 : ℝ))
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt
  have hp2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 2 : ℝ))
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt
  have hlamd : HasDerivAt (rnLambda M Q) (deriv (rnLambda M Q) (x 1)) (x 1) := by
    rw [deriv_rnLambda hx1.ne']; exact hasDerivAt_rnLambda hx1.ne'
  have hsqrtd := hlamd.sqrt hlam.ne'
  revert b; rw [forall_fin4]; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (fun z : EuclideanSpace ℝ (Fin 4) ↦ rnTetrad M Q (z 1) (z 2) 0 0) =
        (fun s ↦ Real.sqrt (rnLambda M Q s)) ∘ fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 1 : ℝ) from
        funext fun z ↦ by simp [rnTetrad_apply]]
    exact hsqrtd.comp_hasFDerivAt x hp1
  · have hder : -(deriv (rnLambda M Q) (x 1) / (2 * Real.sqrt (rnLambda M Q (x 1)))) /
        Real.sqrt (rnLambda M Q (x 1)) ^ 2 =
        -(deriv (rnLambda M Q) (x 1) / (2 * Real.sqrt (rnLambda M Q (x 1)))) /
          rnLambda M Q (x 1) := by rw [Real.sq_sqrt hlam.le]
    rw [show (fun z : EuclideanSpace ℝ (Fin 4) ↦ rnTetrad M Q (z 1) (z 2) 1 1) =
        (fun s ↦ (Real.sqrt (rnLambda M Q s))⁻¹) ∘
          fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 1 : ℝ) from
        funext fun z ↦ by simp [rnTetrad_apply], ← hder]
    exact (hsqrtd.inv (Real.sqrt_pos.mpr hlam).ne').comp_hasFDerivAt x hp1
  · rw [show (fun z : EuclideanSpace ℝ (Fin 4) ↦ rnTetrad M Q (z 1) (z 2) 2 2) =
        fun z ↦ (z 1 : ℝ) from funext fun z ↦ by simp [rnTetrad_apply]]
    exact hp1
  · have hsin := HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_sin (x 2)) hp2
    rw [show (fun z : EuclideanSpace ℝ (Fin 4) ↦ rnTetrad M Q (z 1) (z 2) 3 3) =
        (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 1 : ℝ)) *
          (Real.sin ∘ fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 2 : ℝ)) from
        funext fun z ↦ by simp [rnTetrad_apply]]
    convert hp1.mul hsin using 1; ext v; simp; ring

private lemma fderiv_rnTetrad_single (M Q : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ rnExteriorDomain M Q) (b ν μ : Fin 4) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ rnTetrad M Q (z 1) (z 2) b ν) x
        (EuclideanSpace.single μ 1) =
      if b ≠ ν then 0 else
        match b.1, μ.1 with
        | 0, 1 => deriv (rnLambda M Q) (x 1) / (2 * Real.sqrt (rnLambda M Q (x 1)))
        | 1, 1 => -(deriv (rnLambda M Q) (x 1) / (2 * Real.sqrt (rnLambda M Q (x 1)))) /
            rnLambda M Q (x 1)
        | 2, 1 => 1
        | 3, 1 => Real.sin (x 2)
        | 3, 2 => x 1 * Real.cos (x 2)
        | _, _ => 0 := by
  rw [(hasFDerivAt_rnTetrad M Q hx b ν).fderiv]
  by_cases hbv : b ≠ ν
  · simp [hbv]
  push Not at hbv; subst hbv; fin_cases b <;> fin_cases μ <;> simp

/-- Exact formula for `rnTetradCovDerivMetric` via metric compatibility of the Levi-Civita
connection: `g(∇_{∂_μ} e_{(b)}, ∂_ν) = η_b (∂_μ(e^{(b)}_ν) - ∑_ρ Γ^ρ_{μν} e^{(b)}_ρ)`. -/
theorem rnTetradCovDerivMetric_eq (M Q : ℝ) (b ν μ : Fin 4) (x : rnExteriorDomain M Q) :
    rnTetradCovDerivMetric M Q b ν μ x =
      minkowskiSign b *
        (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ rnTetrad M Q (z 1) (z 2) b ν) x.1
            (EuclideanSpace.single μ 1) -
          ∑ ρ : Fin 4, rnChristoffel M Q x μ ν ρ * rnTetrad M Q (x.1 1) (x.1 2) b ρ) := by
  let E4 := EuclideanSpace ℝ (Fin 4)
  let g := rnLorentzianMetric M Q
  have hcompat := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    ((contMDiff_rnTetradVectorField M Q b).mdifferentiable (by simp)).mdifferentiableAt
    ((contMDiff_rnCoordVector M Q ν).mdifferentiable (by simp)).mdifferentiableAt
    (rnCoordVector M Q μ x)
  have hfun : (fun y ↦ g y (rnTetradVectorField M Q b y) (rnCoordVector M Q ν y)) =
      (fun z : E4 ↦ minkowskiSign b * rnTetrad M Q (z 1) (z 2) b ν) ∘ Subtype.val :=
    funext fun y ↦ rnLorentzianMetric_tetrad_coordVector M Q b ν y
  have hdiff_tet := (hasFDerivAt_rnTetrad M Q x.2 b ν).differentiableAt
  have hsub := (contMDiff_subtype_val x).mdifferentiableAt (I := 𝓘(ℝ, E4)) one_ne_zero
  have hlhs :
      mvfderiv 𝓘(ℝ, E4) (fun y ↦ g y (rnTetradVectorField M Q b y) (rnCoordVector M Q ν y))
          x (rnCoordVector M Q μ x) =
        minkowskiSign b *
          fderiv ℝ (fun z : E4 ↦ rnTetrad M Q (z 1) (z 2) b ν) x.1 (EuclideanSpace.single μ 1) := by
    rw [hfun, TauCeti.mvfderiv_comp_apply_of_differentiableAt (hdiff_tet.const_mul _) hsub,
      TauCeti.Manifold.mvfderiv_subtype_val_apply,
      (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) x.1 (rnCoordVector M Q μ x)).symm.trans
        (rnCoordVector_apply M Q μ x),
      fderiv_const_mul hdiff_tet (minkowskiSign b), smul_apply, smul_eq_mul]
  have hrhs :
      g x (rnTetradVectorField M Q b x)
          (g.leviCivitaConnection (rnCoordVector M Q ν) x (rnCoordVector M Q μ x)) =
        minkowskiSign b *
          ∑ ρ : Fin 4, rnChristoffel M Q x μ ν ρ * rnTetrad M Q (x.1 1) (x.1 2) b ρ := by
    rw [leviCivitaConnection_rnCoordVector, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [map_smul, smul_eq_mul, rnLorentzianMetric_tetrad_coordVector]; ring
  rw [rnTetradCovDerivMetric_def]
  change g x (g.leviCivitaConnection (rnTetradVectorField M Q b) x (rnCoordVector M Q μ x))
      (rnCoordVector M Q ν x) = _
  linarith [hcompat, hlhs, hrhs]

/-- Tetrad covariant derivative `e_{(b)ν;μ}` in the `(+, -, -, -)` Clifford signature
`-minkowskiSign = minkowskiEta`, corresponding to `-rnLorentzianMetric M Q` (which shares the
same Levi-Civita connection and Christoffel symbols as `rnLorentzianMetric M Q`). -/
def rnTetradCovDerivClifford (M Q : ℝ) (b ν μ : Fin 4) (x : rnExteriorDomain M Q) : ℝ :=
  -rnTetradCovDerivMetric M Q b ν μ x

theorem rnTetradCovDerivClifford_def (M Q : ℝ) (b ν μ : Fin 4) (x : rnExteriorDomain M Q) :
    rnTetradCovDerivClifford M Q b ν μ x = -rnTetradCovDerivMetric M Q b ν μ x := by rfl

theorem rnTetradCovDerivMetric_eq_neg_clifford (M Q : ℝ) (b ν μ : Fin 4)
    (x : rnExteriorDomain M Q) :
    rnTetradCovDerivMetric M Q b ν μ x = -rnTetradCovDerivClifford M Q b ν μ x := by
  rw [rnTetradCovDerivClifford_def, neg_neg]

theorem rnTetradCovDerivClifford_eq (M Q : ℝ) (b ν μ : Fin 4) (x : rnExteriorDomain M Q) :
    rnTetradCovDerivClifford M Q b ν μ x =
      (-minkowskiSign b) *
        (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 4) ↦ rnTetrad M Q (z 1) (z 2) b ν) x.1
            (EuclideanSpace.single μ 1) -
          ∑ ρ : Fin 4, rnChristoffel M Q x μ ν ρ * rnTetrad M Q (x.1 1) (x.1 2) b ρ) := by
  rw [rnTetradCovDerivClifford_def, rnTetradCovDerivMetric_eq]; ring

/-! ### 3. Spin Connection `(z3)` and Curved Dirac Operator `(z2) ⇒ (z5)` -/

/-- The Dirac spin connection matrices `Γ_μ = (1/4) γᵃ γᵇ e_{(a)}^ν e_{(b)ν;μ}` from `(z3)`
in the `(+, -, -, -)` Clifford signature matching `diracGamma`. -/
def rnSpinConnection (M Q : ℝ) (μ : Fin 4) (x : rnExteriorDomain M Q) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 / 4 : ℝ) : ℂ) • ∑ a : Fin 4, ∑ b : Fin 4, ∑ ν : Fin 4,
    ((rnTetradCovDerivClifford M Q b ν μ x *
      rnTetradInv M Q (x.1 1) (x.1 2) ν a : ℝ) : ℂ) • (diracGamma a * diracGamma b)

theorem rnSpinConnection_def (M Q : ℝ) (μ : Fin 4) (x : rnExteriorDomain M Q) :
    rnSpinConnection M Q μ x =
      ((1 / 4 : ℝ) : ℂ) • ∑ a : Fin 4, ∑ b : Fin 4, ∑ ν : Fin 4,
        ((rnTetradCovDerivClifford M Q b ν μ x *
          rnTetradInv M Q (x.1 1) (x.1 2) ν a : ℝ) : ℂ) • (diracGamma a * diracGamma b) := by rfl

/-- Spin connection formed directly with `rnTetradCovDerivMetric` in `(-, +, +, +)` metric sign,
which equals `-rnSpinConnection M Q μ x`. -/
def rnSpinConnectionMetricSign (M Q : ℝ) (μ : Fin 4) (x : rnExteriorDomain M Q) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 / 4 : ℝ) : ℂ) • ∑ a : Fin 4, ∑ b : Fin 4, ∑ ν : Fin 4,
    ((rnTetradCovDerivMetric M Q b ν μ x *
      rnTetradInv M Q (x.1 1) (x.1 2) ν a : ℝ) : ℂ) • (diracGamma a * diracGamma b)

theorem rnSpinConnectionMetricSign_eq_neg (M Q : ℝ) (μ : Fin 4) (x : rnExteriorDomain M Q) :
    rnSpinConnectionMetricSign M Q μ x = -rnSpinConnection M Q μ x := by
  simp only [rnSpinConnectionMetricSign, rnSpinConnection,
    rnTetradCovDerivMetric_eq_neg_clifford, neg_mul, Complex.ofReal_neg, neg_smul,
    Finset.sum_neg_distrib, smul_neg]

private lemma diracGamma_mul_comm_neg {a b : Fin 4} (hab : a ≠ b) :
    diracGamma a * diracGamma b = -(diracGamma b * diracGamma a) :=
  eq_neg_of_add_eq_zero_left <| by simpa [hab] using diracGamma_anticomm a b

private lemma rnSpinConnection_eq_sum_diag (M Q : ℝ) (μ : Fin 4) (x : rnExteriorDomain M Q) :
    rnSpinConnection M Q μ x =
      ((1 / 4 : ℝ) : ℂ) • ∑ a : Fin 4, ∑ b : Fin 4,
        ((rnTetradCovDerivClifford M Q b a μ x *
          rnTetradInv M Q (x.1 1) (x.1 2) a a : ℝ) : ℂ) • (diracGamma a * diracGamma b) := by
  rw [rnSpinConnection_def]; congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  exact Finset.sum_eq_single a (fun ν _ hν ↦ by simp [rnTetradInv_apply, hν])
    (fun ha ↦ absurd (Finset.mem_univ a) ha)

private lemma rnTetradCovDerivClifford_eval (M Q : ℝ) (x : rnExteriorDomain M Q)
    (b a μ : Fin 4) :
    rnTetradCovDerivClifford M Q b a μ x =
      (-minkowskiSign b) *
        ((if b ≠ a then 0 else
          match b.1, μ.1 with
          | 0, 1 => deriv (rnLambda M Q) (x.1 1) / (2 * Real.sqrt (rnLambda M Q (x.1 1)))
          | 1, 1 => -(deriv (rnLambda M Q) (x.1 1) / (2 * Real.sqrt (rnLambda M Q (x.1 1)))) /
              rnLambda M Q (x.1 1)
          | 2, 1 => 1
          | 3, 1 => Real.sin (x.1 2)
          | 3, 2 => x.1 1 * Real.cos (x.1 2)
          | _, _ => 0) -
          rnChristoffel M Q x μ a b * rnTetrad M Q (x.1 1) (x.1 2) b b) := by
  rw [rnTetradCovDerivClifford_eq, fderiv_rnTetrad_single M Q x.2 b a μ]; congr 2
  exact Finset.sum_eq_single b (fun ρ _ hρ ↦ by simp [rnTetrad_apply, hρ.symm])
    (fun hb ↦ absurd (Finset.mem_univ b) hb)

private lemma rnSpinCoeff_eq (M Q : ℝ) (x : rnExteriorDomain M Q) (μ a b : Fin 4) :
    rnTetradCovDerivClifford M Q b a μ x * rnTetradInv M Q (x.1 1) (x.1 2) a a =
      if μ = 0 then
        if a = 0 ∧ b = 1 then deriv (rnLambda M Q) (x.1 1) / 2
        else if a = 1 ∧ b = 0 then -(deriv (rnLambda M Q) (x.1 1) / 2) else 0
      else if μ = 2 then
        if a = 1 ∧ b = 2 then Real.sqrt (rnLambda M Q (x.1 1))
        else if a = 2 ∧ b = 1 then -Real.sqrt (rnLambda M Q (x.1 1)) else 0
      else if μ = 3 then
        if a = 1 ∧ b = 3 then Real.sqrt (rnLambda M Q (x.1 1)) * Real.sin (x.1 2)
        else if a = 3 ∧ b = 1 then -(Real.sqrt (rnLambda M Q (x.1 1)) * Real.sin (x.1 2))
        else if a = 2 ∧ b = 3 then Real.cos (x.1 2)
        else if a = 3 ∧ b = 2 then -Real.cos (x.1 2) else 0
      else 0 := by
  rcases (mem_rnExteriorDomain_iff M Q x.1).mp x.2 with ⟨hx1, hlam, hx2, hx2pi⟩
  have hsin := (Real.sin_pos_of_pos_of_lt_pi hx2 hx2pi).ne'
  have hsqrt := (Real.sqrt_pos.mpr hlam).ne'
  have hlsq := Real.sq_sqrt hlam.le
  rw [rnTetradCovDerivClifford_eval]
  fin_cases μ <;> fin_cases a <;> fin_cases b <;>
    simp only [Fin.coe_ofNat_eq_mod, Fin.isValue, Fin.mk_one, Fin.reduceEq, Fin.reduceFinMk,
      Fin.zero_eta, Nat.mod_succ, Nat.one_mod, Nat.reduceAdd, Nat.reduceMod, Nat.succ_eq_add_one,
      Nat.zero_mod, _root_.mul_inv_rev, and_false, and_self, and_true, cons_val, cons_val_one,
      cons_val_zero, diagonal_apply_eq, minkowskiSign_apply, mul_neg, mul_zero, ne_eq, neg_inj,
      neg_mul, neg_neg, neg_sub, not_false_eq_true, not_true_eq_false, one_div, one_mul,
      one_ne_zero, rnChristoffel_def, rnTetradInv_apply, rnTetrad_apply, sub_neg_eq_add,
      sub_self, zero_add, zero_mul, zero_ne_one, zero_sub, ↓reduceIte] <;>
    field_simp [hx1.ne', hlam.ne', hsin, hsqrt] <;> (try simp only [hlsq]) <;> ring

/-- Exact spin connection `Γ₀ = (λ'/4) γ⁰ γ¹`. -/
theorem rnSpinConnection_zero (M Q : ℝ) (x : rnExteriorDomain M Q) :
    rnSpinConnection M Q 0 x =
      ((deriv (rnLambda M Q) (x.1 1) / 4 : ℝ) : ℂ) • (diracGamma 0 * diracGamma 1) := by
  have h10 := diracGamma_mul_comm_neg (by decide : (1 : Fin 4) ≠ 0)
  rw [rnSpinConnection_eq_sum_diag]; simp_rw [rnSpinCoeff_eq]
  simp only [Fin.sum_univ_four, ↓reduceIte, Fin.reduceEq, and_true, and_false,
    Complex.ofReal_zero, zero_smul, add_zero, zero_add, h10, Complex.ofReal_neg, neg_smul,
    smul_neg, neg_neg]
  rw [← two_smul ℂ, smul_smul, smul_smul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]; congr 2; ring

/-- Exact spin connection `Γ₁ = 0`. -/
theorem rnSpinConnection_one (M Q : ℝ) (x : rnExteriorDomain M Q) :
    rnSpinConnection M Q 1 x = 0 := by
  rw [rnSpinConnection_eq_sum_diag]; simp_rw [rnSpinCoeff_eq]; simp

/-- Exact spin connection `Γ₂ = (√λ / 2) γ¹ γ²`. -/
theorem rnSpinConnection_two (M Q : ℝ) (x : rnExteriorDomain M Q) :
    rnSpinConnection M Q 2 x =
      ((Real.sqrt (rnLambda M Q (x.1 1)) / 2 : ℝ) : ℂ) • (diracGamma 1 * diracGamma 2) := by
  have h21 := diracGamma_mul_comm_neg (by decide : (2 : Fin 4) ≠ 1)
  rw [rnSpinConnection_eq_sum_diag]; simp_rw [rnSpinCoeff_eq]
  simp only [Fin.sum_univ_four, ↓reduceIte, Fin.reduceEq, and_true, and_false,
    Complex.ofReal_zero, zero_smul, add_zero, zero_add, h21, Complex.ofReal_neg, neg_smul,
    smul_neg, neg_neg]
  rw [← two_smul ℂ, smul_smul, smul_smul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]; congr 2; ring

/-- Exact spin connection `Γ₃ = ((√λ sin θ) / 2) γ¹ γ³ + (cos θ / 2) γ² γ³`. -/
theorem rnSpinConnection_three (M Q : ℝ) (x : rnExteriorDomain M Q) :
    rnSpinConnection M Q 3 x =
      ((Real.sqrt (rnLambda M Q (x.1 1)) * Real.sin (x.1 2) / 2 : ℝ) : ℂ) •
        (diracGamma 1 * diracGamma 3) +
      ((Real.cos (x.1 2) / 2 : ℝ) : ℂ) • (diracGamma 2 * diracGamma 3) := by
  have h31 := diracGamma_mul_comm_neg (by decide : (3 : Fin 4) ≠ 1)
  have h32 := diracGamma_mul_comm_neg (by decide : (3 : Fin 4) ≠ 2)
  rw [rnSpinConnection_eq_sum_diag]; simp_rw [rnSpinCoeff_eq]
  simp only [Fin.sum_univ_four, ↓reduceIte, Fin.reduceEq, and_true, and_false,
    Complex.ofReal_zero, zero_smul, add_zero, zero_add, h31, h32, Complex.ofReal_neg, neg_smul,
    smul_neg, neg_neg]
  rw [← two_smul ℂ, smul_smul, smul_add, smul_smul, smul_smul]
  simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]; congr 2 <;> congr 1 <;> ring

/-- Curved spacetime coordinate gamma matrices `γ^μ = e_{(a)}^μ γ^{(a)}`. -/
def rnCurvedGamma (M Q : ℝ) (μ : Fin 4) (x : rnExteriorDomain M Q) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ a : Fin 4, ((rnTetradInv M Q (x.1 1) (x.1 2) μ a : ℝ) : ℂ) • diracGamma a

theorem rnCurvedGamma_def (M Q : ℝ) (μ : Fin 4) (x : rnExteriorDomain M Q) :
    rnCurvedGamma M Q μ x =
      ∑ a : Fin 4, ((rnTetradInv M Q (x.1 1) (x.1 2) μ a : ℝ) : ℂ) • diracGamma a := by rfl

@[simp]
theorem rnCurvedGamma_eq_smul (M Q : ℝ) (μ : Fin 4) (x : rnExteriorDomain M Q) :
    rnCurvedGamma M Q μ x =
      ((rnTetradInv M Q (x.1 1) (x.1 2) μ μ : ℝ) : ℂ) • diracGamma μ := by
  rw [rnCurvedGamma_def]
  exact Finset.sum_eq_single μ (fun a _ ha ↦ by simp [rnTetradInv_apply, ha.symm])
    (fun hμ ↦ absurd (Finset.mem_univ μ) hμ)

/-- Curved Clifford anticommutation relation `{γ^μ, γ^ν} = -2 g^{μν} I₄` in the
`(+, -, -, -)` Clifford signature relative to the `(-, +, +, +)` metric `rnLorentzianMetric`. -/
theorem rnCurvedGamma_anticomm (M Q : ℝ) (x : rnExteriorDomain M Q) (μ ν : Fin 4) :
    rnCurvedGamma M Q μ x * rnCurvedGamma M Q ν x +
      rnCurvedGamma M Q ν x * rnCurvedGamma M Q μ x =
      (if μ = ν then
        (((-2 : ℝ) * (rnLorentzianMetric M Q x (rnCoordVector M Q μ x)
          (rnCoordVector M Q μ x))⁻¹ : ℝ) : ℂ)
      else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [rnCurvedGamma_eq_smul, rnCurvedGamma_eq_smul, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, mul_comm (rnTetradInv M Q (x.1 1) (x.1 2) ν ν), ← smul_add,
    diracGamma_anticomm]
  by_cases hμν : μ = ν
  · subst hμν
    rw [rnLorentzianMetric_basis_eq_sum_tetrad]; simp only [↓reduceIte, smul_smul]; congr 1
    fin_cases μ <;>
      simp [-rnLambda_apply, minkowskiEta_zero, minkowskiEta_one, minkowskiEta_two,
        minkowskiEta_three, minkowskiSign_apply, rnTetrad_apply, rnTetradInv_apply,
        Fin.sum_univ_four] <;> ring
  · simp [hμν]

private lemma diracGamma_sandwich {a b : Fin 4} (hab : b ≠ a) (hb : minkowskiEta b = -1) :
    diracGamma b * (diracGamma a * diracGamma b) = diracGamma a := by
  rw [← mul_assoc, diracGamma_mul_comm_neg hab, neg_mul, mul_assoc, diracGamma_sq b, hb,
    neg_smul, one_smul, mul_neg, mul_one, neg_neg]

private lemma rnTetradInv_diag (M Q r θ : ℝ) :
    rnTetradInv M Q r θ 0 0 = (Real.sqrt (rnLambda M Q r))⁻¹ ∧
    rnTetradInv M Q r θ 1 1 = Real.sqrt (rnLambda M Q r) ∧
    rnTetradInv M Q r θ 2 2 = r⁻¹ ∧
    rnTetradInv M Q r θ 3 3 = (r * Real.sin θ)⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [rnTetradInv_apply]

/-- Summed spin-connection contraction `∑_μ γ^μ Γ_μ` appearing in `(z5)`:
`√λ (1/r + λ'/(4λ)) γ¹ + (cos θ / (2 r sin θ)) γ²`. -/
theorem sum_rnCurvedGamma_mul_rnSpinConnection_eq (M Q : ℝ) (x : rnExteriorDomain M Q) :
    ∑ μ : Fin 4, rnCurvedGamma M Q μ x * rnSpinConnection M Q μ x =
      ((Real.sqrt (rnLambda M Q (x.1 1)) *
          (1 / x.1 1 + deriv (rnLambda M Q) (x.1 1) / (4 * rnLambda M Q (x.1 1))) : ℝ) : ℂ) •
        diracGamma 1 +
      ((Real.cos (x.1 2) / (2 * x.1 1 * Real.sin (x.1 2)) : ℝ) : ℂ) • diracGamma 2 := by
  rcases (mem_rnExteriorDomain_iff M Q x.1).mp x.2 with ⟨hx1, hlam, hx2, hx2pi⟩
  have hsin := (Real.sin_pos_of_pos_of_lt_pi hx2 hx2pi).ne'
  have hsqrt := (Real.sqrt_pos.mpr hlam).ne'
  have g001 : diracGamma 0 * (diracGamma 0 * diracGamma 1) = diracGamma 1 := by
    rw [← mul_assoc, diracGamma_sq 0, minkowskiEta_zero, one_smul, one_mul]
  have g212 := diracGamma_sandwich (by decide : (2 : Fin 4) ≠ 1) minkowskiEta_two
  have g313 := diracGamma_sandwich (by decide : (3 : Fin 4) ≠ 1) minkowskiEta_three
  have g323 := diracGamma_sandwich (by decide : (3 : Fin 4) ≠ 2) minkowskiEta_three
  rcases rnTetradInv_diag M Q (x.1 1) (x.1 2) with ⟨hi0, -, hi2, hi3⟩
  rw [Fin.sum_univ_four, rnCurvedGamma_eq_smul, rnCurvedGamma_eq_smul, rnCurvedGamma_eq_smul,
    rnCurvedGamma_eq_smul, rnSpinConnection_zero, rnSpinConnection_one, rnSpinConnection_two,
    rnSpinConnection_three, hi0, hi2, hi3]
  conv_lhs =>
    simp only [mul_zero, add_zero, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      g001, g212, g313, g323, ← Complex.ofReal_mul]
  have hc1 :
      ((deriv (rnLambda M Q) (x.1 1) / 4 * (Real.sqrt (rnLambda M Q (x.1 1)))⁻¹ +
          Real.sqrt (rnLambda M Q (x.1 1)) / 2 * (x.1 1)⁻¹ +
          Real.sqrt (rnLambda M Q (x.1 1)) * Real.sin (x.1 2) / 2 *
            (x.1 1 * Real.sin (x.1 2))⁻¹ : ℝ) : ℂ) =
        ((Real.sqrt (rnLambda M Q (x.1 1)) *
            (1 / x.1 1 + deriv (rnLambda M Q) (x.1 1) / (4 * rnLambda M Q (x.1 1))) : ℝ) : ℂ) := by
    congr 1; field_simp [hsqrt, hx1.ne', hsin, hlam.ne']; rw [Real.sq_sqrt hlam.le]; ring
  have hc2 : ((Real.cos (x.1 2) / 2 * (x.1 1 * Real.sin (x.1 2))⁻¹ : ℝ) : ℂ) =
      ((Real.cos (x.1 2) / (2 * x.1 1 * Real.sin (x.1 2)) : ℝ) : ℂ) := by
    congr 1; field_simp [hx1.ne', hsin]
  rw [← hc1, ← hc2, Complex.ofReal_add, Complex.ofReal_add, add_smul, add_smul]; abel

/-- The intrinsic curved-spacetime Dirac operator `(z2)` on `rnExteriorDomain M Q` (with `-m`
moved outside `i ∑_μ γ^μ (...)` relative to `(z2)`, matching `(z5)` once `i` is restored in
`(z5)` with electrostatic four-potential `A = (A₀, 0, 0, 0)`):
`i ∑_μ γ^μ (∂_μ + i q A₀ δ_{μ0} + Γ_μ) ψ - m ψ`. -/
def diracCurvedOp (M Q : ℝ) (qA0 : ℝ → ℝ) (m : ℝ)
    (ψ : rnExteriorDomain M Q → Fin 4 → ℂ) (x : rnExteriorDomain M Q) : Fin 4 → ℂ :=
  Complex.I • ∑ μ : Fin 4, rnCurvedGamma M Q μ x *ᵥ
    (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ψ x (rnCoordVector M Q μ x) +
      (if μ = 0 then (Complex.I * (qA0 (x.1 1) : ℂ)) • ψ x else 0) +
      rnSpinConnection M Q μ x *ᵥ ψ x) -
    (m : ℂ) • ψ x

theorem diracCurvedOp_def (M Q : ℝ) (qA0 : ℝ → ℝ) (m : ℝ)
    (ψ : rnExteriorDomain M Q → Fin 4 → ℂ) (x : rnExteriorDomain M Q) :
    diracCurvedOp M Q qA0 m ψ x =
      Complex.I • ∑ μ : Fin 4, rnCurvedGamma M Q μ x *ᵥ
        (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ψ x (rnCoordVector M Q μ x) +
          (if μ = 0 then (Complex.I * (qA0 (x.1 1) : ℂ)) • ψ x else 0) +
          rnSpinConnection M Q μ x *ᵥ ψ x) - (m : ℂ) • ψ x := by rfl

private lemma fderiv_coord_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin 4) → F} {x : EuclideanSpace ℝ (Fin 4)}
    (hg : DifferentiableAt ℝ g x) (μ : Fin 4) :
    fderiv ℝ g x (EuclideanSpace.single μ 1) =
      deriv (fun s : ℝ ↦ g (x + (s - x μ) • EuclideanSpace.single μ 1)) (x μ) := by
  have hc : HasDerivAt (fun s : ℝ ↦ x + (s - x μ) • EuclideanSpace.single μ 1)
      (EuclideanSpace.single μ (1 : ℝ)) (x μ) := by
    have h0 : HasDerivAt (fun s : ℝ ↦ (s - x μ) • EuclideanSpace.single μ (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single μ (1 : ℝ)) (x μ) :=
      ((hasDerivAt_id (x μ)).sub_const (x μ)).smul_const _
    simpa only [one_smul] using h0.const_add x
  have hg' : HasFDerivAt g (fderiv ℝ g x) (x + (x μ - x μ) • EuclideanSpace.single μ (1 : ℝ)) := by
    simpa [sub_self] using hg.hasFDerivAt
  exact (hg'.comp_hasDerivAt (x μ) hc).deriv.symm

/-- Exact equivalence `(z2) ⇒ (z5)`: on `rnExteriorDomain M Q`, the intrinsic curved-spacetime
Dirac operator `diracCurvedOp` coincides with the spherical Dirac operator `diracSphericalOp`. -/
theorem diracCurvedOp_eq_diracSphericalOp (M Q : ℝ) (qA0 : ℝ → ℝ) (m : ℝ)
    (ψ : ℝ → ℝ → ℝ → ℝ → Fin 4 → ℂ) (x : rnExteriorDomain M Q)
    (hψ : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ ψ (y 0) (y 1) (y 2) (y 3)) x.1) :
    diracCurvedOp M Q qA0 m (fun y ↦ ψ (y.1 0) (y.1 1) (y.1 2) (y.1 3)) x =
      diracSphericalOp (rnLambda M Q) qA0 m ψ (x.1 0) (x.1 1) (x.1 2) (x.1 3) := by
  let g : EuclideanSpace ℝ (Fin 4) → Fin 4 → ℂ := fun y ↦ ψ (y 0) (y 1) (y 2) (y 3)
  have hsub : MDiffAt (Subtype.val : rnExteriorDomain M Q → EuclideanSpace ℝ (Fin 4)) x :=
    (contMDiff_subtype_val x).mdifferentiableAt one_ne_zero
  have hd (μ : Fin 4) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (g ∘ Subtype.val) x (rnCoordVector M Q μ x) =
        fderiv ℝ g x.1 (EuclideanSpace.single μ 1) := by
    rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hψ hsub,
      TauCeti.Manifold.mvfderiv_subtype_val_apply,
      (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) x.1 (rnCoordVector M Q μ x)).symm.trans
        (rnCoordVector_apply M Q μ x)]
  have hd0 : fderiv ℝ g x.1 (EuclideanSpace.single 0 1) =
      deriv (fun s ↦ ψ s (x.1 1) (x.1 2) (x.1 3)) (x.1 0) := by
    rw [fderiv_coord_line hψ 0]; congr 1; ext s; simp
  have hd1 : fderiv ℝ g x.1 (EuclideanSpace.single 1 1) =
      deriv (fun s ↦ ψ (x.1 0) s (x.1 2) (x.1 3)) (x.1 1) := by
    rw [fderiv_coord_line hψ 1]; congr 1; ext s; simp
  have hd2 : fderiv ℝ g x.1 (EuclideanSpace.single 2 1) =
      deriv (fun s ↦ ψ (x.1 0) (x.1 1) s (x.1 3)) (x.1 2) := by
    rw [fderiv_coord_line hψ 2]; congr 1; ext s; simp
  have hd3 : fderiv ℝ g x.1 (EuclideanSpace.single 3 1) =
      deriv (fun s ↦ ψ (x.1 0) (x.1 1) (x.1 2) s) (x.1 3) := by
    rw [fderiv_coord_line hψ 3]; congr 1; ext s; simp
  rcases rnTetradInv_diag M Q (x.1 1) (x.1 2) with ⟨hi0, hi1, hi2, hi3⟩
  rw [diracCurvedOp_def, diracSphericalOp_def]
  change Complex.I • ∑ μ : Fin 4, rnCurvedGamma M Q μ x *ᵥ
      (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (g ∘ Subtype.val) x (rnCoordVector M Q μ x) +
        (if μ = 0 then (Complex.I * (qA0 (x.1 1) : ℂ)) • g x.1 else 0) +
        rnSpinConnection M Q μ x *ᵥ g x.1) - (m : ℂ) • g x.1 = _
  simp_rw [Matrix.mulVec_add, Finset.sum_add_distrib, Matrix.mulVec_mulVec, ← Matrix.sum_mulVec,
    sum_rnCurvedGamma_mul_rnSpinConnection_eq, hd]
  rw [Fin.sum_univ_four, Fin.sum_univ_four, hd0, hd1, hd2, hd3, rnCurvedGamma_eq_smul,
    rnCurvedGamma_eq_smul, rnCurvedGamma_eq_smul, rnCurvedGamma_eq_smul, hi0, hi1, hi2, hi3]
  rcases (mem_rnExteriorDomain_iff M Q x.1).mp x.2 with ⟨hx1, -, hx2, hx2pi⟩
  simp only [one_div, ↓reduceIte, Fin.reduceEq, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_zero, add_zero]
  have hcos : (((x.1 1)⁻¹ : ℝ) : ℂ) * ((Real.cos (x.1 2) / (2 * Real.sin (x.1 2)) : ℝ) : ℂ) =
      ((Real.cos (x.1 2) / (2 * x.1 1 * Real.sin (x.1 2)) : ℝ) : ℂ) := by
    norm_cast; field_simp [hx1.ne', (Real.sin_pos_of_pos_of_lt_pi hx2 hx2pi).ne']
  congr 2
  simp only [g, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_smul,
    ← Complex.ofReal_mul, hcos]; abel

private lemma diracGamma_mul_ne_zero {a b : Fin 4} (hab : b ≠ a) :
    diracGamma a * diracGamma b ≠ 0 := by
  intro h0
  have hsq : (diracGamma a * diracGamma b) * (diracGamma a * diracGamma b) =
      (-(minkowskiEta a * minkowskiEta b) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [mul_assoc, ← mul_assoc (diracGamma b), diracGamma_mul_comm_neg hab, neg_mul, mul_neg,
      ← mul_assoc (diracGamma a), ← mul_assoc (diracGamma a),
      mul_assoc (diracGamma a * diracGamma a), diracGamma_sq a, diracGamma_sq b,
      smul_mul_smul_comm, mul_one, ← neg_smul]
  rw [h0, zero_mul] at hsq
  have hne : -(minkowskiEta a * minkowskiEta b : ℂ) ≠ 0 := by
    fin_cases a <;> fin_cases b <;>
      simp [minkowskiEta_zero, minkowskiEta_one, minkowskiEta_two, minkowskiEta_three]
  exact smul_ne_zero hne (one_ne_zero (α := Matrix (Fin 4) (Fin 4) ℂ)) hsq.symm

/-- Non-vacuity witness at `M = 2, Q = 1, x = !₂[0, 4, Real.pi / 2, 0]` confirming nontrivial
Christoffel symbols, spin-connection components, and `diracCurvedOp_eq_diracSphericalOp`. -/
theorem curvedDiracConnection_nonvacuous_witness :
    ∃ p : rnExteriorDomain 2 1,
      p.1 = !₂[0, 4, Real.pi / 2, 0] ∧
      rnChristoffel 2 1 p 0 1 0 = 7 / 4 ∧
      rnSpinConnection 2 1 0 p ≠ 0 ∧
      rnSpinConnection 2 1 1 p = 0 ∧
      rnSpinConnection 2 1 2 p ≠ 0 ∧
      ∀ (qA0 : ℝ → ℝ) (m : ℝ),
        diracCurvedOp 2 1 qA0 m (fun _ ↦ ![1, 0, 0, 0]) p =
          diracSphericalOp (rnLambda 2 1) qA0 m (fun _ _ _ _ ↦ ![1, 0, 0, 0])
            0 4 (Real.pi / 2) 0 := by
  let x₀ : EuclideanSpace ℝ (Fin 4) := !₂[0, 4, Real.pi / 2, 0]
  have hlam : rnLambda 2 1 4 = 1 / 16 := by rw [rnLambda_apply]; norm_num
  let p : rnExteriorDomain 2 1 := ⟨x₀, (mem_rnExteriorDomain_iff 2 1 x₀).mpr
    ⟨by simp [x₀], by rw [show x₀ 1 = 4 by simp [x₀], hlam]; norm_num,
      by simp [x₀, Real.pi_pos], by simp [x₀, half_lt_self Real.pi_pos]⟩⟩
  have hp : p.1 0 = 0 ∧ p.1 1 = 4 ∧ p.1 2 = Real.pi / 2 ∧ p.1 3 = 0 := by simp [p, x₀]
  have hd : deriv (rnLambda 2 1) 4 = 7 / 32 := by rw [deriv_rnLambda (by norm_num)]; norm_num
  have hsq16 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one,
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨p, rfl, ?_, ?_, rnSpinConnection_one 2 1 p, ?_, fun qA0 m ↦ ?_⟩
  · rw [rnChristoffel_010, hp.2.1, hd, hlam]; norm_num
  · rw [rnSpinConnection_zero, hp.2.1, hd]
    exact smul_ne_zero (by norm_num) (diracGamma_mul_ne_zero (by decide : (1 : Fin 4) ≠ 0))
  · rw [rnSpinConnection_two, hp.2.1, hlam, hsq16]
    exact smul_ne_zero (by norm_num) (diracGamma_mul_ne_zero (by decide : (2 : Fin 4) ≠ 1))
  · simpa only [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2] using
      diracCurvedOp_eq_diracSphericalOp 2 1 qA0 m (fun _ _ _ _ ↦ ![1, 0, 0, 0]) p
        (differentiableAt_const _)

end Papers.arxiv_2107_09503

end
