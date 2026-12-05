module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Maria Dall'Ara, Duong Ngoc Son, "An
   upper bound for the first positive eigenvalue of the Kohn Laplacian on Reinhardt real
   hypersurfaces", arXiv:2110.06704, https://arxiv.org/abs/2110.06704, DOI:
   https://doi.org/10.1090/proc/16077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_06704.ReinhardtHypersurface
public import Papers.arxiv_2110_06704.KohnLaplacian
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.Multiplier

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Essential Self-Adjointness and Compact Resolvent for the Mode Operators $B_{m,l}$

Establishes the foundational operator-theoretic properties of the 1D Schrödinger operators
$B_{m,l} = (2\kappa)^{-1}(-d^2/ds^2 + V_{m,l})$ on $L^2(\mathbb{R}/\ell\mathbb{Z}, \kappa\,ds)$
from Section 2 (`main.tex:293–305`) of Dall'Ara and Son (*An upper bound for the first positive
eigenvalue of the Kohn Laplacian on Reinhardt real hypersurfaces*, `arXiv:2110.06704v1`), proved
under standard Lean axioms.

## Main declarations

* `SmoothPeriodic1D.toLp_injective`, `SmoothPeriodicM.toLp_injective`,
  `dense_smoothPeriodic1DSubmodule`, `dense_smoothPeriodicMSubmodule`: injectivity and $L^2$ density
  of smooth periodic test functions.
* `modeSchrodingerMinOp`, `modeSchrodingerOp`: minimal smooth operator $B_{m,l}$ and its closed
  extension on $L^2(\mathbb{R}/\ell\mathbb{Z}, \kappa\,ds)$.
* `modeSchrodingerMinOp_isFormalAdjoint`, `modeSchrodingerMinOp_isNonnegative`,
  `modeSchrodingerOp_isNonnegative`: symmetry and nonnegativity of $B_{m,l}$.
* `toHaarLp`, `toSobolev0`, `modeSchrodingerMinOp_closure_eq_adjoint`,
  `isEssentiallySelfAdjoint_modeSchrodingerMinOp`, `isSelfAdjoint_modeSchrodingerOp`: Sobolev
  $H^2$ elliptic regularity for $(B_{m,l})^*$, yielding essential self-adjointness on smooth
  periodic functions and `H^2` domain inclusion.
* `hasCompactResolvent_modeSchrodingerOp`: compact resolvent via Rellich--Kondrachov embedding
  $H^2(\mathbb{R}/\ell\mathbb{Z}) \hookrightarrow H^0(\mathbb{R}/\ell\mathbb{Z})$.

## Source correspondence

`main.tex`, Section 2 (`main.tex:293–305`):
* `isEssentiallySelfAdjoint_modeSchrodingerMinOp`: essential self-adjointness of $B_{m,l}$ on
  $C^\infty(\mathbb{R}/\ell\mathbb{Z})$.
* `hasCompactResolvent_modeSchrodingerOp`: compact resolvent of the self-adjoint closure $B_{m,l}$.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace LinearPMap

namespace Papers.arxiv_2110_06704

local instance instFactTwoPiPosSobolev : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Part 1: Injectivity of smooth embeddings, Sobolev bridge, and `B_{m,l}` regularity -/

lemma circleLenMeasure_ac_haar {T : ℝ} [Fact (0 < T)] :
    circleLenMeasure T ≪ AddCircle.haarAddCircle (T := T) := by
  change ENNReal.ofReal T • AddCircle.haarAddCircle (T := T) ≪ AddCircle.haarAddCircle (T := T)
  exact Measure.smul_absolutelyContinuous

lemma haar_ac_circleLenMeasure {T : ℝ} [hT : Fact (0 < T)] :
    AddCircle.haarAddCircle (T := T) ≪ circleLenMeasure T := by
  have hsmul : AddCircle.haarAddCircle (T := T) =
      ENNReal.ofReal T⁻¹ • circleLenMeasure T := by
    change AddCircle.haarAddCircle (T := T) =
      ENNReal.ofReal T⁻¹ • (ENNReal.ofReal T • AddCircle.haarAddCircle (T := T))
    rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hT.out.le),
      inv_mul_cancel₀ hT.out.ne', ENNReal.ofReal_one, one_smul]
  rw [hsmul]
  exact Measure.smul_absolutelyContinuous

lemma ae_circleLenMeasure_eq_haar {T : ℝ} [Fact (0 < T)] :
    ae (circleLenMeasure T) = ae (AddCircle.haarAddCircle (T := T)) :=
  le_antisymm circleLenMeasure_ac_haar.ae_le haar_ac_circleLenMeasure.ae_le

lemma memLp_circleLenMeasure_iff_haar {T : ℝ} [hT : Fact (0 < T)]
    {f : AddCircle T → ℂ} {p : ℝ≥0∞} :
    MemLp f p (circleLenMeasure T) ↔ MemLp f p (AddCircle.haarAddCircle (T := T)) := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have hsmul : AddCircle.haarAddCircle (T := T) =
        ENNReal.ofReal T⁻¹ • circleLenMeasure T := by
      change AddCircle.haarAddCircle (T := T) =
        ENNReal.ofReal T⁻¹ • (ENNReal.ofReal T • AddCircle.haarAddCircle (T := T))
      rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hT.out.le),
        inv_mul_cancel₀ hT.out.ne', ENNReal.ofReal_one, one_smul]
    rw [hsmul]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  · change MemLp f p (ENNReal.ofReal T • AddCircle.haarAddCircle (T := T))
    exact hf.smul_measure ENNReal.ofReal_ne_top

theorem SmoothPeriodic1D.toLp_injective {γ : GeneratingCurve} :
    Function.Injective (SmoothPeriodic1D.toLp : SmoothPeriodic1D γ → L2CircleKappa γ) := by
  intro u v huv
  have hae : u.lift =ᵐ[circleLenMeasure γ.ell] v.lift := by
    rw [← ae_kappaMeasure_eq_circleLen γ]
    exact u.coeFn_toLp.symm.trans ((congrArg (fun x : L2CircleKappa γ ↦ (x : AddCircle γ.ell → ℂ))
      huv).eventuallyEq.trans v.coeFn_toLp)
  rw [circleLenMeasure_eq_volume] at hae
  have hlift : u.lift = v.lift :=
    (u.continuous_lift.ae_eq_iff_eq (μ := volume) v.continuous_lift).mp hae
  ext s
  have hs := congrFun hlift (s : AddCircle γ.ell)
  simpa only [SmoothPeriodic1D.lift_coe] using hs

theorem SmoothPeriodicM.toLp_injective {γ : GeneratingCurve} :
    Function.Injective (SmoothPeriodicM.toLp : SmoothPeriodicM γ → L2M γ) := by
  intro u v huv
  obtain ⟨κmin, _, hκmin, hκ⟩ := γ.exists_kappa_bounds
  have hge_inv : circleLenMeasure γ.ell ≤ ENNReal.ofReal κmin⁻¹ • kappaMeasure γ := by
    have hge : ENNReal.ofReal κmin • circleLenMeasure γ.ell ≤ kappaMeasure γ := by
      change ENNReal.ofReal κmin • circleLenMeasure γ.ell ≤
        (circleLenMeasure γ.ell).withDensity (fun s ↦ ENNReal.ofReal (γ.kappaLift s))
      rw [← withDensity_const]
      exact withDensity_mono (ae_of_all _ fun s ↦ ENNReal.ofReal_le_ofReal (hκ s).1)
    rw [show circleLenMeasure γ.ell = ENNReal.ofReal κmin⁻¹ • (ENNReal.ofReal κmin •
        circleLenMeasure γ.ell) by rw [smul_smul, ← ENNReal.ofReal_mul
        (inv_nonneg.mpr hκmin.le), inv_mul_cancel₀ hκmin.ne', ENNReal.ofReal_one, one_smul]]
    exact Measure.le_iff.mpr fun s _ ↦ by
      simp only [smul_apply, smul_eq_mul]; gcongr; exact hge s
  have hbase_le : baseMeasureM γ ≤ ENNReal.ofReal κmin⁻¹ • volumeMeasureM γ := by
    change (circleLenMeasure γ.ell).prod
        ((circleLenMeasure (2 * Real.pi)).prod (circleLenMeasure (2 * Real.pi))) ≤
      ENNReal.ofReal κmin⁻¹ • ((kappaMeasure γ).prod
        ((circleLenMeasure (2 * Real.pi)).prod (circleLenMeasure (2 * Real.pi))))
    rw [← Measure.prod_smul_left]
    exact Measure.prod_mono hge_inv le_rfl
  have hbase_ac : baseMeasureM γ ≪ volumeMeasureM γ :=
    (Measure.absolutelyContinuous_of_le hbase_le).trans Measure.smul_absolutelyContinuous
  have hae : u.lift =ᵐ[baseMeasureM γ] v.lift := hbase_ac.ae_eq <|
    u.coeFn_toLp.symm.trans ((congrArg (fun x : L2M γ ↦ (x : MParam γ → ℂ))
      huv).eventuallyEq.trans v.coeFn_toLp)
  have : Measure.IsOpenPosMeasure (baseMeasureM γ) := by
    change Measure.IsOpenPosMeasure ((circleLenMeasure γ.ell).prod
      ((circleLenMeasure (2 * Real.pi)).prod (circleLenMeasure (2 * Real.pi))))
    rw [circleLenMeasure_eq_volume, circleLenMeasure_eq_volume]; infer_instance
  have hlift : u.lift = v.lift :=
    (u.continuous_lift.ae_eq_iff_eq (μ := baseMeasureM γ) v.continuous_lift).mp hae
  ext s x y
  simpa only [SmoothPeriodicM.lift_coe] using congrFun hlift
    ((s : AddCircle γ.ell), (x : AddCircle (2 * Real.pi)), (y : AddCircle (2 * Real.pi)))

/-- Linear embedding of `SmoothPeriodic1D γ` into `L2CircleKappa γ`. -/
def SmoothPeriodic1D.toLpLinearMap (γ : GeneratingCurve) :
    SmoothPeriodic1D γ →ₗ[ℂ] L2CircleKappa γ where
  toFun := SmoothPeriodic1D.toLp
  map_add' := SmoothPeriodic1D.toLp_add
  map_smul' := SmoothPeriodic1D.toLp_smul

/-- Submodule of `L2CircleKappa γ` consisting of smooth `ℓ`-periodic functions. -/
def smoothPeriodic1DSubmodule (γ : GeneratingCurve) : Submodule ℂ (L2CircleKappa γ) :=
  LinearMap.range (SmoothPeriodic1D.toLpLinearMap γ)

theorem mem_smoothPeriodic1DSubmodule_iff (γ : GeneratingCurve) (f : L2CircleKappa γ) :
    f ∈ smoothPeriodic1DSubmodule γ ↔ ∃ v : SmoothPeriodic1D γ, v.toLp = f := Iff.rfl

theorem dense_smoothPeriodic1DSubmodule (γ : GeneratingCurve) :
    Dense (smoothPeriodic1DSubmodule γ : Set (L2CircleKappa γ)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff,
    ← span_fourierMode1D_topologicalClosure_eq_top γ]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨n, rfl⟩; exact ⟨fourierMode1D γ n, rfl⟩

/-- Linear embedding of `SmoothPeriodicM γ` into `L2M γ`. -/
def SmoothPeriodicM.toLpLinearMap (γ : GeneratingCurve) : SmoothPeriodicM γ →ₗ[ℂ] L2M γ where
  toFun := SmoothPeriodicM.toLp
  map_add' := SmoothPeriodicM.toLp_add
  map_smul' := SmoothPeriodicM.toLp_smul

/-- Submodule of `L2M γ` consisting of smooth triply periodic functions. -/
def smoothPeriodicMSubmodule (γ : GeneratingCurve) : Submodule ℂ (L2M γ) :=
  LinearMap.range (SmoothPeriodicM.toLpLinearMap γ)

theorem mem_smoothPeriodicMSubmodule_iff (γ : GeneratingCurve) (f : L2M γ) :
    f ∈ smoothPeriodicMSubmodule γ ↔ ∃ u : SmoothPeriodicM γ, u.toLp = f := Iff.rfl

theorem dense_smoothPeriodicMSubmodule (γ : GeneratingCurve) :
    Dense (smoothPeriodicMSubmodule γ : Set (L2M γ)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff,
    ← iSup_modeSubspace_closure_eq_top γ]
  refine Submodule.topologicalClosure_minimal _ (iSup_le fun p x hx ↦ ?_)
    (Submodule.isClosed_topologicalClosure _)
  rcases hx with ⟨v, rfl⟩
  have hcl : v ∈ (Submodule.span ℂ (Set.range fun n : ℤ ↦
      (fourierMode1D γ n).toLp)).topologicalClosure := by
    rw [span_fourierMode1D_topologicalClosure_eq_top]; trivial
  have himg := (modeEmbed γ p.1 p.2).continuous.continuousOn.image_closure
    (s := (Submodule.span ℂ (Set.range fun n : ℤ ↦ (fourierMode1D γ n).toLp) :
      Set (L2CircleKappa γ)))
  have hmem : modeEmbed γ p.1 p.2 v ∈
      (modeEmbed γ p.1 p.2) '' closure (Submodule.span ℂ (Set.range fun n : ℤ ↦
        (fourierMode1D γ n).toLp) : Set (L2CircleKappa γ)) := ⟨v, hcl, rfl⟩
  refine (closure_minimal ?_ (Submodule.isClosed_topologicalClosure _)) (himg hmem)
  rintro _ ⟨w, hw, rfl⟩
  induction hw using Submodule.span_induction with
  | mem _ hn =>
    rcases hn with ⟨n, rfl⟩
    rw [modeEmbed_toLp]
    exact (smoothPeriodicMSubmodule γ).topologicalClosure.smul_mem _
      (Submodule.le_topologicalClosure _
        ⟨SmoothPeriodicM.mode γ (fourierMode1D γ n) p.1 p.2, rfl⟩)
  | zero => rw [map_zero]; exact (smoothPeriodicMSubmodule γ).topologicalClosure.zero_mem
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Minimal 1D Schrödinger operator `B_{m,l}` on smooth periodic functions in `L2CircleKappa γ`. -/
def modeSchrodingerMinOp (γ : GeneratingCurve) (m l : ℤ) :
    L2CircleKappa γ →ₗ.[ℂ] L2CircleKappa γ where
  domain := smoothPeriodic1DSubmodule γ
  toFun :=
    let e := LinearEquiv.ofInjective (SmoothPeriodic1D.toLpLinearMap γ)
      SmoothPeriodic1D.toLp_injective
    let B : SmoothPeriodic1D γ →ₗ[ℂ] SmoothPeriodic1D γ :=
      { toFun := fun v ↦ v.modeSchrodinger γ m l
        map_add' := fun u v ↦ SmoothPeriodic1D.ext <| funext fun s ↦ by
          change (2 * (γ.kappa s : ℂ))⁻¹ * (-deriv (deriv (u.toFun + v.toFun)) s +
              (potentialML γ m l s : ℂ) * (u.toFun + v.toFun) s) =
            (2 * (γ.kappa s : ℂ))⁻¹ * (-deriv (deriv u.toFun) s +
              (potentialML γ m l s : ℂ) * u.toFun s) +
            (2 * (γ.kappa s : ℂ))⁻¹ * (-deriv (deriv v.toFun) s +
              (potentialML γ m l s : ℂ) * v.toFun s)
          have hd1 : deriv (u.toFun + v.toFun) = deriv u.toFun + deriv v.toFun :=
            funext fun t ↦ deriv_add (u.differentiable t) (v.differentiable t)
          have hd2 : deriv (deriv (u.toFun + v.toFun)) s =
              deriv (deriv u.toFun) s + deriv (deriv v.toFun) s := by
            rw [hd1]; exact deriv_add (u.deriv.differentiable s) (v.deriv.differentiable s)
          rw [hd2]; change _ = _; simp only [Pi.add_apply]; ring
        map_smul' := fun c u ↦ SmoothPeriodic1D.ext <| funext fun s ↦ by
          change (2 * (γ.kappa s : ℂ))⁻¹ * (-deriv (deriv fun t ↦ c * u.toFun t) s +
              (potentialML γ m l s : ℂ) * (c * u.toFun s)) =
            c * ((2 * (γ.kappa s : ℂ))⁻¹ * (-deriv (deriv u.toFun) s +
              (potentialML γ m l s : ℂ) * u.toFun s))
          have hd1 : deriv (fun t ↦ c * u.toFun t) = fun t ↦ c * deriv u.toFun t :=
            funext fun t ↦ deriv_const_mul c (u.differentiable t)
          have hd2 : deriv (deriv (fun t ↦ c * u.toFun t)) s = c * deriv (deriv u.toFun) s := by
            rw [hd1]; exact deriv_const_mul c (u.deriv.differentiable s)
          rw [hd2]; ring }
    (SmoothPeriodic1D.toLpLinearMap γ).comp (B.comp e.symm.toLinearMap)

theorem modeSchrodingerMinOp_apply_toLp (γ : GeneratingCurve) (m l : ℤ)
    (v : SmoothPeriodic1D γ) (hv : v.toLp ∈ (modeSchrodingerMinOp γ m l).domain) :
    modeSchrodingerMinOp γ m l ⟨v.toLp, hv⟩ = (v.modeSchrodinger γ m l).toLp := by
  let e := LinearEquiv.ofInjective (SmoothPeriodic1D.toLpLinearMap γ)
    SmoothPeriodic1D.toLp_injective
  have heq : e.symm ⟨v.toLp, hv⟩ = v := e.symm_apply_apply v
  change (SmoothPeriodic1D.toLpLinearMap γ)
    ((e.symm ⟨v.toLp, hv⟩).modeSchrodinger γ m l) = (v.modeSchrodinger γ m l).toLp
  rw [heq]; rfl

/-- Self-adjoint closure `B_{m,l}` of `modeSchrodingerMinOp γ m l` on `L2CircleKappa γ`. -/
def modeSchrodingerOp (γ : GeneratingCurve) (m l : ℤ) :
    L2CircleKappa γ →ₗ.[ℂ] L2CircleKappa γ :=
  (modeSchrodingerMinOp γ m l).closure

theorem modeSchrodingerMinOp_isFormalAdjoint (γ : GeneratingCurve) (m l : ℤ) :
    (modeSchrodingerMinOp γ m l).IsFormalAdjoint (modeSchrodingerMinOp γ m l) := by
  rintro ⟨x, ⟨v, hveq⟩⟩ ⟨y, ⟨w, hweq⟩⟩
  change v.toLp = x at hveq
  change w.toLp = y at hweq
  subst hveq; subst hweq
  have hv' : v.toLp ∈ (modeSchrodingerMinOp γ m l).domain := ⟨v, rfl⟩
  have hw' : w.toLp ∈ (modeSchrodingerMinOp γ m l).domain := ⟨w, rfl⟩
  change ⟪modeSchrodingerMinOp γ m l ⟨v.toLp, hv'⟩, w.toLp⟫_ℂ =
    ⟪v.toLp, modeSchrodingerMinOp γ m l ⟨w.toLp, hw'⟩⟫_ℂ
  rw [modeSchrodingerMinOp_apply_toLp, modeSchrodingerMinOp_apply_toLp]
  exact inner_modeSchrodinger_symm γ m l v w

theorem modeSchrodingerMinOp_isNonnegative (γ : GeneratingCurve) (m l : ℤ) :
    (modeSchrodingerMinOp γ m l).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff]
  rintro ⟨x, ⟨v, hveq⟩⟩
  change v.toLp = x at hveq
  subst hveq
  have hv' : v.toLp ∈ (modeSchrodingerMinOp γ m l).domain := ⟨v, rfl⟩
  change 0 ≤ RCLike.re ⟪v.toLp, modeSchrodingerMinOp γ m l ⟨v.toLp, hv'⟩⟫_ℂ
  rw [modeSchrodingerMinOp_apply_toLp, RCLike.re_to_complex, ← inner_conj_symm v.toLp]
  simpa only [Complex.conj_re] using modeSchrodinger_nonneg γ m l v

theorem modeSchrodingerOp_isNonnegative (γ : GeneratingCurve) (m l : ℤ) :
    (modeSchrodingerOp γ m l).IsNonnegative :=
  (modeSchrodingerMinOp_isNonnegative γ m l).closure

private lemma norm_toLp_le_of_measure_le' {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {C : ℝ} (hC : 0 < C) (hle : μ ≤ ENNReal.ofReal C • ν)
    (f : Lp ℂ 2 ν) (hf : MemLp (⇑f) 2 μ) : ‖hf.toLp f‖ ≤ C ^ (1 / 2 : ℝ) * ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp, ← ENNReal.toReal_ofReal
    (Real.rpow_nonneg hC.le (1 / 2 : ℝ)), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f))
    ((eLpNorm_mono_measure (⇑f) hle).trans_eq (by rw [eLpNorm_smul_measure_of_ne_zero
      (ENNReal.ofReal_pos.mpr hC).ne', ← ENNReal.ofReal_rpow_of_pos hC]; simp))

/-- Continuous linear equivalence `L2CircleKappa γ ≃L[ℂ] Lp ℂ 2 haarAddCircle`. -/
def toHaarLp (γ : GeneratingCurve) :
    L2CircleKappa γ ≃L[ℂ] Lp ℂ 2 (AddCircle.haarAddCircle (T := γ.ell)) :=
  let m1 := fun f : Lp ℂ 2 (circleLenMeasure γ.ell) ↦
    (memLp_circleLenMeasure_iff_haar (T := γ.ell)).mp (Lp.memLp f)
  let m2 := fun f : Lp ℂ 2 (AddCircle.haarAddCircle (T := γ.ell)) ↦
    (memLp_circleLenMeasure_iff_haar (T := γ.ell)).mpr (Lp.memLp f)
  let toFun := lpCast haar_ac_circleLenMeasure m1
  let invFun := lpCast circleLenMeasure_ac_haar m2
  let e1 : Lp ℂ 2 (circleLenMeasure γ.ell) ≃L[ℂ] Lp ℂ 2 (AddCircle.haarAddCircle (T := γ.ell)) :=
    { toFun := toFun, invFun := invFun, map_add' := toFun.map_add, map_smul' := toFun.map_smul
      left_inv := fun f ↦ Lp.ext <| (m2 (toFun f)).coeFn_toLp.trans
        (circleLenMeasure_ac_haar.ae_eq (m1 f).coeFn_toLp)
      right_inv := fun f ↦ Lp.ext <| (m1 (invFun f)).coeFn_toLp.trans
        (haar_ac_circleLenMeasure.ae_eq (m2 f).coeFn_toLp)
      continuous_toFun := by
        have hle : AddCircle.haarAddCircle (T := γ.ell) ≤
            ENNReal.ofReal γ.ell⁻¹ • circleLenMeasure γ.ell := by
          change AddCircle.haarAddCircle (T := γ.ell) ≤
            ENNReal.ofReal γ.ell⁻¹ • (ENNReal.ofReal γ.ell • AddCircle.haarAddCircle (T := γ.ell))
          rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr γ.ell_pos.le),
            inv_mul_cancel₀ γ.ell_pos.ne', ENNReal.ofReal_one, one_smul]
        exact (toFun.mkContinuous (γ.ell⁻¹ ^ (1 / 2 : ℝ)) fun f ↦
          norm_toLp_le_of_measure_le' (inv_pos.mpr γ.ell_pos) hle f (m1 f)).continuous
      continuous_invFun := by
        have hle : circleLenMeasure γ.ell ≤
            ENNReal.ofReal γ.ell • AddCircle.haarAddCircle (T := γ.ell) := by
          change ENNReal.ofReal γ.ell • AddCircle.haarAddCircle (T := γ.ell) ≤
            ENNReal.ofReal γ.ell • AddCircle.haarAddCircle (T := γ.ell)
          exact le_rfl
        exact (invFun.mkContinuous (γ.ell ^ (1 / 2 : ℝ)) fun f ↦
          norm_toLp_le_of_measure_le' γ.ell_pos hle f (m2 f)).continuous }
  (L2CircleKappaEquiv γ).trans e1

lemma coeFn_toHaarLp (γ : GeneratingCurve) (f : L2CircleKappa γ) :
    (toHaarLp γ f : AddCircle γ.ell → ℂ) =ᵐ[AddCircle.haarAddCircle] (f : AddCircle γ.ell → ℂ) := by
  have h1 : (L2CircleKappaEquiv γ f : AddCircle γ.ell → ℂ) =ᵐ[circleLenMeasure γ.ell] f :=
    ((memLp_kappaMeasure_iff γ).mp (Lp.memLp f)).coeFn_toLp
  have h2 : (toHaarLp γ f : AddCircle γ.ell → ℂ) =ᵐ[AddCircle.haarAddCircle]
      (L2CircleKappaEquiv γ f : AddCircle γ.ell → ℂ) :=
    ((memLp_circleLenMeasure_iff_haar (T := γ.ell)).mp
      (Lp.memLp (L2CircleKappaEquiv γ f))).coeFn_toLp
  rw [ae_circleLenMeasure_eq_haar] at h1
  exact h2.trans h1

/-- Equivalence identifying `L2CircleKappa γ` with `CircleSobolev 0 ℂ` (period `γ.ell`). -/
def toSobolev0 (γ : GeneratingCurve) : L2CircleKappa γ ≃L[ℂ] CircleSobolev 0 ℂ :=
  (toHaarLp γ).trans (CircleSobolev.toLpₗᵢ γ.ell).symm.toContinuousLinearEquiv

lemma coe_toLp_toSobolev0 (γ : GeneratingCurve) (f : L2CircleKappa γ) :
    (CircleSobolev.toLpₗᵢ γ.ell (toSobolev0 γ f) : AddCircle γ.ell → ℂ) =ᵐ[AddCircle.haarAddCircle]
      (f : AddCircle γ.ell → ℂ) := by
  simpa [toSobolev0] using coeFn_toHaarLp γ f

lemma toSobolev0_toLp_fourierMode1D (γ : GeneratingCurve) (n : ℤ) :
    toSobolev0 γ (fourierMode1D γ n).toLp = CircleSobolev.single (s := 0) n (1 : ℂ) := by
  have hhaar : toHaarLp γ (fourierMode1D γ n).toLp = fourierLp (T := γ.ell) 2 n := by
    refine Lp.ext ?_
    have h1 := coeFn_toHaarLp γ (fourierMode1D γ n).toLp
    have h2 : ((fourierMode1D γ n).toLp : AddCircle γ.ell → ℂ) =ᵐ[AddCircle.haarAddCircle]
        (fourierMode1D γ n).lift := by
      have hκ := (fourierMode1D γ n).coeFn_toLp
      rw [ae_kappaMeasure_eq_circleLen, ae_circleLenMeasure_eq_haar] at hκ
      exact hκ
    have h3 := coeFn_fourierLp (T := γ.ell) 2 n
    filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
    rw [hs1, hs2, hs3, fourierMode1D_lift]
  rw [toSobolev0, ContinuousLinearEquiv.trans_apply, hhaar]
  apply (CircleSobolev.toLpₗᵢ γ.ell).injective
  simp

/-- Continuous `ℂ`-valued lift of `γ.kappa` to `AddCircle γ.ell`. -/
def kappaLiftC (γ : GeneratingCurve) : C(AddCircle γ.ell, ℂ) where
  toFun s := (γ.kappaLift s : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp γ.kappaLift_continuous

lemma kappaLiftC_contDiff (γ : GeneratingCurve) :
    ContDiff ℝ ∞ fun x : ℝ ↦ kappaLiftC γ (x : AddCircle γ.ell) :=
  Complex.ofRealCLM.contDiff.comp γ.kappa_contDiff

private def invTwoKappaLiftC (γ : GeneratingCurve) : C(AddCircle γ.ell, ℂ) where
  toFun s := (2 * (γ.kappaLift s : ℂ))⁻¹
  continuous_toFun :=
    (continuous_const.mul (Complex.continuous_ofReal.comp γ.kappaLift_continuous)).inv₀ fun s ↦
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (γ.kappaLift_ne_zero s))

private lemma invTwoKappaLiftC_contDiff (γ : GeneratingCurve) :
    ContDiff ℝ ∞ fun x : ℝ ↦ invTwoKappaLiftC γ (x : AddCircle γ.ell) := by
  have heq : (fun x : ℝ ↦ invTwoKappaLiftC γ (x : AddCircle γ.ell)) =
      Complex.ofRealCLM ∘ (fun x : ℝ ↦ (2 * γ.kappa x)⁻¹) := by
    ext x; simp [invTwoKappaLiftC, Complex.ofRealCLM_apply]
  rw [heq]
  exact Complex.ofRealCLM.contDiff.comp (((contDiff_const.mul γ.kappa_contDiff)).inv
    fun x ↦ mul_ne_zero two_ne_zero (γ.kappa_ne_zero x))

/-- Real-valued lifted potential `V_{m,l}` on `AddCircle γ.ell`. -/
def potentialMLLift (γ : GeneratingCurve) (m l : ℤ) (s : AddCircle γ.ell) : ℝ :=
  ((l : ℝ) * γ.pLift s + (m : ℝ) * γ.qLift s) ^ 2 +
    γ.kappaLift s * ((l : ℝ) * γ.qLift s - (m : ℝ) * γ.pLift s)

/-- Continuous `ℂ`-valued lift of `V_{m,l}` to `AddCircle γ.ell`. -/
def potentialMLLiftC (γ : GeneratingCurve) (m l : ℤ) : C(AddCircle γ.ell, ℂ) where
  toFun s := (potentialMLLift γ m l s : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp (((((continuous_const.mul
    γ.pLift_continuous).add (continuous_const.mul γ.qLift_continuous)).pow 2).add
    (γ.kappaLift_continuous.mul ((continuous_const.mul γ.qLift_continuous).sub
      (continuous_const.mul γ.pLift_continuous)))))

lemma potentialMLLiftC_contDiff (γ : GeneratingCurve) (m l : ℤ) :
    ContDiff ℝ ∞ fun x : ℝ ↦ potentialMLLiftC γ m l (x : AddCircle γ.ell) := by
  have heq : (fun x : ℝ ↦ potentialMLLiftC γ m l (x : AddCircle γ.ell)) =
      Complex.ofRealCLM ∘ potentialML γ m l := by
    ext x
    change (((((l : ℝ) * γ.pLift (x : AddCircle γ.ell) +
      (m : ℝ) * γ.qLift (x : AddCircle γ.ell)) ^ 2 +
      γ.kappaLift (x : AddCircle γ.ell) * ((l : ℝ) * γ.qLift (x : AddCircle γ.ell) -
        (m : ℝ) * γ.pLift (x : AddCircle γ.ell))) : ℝ) : ℂ) =
      (((((l : ℝ) * γ.p x + (m : ℝ) * γ.q x) ^ 2 +
        γ.kappa x * ((l : ℝ) * γ.q x - (m : ℝ) * γ.p x)) : ℝ) : ℂ)
    simp only [γ.pLift_coe, γ.qLift_coe, γ.kappaLift_coe]
  rw [heq]
  exact Complex.ofRealCLM.contDiff.comp (((((contDiff_const.mul γ.p_contDiff).add
    (contDiff_const.mul γ.q_contDiff)).pow 2).add (γ.kappa_contDiff.mul ((contDiff_const.mul
    γ.q_contDiff).sub (contDiff_const.mul γ.p_contDiff)))))

private lemma coeff_mulFourierSeries_contMap (γ : GeneratingCurve) (ϕ : C(AddCircle γ.ell, ℂ))
    (hϕ : ContDiff ℝ ∞ fun x : ℝ ↦ ϕ (x : AddCircle γ.ell)) (f : L2CircleKappa γ) (n : ℤ) :
    (CircleSobolev.mulFourierSeries (fourierCoeff ⇑ϕ) (toSobolev0 γ f)).coeff n =
      fourierCoeff (fun s ↦ ϕ s * f s) n := by
  rw [← CircleSobolev.fourierCoeff_toLpₗᵢ γ.ell,
    CircleSobolev.mulFourierSeries_fourierCoeff_eq_multiplicationOperator hϕ]
  refine congrFun (fourierCoeff_congr_ae ?_) n
  have h1 := CircleSobolev.toLpₗᵢ_multiplicationOperator_ae
    (ContinuousMap.toLp ⊤ AddCircle.haarAddCircle ℂ ϕ) (toSobolev0 γ f)
  have h2 := ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) AddCircle.haarAddCircle ϕ
  have h3 := coe_toLp_toSobolev0 γ f
  filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
  rw [hs1, hs2, hs3]

private lemma modeSchrodinger_fourierMode1D (γ : GeneratingCurve) (m l : ℤ) (n : ℤ) (x : ℝ) :
    ((fourierMode1D γ n).modeSchrodinger γ m l).toFun x =
      ((2 * γ.kappa x)⁻¹ : ℂ) * (((2 * Real.pi * n / γ.ell : ℂ) ^ 2) +
        (potentialML γ m l x : ℂ)) * (fourierMode1D γ n).toFun x := by
  have hell : (γ.ell : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr γ.ell_pos.ne'
  set c : ℂ := 2 * Real.pi * Complex.I * (n : ℂ) / (γ.ell : ℂ)
  have hd1 : ∀ t, HasDerivAt (fourierMode1D γ n).toFun (c * (fourierMode1D γ n).toFun t) t := by
    intro t
    have hl : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * Complex.I * (n : ℂ) * (r : ℂ) /
        (γ.ell : ℂ)) c t := by
      simpa [c, mul_div_assoc] using ((hasDerivAt_id' t).ofReal_comp.const_mul
        (2 * Real.pi * Complex.I * (n : ℂ))).div_const (γ.ell : ℂ)
    change HasDerivAt (fun r : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * n * r / γ.ell))
      (c * Complex.exp (2 * Real.pi * Complex.I * n * t / γ.ell)) t
    simpa only [mul_comm _ c] using hl.cexp
  have hder : deriv (fourierMode1D γ n).toFun = fun t ↦ c * (fourierMode1D γ n).toFun t :=
    funext fun t ↦ (hd1 t).deriv
  have hd2 : deriv (deriv (fourierMode1D γ n).toFun) x =
      c * (c * (fourierMode1D γ n).toFun x) := by
    rw [hder]
    exact ((hd1 x).const_mul c).deriv
  have hcsq : -(c * c) = (2 * Real.pi * n / γ.ell : ℂ) ^ 2 := by
    dsimp only [c]
    field_simp [hell]
    ring_nf
    simp [Complex.I_sq]
  change (2 * (γ.kappa x : ℂ))⁻¹ * (-deriv (deriv (fourierMode1D γ n).toFun) x +
    (potentialML γ m l x : ℂ) * (fourierMode1D γ n).toFun x) = _
  rw [hd2, ← mul_assoc c, ← neg_mul, hcsq]
  ring

private lemma l2CircleKappa_integrable_haar (γ : GeneratingCurve) (f : L2CircleKappa γ) :
    Integrable (fun s : AddCircle γ.ell ↦ (f : AddCircle γ.ell → ℂ) s)
      (AddCircle.haarAddCircle (T := γ.ell)) :=
  (memLp_circleLenMeasure_iff_haar.mp ((memLp_kappaMeasure_iff γ).mp
    (Lp.memLp f))).integrable one_le_two

/-- Definitional cast across equal Sobolev indices. -/
def sobolevCast {s t : ℝ} (h : s = t) (c : CircleSobolev s ℂ) : CircleSobolev t ℂ :=
  h ▸ c

lemma coeff_sobolevCast {s t : ℝ} (h : s = t) (c : CircleSobolev s ℂ) (n : ℤ) :
    (sobolevCast h c).coeff n = c.coeff n := by subst h; rfl

private lemma derivative_sobolevCast (γ : GeneratingCurve) {s' t' s t : ℝ}
    (h1 : s' = t') (h2 : s = t) (hs : s' + 1 ≤ s) (ht : t' + 1 ≤ t) (a : CircleSobolev s ℂ) :
    sobolevCast h1 (CircleSobolev.derivative γ.ell hs a) =
      CircleSobolev.derivative γ.ell ht (sobolevCast h2 a) := by
  subst h1; subst h2; rfl

private lemma adjoint_modeSchrodingerMinOp_coeff_eq_L (γ : GeneratingCurve) (m l : ℤ)
    (f : L2CircleKappa γ) (n : ℤ) :
    ⟪((fourierMode1D γ n).modeSchrodinger γ m l).toLp, f⟫_ℂ =
      (γ.ell / 2 : ℂ) * (((2 * Real.pi * n / γ.ell : ℂ) ^ 2) *
        (toSobolev0 γ f).coeff n +
        (CircleSobolev.mulFourierSeries (fourierCoeff ⇑(potentialMLLiftC γ m l))
          (toSobolev0 γ f)).coeff n) := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun s : AddCircle γ.ell ↦
      ⟪(((fourierMode1D γ n).modeSchrodinger γ m l).toLp : AddCircle γ.ell → ℂ) s,
        (f : AddCircle γ.ell → ℂ) s⟫_ℂ) =ᵐ[kappaMeasure γ]
      fun s ↦ (γ.kappaLift s : ℂ)⁻¹ * ((1 / 2 : ℂ) * (((2 * Real.pi * n / γ.ell : ℂ) ^ 2) +
        (potentialMLLift γ m l s : ℂ)) * (fourier (T := γ.ell) (-n) s * (f s))) := by
    filter_upwards [((fourierMode1D γ n).modeSchrodinger γ m l).coeFn_toLp] with s hs
    simp only [RCLike.inner_apply', hs]
    induction s using QuotientAddGroup.induction_on with | H t =>
    rw [SmoothPeriodic1D.lift_coe, modeSchrodinger_fourierMode1D γ m l n t]
    have hfour : starRingEnd ℂ ((fourierMode1D γ n).toFun t) =
        fourier (T := γ.ell) (-n) (t : AddCircle γ.ell) := by
      rw [← SmoothPeriodic1D.lift_coe, fourierMode1D_lift, ← fourier_neg]
    have hk_ne : (γ.kappa t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (γ.kappa_ne_zero t)
    have hpot : (potentialML γ m l t : ℂ) =
        (potentialMLLift γ m l (t : AddCircle γ.ell) : ℂ) := by
      dsimp only [potentialMLLift]
      simp only [γ.pLift_coe, γ.qLift_coe, γ.kappaLift_coe]; rfl
    simp only [map_mul, Complex.conj_inv, Complex.conj_ofReal, map_add, map_intCast,
      map_pow, map_div₀, map_ofNat, hfour, γ.kappaLift_coe, ← hpot]
    field_simp [hk_ne]
  rw [integral_congr_ae hae, integral_kappaMeasure]
  have hsimp : (fun s : AddCircle γ.ell ↦ γ.kappaLift s • ((γ.kappaLift s : ℂ)⁻¹ * ((1 / 2 : ℂ) *
      (((2 * Real.pi * n / γ.ell : ℂ) ^ 2) + (potentialMLLift γ m l s : ℂ)) *
      (fourier (T := γ.ell) (-n) s * f s)))) =
      fun s ↦ (1 / 2 : ℂ) * (((2 * Real.pi * n / γ.ell : ℂ) ^ 2) *
        (fourier (T := γ.ell) (-n) s * f s) +
        fourier (T := γ.ell) (-n) s * (potentialMLLiftC γ m l s * f s)) := funext fun s ↦ by
    have hk_ne : (γ.kappaLift s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (γ.kappaLift_ne_zero s)
    rw [Complex.real_smul, ← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul]
    dsimp only [potentialMLLiftC, ContinuousMap.coe_mk]
    ring
  rw [hsimp, integral_circleLenMeasure_eq_smul_haar, Complex.real_smul, integral_const_mul]
  have hf_int := l2CircleKappa_integrable_haar γ f
  have hint1 : Integrable (fun s : AddCircle γ.ell ↦ ((2 * Real.pi * n / γ.ell : ℂ) ^ 2) *
      (fourier (T := γ.ell) (-n) s * f s)) (AddCircle.haarAddCircle (T := γ.ell)) :=
    (hf_int.bdd_mul (c := 1) (fourier (-n)).continuous.aestronglyMeasurable
      (ae_of_all _ fun s ↦ by simp [fourier_apply, Circle.norm_coe])).const_mul _
  have hint2 : Integrable (fun s : AddCircle γ.ell ↦ fourier (T := γ.ell) (-n) s *
      (potentialMLLiftC γ m l s * f s)) (AddCircle.haarAddCircle (T := γ.ell)) := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      (potentialMLLiftC γ m l).continuous.continuousOn
    exact (hf_int.bdd_mul (c := M) ((fourier (-n)).continuous.mul
      (potentialMLLiftC γ m l).continuous).aestronglyMeasurable (ae_of_all _ fun s ↦ by
        change ‖fourier (T := γ.ell) (-n) s * potentialMLLiftC γ m l s‖ ≤ M
        rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
        exact hM s (Set.mem_univ s))).congr (ae_of_all _ fun s ↦ by
        change (fourier (T := γ.ell) (-n) s * potentialMLLiftC γ m l s) *
          (f : AddCircle γ.ell → ℂ) s = _; ring)
  rw [integral_add hint1 hint2, integral_const_mul,
    coeff_mulFourierSeries_contMap γ (potentialMLLiftC γ m l)
      (potentialMLLiftC_contDiff γ m l) f n]
  have hc0 : (toSobolev0 γ f).coeff n = fourierCoeff (fun s ↦ f s) n := by
    rw [← CircleSobolev.fourierCoeff_toLpₗᵢ γ.ell]
    exact congrFun (fourierCoeff_congr_ae (coe_toLp_toSobolev0 γ f)) n
  rw [hc0]
  simp only [fourierCoeff, smul_eq_mul]
  ring

private lemma adjoint_modeSchrodingerMinOp_coeff_eq_R (γ : GeneratingCurve) (g : L2CircleKappa γ)
    (n : ℤ) :
    ⟪(fourierMode1D γ n).toLp, g⟫_ℂ = (γ.ell : ℂ) *
      (CircleSobolev.mulFourierSeries (fourierCoeff ⇑(kappaLiftC γ)) (toSobolev0 γ g)).coeff n := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun s : AddCircle γ.ell ↦ ⟪((fourierMode1D γ n).toLp : AddCircle γ.ell → ℂ) s,
      (g : AddCircle γ.ell → ℂ) s⟫_ℂ) =ᵐ[kappaMeasure γ]
      fun s ↦ fourier (T := γ.ell) (-n) s * (g : AddCircle γ.ell → ℂ) s := by
    filter_upwards [(fourierMode1D γ n).coeFn_toLp] with s hs
    rw [RCLike.inner_apply', hs, fourierMode1D_lift]
    congr 1
    rw [← fourier_neg]
  rw [integral_congr_ae hae, integral_kappaMeasure, integral_circleLenMeasure_eq_smul_haar,
    Complex.real_smul, coeff_mulFourierSeries_contMap γ (kappaLiftC γ) (kappaLiftC_contDiff γ) g n]
  simp only [fourierCoeff, smul_eq_mul, Complex.real_smul, kappaLiftC, ContinuousMap.coe_mk]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun s ↦ by ring)

lemma adjoint_modeSchrodingerMinOp_coeff_eq (γ : GeneratingCurve) (m l : ℤ)
    (f : (modeSchrodingerMinOp γ m l)†.domain) :
    let g := (modeSchrodingerMinOp γ m l)† f
    ∀ n : ℤ, ((2 * Real.pi * n / γ.ell : ℂ) ^ 2) * (toSobolev0 γ (f : L2CircleKappa γ)).coeff n =
      (2 • CircleSobolev.mulFourierSeries (fourierCoeff ⇑(kappaLiftC γ)) (toSobolev0 γ g) -
        CircleSobolev.mulFourierSeries (fourierCoeff ⇑(potentialMLLiftC γ m l))
          (toSobolev0 γ (f : L2CircleKappa γ))).coeff n := by
  intro g n
  have hdom : (fourierMode1D γ n).toLp ∈ (modeSchrodingerMinOp γ m l).domain :=
    ⟨fourierMode1D γ n, rfl⟩
  have hadj := LinearPMap.adjoint_isFormalAdjoint (dense_smoothPeriodic1DSubmodule γ) f
    ⟨(fourierMode1D γ n).toLp, hdom⟩
  rw [modeSchrodingerMinOp_apply_toLp] at hadj
  have hpair : ⟪((fourierMode1D γ n).modeSchrodinger γ m l).toLp, (f : L2CircleKappa γ)⟫_ℂ =
      ⟪(fourierMode1D γ n).toLp, g⟫_ℂ := by
    rw [← inner_conj_symm, ← hadj, inner_conj_symm]
  have heq := (adjoint_modeSchrodingerMinOp_coeff_eq_L γ m l (f : L2CircleKappa γ) n).symm.trans
    (hpair.trans (adjoint_modeSchrodingerMinOp_coeff_eq_R γ g n))
  have hell : (γ.ell : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr γ.ell_pos.ne'
  have heq' : (γ.ell : ℂ) * (((2 * Real.pi * n / γ.ell : ℂ) ^ 2) *
      (toSobolev0 γ (f : L2CircleKappa γ)).coeff n +
      (CircleSobolev.mulFourierSeries (fourierCoeff ⇑(potentialMLLiftC γ m l))
        (toSobolev0 γ (f : L2CircleKappa γ))).coeff n) =
      (γ.ell : ℂ) * (2 * (CircleSobolev.mulFourierSeries (fourierCoeff ⇑(kappaLiftC γ))
        (toSobolev0 γ g)).coeff n) := by linear_combination 2 * heq
  have heq2 := mul_left_cancel₀ hell heq'
  simp only [CircleSobolev.coeff_sub, Pi.sub_apply]
  have h2 : (2 • CircleSobolev.mulFourierSeries (fourierCoeff ⇑(kappaLiftC γ))
      (toSobolev0 γ g)).coeff n = 2 * (CircleSobolev.mulFourierSeries (fourierCoeff ⇑(kappaLiftC γ))
      (toSobolev0 γ g)).coeff n := by
    rw [two_nsmul, CircleSobolev.coeff_add, Pi.add_apply]; ring
  rw [h2]
  linear_combination heq2

lemma sobolev_elliptic_step {γ : GeneratingCurve} {s : ℝ} (a h : CircleSobolev s ℂ)
    (heq : ∀ n : ℤ, ((2 * Real.pi * n / γ.ell : ℂ) ^ 2) * a.coeff n = h.coeff n) :
    ∃ c : CircleSobolev (s + 2) ℂ,
      CircleSobolev.inclusion (by linarith) c = a ∧
      CircleSobolev.derivative γ.ell (le_rfl : s + 1 ≤ s + 1)
        (CircleSobolev.derivative γ.ell (by linarith : (s + 1) + 1 ≤ s + 2) c) = -h := by
  let d_seq : ℤ → ℂ := fun n ↦ (2 * Real.pi * Complex.I * n / γ.ell : ℂ) * a.coeff n
  have hell_pos : 0 < γ.ell := γ.ell_pos
  have hd_mem : Memℓp (fun n ↦ CircleSobolev.weight s n • d_seq n) 2 := by
    refine CircleSobolev.memℓp_of_forall_le (a := h) (C := γ.ell / (2 * Real.pi)) fun n ↦ ?_
    rw [mul_comm (CircleSobolev.weight s n) (‖d_seq n‖)]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [d_seq, Int.cast_zero, mul_zero, zero_div, norm_zero, zero_mul]
      have hC0 : 0 ≤ γ.ell / (2 * Real.pi) := div_nonneg hell_pos.le (by positivity)
      exact mul_nonneg hC0 (mul_nonneg (CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
    · have hnorm_coeff : ‖(2 * Real.pi * Complex.I * (n : ℂ) / (γ.ell : ℂ))‖ =
          2 * Real.pi / γ.ell * |(n : ℝ)| := by
        rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hell_pos]
        ring
      have hnorm_d : ‖d_seq n‖ = (2 * Real.pi / γ.ell * |(n : ℝ)|) * ‖a.coeff n‖ := by
        dsimp only [d_seq]; rw [norm_mul, hnorm_coeff]
      have hnorm_h : ‖h.coeff n‖ = (2 * Real.pi / γ.ell * |(n : ℝ)|) ^ 2 * ‖a.coeff n‖ := by
        rw [← heq n, norm_mul, norm_pow]
        congr 1
        rw [Complex.norm_div, Complex.norm_mul, Complex.norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hell_pos]
        ring
      have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have hstep : ‖d_seq n‖ ≤ (γ.ell / (2 * Real.pi)) * ‖h.coeff n‖ := by
        rw [hnorm_d, hnorm_h]
        have heq1 : (γ.ell / (2 * Real.pi)) * ((2 * Real.pi / γ.ell * |(n : ℝ)|) ^ 2 *
            ‖a.coeff n‖) = ((2 * Real.pi / γ.ell * |(n : ℝ)|) * |(n : ℝ)|) * ‖a.coeff n‖ := by
          field_simp [Real.pi_ne_zero, hell_pos.ne']
        rw [heq1]
        have hpos1 : 0 ≤ (2 * Real.pi / γ.ell) * |(n : ℝ)| :=
          mul_nonneg (div_nonneg (by positivity) hell_pos.le) (abs_nonneg _)
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hpos1 hn1) (norm_nonneg _)
      calc ‖d_seq n‖ * CircleSobolev.weight s n
          ≤ ((γ.ell / (2 * Real.pi)) * ‖h.coeff n‖) * CircleSobolev.weight s n :=
            mul_le_mul_of_nonneg_right hstep (CircleSobolev.weight_nonneg _ _)
        _ = γ.ell / (2 * Real.pi) * (CircleSobolev.weight s n * ‖h.coeff n‖) := by ring
  let d : CircleSobolev s ℂ := ⟨d_seq, hd_mem⟩
  obtain ⟨a₁, ha₁_inc, ha₁_der⟩ :=
    CircleSobolev.exists_inclusion_eq_and_derivative_eq γ.ell a d fun n ↦ rfl
  obtain ⟨d₁, hd₁_inc, hd₁_der⟩ :=
    CircleSobolev.exists_inclusion_eq_and_derivative_eq γ.ell d (-h) fun n ↦ by
      simp only [CircleSobolev.coeff_neg, Pi.neg_apply, d, d_seq, smul_eq_mul, ← heq n]
      have hell : (γ.ell : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr γ.ell_pos.ne'
      field_simp [hell]; ring_nf; simp [Complex.I_sq]
  obtain ⟨c, hc_inc, hc_der⟩ :=
    CircleSobolev.exists_inclusion_eq_and_derivative_eq γ.ell a₁ d₁ fun n ↦ by
      have h1 : d₁.coeff n = d.coeff n := by
        rw [← CircleSobolev.coeff_inclusion (by linarith) d₁, hd₁_inc]
      have h2 : a₁.coeff n = a.coeff n := by
        rw [← CircleSobolev.coeff_inclusion (by linarith) a₁, ha₁_inc]
      rw [h1, h2]; rfl
  have h2eq : s + 1 + 1 = s + 2 := by ring
  let c' : CircleSobolev (s + 2) ℂ := sobolevCast h2eq c
  refine ⟨c', ?_, ?_⟩
  · refine (CircleSobolev.ext (funext fun n ↦ ?_)).trans ha₁_inc
    have hc' : c'.coeff n = c.coeff n := coeff_sobolevCast h2eq c n
    have hc1 : c.coeff n = a₁.coeff n := by
      have htmp := congrArg (fun x : CircleSobolev (s + 1) ℂ ↦ x.coeff n) hc_inc
      rwa [CircleSobolev.coeff_inclusion] at htmp
    simp [hc', hc1]
  · have hder1 : CircleSobolev.derivative γ.ell (by linarith : (s + 1) + 1 ≤ s + 2) c' = d₁ := by
      refine CircleSobolev.ext (funext fun n ↦ ?_)
      have hc' : c'.coeff n = c.coeff n := coeff_sobolevCast h2eq c n
      have hder_c : (CircleSobolev.derivative γ.ell (le_rfl : (s + 1) + 1 ≤ s + 1 + 1) c).coeff n =
          d₁.coeff n := by rw [hc_der]
      simpa only [CircleSobolev.coeff_derivative, smul_eq_mul, hc'] using hder_c
    rw [hder1]
    exact hd₁_der

private lemma mulFourierSeries_invTwoKappa_two_kappa (γ : GeneratingCurve) (x : CircleSobolev 0 ℂ) :
    CircleSobolev.mulFourierSeries (fourierCoeff ⇑(invTwoKappaLiftC γ))
      (2 • CircleSobolev.mulFourierSeries (fourierCoeff ⇑(kappaLiftC γ)) x) = x := by
  have hfc : fourierCoeff (fun s ↦ (2 : ℂ) * kappaLiftC γ s) =
      (2 : ℂ) • fourierCoeff ⇑(kappaLiftC γ) := funext fun k ↦ by
    simp only [fourierCoeff, smul_eq_mul, Pi.smul_apply]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ by ring)
  rw [two_nsmul, ← two_smul ℂ, ← smul_apply, ← CircleSobolev.mulFourierSeries_smul, ← hfc,
    ← ContinuousLinearMap.comp_apply, CircleSobolev.mulFourierSeries_fourierCoeff_comp
      (invTwoKappaLiftC_contDiff γ) (contDiff_const.mul (kappaLiftC_contDiff γ))]
  have hprod : (fun s : AddCircle γ.ell ↦ invTwoKappaLiftC γ s * (2 * kappaLiftC γ s)) =
      fun _ ↦ (1 : ℂ) := funext fun s ↦ by
    dsimp only [invTwoKappaLiftC, kappaLiftC, ContinuousMap.coe_mk]
    have hk_ne : (γ.kappaLift s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (γ.kappaLift_ne_zero s)
    field_simp [hk_ne]
  rw [hprod, CircleSobolev.mulFourierSeries_fourierCoeff_one, ContinuousLinearMap.id_apply]

private lemma toSobolev0_modeSchrodinger (γ : GeneratingCurve) (m l : ℤ) (v : SmoothPeriodic1D γ) :
    ∃ u : CircleSobolev 2 ℂ,
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u = toSobolev0 γ v.toLp ∧
      toSobolev0 γ (v.modeSchrodinger γ m l).toLp =
        CircleSobolev.mulFourierSeries (fourierCoeff ⇑(invTwoKappaLiftC γ))
          (-CircleSobolev.derivative γ.ell (by norm_num : (0 : ℝ) + 1 ≤ 1)
              (CircleSobolev.derivative γ.ell (by norm_num : (1 : ℝ) + 1 ≤ 2) u) +
            CircleSobolev.mulFourierSeries (fourierCoeff ⇑(potentialMLLiftC γ m l))
              (toSobolev0 γ v.toLp)) := by
  have heq : ∀ n : ℤ, ((2 * Real.pi * n / γ.ell : ℂ) ^ 2) * (toSobolev0 γ v.toLp).coeff n =
      (2 • CircleSobolev.mulFourierSeries (fourierCoeff ⇑(kappaLiftC γ))
          (toSobolev0 γ (v.modeSchrodinger γ m l).toLp) -
        CircleSobolev.mulFourierSeries (fourierCoeff ⇑(potentialMLLiftC γ m l))
          (toSobolev0 γ v.toLp)).coeff n := by
    intro n
    have hmem : v.toLp ∈ (modeSchrodingerMinOp γ m l)†.domain :=
      ((modeSchrodingerMinOp_isFormalAdjoint γ m l).le_adjoint
        (by simpa [modeSchrodingerMinOp] using dense_smoothPeriodic1DSubmodule γ)).1 ⟨v, rfl⟩
    have hval : (modeSchrodingerMinOp γ m l)† ⟨v.toLp, hmem⟩ = (v.modeSchrodinger γ m l).toLp := by
      have hle := (modeSchrodingerMinOp_isFormalAdjoint γ m l).le_adjoint
        (by simpa [modeSchrodingerMinOp] using dense_smoothPeriodic1DSubmodule γ)
      have hv_dom : v.toLp ∈ (modeSchrodingerMinOp γ m l).domain := ⟨v, rfl⟩
      rw [← hle.2 (x := ⟨v.toLp, hv_dom⟩) (y := ⟨v.toLp, hmem⟩) rfl,
        modeSchrodingerMinOp_apply_toLp]
    simpa only [hval] using adjoint_modeSchrodingerMinOp_coeff_eq γ m l ⟨v.toLp, hmem⟩ n
  obtain ⟨u, hu_inc, hu_der⟩ := sobolev_elliptic_step (γ := γ) (toSobolev0 γ v.toLp) _ heq
  refine ⟨sobolevCast (by norm_num) u, ?_, ?_⟩
  · refine (CircleSobolev.ext (funext fun n ↦ ?_)).trans hu_inc
    simp [coeff_sobolevCast]
  · have h1 : -CircleSobolev.derivative γ.ell (by norm_num : (0 : ℝ) + 1 ≤ 1)
          (CircleSobolev.derivative γ.ell (by norm_num : (1 : ℝ) + 1 ≤ 2)
            (sobolevCast (by norm_num) u)) +
        CircleSobolev.mulFourierSeries (fourierCoeff ⇑(potentialMLLiftC γ m l))
          (toSobolev0 γ v.toLp) =
        2 • CircleSobolev.mulFourierSeries (fourierCoeff ⇑(kappaLiftC γ))
          (toSobolev0 γ (v.modeSchrodinger γ m l).toLp) := by
      have hcast1 : CircleSobolev.derivative γ.ell (by norm_num : (1 : ℝ) + 1 ≤ 2)
            (sobolevCast (by norm_num) u) =
          sobolevCast (by norm_num : (0 : ℝ) + 1 = 1)
            (CircleSobolev.derivative γ.ell (by norm_num : ((0 : ℝ) + 1) + 1 ≤ 0 + 2) u) :=
        (derivative_sobolevCast γ (by norm_num : (0 : ℝ) + 1 = 1)
          (by norm_num : (0 : ℝ) + 2 = 2) _ _ u).symm
      have hcast2 : CircleSobolev.derivative γ.ell (by norm_num : (0 : ℝ) + 1 ≤ 1)
            (sobolevCast (by norm_num : (0 : ℝ) + 1 = 1)
              (CircleSobolev.derivative γ.ell (by norm_num : ((0 : ℝ) + 1) + 1 ≤ 0 + 2) u)) =
          sobolevCast rfl (CircleSobolev.derivative γ.ell (le_rfl : (0 : ℝ) + 1 ≤ 0 + 1)
            (CircleSobolev.derivative γ.ell (by norm_num : ((0 : ℝ) + 1) + 1 ≤ 0 + 2) u)) :=
        (derivative_sobolevCast γ rfl (by norm_num : (0 : ℝ) + 1 = 1) _ _ _).symm
      rw [hcast1, hcast2]; change -(CircleSobolev.derivative γ.ell _ _) + _ = _; rw [hu_der]; abel
    rw [h1, mulFourierSeries_invTwoKappa_two_kappa]

theorem modeSchrodingerMinOp_closure_eq_adjoint (γ : GeneratingCurve) (m l : ℤ) :
    (modeSchrodingerMinOp γ m l).closure = (modeSchrodingerMinOp γ m l)† := by
  have hdense : Dense ((modeSchrodingerMinOp γ m l).domain : Set (L2CircleKappa γ)) :=
    dense_smoothPeriodic1DSubmodule γ
  have hc : (modeSchrodingerMinOp γ m l).IsClosable :=
    (modeSchrodingerMinOp_isFormalAdjoint γ m l).isClosable hdense
  have hle : (modeSchrodingerMinOp γ m l).closure ≤ (modeSchrodingerMinOp γ m l)† := by
    rw [← hc.adjoint_closure hdense]
    exact (modeSchrodingerMinOp_isFormalAdjoint γ m l).closure.le_adjoint
      (LinearPMap.dense_closure_domain hdense)
  refine le_antisymm hle ?_
  refine ⟨fun f hf ↦ ?_, fun x y hxy ↦ ?_⟩
  · set g := (modeSchrodingerMinOp γ m l)† ⟨f, hf⟩
    obtain ⟨u0, hu0_inc, hu0_der⟩ := sobolev_elliptic_step (γ := γ) (toSobolev0 γ f) _
      (adjoint_modeSchrodingerMinOp_coeff_eq γ m l ⟨f, hf⟩)
    let u : CircleSobolev 2 ℂ := sobolevCast (by norm_num) u0
    have hu_inc : CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u = toSobolev0 γ f := by
      refine (CircleSobolev.ext (funext fun n ↦ ?_)).trans hu0_inc
      simp [u, coeff_sobolevCast]
    have hu_der : CircleSobolev.derivative γ.ell (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (CircleSobolev.derivative γ.ell (by norm_num : (1 : ℝ) + 1 ≤ 2) u) =
        -(2 • CircleSobolev.mulFourierSeries (fourierCoeff ⇑(kappaLiftC γ)) (toSobolev0 γ g) -
          CircleSobolev.mulFourierSeries (fourierCoeff ⇑(potentialMLLiftC γ m l))
            (toSobolev0 γ f)) := by
      have hcast1 : CircleSobolev.derivative γ.ell (by norm_num : (1 : ℝ) + 1 ≤ 2) u =
          sobolevCast (by norm_num : (0 : ℝ) + 1 = 1)
            (CircleSobolev.derivative γ.ell (by norm_num : ((0 : ℝ) + 1) + 1 ≤ 0 + 2) u0) :=
        (derivative_sobolevCast γ (by norm_num : (0 : ℝ) + 1 = 1)
          (by norm_num : (0 : ℝ) + 2 = 2) _ _ u0).symm
      have hcast2 : CircleSobolev.derivative γ.ell (by norm_num : (0 : ℝ) + 1 ≤ 1)
            (sobolevCast (by norm_num : (0 : ℝ) + 1 = 1)
              (CircleSobolev.derivative γ.ell (by norm_num : ((0 : ℝ) + 1) + 1 ≤ 0 + 2) u0)) =
          sobolevCast rfl (CircleSobolev.derivative γ.ell (le_rfl : (0 : ℝ) + 1 ≤ 0 + 1)
            (CircleSobolev.derivative γ.ell (by norm_num : ((0 : ℝ) + 1) + 1 ≤ 0 + 2) u0)) :=
        (derivative_sobolevCast γ rfl (by norm_num : (0 : ℝ) + 1 = 1) _ _ _).symm
      rw [hcast1, hcast2]; change CircleSobolev.derivative γ.ell _ _ = _; exact hu0_der
    let L_diff : CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
      CircleSobolev.mulFourierSeries (fourierCoeff ⇑(invTwoKappaLiftC γ)) ∘L
        (-(CircleSobolev.derivative γ.ell (by norm_num : (0 : ℝ) + 1 ≤ 1) ∘L
            CircleSobolev.derivative γ.ell (by norm_num : (1 : ℝ) + 1 ≤ 2)) +
          CircleSobolev.mulFourierSeries (fourierCoeff ⇑(potentialMLLiftC γ m l)) ∘L
            CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2))
    let uSeq : ℕ → CircleSobolev 2 ℂ := fun N ↦
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, CircleSobolev.single n (u.coeff n)
    let vSeq : ℕ → SmoothPeriodic1D γ := fun N ↦
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, u.coeff n • fourierMode1D γ n
    have huSeq_tend : Tendsto uSeq atTop (𝓝 u) := by
      have hcof : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) N) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun s ↦ by
          by_cases hs : s.Nonempty
          · let M₀ : ℤ := max (s.sup' hs id) (-s.inf' hs id)
            let N : ℕ := M₀.natAbs
            refine ⟨N, fun M hM n hn ↦ Finset.mem_Icc.mpr ?_⟩
            have h1 : n ≤ s.sup' hs id := s.le_sup' id hn
            have h2 : s.inf' hs id ≤ n := s.inf'_le id hn
            have hN : M₀ ≤ (N : ℤ) := Int.le_natAbs
            have hNM : (N : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr hM
            have hm1 : s.sup' hs id ≤ M₀ := le_max_left _ _
            have hm2 : -s.inf' hs id ≤ M₀ := le_max_right _ _
            omega
          · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; exact ⟨0, fun _ _ ↦ Finset.empty_subset _⟩
      exact (CircleSobolev.hasSum_single u).comp hcof
    have hv_eq : ∀ N, toSobolev0 γ (vSeq N).toLp =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (uSeq N) := fun N ↦ by
      dsimp only [vSeq, uSeq]
      change (toSobolev0 γ) ((SmoothPeriodic1D.toLpLinearMap γ)
        (∑ n ∈ Finset.Icc (-(N : ℤ)) N, u.coeff n • fourierMode1D γ n)) = _
      rw [map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      change toSobolev0 γ (u.coeff n • fourierMode1D γ n).toLp = _
      rw [SmoothPeriodic1D.toLp_smul, map_smul, toSobolev0_toLp_fourierMode1D,
        CircleSobolev.inclusion_single, ← map_smul, smul_eq_mul, mul_one]
    have hv_tend : Tendsto (fun N ↦ (vSeq N).toLp) atTop (𝓝 f) := by
      have hlim := ((toSobolev0 γ).symm.continuous.comp
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)).continuous).tendsto u |>.comp
        huSeq_tend
      have htarget : ((toSobolev0 γ).symm ∘
          CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)) u = f := by
        dsimp only [Function.comp_apply]; rw [hu_inc, (toSobolev0 γ).symm_apply_apply]
      rw [htarget] at hlim
      refine hlim.congr fun N ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← hv_eq N, (toSobolev0 γ).symm_apply_apply]
    have hBv_eq : ∀ N, toSobolev0 γ ((vSeq N).modeSchrodinger γ m l).toLp =
        L_diff (uSeq N) := fun N ↦ by
      obtain ⟨w, hw_inc, hw_eq⟩ := toSobolev0_modeSchrodinger γ m l (vSeq N)
      have hwu : w = uSeq N :=
        CircleSobolev.inclusion_injective (by norm_num) (hw_inc.trans (hv_eq N))
      rw [hw_eq, hwu, hv_eq N]
      rfl
    have hLg : L_diff u = toSobolev0 γ g := by
      have hsub : -CircleSobolev.derivative γ.ell (by norm_num : (0 : ℝ) + 1 ≤ 1)
            (CircleSobolev.derivative γ.ell (by norm_num : (1 : ℝ) + 1 ≤ 2) u) +
          CircleSobolev.mulFourierSeries (fourierCoeff ⇑(potentialMLLiftC γ m l))
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u) =
          2 • CircleSobolev.mulFourierSeries (fourierCoeff ⇑(kappaLiftC γ)) (toSobolev0 γ g) := by
        rw [hu_der, hu_inc]
        abel
      dsimp only [L_diff]
      rw [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.comp_apply,
        neg_apply, ContinuousLinearMap.comp_apply, hsub, mulFourierSeries_invTwoKappa_two_kappa]
    have hBv_tend : Tendsto (fun N ↦ ((vSeq N).modeSchrodinger γ m l).toLp) atTop (𝓝 g) := by
      have hlim := ((toSobolev0 γ).symm.continuous.comp L_diff.continuous).tendsto u |>.comp
        huSeq_tend
      have htarget : ((toSobolev0 γ).symm ∘ L_diff) u = g := by
        dsimp only [Function.comp_apply]; rw [hLg, (toSobolev0 γ).symm_apply_apply]
      rw [htarget] at hlim
      refine hlim.congr fun N ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← hBv_eq N, (toSobolev0 γ).symm_apply_apply]
    have hmem_graph : (f, g) ∈ ((modeSchrodingerMinOp γ m l).graph).topologicalClosure := by
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
      exact mem_closure_of_tendsto (hv_tend.prodMk_nhds hBv_tend) (Eventually.of_forall fun N ↦ by
        refine (modeSchrodingerMinOp γ m l).mem_graph_iff.mpr ?_
        have hvN : (vSeq N).toLp ∈ (modeSchrodingerMinOp γ m l).domain := ⟨vSeq N, rfl⟩
        exact ⟨⟨(vSeq N).toLp, hvN⟩, rfl, modeSchrodingerMinOp_apply_toLp γ m l (vSeq N) hvN⟩)
    rw [hc.graph_closure_eq_closure_graph] at hmem_graph
    obtain ⟨z, hz1, -⟩ := (modeSchrodingerMinOp γ m l).closure.mem_graph_iff.mp hmem_graph
    dsimp only at hz1
    exact hz1 ▸ z.2
  · exact (hle.2 (x := y) (y := x) hxy.symm).symm

theorem isEssentiallySelfAdjoint_modeSchrodingerMinOp (γ : GeneratingCurve) (m l : ℤ) :
    (modeSchrodingerMinOp γ m l).IsEssentiallySelfAdjoint :=
  (LinearPMap.isEssentiallySelfAdjoint_iff_closure_eq_adjoint
    (by simpa [modeSchrodingerMinOp] using dense_smoothPeriodic1DSubmodule γ)
    (modeSchrodingerMinOp_isFormalAdjoint γ m l)).mpr
    (modeSchrodingerMinOp_closure_eq_adjoint γ m l)

theorem isSelfAdjoint_modeSchrodingerOp (γ : GeneratingCurve) (m l : ℤ) :
    IsSelfAdjoint (modeSchrodingerOp γ m l) :=
  (isEssentiallySelfAdjoint_modeSchrodingerMinOp γ m l).isSelfAdjoint_closure

theorem mem_modeSchrodingerOp_domain_sobolev (γ : GeneratingCurve) (m l : ℤ)
    {f : L2CircleKappa γ} (hf : f ∈ (modeSchrodingerOp γ m l).domain) :
    ∃ u : CircleSobolev 2 ℂ,
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u = toSobolev0 γ f := by
  have hf_adj : f ∈ (modeSchrodingerMinOp γ m l)†.domain := by
    change f ∈ (modeSchrodingerMinOp γ m l).closure.domain at hf
    rw [modeSchrodingerMinOp_closure_eq_adjoint] at hf; exact hf
  obtain ⟨u, hu, _⟩ := sobolev_elliptic_step (γ := γ) (toSobolev0 γ f) _
    (adjoint_modeSchrodingerMinOp_coeff_eq γ m l ⟨f, hf_adj⟩)
  refine ⟨sobolevCast (by norm_num) u, (CircleSobolev.ext (funext fun n ↦ ?_)).trans hu⟩
  simp [coeff_sobolevCast]

theorem hasCompactResolvent_modeSchrodingerOp (γ : GeneratingCurve) (m l : ℤ) :
    (modeSchrodingerOp γ m l).HasCompactResolvent := by
  have hsa := isSelfAdjoint_modeSchrodingerOp γ m l
  rw [hsa.hasCompactResolvent_iff_isCompactOperator_resolvent (z := Complex.I) (by simp)]
  let R := (modeSchrodingerOp γ m l).resolvent Complex.I
  have hR_sobolev : ∀ x : L2CircleKappa γ, ∃ u : CircleSobolev 2 ℂ,
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) u = toSobolev0 γ (R x) := fun x ↦
    mem_modeSchrodingerOp_domain_sobolev γ m l
      (LinearPMap.resolvent_mem_domain hsa.I_mem_resolventSet x)
  let R_H2ₗ : L2CircleKappa γ →ₗ[ℂ] CircleSobolev 2 ℂ :=
    { toFun := fun x ↦ (hR_sobolev x).choose
      map_add' := fun x y ↦ CircleSobolev.inclusion_injective (by norm_num : (0 : ℝ) ≤ 2) <| by
        rw [map_add (CircleSobolev.inclusion _), (hR_sobolev (x + y)).choose_spec,
          (hR_sobolev x).choose_spec, (hR_sobolev y).choose_spec, map_add R, map_add (toSobolev0 γ)]
      map_smul' := fun c x ↦ CircleSobolev.inclusion_injective (by norm_num : (0 : ℝ) ≤ 2) <| by
        rw [map_smul (CircleSobolev.inclusion _), (hR_sobolev (c • x)).choose_spec,
          (hR_sobolev x).choose_spec, map_smul R, map_smul (toSobolev0 γ)]; rfl }
  have hclosed : _root_.IsClosed (R_H2ₗ.graph : Set (L2CircleKappa γ × CircleSobolev 2 ℂ)) := by
    have hgr : (R_H2ₗ.graph : Set (L2CircleKappa γ × CircleSobolev 2 ℂ)) =
        {p | CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) p.2 = toSobolev0 γ (R p.1)} := by
      ext ⟨x, u⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ h ▸ (hR_sobolev x).choose_spec, fun h ↦
        CircleSobolev.inclusion_injective (by norm_num : (0 : ℝ) ≤ 2)
          (h.trans (hR_sobolev x).choose_spec.symm)⟩
    rw [hgr]
    exact isClosed_eq ((CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)).continuous.comp
      continuous_snd) (((toSobolev0 γ).continuous.comp R.continuous).comp continuous_fst)
  let R_H2 : L2CircleKappa γ →L[ℂ] CircleSobolev 2 ℂ :=
    ContinuousLinearMap.ofIsClosedGraph hclosed
  have hfac : (R : L2CircleKappa γ →L[ℂ] L2CircleKappa γ) =
      (toSobolev0 γ).symm.toContinuousLinearMap ∘L
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) ∘L R_H2) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hx : R_H2 x = (hR_sobolev x).choose := rfl
    change R x = (toSobolev0 γ).symm (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (R_H2 x))
    rw [hx, (hR_sobolev x).choose_spec, (toSobolev0 γ).symm_apply_apply]
  change IsCompactOperator ⇑R
  rw [hfac]
  exact ((CircleSobolev.isCompactOperator_inclusion
    (by norm_num : (0 : ℝ) < 2)).comp_clm R_H2).clm_comp (toSobolev0 γ).symm.toContinuousLinearMap


end Papers.arxiv_2110_06704

end
