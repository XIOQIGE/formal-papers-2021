module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "Energy balance for
   nonholonomic nonlinear systems", arXiv:2107.04595 (v1), https://arxiv.org/abs/2107.04595.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2107_04595.VoronecEquations
public import Papers.arxiv_2107_04595.ExamplesEquations
public import Papers.arxiv_2107_04595.ExamplesPerpendicular

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Genuine-Carrier Counterexamples to Source Coefficient and Equation Discrepancies

Concrete, regular `HolonomicSystem` witnesses with strictly positive masses and smooth `C^∞`
trajectories refuting the unamended Section 2 coefficient and equation formulas printed in
`arXiv:2107.04595v1` under all standing and local assumptions (verified under standard Lean axioms).

## Main declarations

* Multi-sum `coeffC`/`coeffE`/`coeffG` counterexamples for `k = 2`:
  `shearedParticle3DSystem`, `contDiff_shearedParticle3DSystem`,
  `isRegularAt_shearedParticle3DSystem`, `shearedLinearAlpha`, `counterexample_coeffC_double_sum`,
  `counterexample_coeffE_double_sum`, `counterexample_coeffG_triple_sum`.
* Zero-order Newtonian coefficient `coeffG` counterexamples: `counterexample_coeffG_cartesian`,
  `counterexample_coeffG_cartesian_partialT`, `counterexample_ex1_coeffG_snd`.
* Section 2 worked-example counterexamples: `counterexample_ex2_coeffC`,
  `counterexample_ex2_vnl2_and_coeffB`, `counterexample_ex2_vnl_row2`, `counterexample_ex3_coeffC`.

## Source correspondence

* `main.tex:258-281`: `counterexample_coeffC_double_sum` (`k = 2` double-sum
  `C_i^r` multiplication, `5 ≠ 7`), `counterexample_coeffE_double_sum` (`k = 2` double-sum
  `2 η_{r,m+μ}` in `E_i^r`, `4 ≠ 2`), and `counterexample_coeffG_triple_sum` (`k = 2` triple-sum
  `g ∂_t α + ζ` in `G_i`, `6 ≠ 2`).
* `main.tex:337-338` (Remark 1): `counterexample_coeffG_cartesian` (omitted
  `∂α_ν/∂q̇_i` factor in Cartesian `G_i`, `0 ≠ 1`) and `counterexample_coeffG_cartesian_partialT`
  (omitted `∂α_ν/∂t`, `1 ≠ 0`).
* `main.tex:390` (Example 1): `counterexample_ex1_coeffG_snd` (sign of second component of `G` on
  `ex4System`, `4 ≠ -4`).
* `main.tex:586, 588, 602-603, 616, 628-630` (Example 2): `counterexample_ex2_coeffC` (`M₁` vs
  `M₂` and spurious `q̇₃²`), `counterexample_ex2_vnl2_and_coeffB` (sign of `-q̇₁ q̈₃` and missing
  `2` in `B_2^1`), and `counterexample_ex2_vnl_row2` (missing `2` in `\label{vnlvelperp}` row 2).
* `main.tex:651` (Example 3): `counterexample_ex3_coeffC` (extra factor `M` in `C_i^i`,
  `8/3 ≠ 10/3`).
-/

namespace Papers.arxiv_2107_04595

public section

open scoped Topology ContDiff RealInnerProductSpace

private lemma ca0 : (Fin.castAdd 1 (0 : Fin 2) : Fin 3) = 0 := rfl
private lemma ca1 : (Fin.castAdd 1 (1 : Fin 2) : Fin 3) = 1 := rfl
private lemma na0 : (Fin.natAdd 2 (0 : Fin 1) : Fin 3) = 2 := rfl

private lemma contDiff_fin3 {f₀ f₁ f₂ : ℝ → ℝ} (h0 : ContDiff ℝ ⊤ f₀) (h1 : ContDiff ℝ ⊤ f₁)
    (h2 : ContDiff ℝ ⊤ f₂) : ContDiff ℝ ⊤ (fun s : ℝ ↦ (![f₀ s, f₁ s, f₂ s] : Fin (1 + 2) → ℝ)) :=
  contDiff_pi.mpr fun j ↦ by fin_cases j <;> assumption

private noncomputable def mkP1L : (Fin 3 → ℝ) →L[ℝ] ParticleSpace 1 :=
  ContinuousLinearMap.pi fun _ ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap

private lemma mkP1L_ofLp (v : Fin 3 → ℝ) (c : Fin 3) : (mkP1L v 0).ofLp c = v c := rfl

private lemma partialQ_mkP1L {n : ℕ} {f : ConfigTime n → Fin 3 → ℝ} {pc : ConfigTime n}
    (hf : ∀ c, DifferentiableAt ℝ (fun x ↦ f x c) pc) (j : Fin n) :
    partialQ (fun x ↦ mkP1L (f x)) j pc = mkP1L (fun c ↦ partialQ (fun x ↦ f x c) j pc) := by
  have hfn : (fun x ↦ mkP1L (f x)) = mkP1L ∘ f := rfl
  have hd : DifferentiableAt ℝ f pc := differentiableAt_pi.mpr hf
  rw [partialQ_apply, hfn, (mkP1L.hasFDerivAt.comp pc hd.hasFDerivAt).fderiv]
  ext a c; rw [Subsingleton.elim a 0]; simp only [ContinuousLinearMap.comp_apply, mkP1L_ofLp]
  rw [partialQ_apply]; have hpi := (hasFDerivAt_pi.mpr fun d ↦ (hf d).hasFDerivAt).fderiv
  change (fderiv ℝ (fun x d ↦ f x d) pc (Pi.single j 1, 0)) c = _; rw [hpi]; rfl

private lemma partialT_mkP1L {n : ℕ} {f : ConfigTime n → Fin 3 → ℝ} {pc : ConfigTime n}
    (hf : ∀ c, DifferentiableAt ℝ (fun x ↦ f x c) pc) :
    partialT (fun x ↦ mkP1L (f x)) pc = mkP1L (fun c ↦ partialT (fun x ↦ f x c) pc) := by
  have hfn : (fun x ↦ mkP1L (f x)) = mkP1L ∘ f := rfl
  have hd : DifferentiableAt ℝ f pc := differentiableAt_pi.mpr hf
  rw [partialT_apply, hfn, (mkP1L.hasFDerivAt.comp pc hd.hasFDerivAt).fderiv]
  ext a c; rw [Subsingleton.elim a 0]; simp only [ContinuousLinearMap.comp_apply, mkP1L_ofLp]
  rw [partialT_apply]; have hpi := (hasFDerivAt_pi.mpr fun d ↦ (hf d).hasFDerivAt).fderiv
  change (fderiv ℝ (fun x d ↦ f x d) pc (0, 1)) c = _; rw [hpi]; rfl

private lemma euclidDot_mkP1L (u v : Fin 3 → ℝ) :
    euclidDot (mkP1L u) (mkP1L v) = ∑ c : Fin 3, u c * v c := by
  rw [euclidDot_def, Fin.sum_univ_one, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, mkP1L_ofLp, Fin.sum_univ_three]; ring

/-! ### 1. Multi-sum `coeffC` and `coeffE` counterexamples for `k = 2` -/

/-- Sheared 3D single-particle holonomic system `X(q, t) = (q₀ + q₁, q₁, q₂)` of unit mass. -/
noncomputable def shearedParticle3DSystem : HolonomicSystem 1 (1 + 2) where
  mass := fun _ ↦ 1; mass_pos := fun _ ↦ zero_lt_one
  config := fun pc _ ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm ![pc.1 0 + pc.1 1, pc.1 1, pc.1 2]

/-- Mass vector of `shearedParticle3DSystem`. -/
@[simp] theorem shearedParticle3DSystem_mass : shearedParticle3DSystem.mass = fun _ ↦ 1 := by rfl

/-- Configuration map of `shearedParticle3DSystem`. -/
@[simp] theorem shearedParticle3DSystem_config (pc : ConfigTime (1 + 2)) (a : Fin 1) :
    shearedParticle3DSystem.config pc a =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![pc.1 0 + pc.1 1, pc.1 1, pc.1 2] := by rfl

private noncomputable def shearedCLM : ConfigTime (1 + 2) →L[ℝ] ParticleSpace 1 :=
  ContinuousLinearMap.pi fun _ ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun c : Fin 3 ↦ ![ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 ↦ ℝ) 0 + ContinuousLinearMap.proj 1,
      ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 2] c).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ))

private lemma shearedCLM_ofLp (pc : ConfigTime (1 + 2)) (c : Fin 3) :
    (shearedCLM pc 0).ofLp c = ![pc.1 0 + pc.1 1, pc.1 1, pc.1 2] c := by
  fin_cases c <;> simp [shearedCLM]

private lemma sheared_config_eq_clm : shearedParticle3DSystem.config = shearedCLM := by
  ext pc a c; fin_cases a; exact (shearedCLM_ofLp pc c).symm

/-- Global `C^∞` smoothness of `shearedParticle3DSystem`. -/
theorem contDiff_shearedParticle3DSystem : ContDiff ℝ ⊤ shearedParticle3DSystem.config := by
  rw [sheared_config_eq_clm]; exact shearedCLM.contDiff

/-- Regularity of `shearedParticle3DSystem` at every configuration-time point. -/
theorem isRegularAt_shearedParticle3DSystem (pc : ConfigTime (1 + 2)) :
    shearedParticle3DSystem.IsRegularAt pc := by
  rw [HolonomicSystem.isRegularAt_iff, sheared_config_eq_clm, Fintype.linearIndependent_iff]
  intro c hc
  have hev (d : Fin 3) : (∑ k : Fin 3, c k • shearedCLM (Pi.single k 1, 0) 0).ofLp d = 0 := by
    simpa [partialQ_apply, shearedCLM.hasFDerivAt.fderiv] using
      congr_arg (fun U : ParticleSpace 1 ↦ (U 0).ofLp d) hc
  have h0 := hev 0; have h1 := hev 1; have h2 := hev 2
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    shearedCLM_ofLp] at h0 h1 h2
  norm_num at h0 h1 h2; intro j; fin_cases j <;> dsimp <;> linarith

/-- Smooth linear constraints `α₀(v) = v₀`, `α₁(v) = 0` for `m = 1`, `k = 2`. -/
def shearedLinearAlpha : Fin 2 → PhaseTime (1 + 2) 1 → ℝ :=
  fun ν p ↦ if ν = 0 then p.1.2 0 else 0

/-- Unapplied definition of `shearedLinearAlpha`. -/
theorem shearedLinearAlpha_def :
    shearedLinearAlpha = fun ν p ↦ if ν = 0 then p.1.2 0 else 0 := by rfl

/-- Evaluation formula for `shearedLinearAlpha`. -/
@[simp, grind =] theorem shearedLinearAlpha_apply (ν : Fin 2) (p : PhaseTime (1 + 2) 1) :
    shearedLinearAlpha ν p = if ν = 0 then p.1.2 0 else 0 := by rfl

/-- Genuine-carrier counterexample showing that for `k = 2` constraints on
`shearedParticle3DSystem` with off-diagonal metric entry `g_{0,1} = 1`, wrapping the linear `α_ν`
cross-terms inside the double sum `∑_{ν,μ}` multiplies them by `k = 2` and disagrees with
`X_0^{(M)} · X_0`. -/
theorem counterexample_coeffC_double_sum (p : PhaseTime (1 + 2) 1) :
    ContDiff ℝ ⊤ shearedParticle3DSystem.config ∧
      shearedParticle3DSystem.IsRegularAt (p.1.1, p.2) ∧
      (∀ ν : Fin 2, ContDiff ℝ ⊤ (shearedLinearAlpha ν)) ∧
      euclidDot (massWeight shearedParticle3DSystem.mass
          (virtualBasis shearedParticle3DSystem shearedLinearAlpha 0 p))
        (virtualBasis shearedParticle3DSystem shearedLinearAlpha 0 p) ≠
        metricG shearedParticle3DSystem (Fin.castAdd 2 0) (Fin.castAdd 2 0) (p.1.1, p.2) +
          ∑ ν : Fin 2, ∑ μ : Fin 2,
            (metricG shearedParticle3DSystem (Fin.castAdd 2 0) (Fin.natAdd 1 ν) (p.1.1, p.2) *
                phasePartialV (shearedLinearAlpha ν) 0 p +
              metricG shearedParticle3DSystem (Fin.natAdd 1 ν) (Fin.castAdd 2 0) (p.1.1, p.2) *
                phasePartialV (shearedLinearAlpha ν) 0 p +
              metricG shearedParticle3DSystem (Fin.natAdd 1 ν) (Fin.natAdd 1 μ) (p.1.1, p.2) *
                phasePartialV (shearedLinearAlpha μ) 0 p *
                phasePartialV (shearedLinearAlpha ν) 0 p) := by
  refine ⟨contDiff_shearedParticle3DSystem, isRegularAt_shearedParticle3DSystem (p.1.1, p.2),
    fun ν ↦ by fin_cases ν <;> [exact (by fun_prop : ContDiff ℝ ⊤
      fun x : PhaseTime 3 1 ↦ x.1.2 0); exact contDiff_const], ?_⟩
  rw [← coeffC_eq_euclidDot, coeffC_apply]
  have hpV0 : phasePartialV (shearedLinearAlpha 0) 0 p = 1 := by
    change phasePartialV (fun x : PhaseTime 3 1 ↦ x.1.2 0) 0 p = 1; simp
  have hpV1 : phasePartialV (shearedLinearAlpha 1) 0 p = 0 := by
    change phasePartialV (fun _ : PhaseTime 3 1 ↦ (0 : ℝ)) 0 p = 0; simp
  have hg (i j : Fin 3) : metricG shearedParticle3DSystem i j (p.1.1, p.2) =
      ![![1, 1, 0], ![1, 2, 0], ![0, 0, 1]] i j := by
    rw [metricG_def, partialQ_massWeight_fn, euclidDot_def, Fin.sum_univ_one]
    simp only [partialQ_apply, sheared_config_eq_clm, shearedCLM.hasFDerivAt.fderiv,
      massWeight_apply, shearedParticle3DSystem_mass, one_smul, PiLp.inner_apply,
      Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, shearedCLM_ofLp]
    fin_cases i <;> fin_cases j <;> simp; norm_num
  simp only [Fin.sum_univ_two, hpV0, hpV1, show (Fin.castAdd 2 (0 : Fin 1) : Fin 3) = 0 from rfl,
    show (Fin.natAdd 1 (0 : Fin 2) : Fin 3) = 1 from rfl,
    show (Fin.natAdd 1 (1 : Fin 2) : Fin 3) = 2 from rfl, hg]; norm_num

/-- Genuine-carrier counterexample showing that for `k = 2` on a regular `C^∞` rheonomic 3D
particle `X(q, t) = (q₀, t q₀ + q₁, q₂)` under `shearedLinearAlpha` along `q(s) = (s, s, 0)` at
`t = 0`, wrapping `2 η_{r,m+μ}` inside the double sum `∑_{ν,μ}` (`main.tex:263-268`) doubles the
rheonomic contribution and disagrees with `coeffE` (`4 ≠ 2`). -/
theorem counterexample_coeffE_double_sum :
    let sys : HolonomicSystem 1 (1 + 2) := {
      mass := fun _ ↦ 1
      mass_pos := fun _ ↦ zero_lt_one
      config := fun x _ ↦
        (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x.1 0, x.2 * x.1 0 + x.1 1, x.1 2] }
    let α := shearedLinearAlpha
    let q : ℝ → Fin (1 + 2) → ℝ := fun s ↦ ![s, s, 0]
    let p : PhaseTime (1 + 2) 1 := phasePoint q 0
    ContDiff ℝ ⊤ sys.config ∧ (∀ pc, sys.IsRegularAt pc) ∧ (∀ ν : Fin 2, ContDiff ℝ ⊤ (α ν)) ∧
      ContDiff ℝ ⊤ q ∧ SatisfiesConstraints α q Set.univ ∧ coeffE sys α 0 0 p ≠
        (∑ ν : Fin 2, ∑ μ : Fin 2,
          (2 * christoffelXi sys (Fin.castAdd 2 0) (Fin.natAdd 1 ν) (Fin.natAdd 1 μ)
                (p.1.1, p.2) * α ν p +
              metricG sys (Fin.natAdd 1 ν) (Fin.natAdd 1 μ) (p.1.1, p.2) *
                phasePartialQ (α ν) (Fin.castAdd 2 0) p +
              2 * rheonomicEta sys (Fin.castAdd 2 0) (Fin.natAdd 1 μ) (p.1.1, p.2)) *
            phasePartialV (α μ) 0 p) +
          (∑ ν : Fin 2,
            (2 * christoffelXi sys (Fin.castAdd 2 0) (Fin.natAdd 1 ν) (Fin.castAdd 2 0)
                  (p.1.1, p.2) * α ν p +
              metricG sys (Fin.natAdd 1 ν) (Fin.castAdd 2 0) (p.1.1, p.2) *
                phasePartialQ (α ν) (Fin.castAdd 2 0) p)) +
          2 * rheonomicEta sys (Fin.castAdd 2 0) (Fin.castAdd 2 0) (p.1.1, p.2) := by
  intro sys α q p
  have hsys_cfg : sys.config = fun x ↦ mkP1L (fun c ↦
      if c = 0 then x.1 0 else if c = 1 then x.2 * x.1 0 + x.1 1 else x.1 2) := by
    ext x a c; rw [Subsingleton.elim a 0]; fin_cases c <;> simp [sys, mkP1L_ofLp]
  have hcfg_cd : ContDiff ℝ ⊤ sys.config := by
    rw [hsys_cfg]; refine mkP1L.contDiff.comp (contDiff_pi.mpr fun c ↦ ?_)
    fin_cases c
    · simpa using (by fun_prop : ContDiff ℝ ⊤ fun x : ConfigTime 3 ↦ x.1 0)
    · simpa using (by fun_prop : ContDiff ℝ ⊤ fun x : ConfigTime 3 ↦ x.2 * x.1 0 + x.1 1)
    · simpa using (by fun_prop : ContDiff ℝ ⊤ fun x : ConfigTime 3 ↦ x.1 2)
  have hmw : (fun x : ConfigTime 3 ↦ massWeight sys.mass (sys.config x)) = sys.config := by
    ext x a c; rw [Subsingleton.elim a 0]; simp [sys, massWeight_apply]
  have hdf (d : Fin 3) (x : ConfigTime 3) :
      DifferentiableAt ℝ (fun y : ConfigTime 3 ↦ y.1 d) x :=
    (differentiableAt_pi.mp differentiableAt_fst) d
  have hdt (x : ConfigTime 3) : DifferentiableAt ℝ (fun y : ConfigTime 3 ↦ y.2) x :=
    differentiableAt_snd
  have hpQ_fn (j : Fin 3) : partialQ sys.config j = fun x ↦
      mkP1L (fun c ↦ if j = 0 then (if c = 0 then 1 else if c = 1 then x.2 else 0)
        else if j = 1 then (if c = 1 then 1 else 0) else (if c = 2 then 1 else 0)) := by
    rw [hsys_cfg]; ext pc a c
    have hf (d : Fin 3) : DifferentiableAt ℝ (fun x : ConfigTime 3 ↦
        if d = 0 then x.1 0 else if d = 1 then x.2 * x.1 0 + x.1 1 else x.1 2) pc := by
      fin_cases d <;> dsimp
      · exact hdf 0 pc
      · exact ((hdt pc).fun_mul (hdf 0 pc)).fun_add (hdf 1 pc)
      · exact hdf 2 pc
    have hp' := congr_arg (fun U : ParticleSpace 1 ↦ (U a).ofLp c) (partialQ_mkP1L hf j)
    rw [Subsingleton.elim a 0] at hp' ⊢; rw [hp']
    simp only [mkP1L_ofLp]; fin_cases c <;> fin_cases j <;> dsimp
    · simp
    · simp
    · simp
    · rw [partialQ_add 0 ((hdt pc).fun_mul (hdf 0 pc)) (hdf 1 pc),
        partialQ_mul 0 (hdt pc) (hdf 0 pc)]; simp
    · rw [partialQ_add 1 ((hdt pc).fun_mul (hdf 0 pc)) (hdf 1 pc),
        partialQ_mul 1 (hdt pc) (hdf 0 pc)]; simp
    · rw [partialQ_add 2 ((hdt pc).fun_mul (hdf 0 pc)) (hdf 1 pc),
        partialQ_mul 2 (hdt pc) (hdf 0 pc)]; simp
    · simp
    · simp
    · simp
  have hpT_fn : partialT sys.config = fun x ↦ mkP1L (fun c ↦ if c = 1 then x.1 0 else 0) := by
    rw [hsys_cfg]; ext pc a c
    have hf (d : Fin 3) : DifferentiableAt ℝ (fun x : ConfigTime 3 ↦
        if d = 0 then x.1 0 else if d = 1 then x.2 * x.1 0 + x.1 1 else x.1 2) pc := by
      fin_cases d <;> dsimp
      · exact hdf 0 pc
      · exact ((hdt pc).fun_mul (hdf 0 pc)).fun_add (hdf 1 pc)
      · exact hdf 2 pc
    have hp' := congr_arg (fun U : ParticleSpace 1 ↦ (U a).ofLp c) (partialT_mkP1L hf)
    rw [Subsingleton.elim a 0] at hp' ⊢; rw [hp']
    simp only [mkP1L_ofLp]; fin_cases c <;> dsimp
    · simp
    · rw [partialT_add ((hdt pc).fun_mul (hdf 0 pc)) (hdf 1 pc),
        partialT_mul (hdt pc) (hdf 0 pc)]; simp
    · simp
  have hreg (pc : ConfigTime 3) : sys.IsRegularAt pc := by
    rw [HolonomicSystem.isRegularAt_iff, Fintype.linearIndependent_iff]; intro coef hc
    have hev (c : Fin 3) : (∑ k : Fin 3, coef k • partialQ sys.config k pc 0).ofLp c = 0 := by
      simpa using congr_arg (fun U : ParticleSpace 1 ↦ (U 0).ofLp c) hc
    simp only [hpQ_fn, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      mkP1L_ofLp] at hev
    have h0 := hev 0; have h1 := hev 1; have h2 := hev 2
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, mul_zero, add_zero, zero_add,
      Fin.reduceEq] at h0 h1 h2
    rw [h0, zero_mul, zero_add] at h1
    intro j; fin_cases j <;> [exact h0; exact h1; exact h2]
  have hq_cd : ContDiff ℝ ⊤ q := contDiff_fin3 contDiff_id contDiff_id contDiff_const
  have hd0 (s : ℝ) : deriv (fun u ↦ q u 0) s = 1 := (hasDerivAt_id' s).deriv
  have hd1 (s : ℝ) : deriv (fun u ↦ q u 1) s = 1 := (hasDerivAt_id' s).deriv
  have hd2 (s : ℝ) : deriv (fun u ↦ q u 2) s = 0 := deriv_const s (0 : ℝ)
  have hcon : SatisfiesConstraints α q Set.univ := by
    rw [satisfiesConstraints_iff]; intro s _ ν; fin_cases ν
    · simp [α, indepVel_apply, hd0, hd1,
        show (Fin.castAdd 2 (0 : Fin 1) : Fin 3) = 0 from rfl,
        show (Fin.natAdd 1 (0 : Fin 2) : Fin 3) = 1 from rfl]
    · simp [α, hd2, show (Fin.natAdd 1 (1 : Fin 2) : Fin 3) = 2 from rfl]
  refine ⟨hcfg_cd, hreg, fun ν ↦ by fin_cases ν <;> [exact (by fun_prop : ContDiff ℝ ⊤
    fun x : PhaseTime 3 1 ↦ x.1.2 0); exact contDiff_const], hq_cd, hcon, ?_⟩
  have hxi (i j l : Fin 3) : christoffelXi sys i j l (p.1.1, p.2) = 0 := by
    rw [christoffelXi_def, hmw, hpQ_fn]
    have h0 : partialQ (fun x ↦ mkP1L (fun c : Fin 3 ↦
        if j = 0 then (if c = 0 then 1 else if c = 1 then x.2 else 0)
        else if j = 1 then (if c = 1 then 1 else 0) else (if c = 2 then 1 else 0)))
        i (p.1.1, p.2) = 0 := by
      have hf (c : Fin 3) : DifferentiableAt ℝ (fun x : ConfigTime 3 ↦
          if j = 0 then (if c = 0 then 1 else if c = 1 then x.2 else 0)
          else if j = 1 then (if c = 1 then 1 else 0) else (if c = 2 then 1 else 0))
          (p.1.1, p.2) := by
        fin_cases j <;> fin_cases c <;> dsimp <;>
          first | exact differentiableAt_const _ | exact hdt _
      rw [partialQ_mkP1L hf i]
      ext a c; rw [Subsingleton.elim a 0]; fin_cases j <;> fin_cases c <;> simp [mkP1L_ofLp]
    rw [h0, euclidDot_zero_left]
  have heta (i j : Fin 3) : rheonomicEta sys i j (p.1.1, p.2) =
      if i = 0 ∧ j = 1 then 1 else 0 := by
    rw [rheonomicEta_def, hmw, hpT_fn, hpQ_fn]
    have hf (c : Fin 3) : DifferentiableAt ℝ (fun x : ConfigTime 3 ↦
        if c = 1 then x.1 0 else 0) (p.1.1, p.2) := by
      fin_cases c <;> dsimp <;> [exact differentiableAt_const _; exact hdf 0 _;
        exact differentiableAt_const _]
    rw [partialQ_mkP1L hf i]
    have hq0 : (fun c : Fin 3 ↦ partialQ (fun x : ConfigTime 3 ↦
        if c = 1 then x.1 0 else 0) i (p.1.1, p.2)) =
        fun c ↦ if i = 0 ∧ c = 1 then 1 else 0 := by
      ext c; fin_cases c <;> fin_cases i <;> simp
    have hpt0 : p.2 = 0 := phasePoint_snd q 0
    rw [hq0, euclidDot_mkP1L, hpt0]; fin_cases i <;> fin_cases j <;> simp
  have hpQα (ν : Fin 2) (j : Fin 3) : phasePartialQ (α ν) j p = 0 := by
    fin_cases ν
    · change phasePartialQ (fun x : PhaseTime 3 1 ↦ x.1.2 0) j p = 0; simp
    · change phasePartialQ (fun _ : PhaseTime 3 1 ↦ (0 : ℝ)) j p = 0; simp
  have hpVα (ν : Fin 2) : phasePartialV (α ν) 0 p = if ν = 0 then 1 else 0 := by
    fin_cases ν
    · change phasePartialV (fun x : PhaseTime 3 1 ↦ x.1.2 0) 0 p = 1; simp
    · change phasePartialV (fun _ : PhaseTime 3 1 ↦ (0 : ℝ)) 0 p = 0; simp
  rw [coeffE_def]; simp only [Fin.sum_univ_two, hxi, heta, hpQα, hpVα,
    show (Fin.castAdd 2 (0 : Fin 1) : Fin 3) = 0 from rfl,
    show (Fin.natAdd 1 (0 : Fin 2) : Fin 3) = 1 from rfl,
    show (Fin.natAdd 1 (1 : Fin 2) : Fin 3) = 2 from rfl]
  norm_num

/-! ### 2. Zero-order Newtonian coefficient `coeffG` counterexamples -/

/-- Genuine-carrier counterexample on `cartesian3DSystem` with stationary constraint
`q̇₂ = q₂ q̇₀` along `q(s) = (s, 0, e^s)` at `t = 0`, where `coeffG` vanishes for `i = 1` whereas
omitting the outer `∂α_ν/∂q̇_i` factor yields `1`. -/
theorem counterexample_coeffG_cartesian :
    let sys : HolonomicSystem 1 (2 + 1) :=
      cartesian3DSystem (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
    let α : Fin 1 → PhaseTime (2 + 1) 2 → ℝ := fun _ x ↦ x.1.1 2 * x.1.2 0
    let q : ℝ → Fin (2 + 1) → ℝ := fun s ↦ ![s, 0, Real.exp s]
    let p : PhaseTime (2 + 1) 2 := phasePoint q 0
    ContDiff ℝ ⊤ sys.config ∧ sys.IsRegularAt (p.1.1, p.2) ∧
      (∀ ν : Fin 1, ContDiff ℝ ⊤ (α ν)) ∧ (∀ ν : Fin 1, phasePartialT (α ν) p = 0) ∧
      SatisfiesConstraints α q Set.univ ∧ coeffG sys α 1 p ≠
        ∑ ν : Fin 1, metricG sys (Fin.natAdd 2 ν) (Fin.natAdd 2 ν) (p.1.1, p.2) *
          ∑ μ : Fin 1, α μ p * phasePartialQ (α ν) (Fin.natAdd 2 μ) p := by
  intro sys α q p
  have hd0 (s : ℝ) : deriv (fun u ↦ q u 0) s = 1 := (hasDerivAt_id' s).deriv
  refine ⟨contDiff_cartesian3DSystem _ _, isRegularAt_cartesian3DSystem _ _ _,
    fun _ ↦ by change ContDiff ℝ ⊤ (fun x : PhaseTime 3 2 ↦ x.1.1 2 * x.1.2 0); fun_prop,
    fun _ ↦ phasePartialT_indep_time (n := 2 + 1) (m := 2) (fun uv ↦ uv.1 2 * uv.2 0) p,
    by rw [satisfiesConstraints_iff]; intro s _ ν; rw [Subsingleton.elim ν 0]
       simp [α, na0, ca0, q], ?_⟩
  have hv0 : p.1.2 0 = 1 := by simp [p, hd0, ca0]
  have hpV1 : phasePartialV (α 0) 1 p = 0 := by
    change phasePartialV (fun x : PhaseTime 3 2 ↦ x.1.1 2 * x.1.2 0) 1 p = 0
    rw [phasePartialV_mul 1 (by fun_prop) (by fun_prop)]; simp
  have hpQ2 : phasePartialQ (α 0) 2 p = 1 := by
    change phasePartialQ (fun x : PhaseTime 3 2 ↦ x.1.1 2 * x.1.2 0) 2 p = 1
    rw [phasePartialQ_mul 2 (by fun_prop) (by fun_prop)]; simp [hv0]
  have hG : coeffG sys α 1 p = 0 := by
    simpa [sys, Fin.sum_univ_one, hpV1] using coeffG_cartesian (N := 1) (m := 2) (k := 1)
      (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) rfl α 1 p
  have hg22 : metricG sys 2 2 (p.1.1, p.2) = 1 := by
    simpa [sys] using metricG_cartesian3DSystem (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
      2 2 (p.1.1, p.2)
  rw [hG, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [na0, hg22, hpQ2, α, show p.1.1 2 = 1 from by simp [p, q], hv0]; norm_num

/-- Genuine-carrier counterexample on `cartesian3DSystem` with rheonomic constraint
`q̇₂ = q̇₀ + t` along `q(s) = (s, 0, s + s² / 2)` at `t = 0`: `∂α₀/∂t = 1` makes
`coeffG sys α 0 p = 1`, whereas Remark 1 (`\label{coeffcart}`, `main.tex:337-338`) omits
`∂α_ν/∂t` and yields `0`. -/
theorem counterexample_coeffG_cartesian_partialT :
    let sys : HolonomicSystem 1 (2 + 1) :=
      cartesian3DSystem (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
    let α : Fin 1 → PhaseTime (2 + 1) 2 → ℝ := fun _ x ↦ x.1.2 0 + x.2
    let q : ℝ → Fin (2 + 1) → ℝ := fun s ↦ ![s, 0, s + (1 / 2 : ℝ) * s ^ 2]
    let p : PhaseTime (2 + 1) 2 := phasePoint q 0
    ContDiff ℝ ⊤ sys.config ∧ sys.IsRegularAt (p.1.1, p.2) ∧
      (∀ ν : Fin 1, ContDiff ℝ ⊤ (α ν)) ∧ phasePartialT (α 0) p ≠ 0 ∧
      SatisfiesConstraints α q Set.univ ∧ coeffG sys α 0 p ≠
        ∑ ν : Fin 1, metricG sys (Fin.natAdd 2 ν) (Fin.natAdd 2 ν) (p.1.1, p.2) *
          ∑ μ : Fin 1, α μ p * phasePartialQ (α ν) (Fin.natAdd 2 μ) p := by
  intro sys α q p
  have hd0 (s : ℝ) : deriv (fun u ↦ q u 0) s = 1 := (hasDerivAt_id' s).deriv
  have hd2 (s : ℝ) : deriv (fun u ↦ q u 2) s = 1 + s :=
    (((hasDerivAt_id' s).fun_add (((hasDerivAt_id' s).pow 2).const_mul
      (1 / 2 : ℝ))).congr_deriv (by ring)).deriv
  have hpT : phasePartialT (α 0) p = 1 := by
    change phasePartialT (fun x : PhaseTime 3 2 ↦ x.1.2 0 + x.2) p = 1
    rw [phasePartialT_add (by fun_prop) (by fun_prop)]; simp
  refine ⟨contDiff_cartesian3DSystem _ _, isRegularAt_cartesian3DSystem _ _ _,
    fun _ ↦ by change ContDiff ℝ ⊤ (fun x : PhaseTime 3 2 ↦ x.1.2 0 + x.2); fun_prop,
    by rw [hpT]; exact one_ne_zero,
    by rw [satisfiesConstraints_iff]; intro s _ ν; rw [Subsingleton.elim ν 0]
       simp [α, na0, ca0, hd0, hd2], ?_⟩
  have hpV0 : phasePartialV (α 0) 0 p = 1 := by
    change phasePartialV (fun x : PhaseTime 3 2 ↦ x.1.2 0 + x.2) 0 p = 1
    rw [phasePartialV_add 0 (by fun_prop) (by fun_prop)]; simp
  have hpQ2 : phasePartialQ (α 0) 2 p = 0 := by
    change phasePartialQ (fun x : PhaseTime 3 2 ↦ x.1.2 0 + x.2) 2 p = 0
    rw [phasePartialQ_add 2 (by fun_prop) (by fun_prop)]; simp
  have hg22 : metricG sys 2 2 (p.1.1, p.2) = 1 := by
    simpa [sys] using metricG_cartesian3DSystem (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
      2 2 (p.1.1, p.2)
  have hG : coeffG sys α 0 p = 1 := by
    simpa [sys, Fin.sum_univ_one, hpV0, hpQ2, hpT, hg22] using coeffG_cartesian (N := 1) (m := 2)
      (k := 1) (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) rfl α 0 p
  rw [hG, Fin.sum_univ_one, Fin.sum_univ_one]; simp [na0, hpQ2]

/-- Genuine-carrier counterexample showing that for `k = 2` on a regular `C^∞` rheonomic 3D
particle `X(q, t) = (q₀, q₁, q₂ + t² / 2)` under `α₀ = 0`, `α₁ = q̇₀ + t` along
`q(s) = (s, 0, s + s² / 2)` at `t = 0`, wrapping `g_{m+ν,m+p} ∂α_ν/∂t` and `ζ_{m+p}` inside the
triple sum `∑_{ν,μ,p}` (`main.tex:270-281`) yields `6 ≠ 2`. -/
theorem counterexample_coeffG_triple_sum :
    let sys : HolonomicSystem 1 (1 + 2) := {
      mass := fun _ ↦ 1
      mass_pos := fun _ ↦ zero_lt_one
      config := fun x _ ↦
        (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x.1 0, x.1 1, x.1 2 + (1 / 2 : ℝ) * x.2 ^ 2] }
    let α : Fin 2 → PhaseTime (1 + 2) 1 → ℝ := fun ν x ↦ if ν = 0 then 0 else x.1.2 0 + x.2
    let q : ℝ → Fin (1 + 2) → ℝ := fun s ↦ ![s, 0, s + (1 / 2 : ℝ) * s ^ 2]
    let p : PhaseTime (1 + 2) 1 := phasePoint q 0
    ContDiff ℝ ⊤ sys.config ∧ (∀ pc, sys.IsRegularAt pc) ∧ (∀ ν : Fin 2, ContDiff ℝ ⊤ (α ν)) ∧
      ContDiff ℝ ⊤ q ∧ SatisfiesConstraints α q Set.univ ∧ coeffG sys α 0 p ≠
        (∑ ν : Fin 2, ∑ μ : Fin 2, ∑ q' : Fin 2,
          (christoffelXi sys (Fin.natAdd 1 ν) (Fin.natAdd 1 μ) (Fin.natAdd 1 q') (p.1.1, p.2) *
              α ν p * α μ p +
            metricG sys (Fin.natAdd 1 ν) (Fin.natAdd 1 q') (p.1.1, p.2) * α μ p *
              phasePartialQ (α ν) (Fin.natAdd 1 μ) p +
            2 * rheonomicEta sys (Fin.natAdd 1 ν) (Fin.natAdd 1 q') (p.1.1, p.2) * α ν p +
            metricG sys (Fin.natAdd 1 ν) (Fin.natAdd 1 q') (p.1.1, p.2) *
              phasePartialT (α ν) p +
            rheonomicZeta sys (Fin.natAdd 1 q') (p.1.1, p.2)) * phasePartialV (α q') 0 p) +
          (∑ ν : Fin 2, ∑ μ : Fin 2,
            (christoffelXi sys (Fin.natAdd 1 ν) (Fin.natAdd 1 μ) (Fin.castAdd 2 0) (p.1.1, p.2) *
                α ν p * α μ p +
              metricG sys (Fin.natAdd 1 ν) (Fin.castAdd 2 0) (p.1.1, p.2) * α μ p *
                phasePartialQ (α ν) (Fin.natAdd 1 μ) p)) +
          (∑ ν : Fin 2,
            (2 * rheonomicEta sys (Fin.natAdd 1 ν) (Fin.castAdd 2 0) (p.1.1, p.2) * α ν p +
              metricG sys (Fin.natAdd 1 ν) (Fin.castAdd 2 0) (p.1.1, p.2) *
                phasePartialT (α ν) p)) +
          rheonomicZeta sys (Fin.castAdd 2 0) (p.1.1, p.2) := by
  intro sys α q p
  have hsys_cfg : sys.config = fun x ↦ mkP1L (fun c ↦
      if c = 0 then x.1 0 else if c = 1 then x.1 1 else x.1 2 + (1 / 2 : ℝ) * x.2 ^ 2) := by
    ext x a c; rw [Subsingleton.elim a 0]; fin_cases c <;> simp [sys, mkP1L_ofLp]
  have hcfg_cd : ContDiff ℝ ⊤ sys.config := by
    rw [hsys_cfg]; refine mkP1L.contDiff.comp (contDiff_pi.mpr fun c ↦ ?_)
    fin_cases c
    · simpa using (by fun_prop : ContDiff ℝ ⊤ fun x : ConfigTime 3 ↦ x.1 0)
    · simpa using (by fun_prop : ContDiff ℝ ⊤ fun x : ConfigTime 3 ↦ x.1 1)
    · simpa using (by fun_prop : ContDiff ℝ ⊤ fun x : ConfigTime 3 ↦
        x.1 2 + (1 / 2 : ℝ) * x.2 ^ 2)
  have hmw : (fun x : ConfigTime 3 ↦ massWeight sys.mass (sys.config x)) = sys.config := by
    ext x a c; rw [Subsingleton.elim a 0]; simp [sys, massWeight_apply]
  have hdf (d : Fin 3) (x : ConfigTime 3) :
      DifferentiableAt ℝ (fun y : ConfigTime 3 ↦ y.1 d) x :=
    (differentiableAt_pi.mp differentiableAt_fst) d
  have hdt (x : ConfigTime 3) : DifferentiableAt ℝ (fun y : ConfigTime 3 ↦ y.2) x :=
    differentiableAt_snd
  have hpQ_fn (j : Fin 3) : partialQ sys.config j =
      fun _ ↦ mkP1L (fun c ↦ if j = c then 1 else 0) := by
    rw [hsys_cfg]; ext pc a c
    have hsq : DifferentiableAt ℝ (fun y : ConfigTime 3 ↦ y.2 ^ 2) pc := (hdt pc).pow 2
    have hhmul : DifferentiableAt ℝ (fun y : ConfigTime 3 ↦ (1 / 2 : ℝ) * y.2 ^ 2) pc :=
      hsq.const_mul (1 / 2 : ℝ)
    have hf (d : Fin 3) : DifferentiableAt ℝ (fun x : ConfigTime 3 ↦
        if d = 0 then x.1 0 else if d = 1 then x.1 1 else x.1 2 + (1 / 2 : ℝ) * x.2 ^ 2) pc := by
      fin_cases d <;> dsimp
      · exact hdf 0 pc
      · exact hdf 1 pc
      · exact (hdf 2 pc).fun_add hhmul
    have hp' := congr_arg (fun U : ParticleSpace 1 ↦ (U a).ofLp c) (partialQ_mkP1L hf j)
    rw [Subsingleton.elim a 0] at hp' ⊢; rw [hp']
    simp only [mkP1L_ofLp]; fin_cases c <;> fin_cases j <;> dsimp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · rw [partialQ_add 0 (hdf 2 pc) hhmul, partialQ_const_mul _ 0 hsq,
        partialQ_sq 0 (hdt pc)]; simp
    · rw [partialQ_add 1 (hdf 2 pc) hhmul, partialQ_const_mul _ 1 hsq,
        partialQ_sq 1 (hdt pc)]; simp
    · rw [partialQ_add 2 (hdf 2 pc) hhmul, partialQ_const_mul _ 2 hsq,
        partialQ_sq 2 (hdt pc)]; simp
  have hpT_fn : partialT sys.config = fun x ↦ mkP1L (fun c ↦ if c = 2 then x.2 else 0) := by
    rw [hsys_cfg]; ext pc a c
    have hsq : DifferentiableAt ℝ (fun y : ConfigTime 3 ↦ y.2 ^ 2) pc := (hdt pc).pow 2
    have hhmul : DifferentiableAt ℝ (fun y : ConfigTime 3 ↦ (1 / 2 : ℝ) * y.2 ^ 2) pc :=
      hsq.const_mul (1 / 2 : ℝ)
    have hf (d : Fin 3) : DifferentiableAt ℝ (fun x : ConfigTime 3 ↦
        if d = 0 then x.1 0 else if d = 1 then x.1 1 else x.1 2 + (1 / 2 : ℝ) * x.2 ^ 2) pc := by
      fin_cases d <;> dsimp
      · exact hdf 0 pc
      · exact hdf 1 pc
      · exact (hdf 2 pc).fun_add hhmul
    have hp' := congr_arg (fun U : ParticleSpace 1 ↦ (U a).ofLp c) (partialT_mkP1L hf)
    rw [Subsingleton.elim a 0] at hp' ⊢; rw [hp']
    simp only [mkP1L_ofLp]; fin_cases c <;> dsimp
    · simp
    · simp
    · rw [partialT_add (hdf 2 pc) hhmul, partialT_const_mul _ hsq,
        partialT_sq (hdt pc)]; simp
  have hreg (pc : ConfigTime 3) : sys.IsRegularAt pc := by
    rw [HolonomicSystem.isRegularAt_iff, Fintype.linearIndependent_iff]; intro coef hc j
    have hev : (∑ k : Fin 3, coef k • partialQ sys.config k pc 0).ofLp j = 0 := by
      simpa using congr_arg (fun U : ParticleSpace 1 ↦ (U 0).ofLp j) hc
    simp only [hpQ_fn, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      mkP1L_ofLp] at hev
    fin_cases j <;> simpa using hev
  have hq_cd : ContDiff ℝ ⊤ q := contDiff_fin3 contDiff_id contDiff_const (by fun_prop)
  have hd0 (s : ℝ) : deriv (fun u ↦ q u 0) s = 1 := (hasDerivAt_id' s).deriv
  have hd1 (s : ℝ) : deriv (fun u ↦ q u 1) s = 0 := deriv_const s (0 : ℝ)
  have hd2 (s : ℝ) : deriv (fun u ↦ q u 2) s = 1 + s :=
    (((hasDerivAt_id' s).fun_add (((hasDerivAt_id' s).pow 2).const_mul
      (1 / 2 : ℝ))).congr_deriv (by ring)).deriv
  have hcon : SatisfiesConstraints α q Set.univ := by
    rw [satisfiesConstraints_iff]; intro s _ ν; fin_cases ν
    · simp [α, show (Fin.natAdd 1 (0 : Fin 2) : Fin 3) = 1 from rfl, hd1]
    · simp [α, indepVel_apply, hd0, hd2,
        show (Fin.castAdd 2 (0 : Fin 1) : Fin 3) = 0 from rfl,
        show (Fin.natAdd 1 (1 : Fin 2) : Fin 3) = 2 from rfl]
  refine ⟨hcfg_cd, hreg, fun ν ↦ by fin_cases ν <;> [exact contDiff_const;
    exact (by change ContDiff ℝ ⊤ (fun x : PhaseTime 3 1 ↦ x.1.2 0 + x.2); fun_prop)],
    hq_cd, hcon, ?_⟩
  have hg (i j : Fin 3) (pc : ConfigTime 3) : metricG sys i j pc = if i = j then 1 else 0 := by
    rw [metricG_def, hmw, hpQ_fn, hpQ_fn, euclidDot_mkP1L]
    fin_cases i <;> fin_cases j <;> simp
  have hxi (i j l : Fin 3) (pc : ConfigTime 3) : christoffelXi sys i j l pc = 0 := by
    rw [christoffelXi_def, hmw, hpQ_fn, partialQ_const, euclidDot_zero_left]
  have heta (i j : Fin 3) (pc : ConfigTime 3) : rheonomicEta sys i j pc = 0 := by
    rw [rheonomicEta_def, hmw, hpT_fn]
    have h0 : partialQ (fun x ↦ mkP1L (fun c : Fin 3 ↦ if c = 2 then x.2 else 0)) i pc = 0 := by
      have hf (c : Fin 3) : DifferentiableAt ℝ (fun x : ConfigTime 3 ↦
          if c = 2 then x.2 else 0) pc := by
        fin_cases c <;> dsimp <;>
          [exact differentiableAt_const _; exact differentiableAt_const _; exact hdt pc]
      rw [partialQ_mkP1L hf i]
      ext a c; rw [Subsingleton.elim a 0]; fin_cases c <;> simp [mkP1L_ofLp]
    rw [h0, euclidDot_zero_left]
  have hzeta (i : Fin 3) (pc : ConfigTime 3) : rheonomicZeta sys i pc = if i = 2 then 1 else 0 := by
    rw [rheonomicZeta_def, hmw, hpT_fn, hpQ_fn]
    have hf (c : Fin 3) : DifferentiableAt ℝ (fun x : ConfigTime 3 ↦
        if c = 2 then x.2 else 0) pc := by
      fin_cases c <;> dsimp <;>
        [exact differentiableAt_const _; exact differentiableAt_const _; exact hdt pc]
    rw [partialT_mkP1L hf]
    have hpt : (fun c : Fin 3 ↦ partialT (fun x : ConfigTime 3 ↦
        if c = 2 then x.2 else 0) pc) = fun c ↦ if c = 2 then 1 else 0 := by
      ext c; fin_cases c <;> simp
    rw [hpt, euclidDot_mkP1L]; fin_cases i <;> simp
  have hpQα (ν : Fin 2) (j : Fin 3) : phasePartialQ (α ν) j p = 0 := by
    fin_cases ν
    · change phasePartialQ (fun _ : PhaseTime 3 1 ↦ (0 : ℝ)) j p = 0; simp
    · change phasePartialQ (fun x : PhaseTime 3 1 ↦ x.1.2 0 + x.2) j p = 0
      rw [phasePartialQ_add j (by fun_prop) (by fun_prop)]; simp
  have hpVα (ν : Fin 2) : phasePartialV (α ν) 0 p = if ν = 0 then 0 else 1 := by
    fin_cases ν
    · change phasePartialV (fun _ : PhaseTime 3 1 ↦ (0 : ℝ)) 0 p = 0; simp
    · change phasePartialV (fun x : PhaseTime 3 1 ↦ x.1.2 0 + x.2) 0 p = 1
      rw [phasePartialV_add 0 (by fun_prop) (by fun_prop)]; simp
  have hpTα (ν : Fin 2) : phasePartialT (α ν) p = if ν = 0 then 0 else 1 := by
    fin_cases ν
    · change phasePartialT (fun _ : PhaseTime 3 1 ↦ (0 : ℝ)) p = 0; simp
    · change phasePartialT (fun x : PhaseTime 3 1 ↦ x.1.2 0 + x.2) p = 1
      rw [phasePartialT_add (by fun_prop) (by fun_prop)]; simp
  rw [coeffG_def]; simp only [Fin.sum_univ_two, hxi, heta, hzeta, hg, hpQα, hpVα, hpTα,
    show (Fin.castAdd 2 (0 : Fin 1) : Fin 3) = 0 from rfl,
    show (Fin.natAdd 1 (0 : Fin 2) : Fin 3) = 1 from rfl,
    show (Fin.natAdd 1 (1 : Fin 2) : Fin 3) = 2 from rfl]
  norm_num

/-- Genuine-carrier counterexample on `ex4System` showing that at
`p = ((![1, 2, 1, 1], ![1, 1, 1]), 0)`, the second component `coeffG ... 1 p` is `+4` rather than
`-4`. -/
theorem counterexample_ex1_coeffG_snd :
    let sys := ex4System 1 1 zero_lt_one zero_lt_one
    let p : PhaseTime (3 + 1) 3 := ((![1, 2, 1, 1], ![1, 1, 1]), 0)
    let phi : ℝ := p.1.1 0 * p.1.2 2 / (p.1.1 3 * p.1.2 1)
    let psi : ℝ := (p.1.1 1 - p.1.1 2 + p.1.1 0 * p.1.2 0 / p.1.2 1) / p.1.1 3
    ContDiff ℝ ⊤ sys.config ∧ sys.IsRegularAt (p.1.1, p.2) ∧
      p.1.1 3 ≠ 0 ∧ p.1.2 1 ≠ 0 ∧ ContDiffAt ℝ ⊤ (ex4Alpha 0) p ∧ coeffG sys ex4Alpha 1 p ≠
        -(1 * (p.1.2 2) ^ 2 / p.1.1 3) * psi ^ 2 * ((p.1.2 0 / p.1.2 1) * phi) := by
  intro sys p phi psi
  have hq3 : p.1.1 3 ≠ 0 := by simp [p]
  have hv1 : p.1.2 1 ≠ 0 := by simp [p]
  have hα_fn : ex4Alpha 0 = fun x ↦ (x.1.2 2 / x.1.1 3) *
      (x.1.1 1 - x.1.1 2 + x.1.1 0 * x.1.2 0 / x.1.2 1) := funext (ex4Alpha_apply 0)
  have hα_cd : ContDiffAt ℝ ⊤ (ex4Alpha 0) p := by
    rw [hα_fn]; exact (((by fun_prop : ContDiffAt ℝ ⊤ (fun x : PhaseTime 4 3 ↦ x.1.2 2) p).div
      (by fun_prop) hq3).mul ((by fun_prop : ContDiffAt ℝ ⊤
        (fun x : PhaseTime 4 3 ↦ x.1.1 1 - x.1.1 2) p).add
        ((by fun_prop : ContDiffAt ℝ ⊤ (fun x : PhaseTime 4 3 ↦ x.1.1 0 * x.1.2 0) p).div
          (by fun_prop) hv1)))
  refine ⟨contDiff_ex4System 1 1 zero_lt_one zero_lt_one,
    isRegularAt_ex4System 1 1 zero_lt_one zero_lt_one (p.1.1, p.2), hq3, hv1, hα_cd, ?_⟩
  let X₀ : (Fin (3 + 1) → ℝ) → ParticleSpace 2 := fun q a' ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).symm (Fin.cases ![q 0, q 1, 0] (fun _ ↦ ![q 3, q 2, 0]) a')
  have hscl : sys.config = fun pc ↦ X₀ pc.1 := by ext pc a' d; simp [sys, X₀]
  have hxi (a b c : Fin 4) (pc : ConfigTime 4) : christoffelXi sys a b c pc = 0 := by
    let L : ConfigTime 4 →L[ℝ] ParticleSpace 2 := ContinuousLinearMap.pi fun a' ↦
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp ((ContinuousLinearMap.pi
        fun d : Fin 3 ↦ (if a' = 0 then ![ContinuousLinearMap.proj (0 : Fin 4),
          ContinuousLinearMap.proj 1, 0] d else ![ContinuousLinearMap.proj (3 : Fin 4),
          ContinuousLinearMap.proj 2, 0] d)).comp (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ))
    have hmw : (fun x ↦ massWeight sys.mass (partialQ sys.config b x)) =
        fun _ ↦ massWeight sys.mass (L (Pi.single b 1, 0)) := by
      have hL : sys.config = L := by
        ext x a' d; fin_cases a' <;> fin_cases d <;> simp [sys, L] <;> rfl
      ext x a' d; rw [partialQ_apply, hL, L.hasFDerivAt.fderiv]
    rw [christoffelXi_def, show partialQ (fun x ↦ massWeight sys.mass (sys.config x)) b =
        fun x ↦ massWeight sys.mass (partialQ sys.config b x) from
      funext (partialQ_massWeight_fn sys _ b), hmw, partialQ_const, euclidDot_zero_left]
  have hαt : phasePartialT (ex4Alpha 0) p = 0 := by
    rw [hα_fn]; exact phasePartialT_indep_time (n := 3 + 1) (m := 3)
      (fun uv ↦ (uv.2 2 / uv.1 3) * (uv.1 1 - uv.1 2 + uv.1 0 * uv.2 0 / uv.2 1)) p
  have hpQ3 : phasePartialQ (ex4Alpha 0) 3 p = -2 := by
    rw [phasePartialQ_eq_deriv_update (hα_cd.differentiableAt (by simp)) 3, hα_fn]
    simp only [p, Function.update_self]
    exact ((((hasDerivAt_const (1 : ℝ) (1 : ℝ)).div (hasDerivAt_id' (1 : ℝ)) one_ne_zero).mul
      (hasDerivAt_const (1 : ℝ) (2 - 1 + 1 * 1 / 1 : ℝ))).congr_deriv (by ring)).deriv
  have hpV1 : phasePartialV (ex4Alpha 0) 1 p = -1 := by
    rw [phasePartialV_eq_deriv_update (hα_cd.differentiableAt (by simp)) 1, hα_fn]
    simp only [p, Function.update_self]
    exact (((hasDerivAt_const (1 : ℝ) (1 / 1 : ℝ)).mul ((hasDerivAt_const (1 : ℝ) (2 - 1 : ℝ)).add
      ((hasDerivAt_const (1 : ℝ) (1 * 1 : ℝ)).div (hasDerivAt_id' 1) one_ne_zero))).congr_deriv
      (by ring)).deriv
  rw [coeffG_def]; simp only [Fin.sum_univ_one, hxi,
    rheonomicEta_eq_zero_of_scleronomic sys (X₀ := X₀) hscl,
    rheonomicZeta_eq_zero_of_scleronomic sys (X₀ := X₀) hscl, hαt,
    show (Fin.castAdd 1 (1 : Fin 3) : Fin 4) = 1 from rfl,
    show (Fin.natAdd 3 (0 : Fin 1) : Fin 4) = 3 from rfl,
    sys, metricG_ex4System 1 1 zero_lt_one zero_lt_one, hpQ3, hpV1, ex4Alpha_apply]
  dsimp only [phi, psi, p]; norm_num

/-! ### 3. Section 2 worked-example counterexamples (Examples 2 and 3) -/

/-- Genuine-carrier counterexample for Example 2 (`main.tex:586, 588`) on `ex2System 1 2` at
`p = ((0, ![1, 1, 2]), 0)`: `C_3^3 = 3 ≠ 2` (printed `M₁`) and `C_1^3 = 4 ≠ 8` (printed
spurious `q̇₃²`). -/
theorem counterexample_ex2_coeffC :
    let sys := ex2System 1 2 zero_lt_one (by norm_num)
    let p : PhaseTime (3 + 1) 3 := ((0, ![1, 1, 2]), 0)
    ContDiff ℝ ⊤ sys.config ∧ sys.IsRegularAt (p.1.1, p.2) ∧ p.1.2 1 ≠ 0 ∧
      coeffC sys ex2Alpha p 2 2 ≠ 1 + 2 * (p.1.2 0 / p.1.2 1) ^ 2 ∧
      coeffC sys ex2Alpha p 0 2 ≠ 2 * p.1.2 0 * (p.1.2 2) ^ 2 / (p.1.2 1) ^ 2 := by
  intro sys p
  have hv₁ : p.1.2 1 ≠ 0 := by simp [p]
  refine ⟨contDiff_ex2System 1 2 zero_lt_one (by norm_num),
    isRegularAt_ex2System 1 2 zero_lt_one (by norm_num) (p.1.1, p.2), hv₁, ?_, ?_⟩
  · rw [ex2_coeffC_22 1 2 zero_lt_one (by norm_num) hv₁]; simp [p]
  · rw [ex2_coeffC_02 1 2 zero_lt_one (by norm_num) hv₁]; simp [p]; norm_num

/-- Genuine-carrier counterexample for Example 2 (`main.tex:602-603, 616, 630`) on `ex2System 1 1`
along the exact Newton–d'Alembert trajectory `q(s) = (s, s, s²/2 + s, -(s²/2 + s))`: omitting
factor `2` in `B_2^1` gives `-2 ≠ -1`, and flipping `-q̇₁ q̈₃` in row 2 of `\label{vnl2velperp}`
gives `1 ≠ -1`. -/
theorem counterexample_ex2_vnl2_and_coeffB :
    let sys := ex2System 1 1 zero_lt_one zero_lt_one
    let q : ℝ → Fin (3 + 1) → ℝ :=
      fun s ↦ ![s, s, (1 / 2 : ℝ) * s ^ 2 + s, -((1 / 2 : ℝ) * s ^ 2 + s)]
    let F_act : ℝ → ParticleSpace 2 := fun _ a ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
      (if a = 0 then 0 else ![1, -1, 0])
    let p := phasePoint q 0
    let accel : Fin 3 → ℝ := ![0, 1, 0]
    ContDiff ℝ ⊤ sys.config ∧ (∀ pc, sys.IsRegularAt pc) ∧ ContDiff ℝ ⊤ q ∧
      indepVel q 0 1 ≠ 0 ∧ SatisfiesConstraints ex2Alpha q Set.univ ∧
      (∀ i : Fin 3, euclidDot (trajMomentumRate sys q 0 - F_act 0)
        (virtualBasis sys ex2Alpha i p) = 0) ∧
      coeffB ex2Alpha 1 0 p accel ≠
        (p.1.2 0 * accel 2 + p.1.2 2 * accel 0) / (p.1.2 1) ^ 2 -
          (p.1.2 0 * p.1.2 2 / (p.1.2 1) ^ 3) * accel 1 ∧
      (1 + 1 * (indepVel q 0 0 * indepVel q 0 2 / (indepVel q 0 1) ^ 2) ^ 2) * indepAccel q 0 1 -
        1 * (indepVel q 0 0 * indepVel q 0 2 / (indepVel q 0 1) ^ 3) *
          (indepVel q 0 2 * indepAccel q 0 0 - indepVel q 0 0 * indepAccel q 0 2) ≠
        genForce sys (F_act 0) 1 (q 0, 0) +
          genForce sys (F_act 0) 3 (q 0, 0) * indepVel q 0 0 * indepVel q 0 2 /
            (indepVel q 0 1) ^ 2 := by
  intro sys q F_act p accel
  have hq_cd : ContDiff ℝ ⊤ q := contDiff_pi.mpr fun j ↦ by
    fin_cases j
    · exact contDiff_id
    · exact contDiff_id
    · change ContDiff ℝ ⊤ (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 + s); fun_prop
    · change ContDiff ℝ ⊤ (fun s : ℝ ↦ -((1 / 2 : ℝ) * s ^ 2 + s)); fun_prop
  have hd0 (s : ℝ) : deriv (fun u ↦ q u 0) s = 1 := (hasDerivAt_id' s).deriv
  have hd1 (s : ℝ) : deriv (fun u ↦ q u 1) s = 1 := (hasDerivAt_id' s).deriv
  have hd2 (s : ℝ) : deriv (fun u ↦ q u 2) s = s + 1 :=
    (((((hasDerivAt_id' s).pow 2).const_mul (1 / 2 : ℝ)).add (hasDerivAt_id' s)).congr_deriv
      (by ring)).deriv
  have hd3 (s : ℝ) : deriv (fun u ↦ q u 3) s = -(s + 1) :=
    ((((((hasDerivAt_id' s).pow 2).const_mul (1 / 2 : ℝ)).add
      (hasDerivAt_id' s)).neg).congr_deriv (by ring)).deriv
  have hv₁ : indepVel q 0 1 ≠ 0 := by simp [indepVel_apply, hd1]
  have hcon : SatisfiesConstraints ex2Alpha q Set.univ := by
    rw [satisfiesConstraints_iff]; intro s _ ν; rw [Subsingleton.elim ν 0]
    simp [ex2Alpha_apply, hd0, hd1, hd2, hd3]
  let clm : ConfigTime (3 + 1) →L[ℝ] ParticleSpace 2 := ContinuousLinearMap.pi fun a ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi
      fun c : Fin 3 ↦ ((if a = 0 then ![ContinuousLinearMap.proj (0 : Fin 4),
        ContinuousLinearMap.proj 1, 0] c else ![ContinuousLinearMap.proj (2 : Fin 4),
        ContinuousLinearMap.proj 3, 0] c)).comp (ContinuousLinearMap.fst ℝ _ _))
  have hcfg : sys.config = clm := by
    ext pc a c; rw [ex2System_config]; fin_cases a <;> fin_cases c <;> rfl
  have hpQ (j : Fin 4) (a : Fin 2) (c : Fin 3) : (partialQ sys.config j (q 0, 0) a).ofLp c =
      ((clm (Pi.single j 1, 0)) a).ofLp c := by
    rw [partialQ_apply, hcfg, clm.hasFDerivAt.fderiv]
  have hgen (j : Fin 4) : genForce sys (F_act 0) j (q 0, 0) = ![0, 0, 1, -1] j := by
    rw [genForce_def, euclidDot_def, Fin.sum_univ_two, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp_rw [hpQ]; fin_cases j <;> simp [F_act, clm]
  have hc0 : (Fin.castAdd 1 (0 : Fin 3) : Fin 4) = 0 := rfl
  have hc1 : (Fin.castAdd 1 (1 : Fin 3) : Fin 4) = 1 := rfl
  have hc2 : (Fin.castAdd 1 (2 : Fin 3) : Fin 4) = 2 := rfl
  have ha0 : indepAccel q 0 0 = 0 := by
    rw [indepAccel_apply, hc0]; simp_rw [hd0]; exact deriv_const 0 (1 : ℝ)
  have ha1 : indepAccel q 0 1 = 0 := by
    rw [indepAccel_apply, hc1]; simp_rw [hd1]; exact deriv_const 0 (1 : ℝ)
  have ha2 : indepAccel q 0 2 = 1 := by
    rw [indepAccel_apply, hc2]; simp_rw [hd2]
    exact (((hasDerivAt_id' (0 : ℝ)).fun_add
      (hasDerivAt_const (0 : ℝ) (1 : ℝ))).congr_deriv (by ring)).deriv
  have hv0 : indepVel q 0 0 = 1 := by simp [indepVel_apply, hc0, hd0]
  have hv1_val : indepVel q 0 1 = 1 := by simp [indepVel_apply, hc1, hd1]
  have hv2 : indepVel q 0 2 = 1 := by simp [indepVel_apply, hc2, hd2]
  have hvnl :
      let v := indepVel q 0; let a := indepAccel q 0
      let F := fun j : Fin 4 ↦ genForce sys (F_act 0) j (q 0, 0)
      ((1 + 1 * (v 2 / v 1) ^ 2) * a 0 -
          1 * (v 0 * v 2 / (v 1) ^ 3) * (v 2 * a 1 - v 1 * a 2) = F 0 - F 3 * v 2 / v 1) ∧
      ((1 + 1 * (v 0 * v 2 / (v 1) ^ 2) ^ 2) * a 1 -
          1 * (v 0 * v 2 / (v 1) ^ 3) * (v 2 * a 0 + v 0 * a 2) =
        F 1 + F 3 * v 0 * v 2 / (v 1) ^ 2) ∧
      ((1 + 1 * (v 0 / v 1) ^ 2) * a 2 +
          1 * (v 0 * v 2 / (v 1) ^ 3) * (v 1 * a 0 - v 0 * a 1) = F 2 - F 3 * v 0 / v 1) := by
    simp_rw [hv0, hv1_val, hv2, ha0, ha1, ha2, hgen]; norm_num
  have hnd : ∀ i : Fin 3, euclidDot (trajMomentumRate sys q 0 - F_act 0)
      (virtualBasis sys ex2Alpha i p) = 0 :=
    (ex2_projected_newton_iff_vnl2 1 1 zero_lt_one zero_lt_one F_act hcon
      Filter.univ_mem (hq_cd.contDiffAt.of_le le_top) hv₁).mpr hvnl
  have hv1p : p.1.2 1 ≠ 0 := by simpa only [p, phasePoint_fst_snd] using hv₁
  refine ⟨contDiff_ex2System 1 1 zero_lt_one zero_lt_one,
    isRegularAt_ex2System 1 1 zero_lt_one zero_lt_one, hq_cd, hv₁, hcon, hnd, ?_, ?_⟩
  · rw [ex2_coeffB_1 hv1p accel]; simp [p, accel, indepVel_apply, hd0, hd1, hd2]
  · rw [ha0, ha1, ha2, hv0, hv1_val, hv2, hgen 1, hgen 3]; norm_num

/-- Genuine-carrier counterexample for row 2 of `\label{vnlvelperp}` (`main.tex:628-630`):
along `q(s) = (s, s²/2 + s, s, -log (s + 1))` on `(-1 / 2, ∞)` at `t = 0`, omitting factor `2` in
`-2 (q̇₀ q̇₂ / q̇₁) q̈₁` yields `3 ≠ 2`. -/
theorem counterexample_ex2_vnl_row2 :
    let sys := ex2System 1 1 zero_lt_one zero_lt_one
    let I : Set ℝ := Set.Ioi (-1 / 2 : ℝ)
    let q : ℝ → Fin (3 + 1) → ℝ := fun s ↦ ![s, (1 / 2 : ℝ) * s ^ 2 + s, s, -Real.log (s + 1)]
    let F_act : ℝ → ParticleSpace 2 := fun _ a ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
      (if a = 0 then ![-1, 2, 0] else ![-1, 0, 0])
    let v := indepVel q 0; let a := indepAccel q 0
    ContDiff ℝ ⊤ sys.config ∧ (∀ pc, sys.IsRegularAt pc) ∧ (0 : ℝ) ∈ I ∧
      (∀ t ∈ I, ContDiffAt ℝ ⊤ q t) ∧ indepVel q 0 1 ≠ 0 ∧ SatisfiesConstraints ex2Alpha q I ∧
      (∀ i : Fin 3, euclidDot (trajMomentumRate sys q 0 - F_act 0)
        (virtualBasis sys ex2Alpha i (phasePoint q 0)) = 0) ∧
      deriv (fun s ↦ indepVel q s 1 *
          (1 - 1 * (indepVel q s 0 * indepVel q s 2 / (indepVel q s 1) ^ 2) ^ 2)) 0 +
        1 * (v 0 * v 2 / (v 1) ^ 3) * (v 2 * a 0 + v 0 * a 2 - (v 0 * v 2 / v 1) * a 1) ≠
        genForce sys (F_act 0) 1 (q 0, 0) +
          genForce sys (F_act 0) 3 (q 0, 0) * v 0 * v 2 / (v 1) ^ 2 := by
  intro sys I q F_act v a
  have h0I : (0 : ℝ) ∈ I := by dsimp only [I]; norm_num
  have hpos (s : ℝ) (hs : s ∈ I) : 0 < s + 1 := by have hs' : -1 / 2 < s := hs; linarith
  have hq_cd (t : ℝ) (ht : t ∈ I) : ContDiffAt ℝ ⊤ q t := contDiffAt_pi.mpr fun j ↦ by
    fin_cases j
    · exact contDiffAt_id
    · change ContDiffAt ℝ ⊤ (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 + s) t; fun_prop
    · exact contDiffAt_id
    · change ContDiffAt ℝ ⊤ (fun s : ℝ ↦ -Real.log (s + 1)) t
      exact ((contDiffAt_id.add contDiffAt_const).log (hpos t ht).ne').neg
  have hd0 (s : ℝ) : deriv (fun u ↦ q u 0) s = 1 := (hasDerivAt_id' s).deriv
  have hd1 (s : ℝ) : deriv (fun u ↦ q u 1) s = s + 1 :=
    (((((hasDerivAt_id' s).pow 2).const_mul (1 / 2 : ℝ)).add (hasDerivAt_id' s)).congr_deriv
      (by ring)).deriv
  have hd2 (s : ℝ) : deriv (fun u ↦ q u 2) s = 1 := (hasDerivAt_id' s).deriv
  have hd3 (s : ℝ) (hs : s ∈ I) : deriv (fun u ↦ q u 3) s = -(1 / (s + 1)) := by
    change deriv (fun u ↦ -Real.log (u + 1)) s = _
    exact ((((hasDerivAt_id' s).fun_add (hasDerivAt_const s (1 : ℝ))).log
      (hpos s hs).ne').neg.congr_deriv (by simp)).deriv
  have hcon : SatisfiesConstraints ex2Alpha q I := by
    rw [satisfiesConstraints_iff]; intro s hs ν; rw [Subsingleton.elim ν 0]
    simp [ex2Alpha_apply, hd0, hd1, hd2, hd3 s hs]; ring
  let clm : ConfigTime (3 + 1) →L[ℝ] ParticleSpace 2 := ContinuousLinearMap.pi fun a' ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi
      fun c : Fin 3 ↦ ((if a' = 0 then ![ContinuousLinearMap.proj (0 : Fin 4),
        ContinuousLinearMap.proj 1, 0] c else ![ContinuousLinearMap.proj (2 : Fin 4),
        ContinuousLinearMap.proj 3, 0] c)).comp (ContinuousLinearMap.fst ℝ _ _))
  have hcfg : sys.config = clm := by
    ext pc a' c; rw [ex2System_config]; fin_cases a' <;> fin_cases c <;> rfl
  have hpQ (j : Fin 4) (a' : Fin 2) (c : Fin 3) : (partialQ sys.config j (q 0, 0) a').ofLp c =
      ((clm (Pi.single j 1, 0)) a').ofLp c := by rw [partialQ_apply, hcfg, clm.hasFDerivAt.fderiv]
  have hgen (j : Fin 4) : genForce sys (F_act 0) j (q 0, 0) = ![-1, 2, -1, 0] j := by
    rw [genForce_def, euclidDot_def, Fin.sum_univ_two, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp_rw [hpQ]; fin_cases j <;> simp [F_act, clm]
  have hc0 : (Fin.castAdd 1 (0 : Fin 3) : Fin 4) = 0 := rfl
  have hc1 : (Fin.castAdd 1 (1 : Fin 3) : Fin 4) = 1 := rfl
  have hc2 : (Fin.castAdd 1 (2 : Fin 3) : Fin 4) = 2 := rfl
  have hv0 : v 0 = 1 := by simp [v, indepVel_apply, hc0, hd0]
  have hv1 : v 1 = 1 := by simp [v, indepVel_apply, hc1, hd1]
  have hv2 : v 2 = 1 := by simp [v, indepVel_apply, hc2, hd2]
  have ha0 : a 0 = 0 := by
    rw [show a = indepAccel q 0 from rfl, indepAccel_apply, hc0]; simp_rw [hd0]
    exact deriv_const 0 (1 : ℝ)
  have ha1 : a 1 = 1 := by
    rw [show a = indepAccel q 0 from rfl, indepAccel_apply, hc1]; simp_rw [hd1]
    exact (((hasDerivAt_id' (0 : ℝ)).fun_add
      (hasDerivAt_const (0 : ℝ) (1 : ℝ))).congr_deriv (by ring)).deriv
  have ha2 : a 2 = 0 := by
    rw [show a = indepAccel q 0 from rfl, indepAccel_apply, hc2]; simp_rw [hd2]
    exact deriv_const 0 (1 : ℝ)
  have hd_inv (k : ℕ) :
      HasDerivAt (fun s : ℝ ↦ (s + 1)⁻¹ ^ k) (-(k : ℝ) * (0 + 1)⁻¹ ^ (k + 1)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s + 1)⁻¹) (-((1 : ℝ) / (0 + 1) ^ 2)) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).fun_add (hasDerivAt_const (0 : ℝ) (1 : ℝ))).fun_inv
        (by norm_num)).congr_deriv (by simp)
    refine (h1.pow k).congr_deriv ?_
    simp
  have hd_row02 :
      deriv (fun s ↦ indepVel q s 0 * (1 + 1 * (indepVel q s 2 / indepVel q s 1) ^ 2)) 0 = -2 := by
    have heq : (fun s ↦ indepVel q s 0 * (1 + 1 * (indepVel q s 2 / indepVel q s 1) ^ 2)) =
        fun s ↦ 1 + (s + 1)⁻¹ ^ 2 := by
      ext s; simp only [indepVel_apply, hc0, hc1, hc2, hd0, hd1, hd2]; ring
    rw [heq, ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hd_inv 2)).deriv]; norm_num
  have hd_row1 : deriv (fun s ↦ indepVel q s 1 *
        (1 - 1 * (indepVel q s 0 * indepVel q s 2 / (indepVel q s 1) ^ 2) ^ 2)) 0 = 4 := by
    have hev : (fun s ↦ indepVel q s 1 *
          (1 - 1 * (indepVel q s 0 * indepVel q s 2 / (indepVel q s 1) ^ 2) ^ 2)) =ᶠ[𝓝 0]
        fun s ↦ (s + 1) - (s + 1)⁻¹ ^ 3 := by
      refine Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h0I) fun s hs ↦ ?_
      have hne : s + 1 ≠ 0 := (hpos s hs).ne'
      simp only [indepVel_apply, hc0, hc1, hc2, hd0, hd1, hd2]; field_simp [hne]
    rw [hev.deriv_eq]
    have hadd := ((hasDerivAt_id' (0 : ℝ)).fun_add
      (hasDerivAt_const (0 : ℝ) (1 : ℝ))).fun_sub (hd_inv 3)
    rw [hadd.deriv]; norm_num
  have hd_row2 :
      deriv (fun s ↦ 1 * indepVel q s 2 * (1 + (indepVel q s 0 / indepVel q s 1) ^ 2)) 0 = -2 := by
    have heq : (fun s ↦ 1 * indepVel q s 2 * (1 + (indepVel q s 0 / indepVel q s 1) ^ 2)) =
        fun s ↦ 1 + (s + 1)⁻¹ ^ 2 := by
      ext s; simp only [indepVel_apply, hc0, hc1, hc2, hd0, hd1, hd2]; ring
    rw [heq, ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hd_inv 2)).deriv]; norm_num
  have hvor :
      (deriv (fun s ↦ indepVel q s 0 * (1 + 1 * (indepVel q s 2 / indepVel q s 1) ^ 2)) 0 +
          1 * (v 0 * v 2 / (v 1) ^ 3) * (v 2 * a 1 - v 1 * a 2) =
        genForce sys (F_act 0) 0 (q 0, 0) - genForce sys (F_act 0) 3 (q 0, 0) * v 2 / v 1) ∧
      (deriv (fun s ↦ indepVel q s 1 *
            (1 - 1 * (indepVel q s 0 * indepVel q s 2 / (indepVel q s 1) ^ 2) ^ 2)) 0 +
          1 * (v 0 * v 2 / (v 1) ^ 3) * (v 2 * a 0 + v 0 * a 2 - 2 * (v 0 * v 2 / v 1) * a 1) =
        genForce sys (F_act 0) 1 (q 0, 0) +
          genForce sys (F_act 0) 3 (q 0, 0) * v 0 * v 2 / (v 1) ^ 2) ∧
      (deriv (fun s ↦ 1 * indepVel q s 2 * (1 + (indepVel q s 0 / indepVel q s 1) ^ 2)) 0 -
          1 * (v 0 * v 2 / (v 1) ^ 3) * (v 1 * a 0 - v 0 * a 1) =
        genForce sys (F_act 0) 2 (q 0, 0) - genForce sys (F_act 0) 3 (q 0, 0) * v 0 / v 1) := by
    simp_rw [hd_row02, hd_row1, hd_row2, hv0, hv1, hv2, ha0, ha1, ha2, hgen]; norm_num
  have hv1_ne : indepVel q 0 1 ≠ 0 := by
    rw [← show v 1 = indepVel q 0 1 from rfl, hv1]; exact one_ne_zero
  have hnd : ∀ i : Fin 3, euclidDot (trajMomentumRate sys q 0 - F_act 0)
      (virtualBasis sys ex2Alpha i (phasePoint q 0)) = 0 :=
    (ex2_projected_newton_iff_voronec 1 1 zero_lt_one zero_lt_one F_act hcon
      (isOpen_Ioi.mem_nhds h0I) ((hq_cd 0 h0I).of_le le_top) hv1_ne).mpr hvor
  refine ⟨contDiff_ex2System 1 1 zero_lt_one zero_lt_one,
    isRegularAt_ex2System 1 1 zero_lt_one zero_lt_one, h0I, hq_cd, hv1_ne, hcon, hnd, ?_⟩
  simp_rw [hd_row1, hv0, hv1, hv2, ha0, ha1, ha2, hgen]; norm_num

/-- Genuine-carrier counterexample for Example 3 (`main.tex:651`): at `M = 2`, `C = 2`, and
`p = ((0, ![1, 0]), 0)`, `C_0^0 = 8 / 3` whereas the printed extra-`M` formula gives `10 / 3`. -/
theorem counterexample_ex3_coeffC :
    let sys := singleParticle3DSystem 2 (by norm_num)
    let α := ex6Alpha 1 2
    let p : PhaseTime (2 + 1) 2 := ((0, ![1, 0]), 0)
    ContDiff ℝ ⊤ sys.config ∧ sys.IsRegularAt (p.1.1, p.2) ∧
      0 < 2 ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2 ∧
      coeffC sys α p 0 0 ≠
        2 * (1 + 2 * (p.1.2 0) ^ 2 / (2 ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2)) := by
  intro sys α p
  have hC : 0 < 2 ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2 := by simp [p]
  refine ⟨contDiff_singleParticle3DSystem 2 (by norm_num),
    isRegularAt_singleParticle3DSystem 2 (by norm_num) (p.1.1, p.2), hC, ?_⟩
  rw [ex3_coeffC_00 2 (by norm_num) 1 2 (one_pow 2) hC]; simp [p]; norm_num

end

end Papers.arxiv_2107_04595
