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
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2107_04595.VoronecEquations
public import Papers.arxiv_2107_04595.ExamplesEnergy
public import Papers.arxiv_2107_04595.ExamplesVelocityNorm
public import Papers.arxiv_2107_04595.ExamplesSpecial

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Genuine-Carrier Counterexamples to Energy-Balance, Voronec, and Lagrangian Discrepancies

Concrete, regular `HolonomicSystem` witnesses with strictly positive masses, smooth `C^∞`
trajectories satisfying the explicit nonholonomic constraints, and exact solutions of the Voronec
equations of motion, refuting the unamended linear Voronec, Čaplygin, affine, and Section 3–4
example formulas printed in `arXiv:2107.04595v1` under all standing and local assumptions
(verified under standard Lean axioms; Section 2 coefficient counterexamples live in
`ErrataCoefficients.lean`).

## Main declarations

* Linear Voronec rheonomic counterexample: `counterexample_voronec_linear_omits_partialT`.
* Nonlinear Čaplygin & worked-example counterexamples: `counterexample_chaplygin_energy_balance`,
  `counterexample_ex4_extra_mass_term`, `counterexample_ex6_rhs_sign`.
* Rigid-rod skate & linear affine counterexamples:
  `counterexample_ex8_potential`, `counterexample_affine_energy_balance_cdot`,
  `counterexample_affine_energy_balance`, `counterexample_ex11_lagrangian`,
  `counterexample_ex11_energy_not_conserved`, `counterexample_ex11_free_sign`.

## Source correspondence

* `main.tex:459-465`: `counterexample_voronec_linear_omits_partialT` (omitted
  `∂a_{ν,i}/∂t` term in rheonomic linear Voronec equations, `2 ≠ 1`).
* `main.tex:818-830` (Corollary 1): `counterexample_chaplygin_energy_balance`
  (omitted `-∑ (ᾱ_ν - α_ν)(∂U/∂q_{m+ν})` term under constant vertical force, `-1 ≠ 0`).
* `main.tex:864` (Example 4) & `main.tex:904` (Example 6): `counterexample_ex4_extra_mass_term`
  (spurious `+ (1/2) M₂`) and `counterexample_ex6_rhs_sign` (un-negated RHS, `-1 ≠ 1`).
* `main.tex:998-1000` (Example 8): `counterexample_ex8_potential` (`-(M₁ + M₂ g) q₃` omits `g` on
  `M₁` and `-(M₁ - M₂) g ℓ sin q₁`).
* `main.tex:1096-1102`: `counterexample_affine_energy_balance_cdot` (spurious
  `+ ċ_ν`) and `counterexample_affine_energy_balance` (omitted `c_μ (∂a_{ν,j}/∂q_{m+μ}) q̇_j`).
* `main.tex:1109, 1113` (Example 11): `counterexample_ex11_lagrangian` (omitted `+ c²` and
  swapped `a² q₀² ↔ b² q₁²`), `counterexample_ex11_energy_not_conserved` (omitted `+ V(q₀, q₁)`,
  `1 ≠ 1/2`), and `counterexample_ex11_free_sign` (reversed sign for free `V = 0`, `3/2 ≠ 1`).
-/

namespace Papers.arxiv_2107_04595

public section

open scoped Topology ContDiff RealInnerProductSpace

/-! ### Shared helpers for 3D single-particle Voronec trajectories -/

private lemma ca0 : (Fin.castAdd 1 (0 : Fin 2) : Fin 3) = 0 := rfl
private lemma ca1 : (Fin.castAdd 1 (1 : Fin 2) : Fin 3) = 1 := rfl
private lemma na0 : (Fin.natAdd 2 (0 : Fin 1) : Fin 3) = 2 := rfl

private abbrev VoronecAt {m k : ℕ} (T : PhaseTime (m + k) (m + k) → ℝ)
    (α : Fin k → PhaseTime (m + k) m → ℝ) (U : ConfigTime (m + k) → ℝ)
    (q : ℝ → Fin (m + k) → ℝ) (t : ℝ) (i : Fin m) : Prop :=
  deriv (fun s ↦ phasePartialV (restrictedKinetic T α) i (phasePoint q s)) t -
      phasePartialQ (restrictedKinetic T α) (Fin.castAdd k i) (phasePoint q t) -
      (∑ ν : Fin k, phasePartialQ (restrictedKinetic T α) (Fin.natAdd m ν) (phasePoint q t) *
        phasePartialV (α ν) i (phasePoint q t)) -
      (∑ ν : Fin k, coeffB α i ν (phasePoint q t) (indepAccel q t) *
        depMomentum T α ν (phasePoint q t)) =
    partialQ U (Fin.castAdd k i) (q t, t) +
      ∑ ν : Fin k, phasePartialV (α ν) i (phasePoint q t) * partialQ U (Fin.natAdd m ν) (q t, t)

private noncomputable def sp3DCLM : ConfigTime 3 →L[ℝ] ParticleSpace 1 :=
  ContinuousLinearMap.pi fun _ ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)

private lemma sp3D_config_eq : (singleParticle3DSystem 1 zero_lt_one).config = sp3DCLM := by
  ext pc a c; simp [sp3DCLM]

private lemma sp3D_partialQ_ofLp (j : Fin 3) (pc : ConfigTime 3) (c : Fin 3) :
    (partialQ (singleParticle3DSystem 1 zero_lt_one).config j pc 0).ofLp c =
      if j = c then 1 else 0 := by
  rw [partialQ_apply, sp3D_config_eq, sp3DCLM.hasFDerivAt.fderiv]; simp [sp3DCLM, eq_comm]

private lemma sp3D_depMomentum (α : Fin 1 → PhaseTime (2 + 1) 2 → ℝ) (p : PhaseTime (2 + 1) 2) :
    depMomentum (kineticEnergy (singleParticle3DSystem 1 zero_lt_one)) α 0 p = α 0 p := by
  rw [depMomentum_def, phasePartialV_kineticEnergy (n := 2 + 1) _
    ((contDiff_singleParticle3DSystem 1 zero_lt_one).contDiffAt.of_le le_top) (Fin.natAdd 2 0)]
  simp only [metricG_singleParticle3DSystem, linearB_singleParticle3DSystem, add_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, liftVel_natAdd]

private lemma contDiff_fin3 {f₀ f₁ f₂ : ℝ → ℝ} (h0 : ContDiff ℝ ⊤ f₀) (h1 : ContDiff ℝ ⊤ f₁)
    (h2 : ContDiff ℝ ⊤ f₂) : ContDiff ℝ ⊤ (fun s : ℝ ↦ (![f₀ s, f₁ s, f₂ s] : Fin (2 + 1) → ℝ)) :=
  contDiff_pi.mpr fun j ↦ by fin_cases j <;> assumption

private lemma contDiffAt_ex6Alpha_unit {p : PhaseTime (2 + 1) 2}
    (hrad : 0 < 1 ^ 2 - (p.1.2 0) ^ 2 - (p.1.2 1) ^ 2) (ν : Fin 1) :
    ContDiffAt ℝ 2 (ex6Alpha 1 1 ν) p := by
  rw [show ex6Alpha 1 1 ν = fun x : PhaseTime 3 2 ↦
      1 * Real.sqrt (1 ^ 2 - (x.1.2 0) ^ 2 - (x.1.2 1) ^ 2) from funext (ex6Alpha_apply 1 1 ν)]
  exact (contDiffAt_const.mul ((by fun_prop : ContDiffAt ℝ ⊤
    (fun x : PhaseTime 3 2 ↦ 1 ^ 2 - (x.1.2 0) ^ 2 - (x.1.2 1) ^ 2) p).sqrt
    hrad.ne')).of_le le_top

private lemma voronec_sp3D_unit {α : Fin 1 → PhaseTime (2 + 1) 2 → ℝ}
    (U : ConfigTime (2 + 1) → ℝ) {f₀ f₁ f₂ : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints α (fun s ↦ ![f₀ s, f₁ s, f₂ s]) I) (hIt : I ∈ 𝓝 t)
    (hf0 : ContDiffAt ℝ 2 f₀ t) (hf1 : ContDiffAt ℝ 2 f₁ t) (hf2 : ContDiffAt ℝ 2 f₂ t)
    (hα : ∀ ν : Fin 1, ContDiffAt ℝ 2 (α ν) (phasePoint (fun s ↦ ![f₀ s, f₁ s, f₂ s]) t))
    (h0 : deriv (fun s ↦ deriv f₀ s) t + phasePartialV (α 0) 0 (phasePoint
        (fun s ↦ ![f₀ s, f₁ s, f₂ s]) t) * deriv (fun s ↦ deriv f₂ s) t =
      partialQ U 0 (![f₀ t, f₁ t, f₂ t], t) + phasePartialV (α 0) 0 (phasePoint
        (fun s ↦ ![f₀ s, f₁ s, f₂ s]) t) * partialQ U 2 (![f₀ t, f₁ t, f₂ t], t))
    (h1 : deriv (fun s ↦ deriv f₁ s) t + phasePartialV (α 0) 1 (phasePoint
        (fun s ↦ ![f₀ s, f₁ s, f₂ s]) t) * deriv (fun s ↦ deriv f₂ s) t =
      partialQ U 1 (![f₀ t, f₁ t, f₂ t], t) + phasePartialV (α 0) 1 (phasePoint
        (fun s ↦ ![f₀ s, f₁ s, f₂ s]) t) * partialQ U 2 (![f₀ t, f₁ t, f₂ t], t)) (i : Fin 2) :
    VoronecAt (kineticEnergy (singleParticle3DSystem 1 zero_lt_one)) α U
      (fun s ↦ ![f₀ s, f₁ s, f₂ s]) t i := by
  let q : ℝ → Fin 3 → ℝ := fun s ↦ ![f₀ s, f₁ s, f₂ s]
  have hq : ContDiffAt ℝ 2 q t := contDiffAt_pi.mpr fun j ↦ by fin_cases j <;> assumption
  let sys := singleParticle3DSystem 1 zero_lt_one; dsimp only [VoronecAt]
  rw [voronec_lhs_eq_dot_virtualBasis sys hcon hIt hq
    ((contDiff_singleParticle3DSystem 1 zero_lt_one).contDiffAt.of_le le_top) hα i]
  let emb : (Fin 3 → ℝ) →L[ℝ] ParticleSpace 1 :=
    ContinuousLinearMap.pi fun _ ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  have hpt : ∀ pc, partialT sys.config pc = 0 := fun pc ↦ by
    rw [partialT_apply, sp3D_config_eq, sp3DCLM.hasFDerivAt.fderiv]; ext a c; simp [sp3DCLM]
  have hmom : trajMomentum sys q = fun s ↦ emb (fun c ↦ 1 * deriv (fun u ↦ q u c) s) := by
    ext s a c; rw [Subsingleton.elim a 0]
    simp only [sys, emb, trajMomentum_def, linearMomentum_def, configVel_def, massWeight_apply,
      singleParticle3DSystem_mass, fullPhasePoint_fst_fst, fullPhasePoint_fst_snd,
      fullPhasePoint_snd, Fin.sum_univ_three, hpt, add_zero, Pi.add_apply, Pi.smul_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sp3D_partialQ_ofLp]; fin_cases c <;> simp
  have hrate : trajMomentumRate sys q t =
      emb (fun c ↦ 1 * deriv (fun s ↦ deriv (fun u ↦ q u c) s) t) := by
    rw [trajMomentumRate_def, hmom]
    exact (emb.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr fun c ↦
      (differentiableAt_coord_deriv hq c).hasDerivAt.const_mul 1)).deriv
  rw [hrate, virtualBasis_def, euclidDot_def, Fin.sum_univ_one, PiLp.inner_apply,
    Fin.sum_univ_three]
  fin_cases i <;> simp [sys, emb, sp3D_partialQ_ofLp, ca0, ca1, na0, q, h0, h1]

/-! ### 1. Linear Voronec rheonomic counterexample -/

/-- Genuine-carrier counterexample showing that the displayed linear Voronec equation
(`\label{voronec}`, `main.tex:459-465`) fails in the rheonomic case when `∂a_{ν,i}/∂t` is
omitted: along `q(s) = (s, 0, s² / 2)` on `singleParticle3DSystem 1` under `q̇₂ = t q̇₀` and
potential `U(q) = q₂`, the true equation gives `1 = 1` at `t = 1` whereas omitting `∂a_{0,0}/∂t`
yields `2 ≠ 1`. -/
theorem counterexample_voronec_linear_omits_partialT :
    let sys := singleParticle3DSystem 1 zero_lt_one
    let a : Fin 1 → Fin 2 → ConfigTime (2 + 1) → ℝ := fun _ j pc ↦ if j = 0 then pc.2 else 0
    let α := linearConstraint a
    let F_act : ℝ → ParticleSpace 1 := fun _ _ ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, 1]
    let q : ℝ → Fin (2 + 1) → ℝ := fun s ↦ ![s, 0, (1 / 2 : ℝ) * s ^ 2]
    ContDiff ℝ ⊤ sys.config ∧ (∀ pc, sys.IsRegularAt pc) ∧ ContDiff ℝ ⊤ q ∧
      SatisfiesConstraints α q Set.univ ∧
      (∀ i : Fin 2, euclidDot (trajMomentumRate sys q 1 - F_act 1)
        (virtualBasis sys α i (phasePoint q 1)) = 0) ∧
      deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy sys) α) 0
          (phasePoint q s)) 1 -
        phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.castAdd 1 0)
          (phasePoint q 1) -
        (∑ ν : Fin 1, a ν 0 (q 1, 1) *
          phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.natAdd 2 ν)
            (phasePoint q 1)) -
        (∑ ν : Fin 1, ∑ r : Fin 2, voronecBeta a 0 r ν (q 1, 1) * indepVel q 1 r *
          depMomentum (kineticEnergy sys) α ν (phasePoint q 1)) ≠
        genForce sys (F_act 1) (Fin.castAdd 1 0) (q 1, 1) +
          ∑ ν : Fin 1, a ν 0 (q 1, 1) * genForce sys (F_act 1) (Fin.natAdd 2 ν) (q 1, 1) := by
  intro sys a α F_act q
  have hq_cd : ContDiff ℝ ⊤ q := contDiff_fin3 contDiff_id contDiff_const (by fun_prop)
  have hd0 (s : ℝ) : deriv (fun u ↦ q u 0) s = 1 := (hasDerivAt_id' s).deriv
  have hd1 (s : ℝ) : deriv (fun u ↦ q u 1) s = 0 := deriv_const s (0 : ℝ)
  have hd2 (s : ℝ) : deriv (fun u ↦ q u 2) s = s :=
    ((((hasDerivAt_id' s).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).deriv
  have hcon : SatisfiesConstraints α q Set.univ := by
    rw [satisfiesConstraints_iff]; intro s _ ν; rw [Subsingleton.elim ν 0]
    simp [α, linearConstraint_apply, a, hd0, hd2, na0, ca0]
  have ha_cd (ν : Fin 1) (j : Fin 2) : ContDiffAt ℝ 2 (a ν j) (q 1, 1) := by
    fin_cases j <;> [exact contDiffAt_snd; exact contDiffAt_const]
  have hα_cd (ν : Fin 1) : ContDiffAt ℝ 2 (α ν) (phasePoint q 1) := by
    rw [show α ν = fun x : PhaseTime 3 2 ↦ x.2 * x.1.2 0 from by
      ext x; simp [α, linearConstraint_apply, a]]
    fun_prop
  let U : ConfigTime (2 + 1) → ℝ := fun pc ↦ pc.1 2
  have hgen (j : Fin 3) : genForce sys (F_act 1) j (q 1, 1) = partialQ U j (q 1, 1) := by
    rw [genForce_def, euclidDot_def, Fin.sum_univ_one, PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases j <;> simp [sys, F_act, U, sp3D_partialQ_ofLp]
  have hpV (r : Fin 2) : phasePartialV (α 0) r (phasePoint q 1) = if r = 0 then 1 else 0 := by
    rw [phasePartialV_linearConstraint (fun j ↦ by
      simpa only [phasePoint_fst_fst, phasePoint_snd] using
        (ha_cd 0 j).differentiableAt (by simp)) r]
    fin_cases r <;> simp [a]
  have hvor : ∀ i : Fin 2, VoronecAt (kineticEnergy sys) α U q 1 i :=
    voronec_sp3D_unit U hcon Filter.univ_mem contDiffAt_id contDiffAt_const (by fun_prop) hα_cd
      (by change _ = partialQ (fun pc : ConfigTime 3 ↦ pc.1 2) 0 _ +
            phasePartialV (α 0) 0 (phasePoint q 1) * partialQ (fun pc : ConfigTime 3 ↦ pc.1 2) 2 _
          rw [hpV 0]; simp)
      (by change _ = partialQ (fun pc : ConfigTime 3 ↦ pc.1 2) 1 _ +
            phasePartialV (α 0) 1 (phasePoint q 1) * partialQ (fun pc : ConfigTime 3 ↦ pc.1 2) 2 _
          rw [hpV 1]; simp)
  have hnd : ∀ i : Fin 2, euclidDot (trajMomentumRate sys q 1 - F_act 1)
      (virtualBasis sys α i (phasePoint q 1)) = 0 :=
    (projected_newton_iff_voronec sys F_act hcon Filter.univ_mem (hq_cd.contDiffAt.of_le le_top)
      ((contDiff_singleParticle3DSystem 1 zero_lt_one).contDiffAt.of_le le_top) hα_cd).mpr
      fun i ↦ by simpa only [hgen, VoronecAt] using hvor i
  have hlin := (voronec_linear_eq sys F_act hcon Filter.univ_mem (hq_cd.contDiffAt.of_le le_top)
    ((contDiff_singleParticle3DSystem 1 zero_lt_one).contDiffAt.of_le le_top) ha_cd).mp hnd 0
  have hpt : partialT (a 0 0) (q 1, 1) = 1 := by
    change partialT (fun pc : ConfigTime 3 ↦ pc.2) (q 1, 1) = 1; simp
  have hdep : depMomentum (kineticEnergy sys) α 0 (phasePoint q 1) = 1 := by
    rw [sp3D_depMomentum α]; simp [α, linearConstraint_apply, a, hd0]
  refine ⟨contDiff_singleParticle3DSystem 1 zero_lt_one,
    isRegularAt_singleParticle3DSystem 1 zero_lt_one, hq_cd, hcon, hnd, ?_⟩
  dsimp only [α] at hdep ⊢
  simp only [Fin.sum_univ_one, hpt, hdep, mul_one] at hlin ⊢; linarith

/-! ### 2. Nonlinear Čaplygin energy-balance counterexample -/

/-- Genuine-carrier counterexample to the unamended nonlinear Čaplygin energy balance on
`singleParticle3DSystem 1` under `q̇₂ = √(1 - q̇₀² - q̇₁²)` and constant vertical force
`U(q) = q₂` along the uniform Voronec trajectory `q(s) = (0, 0, s)`, giving `-1 ≠ 0` at `t = 0`. -/
theorem counterexample_chaplygin_energy_balance :
    let sys := singleParticle3DSystem 1 zero_lt_one; let α := ex6Alpha 1 1
    let F_act : ParticleSpace 1 := fun _ ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, 1]
    let U : ConfigTime (2 + 1) → ℝ := fun pc ↦ pc.1 2
    let Lstar := constrainedLagrangian (kineticEnergy sys) α U
    let q : ℝ → Fin (2 + 1) → ℝ := fun s ↦ ![0, 0, s]
    ContDiff ℝ ⊤ sys.config ∧ (∀ pc, sys.IsRegularAt pc) ∧ ContDiff ℝ ⊤ q ∧
      SatisfiesConstraints α q Set.univ ∧
      0 < 1 ^ 2 - (indepVel q 0 0) ^ 2 - (indepVel q 0 1) ^ 2 ∧
      (∀ μ : Fin 1, ∀ p, phasePartialQ (kineticEnergy sys) (Fin.natAdd 2 μ) p = 0) ∧
      (∀ ν μ : Fin 1, ∀ p, phasePartialQ (α ν) (Fin.natAdd 2 μ) p = 0) ∧
      (∀ μ : Fin 1, ∀ j : Fin (2 + 1), ∀ pc,
        partialQ (genForce sys F_act j) (Fin.natAdd 2 μ) pc = 0) ∧
      (∀ j : Fin (2 + 1), ∀ pc, genForce sys F_act j pc = partialQ U j pc) ∧
      (∀ i : Fin 2, deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy sys) α) i
            (phasePoint q s)) 0 -
          phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.castAdd 1 i)
            (phasePoint q 0) -
          (∑ ν : Fin 1, phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.natAdd 2 ν)
            (phasePoint q 0) * phasePartialV (α ν) i (phasePoint q 0)) -
          (∑ ν : Fin 1, coeffB α i ν (phasePoint q 0) (indepAccel q 0) *
            depMomentum (kineticEnergy sys) α ν (phasePoint q 0)) =
        partialQ U (Fin.castAdd 1 i) (q 0, 0) + ∑ ν : Fin 1, phasePartialV (α ν) i
          (phasePoint q 0) * partialQ U (Fin.natAdd 2 ν) (q 0, 0)) ∧
      deriv (fun s ↦ systemEnergy Lstar (phasePoint q s)) 0 -
        (∑ ν : Fin 1, (deriv (fun s ↦ barAlpha α ν (phasePoint q s) - α ν (phasePoint q s)) 0 +
            phasePartialT (α ν) (phasePoint q 0)) *
          depMomentum (kineticEnergy sys) α ν (phasePoint q 0)) ≠
        -phasePartialT Lstar (phasePoint q 0) := by
  intro sys α F_act U Lstar q
  have hq_cd : ContDiff ℝ ⊤ q := contDiff_fin3 contDiff_const contDiff_const contDiff_id
  have hd0 (s : ℝ) : deriv (fun u ↦ q u 0) s = 0 := deriv_const s (0 : ℝ)
  have hd1 (s : ℝ) : deriv (fun u ↦ q u 1) s = 0 := deriv_const s (0 : ℝ)
  have hd2 (s : ℝ) : deriv (fun u ↦ q u 2) s = 1 := (hasDerivAt_id' s).deriv
  have hcon : SatisfiesConstraints α q Set.univ := by
    rw [satisfiesConstraints_iff]; intro s _ ν; fin_cases ν
    simp [α, ex6Alpha_apply, hd0, hd1, hd2, na0, ca0, ca1]
  have hrad (s : ℝ) : 0 < 1 ^ 2 - (indepVel q s 0) ^ 2 - (indepVel q s 1) ^ 2 := by
    simp [hd0, hd1, ca0, ca1]
  have hTq (μ : Fin 1) (p) : phasePartialQ (kineticEnergy sys) (Fin.natAdd 2 μ) p = 0 := by
    have hT_eq : kineticEnergy sys =
        fun x : PhaseTime 3 3 ↦ (1 / 2 : ℝ) * ∑ j : Fin 3, (x.1.2 j) ^ 2 := by
      ext x; rw [kineticEnergy_eq_quad_affine]
      simp only [sys, metricG_singleParticle3DSystem, linearB_singleParticle3DSystem,
        scalarC_singleParticle3DSystem, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hT_eq, phasePartialQ_eq_deriv_update (by fun_prop)]; simp
  have hαq (ν μ : Fin 1) (p) : phasePartialQ (α ν) (Fin.natAdd 2 μ) p = 0 := by
    rw [show α ν = fun x : PhaseTime 3 2 ↦
        1 * Real.sqrt (1 ^ 2 - (x.1.2 0) ^ 2 - (x.1.2 1) ^ 2) from funext (ex6Alpha_apply 1 1 ν)]
    by_cases h : DifferentiableAt ℝ
        (fun x : PhaseTime 3 2 ↦ 1 * Real.sqrt (1 ^ 2 - (x.1.2 0) ^ 2 - (x.1.2 1) ^ 2)) p
    · rw [phasePartialQ_eq_deriv_update h]; simp
    · rw [phasePartialQ_apply, fderiv_zero_of_not_differentiableAt h]; simp
  have hgen (j : Fin 3) : genForce sys F_act j = fun _ ↦ if j = 2 then 1 else 0 := by
    ext pc; rw [genForce_def, euclidDot_def, Fin.sum_univ_one, PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases j <;> simp [sys, F_act, sp3D_partialQ_ofLp]
  have hα_cd0 := contDiffAt_ex6Alpha_unit (p := phasePoint q 0)
    (by simpa only [phasePoint_fst_snd] using hrad 0)
  have hpV0 (i : Fin 2) : phasePartialV (α 0) i (phasePoint q 0) = 0 := by
    rw [phasePartialV_eq_deriv_update ((hα_cd0 0).differentiableAt (by simp)) i]
    fin_cases i <;> simp [ex6Alpha_apply, hd0, hd1, ca0, ca1,
      show deriv (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)) 0 = 0 from
        ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id' 0).pow 2)).sqrt
          (by norm_num)).congr_deriv (by ring)).deriv]
  have hvor := voronec_sp3D_unit U hcon Filter.univ_mem contDiffAt_const contDiffAt_const
    contDiffAt_id hα_cd0
    (by change _ = partialQ (fun pc : ConfigTime 3 ↦ pc.1 2) 0 _ + _; simp [hpV0, q])
    (by change _ = partialQ (fun pc : ConfigTime 3 ↦ pc.1 2) 1 _ + _; simp [hpV0, q])
  refine ⟨contDiff_singleParticle3DSystem 1 zero_lt_one,
    isRegularAt_singleParticle3DSystem 1 zero_lt_one, hq_cd, hcon, hrad 0, hTq, hαq,
    fun μ j pc ↦ by rw [hgen j]; exact partialQ_const _ _ _,
    fun j pc ↦ by rw [hgen j]; fin_cases j <;> simp [U], hvor, ?_⟩
  have hE : (fun s ↦ systemEnergy Lstar (phasePoint q s)) = fun s ↦ -(1 / 2 : ℝ) - s := by
    ext s; simpa [Lstar, sys, α, U, q] using ex6_systemEnergy 1 zero_lt_one 1 1 (one_pow 2)
      (U₀ := fun x : Fin (2 + 1) → ℝ ↦ x 2) (p := phasePoint q s)
      (by simpa only [phasePoint_fst_snd] using hrad s) (by fun_prop)
  have hdE : deriv (fun s ↦ systemEnergy Lstar (phasePoint q s)) 0 = -1 := by
    rw [hE]; exact (((hasDerivAt_const (0 : ℝ) (-(1 / 2 : ℝ))).sub (hasDerivAt_id' 0)).congr_deriv
      (by ring)).deriv
  have hdiff_bar : (fun s ↦ barAlpha α 0 (phasePoint q s) - α 0 (phasePoint q s)) =
      fun _ ↦ -1 := by
    ext s; change barAlpha (ex6Alpha 1 1) 0 (phasePoint q s) - ex6Alpha 1 1 0 (phasePoint q s) = -1
    rw [ex6_barAlpha 1 1 (by simpa only [phasePoint_fst_snd] using hrad s), ex6Alpha_apply]
    simp [hd0, hd1, ca0, ca1]
  have hαt : phasePartialT (α 0) (phasePoint q 0) = 0 := by
    rw [show α 0 = fun x : PhaseTime 3 2 ↦ 1 * Real.sqrt (1 ^ 2 - (x.1.2 0) ^ 2 - (x.1.2 1) ^ 2)
      from funext (ex6Alpha_apply 1 1 0)]
    exact phasePartialT_indep_time (n := 2 + 1) (m := 2)
      (fun uv ↦ 1 * Real.sqrt (1 ^ 2 - (uv.2 0) ^ 2 - (uv.2 1) ^ 2)) (phasePoint q 0)
  have hLT : phasePartialT Lstar (phasePoint q 0) = 0 := phasePartialT_constrained_zero sys
    (fun _ ↦ 1) α (fun x ↦ x 2) (phasePoint q 0) (metricG_singleParticle3DSystem 1 zero_lt_one)
    (linearB_singleParticle3DSystem 1 zero_lt_one) (scalarC_singleParticle3DSystem 1 zero_lt_one)
    (fun ν ↦ (hα_cd0 ν).differentiableAt (by simp)) (fun ν ↦ by fin_cases ν; exact hαt)
    (by fun_prop)
  rw [hdE, Fin.sum_univ_one, hdiff_bar, deriv_const, hαt, hLT]; norm_num

/-! ### 3. Section 3–4 worked-example discrepancies (Examples 4, 6, 8) -/

/-- Genuine-carrier counterexample on `ex4System` showing that `systemEnergy` does not contain the
spurious `+ (1 / 2) M₂` term printed in the displayed first integral. -/
theorem counterexample_ex4_extra_mass_term :
    let sys := ex4System 1 1 zero_lt_one zero_lt_one; let U₀ : (Fin (3 + 1) → ℝ) → ℝ := fun _ ↦ 0
    let p : PhaseTime (3 + 1) 3 := ((![1, 2, 1, 1], ![1, 1, 1]), 0)
    ContDiff ℝ ⊤ sys.config ∧ sys.IsRegularAt (p.1.1, p.2) ∧ p.1.1 3 ≠ 0 ∧ p.1.2 1 ≠ 0 ∧
      systemEnergy (constrainedLagrangian (kineticEnergy sys) ex4Alpha (fun pc ↦ U₀ pc.1)) p ≠
        (1 / 2 : ℝ) * 1 * ((p.1.2 0) ^ 2 + (p.1.2 1) ^ 2) + (1 / 2 : ℝ) * 1 +
          (1 / 2 : ℝ) * 1 * (p.1.2 2) ^ 2 *
            (1 + (p.1.1 1 - p.1.1 2 + p.1.1 0 * p.1.2 0 / p.1.2 1) ^ 2 / (p.1.1 3) ^ 2) -
          U₀ p.1.1 := by
  intro sys U₀ p
  have hq3 : p.1.1 3 ≠ 0 := by simp [p]
  have hv1 : p.1.2 1 ≠ 0 := by simp [p]
  refine ⟨contDiff_ex4System 1 1 zero_lt_one zero_lt_one,
    isRegularAt_ex4System 1 1 zero_lt_one zero_lt_one (p.1.1, p.2), hq3, hv1, ?_⟩
  rw [ex4_systemEnergy 1 1 zero_lt_one zero_lt_one hq3 hv1 (differentiableAt_const 0),
    ex4Energy_def]; linarith

/-- Genuine-carrier counterexample for a unit-mass constant-speed 3D particle on the circular
Voronec trajectory `q(s) = (1 - cos s, 0, sin s)` for `s ∈ (0, π / 2)` at `t = π / 4`, refuting
the un-negated right-hand side (`-1 ≠ 1`). -/
theorem counterexample_ex6_rhs_sign :
    let sys := singleParticle3DSystem 1 zero_lt_one; let α := ex6Alpha 1 1
    let U₀ : (Fin (2 + 1) → ℝ) → ℝ :=
      fun x ↦ -((1 / 2 : ℝ) * (x 0 - 1) ^ 2 + (1 / 2 : ℝ) * (x 2) ^ 2)
    let I : Set ℝ := Set.Ioo 0 (Real.pi / 2); let t : ℝ := Real.pi / 4
    let q : ℝ → Fin (2 + 1) → ℝ := fun s ↦ ![1 - Real.cos s, 0, Real.sin s]
    ContDiff ℝ ⊤ sys.config ∧ sys.IsRegularAt (q t, t) ∧ t ∈ I ∧ ContDiff ℝ ⊤ q ∧
      SatisfiesConstraints α q I ∧ 0 < 1 ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2 ∧
      (∀ i : Fin 2, deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy sys) α) i
            (phasePoint q s)) t -
          phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.castAdd 1 i)
            (phasePoint q t) -
          phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.natAdd 2 0)
            (phasePoint q t) * phasePartialV (α 0) i (phasePoint q t) -
          coeffB α i 0 (phasePoint q t) (indepAccel q t) *
            depMomentum (kineticEnergy sys) α 0 (phasePoint q t) =
        partialQ (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) (Fin.castAdd 1 i) (q t, t) +
          phasePartialV (α 0) i (phasePoint q t) *
            partialQ (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) (Fin.natAdd 2 0) (q t, t)) ∧
      -(partialQ (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) 0 (q t, t) * indepVel q t 0) -
        partialQ (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) 1 (q t, t) * indepVel q t 1 +
        1 * ((indepVel q t 0) ^ 2 + (indepVel q t 1) ^ 2) /
          Real.sqrt (1 ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2) *
          partialQ (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) 2 (q t, t) ≠
        (1 / 2 : ℝ) * (1 ^ 2 / (1 ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2)) *
          deriv (fun s ↦ (indepVel q s 0) ^ 2 + (indepVel q s 1) ^ 2) t := by
  intro sys α U₀ I t q
  have ht : t ∈ I := by dsimp only [I, t]; constructor <;> linarith [Real.pi_pos]
  have hq_cd : ContDiff ℝ ⊤ q := contDiff_fin3 (by fun_prop) contDiff_const Real.contDiff_sin
  have hd0 (s : ℝ) : deriv (fun u ↦ q u 0) s = Real.sin s :=
    (((hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring)).deriv
  have hd1 (s : ℝ) : deriv (fun u ↦ q u 1) s = 0 := deriv_const s (0 : ℝ)
  have hd2 (s : ℝ) : deriv (fun u ↦ q u 2) s = Real.cos s := (Real.hasDerivAt_sin s).deriv
  have hcon : SatisfiesConstraints α q I := by
    rw [satisfiesConstraints_iff]; intro s hs ν; fin_cases ν
    have hcos_pos : 0 < Real.cos s :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
    have hsq : 1 - (Real.sin s) ^ 2 = (Real.cos s) ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
    simp [α, ex6Alpha_apply, hd0, hd1, hd2, hsq, Real.sqrt_sq hcos_pos.le, na0, ca0, ca1]
  have hcos_t : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  have hsin_t : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  have hC : 0 < 1 ^ 2 - (indepVel q t 0) ^ 2 - (indepVel q t 1) ^ 2 := by
    have hsq : 1 ^ 2 - (Real.sin t) ^ 2 - 0 ^ 2 = (Real.cos t) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq t]
    simp only [indepVel_apply, ca0, ca1, hd0, hd1, hsq]; positivity
  have hU_calc (j : Fin 3) : partialQ (fun pc : ConfigTime 3 ↦ U₀ pc.1) j (q t, t) =
      if j = 0 then Real.cos t else if j = 1 then 0 else -Real.sin t := by
    change partialQ (fun pc : ConfigTime 3 ↦
      -((1 / 2 : ℝ) * (pc.1 0 - 1) ^ 2 + (1 / 2 : ℝ) * (pc.1 2) ^ 2)) j (q t, t) = _
    rw [partialQ_neg, partialQ_add j (by fun_prop) (by fun_prop),
      partialQ_const_mul _ j (by fun_prop), partialQ_const_mul _ j (by fun_prop),
      partialQ_sq j (by fun_prop), partialQ_sq j (by fun_prop),
      partialQ_sub j (by fun_prop) (by fun_prop)]; fin_cases j <;> simp [q]
  have hvor (i : Fin 2) : deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy sys) α) i
        (phasePoint q s)) t - phasePartialQ (restrictedKinetic (kineticEnergy sys) α)
        (Fin.castAdd 1 i) (phasePoint q t) - phasePartialQ (restrictedKinetic (kineticEnergy sys) α)
        (Fin.natAdd 2 0) (phasePoint q t) * phasePartialV (α 0) i (phasePoint q t) -
      coeffB α i 0 (phasePoint q t) (indepAccel q t) * depMomentum (kineticEnergy sys) α 0
        (phasePoint q t) = partialQ (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) (Fin.castAdd 1 i)
        (q t, t) + phasePartialV (α 0) i (phasePoint q t) *
        partialQ (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) (Fin.natAdd 2 0) (q t, t) := by
    simpa only [VoronecAt, Fin.sum_univ_one] using voronec_sp3D_unit
      (fun pc : ConfigTime (2 + 1) ↦ U₀ pc.1) hcon (isOpen_Ioo.mem_nhds ht)
      (by fun_prop) contDiffAt_const Real.contDiff_sin.contDiffAt
      (contDiffAt_ex6Alpha_unit (p := phasePoint q t) (by simpa only [phasePoint_fst_snd] using hC))
      (by have hdd0 : deriv (fun s ↦ deriv (fun u ↦ 1 - Real.cos u) s) t = Real.cos t := by
            rw [show (fun s ↦ deriv (fun u ↦ 1 - Real.cos u) s) = Real.sin from funext fun s ↦
              (((hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring)
                ).deriv]; exact (Real.hasDerivAt_sin t).deriv
          have hdd2 : deriv (fun s ↦ deriv Real.sin s) t = -Real.sin t := by
            simp_rw [fun s ↦ (Real.hasDerivAt_sin s).deriv]; exact (Real.hasDerivAt_cos t).deriv
          rw [hdd0, hdd2]; simp [hU_calc, q]) (by simp [hU_calc, q]) i
  refine ⟨contDiff_singleParticle3DSystem 1 zero_lt_one,
    isRegularAt_singleParticle3DSystem 1 zero_lt_one (q t, t), ht, hq_cd, hcon, hC, hvor, ?_⟩
  have hbal := ex6_energy_balance 1 zero_lt_one 1 1 (one_pow 2) (U₀ := U₀) hcon ht
    (hq_cd.contDiffAt.of_le le_top) (by fun_prop : ContDiffAt ℝ 1 U₀ (q t)) hC hvor
  have hd_vsq : deriv (fun s ↦ (indepVel q s 0) ^ 2 + (indepVel q s 1) ^ 2) t =
      2 * Real.sin t * Real.cos t := by
    rw [show (fun s ↦ (indepVel q s 0) ^ 2 + (indepVel q s 1) ^ 2) = fun s ↦ (Real.sin s) ^ 2
      from funext fun s ↦ by simp [hd0, hd1, ca0, ca1]]
    exact (((Real.hasDerivAt_sin t).pow 2).congr_deriv (by ring)).deriv
  have hrhs_pos : 0 < (1 / 2 : ℝ) * (1 ^ 2 / (1 ^ 2 - (indepVel q t 0) ^ 2 -
      (indepVel q t 1) ^ 2)) * deriv (fun s ↦ (indepVel q s 0) ^ 2 + (indepVel q s 1) ^ 2) t := by
    rw [hd_vsq]; positivity
  rw [hbal]; linarith

/-- Genuine-carrier counterexample for Example 8 (`main.tex:998-1000`): for `ex8System` with
`M₁ = 2`, `M₂ = 1`, `ℓ = 1` in upward vertical gravity `g = 2`, the true restricted potential
`restrictedPotential sys U_amb` disagrees with the printed `-(M₁ + M₂ g) q_y` (`-6 ≠ -4` at
`θ = 0, q_y = 1` and `-2 ≠ 0` at `θ = π / 2, q_y = 0`). -/
theorem counterexample_ex8_potential :
    let sys := ex8System 2 1 (by norm_num) zero_lt_one 1
    let g : ℝ := 2
    let U_amb : ParticleSpace 2 × ℝ → ℝ :=
      fun Xt ↦ -2 * g * (Xt.1 0).ofLp 1 - 1 * g * (Xt.1 1).ofLp 1
    let pc₁ : ConfigTime (2 + 1) := (![0, 0, 1], 0)
    let pc₂ : ConfigTime (2 + 1) := (![Real.pi / 2, 0, 0], 0)
    ContDiff ℝ ⊤ sys.config ∧ (∀ pc, sys.IsRegularAt pc) ∧
      restrictedPotential sys U_amb pc₁ ≠ -(2 + 1 * g) * pc₁.1 2 ∧
      restrictedPotential sys U_amb pc₂ ≠ -(2 + 1 * g) * pc₂.1 2 := by
  intro sys g U_amb pc₁ pc₂
  refine ⟨contDiff_ex8System 2 1 (by norm_num) zero_lt_one 1,
    fun pc ↦ isRegularAt_ex8System 2 1 (by norm_num) zero_lt_one one_ne_zero pc, ?_, ?_⟩
  · rw [← ex8Potential_eq_restrictedPotential, ex8Potential_apply]; simp [pc₁, g]; norm_num
  · rw [← ex8Potential_eq_restrictedPotential, ex8Potential_apply]; simp [pc₂, g]; norm_num

/-! ### 4. Linear affine energy-balance and Example 11 counterexamples -/

/-- Genuine-carrier counterexample refuting the spurious `+ ċ_ν` term in the linear affine energy
balance on `singleParticle3DSystem 1` under `q̇₂ = t` along `q(s) = (0, 0, s² / 2)` at `t = 1`. -/
theorem counterexample_affine_energy_balance_cdot :
    let sys := singleParticle3DSystem 1 zero_lt_one
    let a : Fin 1 → Fin 2 → ConfigTime (2 + 1) → ℝ := fun _ _ _ ↦ 0
    let c : Fin 1 → ℝ → ℝ := fun _ s ↦ s; let α := affineConstraint a c
    let U : ConfigTime (2 + 1) → ℝ := fun _ ↦ 0
    let Lstar := constrainedLagrangian (kineticEnergy sys) α U
    let q : ℝ → Fin (2 + 1) → ℝ := fun s ↦ ![0, 0, (1 / 2 : ℝ) * s ^ 2]
    ContDiff ℝ ⊤ sys.config ∧ sys.IsRegularAt (q 1, 1) ∧ c 0 1 ≠ 0 ∧ ContDiff ℝ ⊤ q ∧
      SatisfiesConstraints α q Set.univ ∧
      (∀ i : Fin 2, deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy sys) α) i
            (phasePoint q s)) 1 -
          phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.castAdd 1 i)
            (phasePoint q 1) -
          (∑ ν : Fin 1, phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.natAdd 2 ν)
            (phasePoint q 1) * phasePartialV (α ν) i (phasePoint q 1)) -
          (∑ ν : Fin 1, coeffB α i ν (phasePoint q 1) (indepAccel q 1) *
            depMomentum (kineticEnergy sys) α ν (phasePoint q 1)) =
        partialQ U (Fin.castAdd 1 i) (q 1, 1) + ∑ ν : Fin 1, phasePartialV (α ν) i
          (phasePoint q 1) * partialQ U (Fin.natAdd 2 ν) (q 1, 1)) ∧
      deriv (fun s ↦ systemEnergy Lstar (phasePoint q s)) 1 +
        (∑ ν : Fin 1, c ν 1 * phasePartialQ Lstar (Fin.natAdd 2 ν) (phasePoint q 1)) -
        (∑ ν : Fin 1, ((∑ j : Fin 2, partialT (a ν j) (q 1, 1) * indepVel q 1 j) +
            deriv (c ν) 1) * depMomentum (kineticEnergy sys) α ν (phasePoint q 1)) ≠
        -phasePartialT Lstar (phasePoint q 1) := by
  intro sys a c α U Lstar q
  have hq_cd : ContDiff ℝ ⊤ q := contDiff_fin3 contDiff_const contDiff_const (by fun_prop)
  have hd2 (s : ℝ) : deriv (fun u ↦ q u 2) s = s :=
    ((((hasDerivAt_id' s).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).deriv
  have hcon : SatisfiesConstraints α q Set.univ := by
    rw [satisfiesConstraints_iff]; intro s _ ν; rw [Subsingleton.elim ν 0]
    simp [α, affineConstraint_apply, a, c, hd2, na0]
  have hpV (i : Fin 2) : phasePartialV (α 0) i (phasePoint q 1) = 0 := by
    rw [phasePartialV_affineConstraint (fun _ ↦ differentiableAt_const 0) differentiableAt_id i]
  have hvor := voronec_sp3D_unit U (t := 1) hcon Filter.univ_mem contDiffAt_const contDiffAt_const
    (by fun_prop) (fun _ ↦ contDiffAt_affineConstraint (fun _ ↦ contDiffAt_const)
      (contDiff_id.contDiffAt.of_le le_top))
    (by have h0 := hpV 0; change _ = partialQ (fun _ : ConfigTime 3 ↦ (0 : ℝ)) 0 _ +
          phasePartialV (α 0) 0 (phasePoint q 1) * partialQ (fun _ : ConfigTime 3 ↦ (0 : ℝ)) 2 _
        rw [show deriv (fun s : ℝ ↦ deriv (fun _ : ℝ ↦ (0 : ℝ)) s) 1 = 0 from by simp,
          show phasePartialV (α 0) 0 (phasePoint q 1) = 0 from h0]; simp)
    (by have h1 := hpV 1; change _ = partialQ (fun _ : ConfigTime 3 ↦ (0 : ℝ)) 1 _ +
          phasePartialV (α 0) 1 (phasePoint q 1) * partialQ (fun _ : ConfigTime 3 ↦ (0 : ℝ)) 2 _
        rw [show deriv (fun s : ℝ ↦ deriv (fun _ : ℝ ↦ (0 : ℝ)) s) 1 = 0 from by simp,
          show phasePartialV (α 0) 1 (phasePoint q 1) = 0 from h1]; simp)
  refine ⟨contDiff_singleParticle3DSystem 1 zero_lt_one,
    isRegularAt_singleParticle3DSystem 1 zero_lt_one (q 1, 1), one_ne_zero, hq_cd, hcon, hvor, ?_⟩
  have hrep := energy_balance_affine (T := kineticEnergy sys) (a := a) (c := c) (U := U)
    hcon (Set.mem_univ 1) (hq_cd.contDiffAt.of_le le_top)
    (contDiffAt_kineticEnergy sys
      ((contDiff_singleParticle3DSystem 1 zero_lt_one).contDiffAt.of_le le_top))
    (fun _ _ ↦ contDiffAt_const) (fun _ ↦ contDiff_id.contDiffAt.of_le le_top) contDiffAt_const
    hvor
  have hdep : depMomentum (kineticEnergy sys) α 0 (phasePoint q 1) = 1 := by
    rw [sp3D_depMomentum α]; simp [α, affineConstraint_apply, a, c]
  have hdc : deriv (c 0) 1 = 1 := (hasDerivAt_id' (1 : ℝ)).deriv
  dsimp only [Lstar, α] at hrep ⊢
  simp only [Fin.sum_univ_one, a, partialT_const, partialQ_const, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add, sub_zero, hdc,
    show affineConstraint (fun _ _ _ ↦ (0 : ℝ)) c = α from rfl, hdep, mul_one] at hrep ⊢
  linarith

/-- Genuine-carrier counterexample refuting the unamended linear affine energy balance for
stationary `a` and constant `c` on `singleParticle3DSystem 1` under `q̇₂ = q₂ q̇₀ + 1` and
`U(q) = 2 q₀` along the Voronec trajectory `q(s) = (s, 0, 2 e^s - 1)` at `t = 0`. -/
theorem counterexample_affine_energy_balance :
    let sys := singleParticle3DSystem 1 zero_lt_one
    let a : Fin 1 → Fin 2 → ConfigTime (2 + 1) → ℝ := fun _ j pc ↦ if j = 0 then pc.1 2 else 0
    let c : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1; let α := affineConstraint a c
    let U : ConfigTime (2 + 1) → ℝ := fun pc ↦ 2 * pc.1 0
    let Lstar := constrainedLagrangian (kineticEnergy sys) α U
    let q : ℝ → Fin (2 + 1) → ℝ := fun s ↦ ![s, 0, 2 * Real.exp s - 1]
    ContDiff ℝ ⊤ sys.config ∧ sys.IsRegularAt (q 0, 0) ∧ c 0 0 ≠ 0 ∧
      (∀ ν j pc, partialT (a ν j) pc = 0) ∧ (∀ ν s, deriv (c ν) s = 0) ∧
      ContDiff ℝ ⊤ q ∧ SatisfiesConstraints α q Set.univ ∧
      (∀ i : Fin 2, deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy sys) α) i
            (phasePoint q s)) 0 -
          phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.castAdd 1 i)
            (phasePoint q 0) -
          (∑ ν : Fin 1, phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.natAdd 2 ν)
            (phasePoint q 0) * phasePartialV (α ν) i (phasePoint q 0)) -
          (∑ ν : Fin 1, coeffB α i ν (phasePoint q 0) (indepAccel q 0) *
            depMomentum (kineticEnergy sys) α ν (phasePoint q 0)) =
        partialQ U (Fin.castAdd 1 i) (q 0, 0) + ∑ ν : Fin 1, phasePartialV (α ν) i
          (phasePoint q 0) * partialQ U (Fin.natAdd 2 ν) (q 0, 0)) ∧
      deriv (fun s ↦ systemEnergy Lstar (phasePoint q s)) 0 +
        (∑ ν : Fin 1, c ν 0 * phasePartialQ Lstar (Fin.natAdd 2 ν) (phasePoint q 0)) -
        (∑ ν : Fin 1, ((∑ j : Fin 2, partialT (a ν j) (q 0, 0) * indepVel q 0 j) +
            deriv (c ν) 0) * depMomentum (kineticEnergy sys) α ν (phasePoint q 0)) ≠
        -phasePartialT Lstar (phasePoint q 0) := by
  intro sys a c α U Lstar q
  have hq_cd : ContDiff ℝ ⊤ q := contDiff_fin3 contDiff_id contDiff_const (by fun_prop)
  have hd0 (s : ℝ) : deriv (fun u ↦ q u 0) s = 1 := (hasDerivAt_id' s).deriv
  have hd1 (s : ℝ) : deriv (fun u ↦ q u 1) s = 0 := deriv_const s (0 : ℝ)
  have hd2 (s : ℝ) : deriv (fun u ↦ q u 2) s = 2 * Real.exp s :=
    ((((Real.hasDerivAt_exp s).const_mul 2).sub (hasDerivAt_const s (1 : ℝ))).congr_deriv
      (by ring)).deriv
  have hcon : SatisfiesConstraints α q Set.univ := by
    rw [satisfiesConstraints_iff]; intro s _ ν; rw [Subsingleton.elim ν 0]
    simp only [α, affineConstraint_apply, a, c, Fin.sum_univ_two, phasePoint_fst_fst,
      phasePoint_fst_snd, indepVel_apply, na0, ca0, hd0, hd2]; simp [q]
  have ha_cd (ν : Fin 1) (j : Fin 2) : ContDiff ℝ ⊤ (a ν j) := by
    fin_cases j <;>
      [exact (by fun_prop : ContDiff ℝ ⊤ fun pc : ConfigTime 3 ↦ pc.1 2); exact contDiff_const]
  have ha_stat (ν) (j) (pc) : partialT (a ν j) pc = 0 := by fin_cases j <;> simp [a]
  have hc_stat (ν) (s) : deriv (c ν) s = 0 := deriv_const s (1 : ℝ)
  have hpV (i : Fin 2) : phasePartialV (α 0) i (phasePoint q 0) = if i = 0 then 1 else 0 := by
    rw [phasePartialV_affineConstraint
      (fun j ↦ (ha_cd 0 j).contDiffAt.differentiableAt (by simp)) (differentiableAt_const 1) i]
    fin_cases i <;> simp [a, q]; norm_num
  have hpU (j : Fin 3) : partialQ U j (q 0, 0) = if j = 0 then 2 else 0 := by
    change partialQ (fun pc : ConfigTime 3 ↦ 2 * pc.1 0) j (q 0, 0) = _
    rw [partialQ_const_mul 2 j (by fun_prop)]; fin_cases j <;> simp
  have hvor := voronec_sp3D_unit U (t := 0) hcon Filter.univ_mem contDiffAt_id contDiffAt_const
    (by fun_prop) (fun ν ↦ contDiffAt_affineConstraint (fun j ↦ (ha_cd ν j).contDiffAt.of_le
      le_top) contDiffAt_const)
    (by have hdd0 : deriv (fun s : ℝ ↦ deriv (fun u : ℝ ↦ u) s) 0 = 0 := by
          simp_rw [fun s : ℝ ↦ (hasDerivAt_id' s).deriv]; exact deriv_const 0 (1 : ℝ)
        have hdd2 : deriv (fun s ↦ deriv (fun u ↦ 2 * Real.exp u - 1) s) 0 = 2 := by
          change deriv (fun s ↦ deriv (fun u ↦ q u 2) s) 0 = 2
          simp_rw [hd2]; exact (((Real.hasDerivAt_exp 0).const_mul 2).congr_deriv (by simp)).deriv
        have hpV0 : phasePartialV (α 0) 0 (phasePoint q 0) = 1 := by simpa using hpV 0
        have hpU0 : partialQ U 0 (q 0, 0) = 2 := by simpa using hpU 0
        have hpU2 : partialQ U 2 (q 0, 0) = 0 := by simpa using hpU 2
        change _ = partialQ U 0 (q 0, 0) +
          phasePartialV (α 0) 0 (phasePoint q 0) * partialQ U 2 (q 0, 0)
        rw [hdd0, hdd2]; change 0 + phasePartialV (α 0) 0 (phasePoint q 0) * 2 = _
        rw [hpV0, hpU0, hpU2]; norm_num)
    (by have hpV1 : phasePartialV (α 0) 1 (phasePoint q 0) = 0 := by simpa using hpV 1
        have hpU1 : partialQ U 1 (q 0, 0) = 0 := by simpa using hpU 1
        have hpU2 : partialQ U 2 (q 0, 0) = 0 := by simpa using hpU 2
        change deriv (fun s : ℝ ↦ deriv (fun _ : ℝ ↦ (0 : ℝ)) s) 0 +
            phasePartialV (α 0) 1 (phasePoint q 0) * _ =
          partialQ U 1 (q 0, 0) + phasePartialV (α 0) 1 (phasePoint q 0) * partialQ U 2 (q 0, 0)
        rw [hpV1, hpU1, hpU2]; simp)
  refine ⟨contDiff_singleParticle3DSystem 1 zero_lt_one,
    isRegularAt_singleParticle3DSystem 1 zero_lt_one (q 0, 0), one_ne_zero, ha_stat, hc_stat,
    hq_cd, hcon, hvor, ?_⟩
  have hrep := energy_balance_affine (T := kineticEnergy sys) (a := a) (c := c) (U := U)
    hcon (Set.mem_univ 0) (hq_cd.contDiffAt.of_le le_top)
    (contDiffAt_kineticEnergy sys
      ((contDiff_singleParticle3DSystem 1 zero_lt_one).contDiffAt.of_le le_top))
    (fun ν j ↦ (ha_cd ν j).contDiffAt.of_le le_top) (fun _ ↦ contDiffAt_const)
    (by change ContDiffAt ℝ 1 (fun pc : ConfigTime 3 ↦ 2 * pc.1 0) (q 0, 0); fun_prop) hvor
  have hdep : depMomentum (kineticEnergy sys) α 0 (phasePoint q 0) = 2 := by
    rw [sp3D_depMomentum α]; simp only [α, affineConstraint_apply, a, c, Fin.sum_univ_two,
      phasePoint_fst_fst, phasePoint_fst_snd, indepVel_apply, ca0, hd0]; simp [q]
  have haQ0 : partialQ (a 0 0) 2 (q 0, 0) = 1 := by
    change partialQ (fun pc : ConfigTime 3 ↦ pc.1 2) 2 (q 0, 0) = 1; simp
  have haQ1 : partialQ (a 0 1) 2 (q 0, 0) = 0 := partialQ_const _ _ _
  dsimp only [Lstar, α] at hrep ⊢
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, ha_stat, na0, haQ0, haQ1, indepVel_apply,
    ca0, ca1, hd0, hd1, show affineConstraint a c = α from rfl, hdep, c, deriv_const] at hrep ⊢
  linarith

/-- Genuine-carrier counterexample for Example 11 (`main.tex:1109`): the printed `L*` formula
omits `+ c²` (witnessed by `a = b = 0, c = 1` at `((0, 0), 0)`, `1 / 2 ≠ 0`) and swaps
`a² q₀² ↔ b² q₁²` (witnessed by `a = 1, b = 0, c = 0` at `((![1, 0, 0], ![1, 0]), 0)`,
`1 / 2 ≠ 1`). -/
theorem counterexample_ex11_lagrangian :
    let sys := singleParticle3DSystem 1 zero_lt_one
    let V : (Fin (2 + 1) → ℝ) → ℝ := fun _ ↦ 0
    let printedL (a b c : ℝ) (p : PhaseTime (2 + 1) 2) : ℝ :=
      (1 / 2 : ℝ) * 1 *
          ((1 + a ^ 2 * (p.1.1 0) ^ 2) * (p.1.2 0) ^ 2 +
            (1 + b ^ 2 * (p.1.1 1) ^ 2) * (p.1.2 1) ^ 2 +
            2 * a * b * p.1.1 0 * p.1.1 1 * p.1.2 0 * p.1.2 1 +
            2 * c * (a * p.1.1 0 * p.1.2 1 + b * p.1.1 1 * p.1.2 0)) - V p.1.1
    let p₁ : PhaseTime (2 + 1) 2 := ((0, 0), 0)
    let p₂ : PhaseTime (2 + 1) 2 := ((![1, 0, 0], ![1, 0]), 0)
    ContDiff ℝ ⊤ sys.config ∧ (∀ pc, sys.IsRegularAt pc) ∧ (1 : ℝ) ≠ 0 ∧
      constrainedLagrangian (kineticEnergy sys) (ex11Alpha 0 0 1) (fun pc ↦ -V pc.1) p₁ ≠
        printedL 0 0 1 p₁ ∧
      constrainedLagrangian (kineticEnergy sys) (ex11Alpha 1 0 0) (fun pc ↦ -V pc.1) p₂ ≠
        printedL 1 0 0 p₂ := by
  intro sys V printedL p₁ p₂
  refine ⟨contDiff_singleParticle3DSystem 1 zero_lt_one,
    isRegularAt_singleParticle3DSystem 1 zero_lt_one, one_ne_zero, ?_, ?_⟩
  · rw [ex11_constrainedLagrangian 1 zero_lt_one 0 0 1 V p₁]; simp [printedL, p₁, V]
  · rw [ex11_constrainedLagrangian 1 zero_lt_one 1 0 0 V p₂]; simp [printedL, p₂, V]

/-- Genuine-carrier counterexample for a 3D particle under `q̇₂ = 1` (`a = 0, b = 0, c = 1`) and
potential `V(q₀, q₁) = (1/2) q₀²` along `q(s) = (sin s, 0, s)`, showing that omitting
`+ V(q₀, q₁)` fails conservation between `t = 0` (`1`) and `t = π / 2` (`1 / 2`). -/
theorem counterexample_ex11_energy_not_conserved :
    let sys := singleParticle3DSystem 1 zero_lt_one; let α := ex11Alpha 0 0 1
    let V₀ : ℝ → ℝ → ℝ := fun x₀ _ ↦ (1 / 2 : ℝ) * x₀ ^ 2
    let q : ℝ → Fin (2 + 1) → ℝ := fun s ↦ ![Real.sin s, 0, s]
    let printedI : PhaseTime (2 + 1) 2 → ℝ := fun p ↦
      (1 / 2 : ℝ) * 1 * ((p.1.2 0) ^ 2 + (p.1.2 1) ^ 2) -
        (1 / 2 : ℝ) * 1 * (0 * p.1.1 0 * p.1.2 1 + 0 * p.1.1 1 * p.1.2 0 + 1) *
          (0 * p.1.1 0 * p.1.2 1 + 0 * p.1.1 1 * p.1.2 0 - 1)
    ContDiff ℝ ⊤ sys.config ∧ (∀ pc, sys.IsRegularAt pc) ∧ ContDiff ℝ ⊤ q ∧
      SatisfiesConstraints α q Set.univ ∧
      (∀ t ∈ (Set.univ : Set ℝ), ∀ i : Fin 2,
        deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy sys) α) i
            (phasePoint q s)) t -
          phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.castAdd 1 i)
            (phasePoint q t) -
          (∑ ν : Fin 1, phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.natAdd 2 ν)
            (phasePoint q t) * phasePartialV (α ν) i (phasePoint q t)) -
          (∑ ν : Fin 1, coeffB α i ν (phasePoint q t) (indepAccel q t) *
            depMomentum (kineticEnergy sys) α ν (phasePoint q t)) =
        partialQ (fun pc : ConfigTime (2 + 1) ↦ -V₀ (pc.1 0) (pc.1 1))
            (Fin.castAdd 1 i) (q t, t) +
          ∑ ν : Fin 1, phasePartialV (α ν) i (phasePoint q t) *
            partialQ (fun pc : ConfigTime (2 + 1) ↦ -V₀ (pc.1 0) (pc.1 1))
              (Fin.natAdd 2 ν) (q t, t)) ∧
      ex11Energy 1 0 0 1 (fun x ↦ V₀ (x 0) (x 1)) (phasePoint q 0) =
        ex11Energy 1 0 0 1 (fun x ↦ V₀ (x 0) (x 1)) (phasePoint q (Real.pi / 2)) ∧
      printedI (phasePoint q 0) ≠ printedI (phasePoint q (Real.pi / 2)) := by
  intro sys α V₀ q printedI
  have hq_cd : ContDiff ℝ ⊤ q := contDiff_fin3 Real.contDiff_sin contDiff_const contDiff_id
  have hd0 (s : ℝ) : deriv (fun u ↦ q u 0) s = Real.cos s := (Real.hasDerivAt_sin s).deriv
  have hd1 (s : ℝ) : deriv (fun u ↦ q u 1) s = 0 := deriv_const s (0 : ℝ)
  have hd2 (s : ℝ) : deriv (fun u ↦ q u 2) s = 1 := (hasDerivAt_id' s).deriv
  have hcon : SatisfiesConstraints α q Set.univ := by
    rw [satisfiesConstraints_iff]; intro s _ ν; rw [Subsingleton.elim ν 0]
    simp [α, ex11Alpha_apply, hd2, na0]
  have hα_const (ν : Fin 1) : α ν = fun _ ↦ (1 : ℝ) := by ext x; simp [α, ex11Alpha_apply]
  have hvor (t : ℝ) (_ : t ∈ (Set.univ : Set ℝ)) : ∀ i : Fin 2,
      VoronecAt (kineticEnergy sys) α (fun pc ↦ -V₀ (pc.1 0) (pc.1 1)) q t i := by
    have hpV (r : Fin 2) : phasePartialV (α 0) r (phasePoint q t) = 0 := by
      rw [hα_const 0]; exact phasePartialV_const 1 r (phasePoint q t)
    have hpU (j : Fin 3) : partialQ (fun pc : ConfigTime 3 ↦ -V₀ (pc.1 0) (pc.1 1)) j (q t, t) =
        if j = 0 then -Real.sin t else 0 := by
      change partialQ (fun pc : ConfigTime 3 ↦ -((1 / 2 : ℝ) * (pc.1 0) ^ 2)) j (q t, t) = _
      rw [partialQ_neg, partialQ_const_mul (1 / 2 : ℝ) j (by fun_prop),
        partialQ_sq j (by fun_prop)]; fin_cases j <;> simp [q]
    exact voronec_sp3D_unit (fun pc : ConfigTime (2 + 1) ↦ -V₀ (pc.1 0) (pc.1 1))
      hcon Filter.univ_mem Real.contDiff_sin.contDiffAt contDiffAt_const contDiffAt_id
      (fun ν ↦ by rw [hα_const ν]; exact contDiffAt_const)
      (by have hdd0 : deriv (fun s ↦ deriv (fun u ↦ q u 0) s) t = -Real.sin t := by
            simp_rw [hd0]; exact (Real.hasDerivAt_cos t).deriv
          have hpV0 := hpV 0; have hpU0 := hpU 0; have hpU2 := hpU 2
          change deriv (fun s ↦ deriv (fun u ↦ q u 0) s) t + phasePartialV (α 0) 0 (phasePoint q t)
              * _ = partialQ (fun pc : ConfigTime 3 ↦ -V₀ (pc.1 0) (pc.1 1)) 0 (q t, t) +
            phasePartialV (α 0) 0 (phasePoint q t) *
              partialQ (fun pc : ConfigTime 3 ↦ -V₀ (pc.1 0) (pc.1 1)) 2 (q t, t)
          rw [hdd0, hpV0, hpU0, hpU2]; simp)
      (by have hpV1 := hpV 1; have hpU1 := hpU 1; have hpU2 := hpU 2
          change deriv (fun s : ℝ ↦ deriv (fun _ : ℝ ↦ (0 : ℝ)) s) t +
              phasePartialV (α 0) 1 (phasePoint q t) * _ =
            partialQ (fun pc : ConfigTime 3 ↦ -V₀ (pc.1 0) (pc.1 1)) 1 (q t, t) +
              phasePartialV (α 0) 1 (phasePoint q t) *
                partialQ (fun pc : ConfigTime 3 ↦ -V₀ (pc.1 0) (pc.1 1)) 2 (q t, t)
          rw [hpV1, hpU1, hpU2]; simp)
  have hcons := ex11_energy_conserved 1 zero_lt_one 0 0 1 (V₀ := V₀)
    isOpen_univ isPreconnected_univ hcon (fun _ _ ↦ hq_cd.contDiffAt.of_le le_top)
    (fun _ _ ↦ by
      change ContDiffAt ℝ 1 (fun xy : ℝ × ℝ ↦ (1 / 2 : ℝ) * xy.1 ^ 2) _; fun_prop)
    hvor (Set.mem_univ 0) (Set.mem_univ (Real.pi / 2))
  refine ⟨contDiff_singleParticle3DSystem 1 zero_lt_one,
    isRegularAt_singleParticle3DSystem 1 zero_lt_one, hq_cd, hcon, hvor, hcons, ?_⟩
  simp [printedI, hd0, hd1, ca0, ca1]

/-- Genuine-carrier counterexample for free motion (`V = 0`) under `q̇₂ = q₀ q̇₁ + 1` along
`q(s) = (s, log(s + √(1 + s²)), √(1 + s²) + s)` on `(-1/2, ∞)`, showing that the reversed sign on
`(a q₀ q̇₁ + b q₁ q̇₀ + c)(a q₀ q̇₁ + b q₁ q̇₀ - c)` fails conservation (`3/2 ≠ 1`). -/
theorem counterexample_ex11_free_sign :
    let sys := singleParticle3DSystem 1 zero_lt_one; let α := ex11Alpha 1 0 1
    let V₀ : ℝ → ℝ → ℝ := fun _ _ ↦ 0; let I : Set ℝ := Set.Ioi (-1 / 2 : ℝ)
    let q : ℝ → Fin (2 + 1) → ℝ :=
      fun s ↦ ![s, Real.log (s + Real.sqrt (1 + s ^ 2)), Real.sqrt (1 + s ^ 2) + s]
    let printedI : PhaseTime (2 + 1) 2 → ℝ := fun p ↦
      (1 / 2 : ℝ) * 1 * ((p.1.2 0) ^ 2 + (p.1.2 1) ^ 2) -
        (1 / 2 : ℝ) * 1 * (1 * p.1.1 0 * p.1.2 1 + 0 * p.1.1 1 * p.1.2 0 + 1) *
          (1 * p.1.1 0 * p.1.2 1 + 0 * p.1.1 1 * p.1.2 0 - 1)
    ContDiff ℝ ⊤ sys.config ∧ (∀ pc, sys.IsRegularAt pc) ∧ (0 : ℝ) ∈ I ∧ (1 : ℝ) ∈ I ∧
      (∀ t ∈ I, ContDiffAt ℝ ⊤ q t) ∧ SatisfiesConstraints α q I ∧
      (∀ t ∈ I, ∀ i : Fin 2,
        deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy sys) α) i
            (phasePoint q s)) t -
          phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.castAdd 1 i)
            (phasePoint q t) -
          (∑ ν : Fin 1, phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.natAdd 2 ν)
            (phasePoint q t) * phasePartialV (α ν) i (phasePoint q t)) -
          (∑ ν : Fin 1, coeffB α i ν (phasePoint q t) (indepAccel q t) *
            depMomentum (kineticEnergy sys) α ν (phasePoint q t)) =
        partialQ (fun pc : ConfigTime (2 + 1) ↦ -V₀ (pc.1 0) (pc.1 1))
            (Fin.castAdd 1 i) (q t, t) +
          ∑ ν : Fin 1, phasePartialV (α ν) i (phasePoint q t) *
            partialQ (fun pc : ConfigTime (2 + 1) ↦ -V₀ (pc.1 0) (pc.1 1))
              (Fin.natAdd 2 ν) (q t, t)) ∧
      ex11Energy 1 1 0 1 (fun x ↦ V₀ (x 0) (x 1)) (phasePoint q 0) =
        ex11Energy 1 1 0 1 (fun x ↦ V₀ (x 0) (x 1)) (phasePoint q 1) ∧
      printedI (phasePoint q 0) ≠ printedI (phasePoint q 1) := by
  intro sys α V₀ I q printedI
  have h0I : (0 : ℝ) ∈ I := by dsimp only [I]; norm_num
  have h1I : (1 : ℝ) ∈ I := by dsimp only [I]; norm_num
  have hsq_pos (s : ℝ) : 0 < 1 + s ^ 2 := by positivity
  have harg_pos (s) (hs : s ∈ I) : 0 < s + Real.sqrt (1 + s ^ 2) := by
    have hs' : -1 / 2 < s := hs
    have hge : (1 : ℝ) ≤ Real.sqrt (1 + s ^ 2) :=
      Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by nlinarith))
    linarith
  have hsqrt_cd (t : ℝ) : ContDiffAt ℝ ⊤ (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2)) t :=
    ((by fun_prop : ContDiffAt ℝ ⊤ (fun s : ℝ ↦ 1 + s ^ 2) t)).sqrt (hsq_pos t).ne'
  have hq_cd (t) (ht : t ∈ I) : ContDiffAt ℝ ⊤ q t := by
    refine contDiffAt_pi.mpr fun j ↦ ?_; fin_cases j
    · exact contDiffAt_id
    · exact ((contDiffAt_id : ContDiffAt ℝ ⊤ (fun s : ℝ ↦ s) t).add (hsqrt_cd t)).log
        (harg_pos t ht).ne'
    · exact (hsqrt_cd t).add (contDiffAt_id : ContDiffAt ℝ ⊤ (fun s : ℝ ↦ s) t)
  have hd_sqrt (s : ℝ) :
      HasDerivAt (fun u ↦ Real.sqrt (1 + u ^ 2)) (s / Real.sqrt (1 + s ^ 2)) s := by
    refine (((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id' s).pow 2)).sqrt
      (hsq_pos s).ne').congr_deriv ?_
    have hne : Real.sqrt (1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hsq_pos s)).ne'
    dsimp only [Pi.add_apply, Pi.pow_apply]; field_simp; ring
  have hd0 (s : ℝ) : deriv (fun u ↦ q u 0) s = 1 := (hasDerivAt_id' s).deriv
  have hd1 (s) (hs : s ∈ I) : deriv (fun u ↦ q u 1) s = 1 / Real.sqrt (1 + s ^ 2) := by
    have hne1 : Real.sqrt (1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hsq_pos s)).ne'
    have hne2 : s + Real.sqrt (1 + s ^ 2) ≠ 0 := (harg_pos s hs).ne'
    refine ((((hasDerivAt_id' s).add (hd_sqrt s)).log hne2).congr_deriv ?_).deriv
    dsimp only [Pi.add_apply]; field_simp; ring
  have hd2 (s : ℝ) : deriv (fun u ↦ q u 2) s = s / Real.sqrt (1 + s ^ 2) + 1 :=
    ((hd_sqrt s).add (hasDerivAt_id' s)).deriv
  have hcon : SatisfiesConstraints α q I := by
    rw [satisfiesConstraints_iff]; intro s hs ν; rw [Subsingleton.elim ν 0]
    simp only [α, ex11Alpha_apply, phasePoint_fst_fst, phasePoint_fst_snd, indepVel_apply,
      na0, ca1, hd1 s hs, hd2 s]; simp [q]; ring
  have hvor (t : ℝ) (ht : t ∈ I) : ∀ i : Fin 2,
      VoronecAt (kineticEnergy sys) α (fun pc ↦ -V₀ (pc.1 0) (pc.1 1)) q t i := by
    have hsqrt_ne : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hsq_pos t)).ne'
    have hsq_sqrt : (Real.sqrt (1 + t ^ 2)) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (hsq_pos t).le
    have hq1'' : deriv (fun s ↦ deriv (fun u ↦ q u 1) s) t =
        -t / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) := by
      have hev : (fun s ↦ deriv (fun u ↦ q u 1) s) =ᶠ[𝓝 t] fun s ↦ 1 / Real.sqrt (1 + s ^ 2) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ hd1 s hs
      rw [hev.deriv_eq]
      refine (((hasDerivAt_const t (1 : ℝ)).div (hd_sqrt t) hsqrt_ne).congr_deriv ?_).deriv
      field_simp; rw [hsq_sqrt]; ring
    have hq2'' : deriv (fun s ↦ deriv (fun u ↦ q u 2) s) t =
        1 / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) := by
      simp_rw [hd2]
      refine (((((hasDerivAt_id' t).div (hd_sqrt t) hsqrt_ne)).add
        (hasDerivAt_const t (1 : ℝ))).congr_deriv ?_).deriv
      field_simp; rw [hsq_sqrt]; ring
    have hpV (r : Fin 2) : phasePartialV (α 0) r (phasePoint q t) = if r = 0 then 0 else t := by
      rw [show α 0 = fun x : PhaseTime 3 2 ↦ x.1.1 0 * x.1.2 1 + 1 from by
          ext x; simp [α, ex11Alpha_apply],
        phasePartialV_add r (by fun_prop) (by fun_prop),
        phasePartialV_mul r (by fun_prop) (by fun_prop)]; fin_cases r <;> simp [q]
    have hpU0 (j : Fin 3) :
        partialQ (fun pc : ConfigTime 3 ↦ -V₀ (pc.1 0) (pc.1 1)) j (q t, t) = 0 := by
      dsimp only [V₀]; simp
    exact voronec_sp3D_unit (fun pc : ConfigTime (2 + 1) ↦ -V₀ (pc.1 0) (pc.1 1))
      hcon (isOpen_Ioi.mem_nhds ht) contDiffAt_id
      ((((contDiffAt_id : ContDiffAt ℝ ⊤ (fun s : ℝ ↦ s) t).add (hsqrt_cd t)).log
        (harg_pos t ht).ne' : ContDiffAt ℝ ⊤ (fun s ↦ Real.log (s + Real.sqrt (1 + s ^ 2))) t
        ).of_le le_top)
      (((hsqrt_cd t).add (contDiffAt_id : ContDiffAt ℝ ⊤ (fun s : ℝ ↦ s) t) :
        ContDiffAt ℝ ⊤ (fun s ↦ Real.sqrt (1 + s ^ 2) + s) t).of_le le_top)
      (fun ν ↦ by
        rw [show α ν = fun x : PhaseTime 3 2 ↦ x.1.1 0 * x.1.2 1 + 1 from by
          ext x; simp [α, ex11Alpha_apply]]; fun_prop)
      (by have hpV0 := hpV 0; have hpU_0 := hpU0 0; have hpU_2 := hpU0 2
          change deriv (fun s : ℝ ↦ deriv (fun u : ℝ ↦ u) s) t +
              phasePartialV (α 0) 0 (phasePoint q t) * deriv (fun s ↦ deriv (fun u ↦ q u 2) s) t =
            partialQ (fun pc : ConfigTime 3 ↦ -V₀ (pc.1 0) (pc.1 1)) 0 (q t, t) +
              phasePartialV (α 0) 0 (phasePoint q t) *
                partialQ (fun pc : ConfigTime 3 ↦ -V₀ (pc.1 0) (pc.1 1)) 2 (q t, t)
          rw [hpV0, hpU_0, hpU_2]; simp)
      (by have hpV1 := hpV 1; have hpU_1 := hpU0 1; have hpU_2 := hpU0 2
          change deriv (fun s ↦ deriv (fun u ↦ q u 1) s) t +
              phasePartialV (α 0) 1 (phasePoint q t) * deriv (fun s ↦ deriv (fun u ↦ q u 2) s) t =
            partialQ (fun pc : ConfigTime 3 ↦ -V₀ (pc.1 0) (pc.1 1)) 1 (q t, t) +
              phasePartialV (α 0) 1 (phasePoint q t) *
                partialQ (fun pc : ConfigTime 3 ↦ -V₀ (pc.1 0) (pc.1 1)) 2 (q t, t)
          rw [hq1'', hq2'', hpV1, hpU_1, hpU_2]; simp; field_simp; ring)
  have hcons := ex11_energy_conserved 1 zero_lt_one 1 0 1 (V₀ := V₀)
    isOpen_Ioi isPreconnected_Ioi hcon (fun t ht ↦ (hq_cd t ht).of_le le_top)
    (fun _ _ ↦ contDiffAt_const) hvor h0I h1I
  refine ⟨contDiff_singleParticle3DSystem 1 zero_lt_one,
    isRegularAt_singleParticle3DSystem 1 zero_lt_one, h0I, h1I, hq_cd, hcon, hvor, hcons, ?_⟩
  have hp0 : printedI (phasePoint q 0) = 3 / 2 := by
    simp only [printedI, phasePoint_fst_fst, phasePoint_fst_snd, indepVel_apply,
      ca0, ca1, hd0 0, hd1 0 h0I]; simp [q]; norm_num
  have hp1 : printedI (phasePoint q 1) = 1 := by
    have hsq2 : (1 / Real.sqrt (1 + 1 ^ 2)) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]; norm_num
    simp only [printedI, phasePoint_fst_fst, phasePoint_fst_snd, indepVel_apply,
      ca0, ca1, hd0 1, hd1 1 h1I]; dsimp only [q, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (1 / 2 : ℝ) * 1 * (1 ^ 2 + (1 / Real.sqrt (1 + 1 ^ 2)) ^ 2) -
          (1 / 2 : ℝ) * 1 * (1 * 1 * (1 / Real.sqrt (1 + 1 ^ 2)) + 0 * _ * 1 + 1) *
            (1 * 1 * (1 / Real.sqrt (1 + 1 ^ 2)) + 0 * _ * 1 - 1)
        = (1 / 2 : ℝ) * (1 + (1 / Real.sqrt (1 + 1 ^ 2)) ^ 2) -
            (1 / 2 : ℝ) * ((1 / Real.sqrt (1 + 1 ^ 2)) ^ 2 - 1) := by ring
      _ = 1 := by rw [hsq2]; norm_num
  rw [hp0, hp1]; norm_num

end

end Papers.arxiv_2107_04595
