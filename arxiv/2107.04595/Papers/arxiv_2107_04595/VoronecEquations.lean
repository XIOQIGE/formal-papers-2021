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
public import Papers.arxiv_2107_04595.NewtonianEquations
public import Papers.arxiv_2107_04595.EnergyBalance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Voronec Equations of Motion, Gibbs–Appell Energy, and Čaplygin Specializations

Euler–Lagrange momentum-projection identity, equivalence of the two expressions for `coeffB`,
nonlinear Voronec equations of motion and their equivalences with projected Newton–d'Alembert and
explicit second-order equations, end-to-end Newton–d'Alembert energy balance, Gibbs–Appell
acceleration energy, and linear Voronec and Čaplygin specializations (`arXiv:2107.04595v1`,
Sections 2.1–2.2 and 3, verified under standard Lean axioms).

## Main declarations

* Euler–Lagrange & Voronec equations: `trajMomentumRate_dot_partialQ_eq_eulerLagrange`,
  `coeffB_eq_deriv_sub`, `voronec_lhs_eq_dot_virtualBasis`, `projected_newton_iff_voronec`,
  `voronec_iff_vnl2`.
* End-to-end Newton–d'Alembert energy balance: `energy_balance_of_newton_dalembert`.
* Gibbs–Appell acceleration energy: `accelEnergy`, `fderiv_accelEnergy`,
  `partialAccel_accelEnergy_eq`.
* Linear Voronec & Čaplygin specializations: `voronecBeta`, `coeffB_linearConstraint_eq`,
  `voronec_linear_eq`, `voronec_linear_stationary_eq`, `chaplygin_nonlinear_eq`,
  `chaplygin_linear_eq`.

## Source correspondence & errata

* Sec. 2.1 Eqs. (10)–(13) (`\label{encin}`, `main.tex:396-440`), Sec. 2.1 Eq. (4) & Sec. 3 Prop.
  2 (`\label{ge}`, `main.tex:218-243, 706-816`), Sec. 2.2 Eqs. (14)–(20) (`\label{voronec}`,
  `main.tex:449-540`).
* Errata: In Eq. (`\label{voronec}`, `main.tex:459-465`), the displayed linear Voronec equation
  omits $\frac{\partial\alpha_{\nu,i}}{\partial t}$ from Eq. (`\label{blin}`, `main.tex:471`);
  `voronec_linear_eq` retains `partialT (a ν i)` and `voronec_linear_stationary_eq` specializes to
  `partialT (a ν i) (q t, t) = 0`. In Eq. (`\label{chapeq}`, `main.tex:509-510`), the underbrace
  prints $-\alpha_\nu$ instead of $-\frac{\partial\alpha_\nu}{\partial q_i}$ from `\label{b2}`,
  while the main sum above has the exact $-\frac{\partial\alpha_\nu}{\partial q_i}$ formalized in
  `chaplygin_nonlinear_eq`.
-/

namespace Papers.arxiv_2107_04595
public section
open scoped Topology ContDiff RealInnerProductSpace

/-! ### Euler–Lagrange identity, nonlinear Voronec equations, and equivalences -/

private lemma fullPhasePoint_differentiableAt {n : ℕ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) : DifferentiableAt ℝ (fullPhasePoint q) t := by
  rw [show fullPhasePoint q = fun s ↦ ((q s, fun j ↦ deriv (fun u ↦ q u j) s), s) from
    funext (fullPhasePoint_def q)]
  exact ((hq.differentiableAt (by simp)).prodMk
    (differentiableAt_pi.mpr (differentiableAt_coord_deriv hq))).prodMk differentiableAt_id
private lemma differentiableAt_kineticEnergy_fullPhasePoint {N n : ℕ}
    (sys : HolonomicSystem N n) {q : ℝ → Fin n → ℝ} {s : ℝ}
    (hc : ContDiffAt ℝ 2 sys.config (q s, s)) :
    DifferentiableAt ℝ (kineticEnergy sys) (fullPhasePoint q s) :=
  differentiableAt_kineticEnergy sys (p := fullPhasePoint q s)
    (by simpa only [fullPhasePoint_fst_fst, fullPhasePoint_snd] using hc)
private lemma hasDerivAt_euclidDot {N : ℕ} {U V : ℝ → ParticleSpace N} {U' V' : ParticleSpace N}
    {t : ℝ} (hU : HasDerivAt U U' t) (hV : HasDerivAt V V' t) :
    HasDerivAt (fun s ↦ euclidDot (U s) (V s)) (euclidDot U' (V t) + euclidDot (U t) V') t := by
  have hsum : HasDerivAt (fun s ↦ ∑ a : Fin N, inner ℝ (U s a) (V s a))
      (∑ a : Fin N, (inner ℝ (U' a) (V t a) + inner ℝ (U t a) (V' a))) t := by
    rw [show (fun s ↦ ∑ a : Fin N, inner ℝ (U s a) (V s a)) =
      ∑ a : Fin N, fun s ↦ inner ℝ (U s a) (V s a) by ext s; simp]
    refine HasDerivAt.sum fun a _ ↦ ?_
    have haU := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) a).hasFDerivAt.comp_hasDerivAt t hU
    have haV := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) a).hasFDerivAt.comp_hasDerivAt t hV
    exact (haU.inner ℝ haV).congr_deriv (by simp [add_comm])
  simpa only [euclidDot_def, Finset.sum_add_distrib] using hsum
private lemma configVel_differentiableAt {N n : ℕ} (sys : HolonomicSystem N n)
    {p : PhaseTime n n} (hc : ContDiffAt ℝ 2 sys.config (p.1.1, p.2)) :
    DifferentiableAt ℝ (configVel sys) p := by
  rw [show configVel sys = fun x ↦ (∑ j : Fin n, x.1.2 j • partialQ sys.config j (x.1.1, x.2)) +
      partialT sys.config (x.1.1, x.2) from funext (configVel_def sys)]
  have hproj : DifferentiableAt ℝ (fun x : PhaseTime n n ↦ (x.1.1, x.2)) p :=
    (differentiableAt_fst.fst).prodMk differentiableAt_snd
  exact (DifferentiableAt.fun_sum fun j _ ↦ (by fun_prop :
    DifferentiableAt ℝ (fun x : PhaseTime n n ↦ x.1.2 j) p).smul
      ((differentiableAt_partialQ j hc).comp p hproj)).add
    ((differentiableAt_partialT hc).comp p hproj)
private lemma fderiv_kineticEnergy_eq {N n : ℕ} (sys : HolonomicSystem N n)
    {p : PhaseTime n n} (hc : ContDiffAt ℝ 2 sys.config (p.1.1, p.2)) (d : PhaseTime n n) :
    fderiv ℝ (kineticEnergy sys) p d =
      euclidDot (linearMomentum sys p) (fderiv ℝ (configVel sys) p d) := by
  have hW := configVel_differentiableAt sys hc
  have hfn : kineticEnergy sys = fun x ↦ (1 / 2 : ℝ) * ∑ a : Fin N,
      sys.mass a * inner ℝ (configVel sys x a) (configVel sys x a) := by
    ext x; simp [kineticEnergy_def, linearMomentum_def, euclidDot_def, massWeight_apply,
      inner_smul_left, Finset.mul_sum]
  have hterm : ∀ a : Fin N, DifferentiableAt ℝ
      (fun x ↦ sys.mass a * inner ℝ (configVel sys x a) (configVel sys x a)) p := fun a ↦
    ((differentiableAt_pi.mp hW a).inner ℝ (differentiableAt_pi.mp hW a)).const_mul (sys.mass a)
  have hsum : HasFDerivAt (fun x ↦ ∑ a : Fin N,
      sys.mass a * inner ℝ (configVel sys x a) (configVel sys x a))
      (∑ a : Fin N, fderiv ℝ (fun x ↦ sys.mass a *
        inner ℝ (configVel sys x a) (configVel sys x a)) p) p := by
    convert HasFDerivAt.sum fun a _ ↦ (hterm a).hasFDerivAt using 1; ext x; simp
  have hf_proj : ∀ a : Fin N, fderiv ℝ (fun x ↦ configVel sys x a) p d =
      fderiv ℝ (configVel sys) p d a := fun a ↦
    congrFun (congrArg DFunLike.coe (((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) a).hasFDerivAt.comp p
        hW.hasFDerivAt).fderiv)) d
  rw [hfn, (hsum.const_mul (1 / 2 : ℝ)).fderiv, smul_apply, smul_eq_mul, sum_apply,
    Finset.mul_sum, linearMomentum_def, euclidDot_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have haW := differentiableAt_pi.mp hW a
  rw [(((haW.inner ℝ haW).hasFDerivAt.const_mul (sys.mass a)).fderiv), smul_apply, smul_eq_mul,
    fderiv_inner_apply (𝕜 := ℝ) haW haW d, hf_proj a, massWeight_apply, inner_smul_left,
    RCLike.conj_to_real, real_inner_comm (fderiv ℝ (configVel sys) p d a)]
  ring
private lemma phasePartialV_kineticEnergy_eq_dot {N n : ℕ} (sys : HolonomicSystem N n)
    {p : PhaseTime n n} (hc : ContDiffAt ℝ 2 sys.config (p.1.1, p.2)) (j : Fin n) :
    phasePartialV (kineticEnergy sys) j p =
      euclidDot (linearMomentum sys p) (partialQ sys.config j (p.1.1, p.2)) := by
  rw [phasePartialV_apply, fderiv_kineticEnergy_eq sys hc]
  have hproj : DifferentiableAt ℝ (fun x : PhaseTime n n ↦ (x.1.1, x.2)) p :=
    (differentiableAt_fst.fst).prodMk differentiableAt_snd
  have hq : ∀ l : Fin n, DifferentiableAt ℝ (fun x : PhaseTime n n ↦
      partialQ sys.config l (x.1.1, x.2)) p := fun l ↦ (differentiableAt_partialQ l hc).comp p hproj
  have ht : DifferentiableAt ℝ (fun x : PhaseTime n n ↦ partialT sys.config (x.1.1, x.2)) p :=
    (differentiableAt_partialT hc).comp p hproj
  have hv : ∀ l : Fin n, DifferentiableAt ℝ (fun x : PhaseTime n n ↦ x.1.2 l) p := fun _ ↦
    by fun_prop
  have hsum : DifferentiableAt ℝ (fun x : PhaseTime n n ↦
      ∑ l : Fin n, x.1.2 l • partialQ sys.config l (x.1.1, x.2)) p := by
    convert DifferentiableAt.fun_sum fun l _ ↦ (hv l).smul (hq l) using 1
  have hcv : fderiv ℝ (configVel sys) p ((0, Pi.single j 1), 0) =
      partialQ sys.config j (p.1.1, p.2) := by
    rw [← phasePartialV_apply, show configVel sys = fun x ↦ (∑ l : Fin n, x.1.2 l •
        partialQ sys.config l (x.1.1, x.2)) + partialT sys.config (x.1.1, x.2) from
      funext (configVel_def sys)]
    rw [phasePartialV_add j hsum ht, phasePartialV_comp_configTime, add_zero,
      phasePartialV_sum (F := fun l x ↦ x.1.2 l • partialQ sys.config l (x.1.1, x.2)) j
        (fun l _ ↦ (hv l).smul (hq l))]
    have hterm : ∀ l : Fin n, phasePartialV (fun x ↦ x.1.2 l •
        partialQ sys.config l (x.1.1, x.2)) j p =
        (if j = l then (1 : ℝ) else 0) • partialQ sys.config l (p.1.1, p.2) := fun l ↦ by
      have hl : HasFDerivAt (fun x ↦ x.1.2 l • partialQ sys.config l (x.1.1, x.2)) _ p :=
        (hv l).hasFDerivAt.smul (hq l).hasFDerivAt
      have hz := phasePartialV_comp_configTime (partialQ sys.config l) j p
      rw [phasePartialV_apply, hl.fderiv]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        ← phasePartialV_apply, phasePartialV_vel, hz, smul_zero, zero_add]
    simp [hterm]
  rw [hcv]
private lemma phasePartialQ_kineticEnergy_eq_dot {N n : ℕ} (sys : HolonomicSystem N n)
    {p : PhaseTime n n} (hc : ContDiffAt ℝ 2 sys.config (p.1.1, p.2)) (j : Fin n) :
    phasePartialQ (kineticEnergy sys) j p =
      euclidDot (linearMomentum sys p)
        ((∑ l : Fin n, p.1.2 l • partialQ (partialQ sys.config l) j (p.1.1, p.2)) +
          partialQ (partialT sys.config) j (p.1.1, p.2)) := by
  rw [phasePartialQ_apply, fderiv_kineticEnergy_eq sys hc]
  have hproj : DifferentiableAt ℝ (fun x : PhaseTime n n ↦ (x.1.1, x.2)) p :=
    (differentiableAt_fst.fst).prodMk differentiableAt_snd
  have hq : ∀ l : Fin n, DifferentiableAt ℝ (fun x : PhaseTime n n ↦
      partialQ sys.config l (x.1.1, x.2)) p := fun l ↦ (differentiableAt_partialQ l hc).comp p hproj
  have ht : DifferentiableAt ℝ (fun x : PhaseTime n n ↦ partialT sys.config (x.1.1, x.2)) p :=
    (differentiableAt_partialT hc).comp p hproj
  have hv : ∀ l : Fin n, DifferentiableAt ℝ (fun x : PhaseTime n n ↦ x.1.2 l) p := fun _ ↦
    by fun_prop
  have hsum : DifferentiableAt ℝ (fun x : PhaseTime n n ↦
      ∑ l : Fin n, x.1.2 l • partialQ sys.config l (x.1.1, x.2)) p := by
    convert DifferentiableAt.fun_sum fun l _ ↦ (hv l).smul (hq l) using 1
  have hcv : fderiv ℝ (configVel sys) p ((Pi.single j 1, 0), 0) =
      (∑ l : Fin n, p.1.2 l • partialQ (partialQ sys.config l) j (p.1.1, p.2)) +
        partialQ (partialT sys.config) j (p.1.1, p.2) := by
    rw [← phasePartialQ_apply, show configVel sys = fun x ↦ (∑ l : Fin n, x.1.2 l •
        partialQ sys.config l (x.1.1, x.2)) + partialT sys.config (x.1.1, x.2) from
      funext (configVel_def sys)]
    rw [phasePartialQ_add j hsum ht, phasePartialQ_comp_configTime,
      phasePartialQ_sum (F := fun l x ↦ x.1.2 l • partialQ sys.config l (x.1.1, x.2)) j
        (fun l _ ↦ (hv l).smul (hq l))]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl : HasFDerivAt (fun x ↦ x.1.2 l • partialQ sys.config l (x.1.1, x.2)) _ p :=
      (hv l).hasFDerivAt.smul (hq l).hasFDerivAt
    rw [phasePartialQ_apply, hl.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ← phasePartialQ_apply, phasePartialQ_vel, zero_smul, add_zero, phasePartialQ_comp_configTime]
  rw [hcv]
private lemma hasDerivAt_phasePartialV_kineticEnergy_fullPhasePoint {N n : ℕ}
    (sys : HolonomicSystem N n) {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (hsys : ContDiffAt ℝ 2 sys.config (q t, t)) (j : Fin n) :
    HasDerivAt (fun s ↦ phasePartialV (kineticEnergy sys) j (fullPhasePoint q s))
      (euclidDot (trajMomentumRate sys q t) (partialQ sys.config j (q t, t)) +
        phasePartialQ (kineticEnergy sys) j (fullPhasePoint q t)) t := by
  have hev : (fun s ↦ phasePartialV (kineticEnergy sys) j (fullPhasePoint q s)) =ᶠ[𝓝 t]
      fun s ↦ euclidDot (trajMomentum sys q s) (partialQ sys.config j (q s, s)) := by
    have hct : ContinuousAt (fun s ↦ (q s, s)) t :=
      (hq.differentiableAt (by simp)).continuousAt.prodMk continuousAt_id
    filter_upwards [hct.eventually (hsys.eventually (by simp))] with s hs
    simpa only [trajMomentum_def, fullPhasePoint_fst_fst, fullPhasePoint_snd] using
      phasePartialV_kineticEnergy_eq_dot sys (p := fullPhasePoint q s)
        (by simpa only [fullPhasePoint_fst_fst, fullPhasePoint_snd] using hs) j
  have hqd : DifferentiableAt ℝ q t := hq.differentiableAt (by simp)
  let mw : ParticleSpace N →L[ℝ] ParticleSpace N :=
    ContinuousLinearMap.pi fun a ↦ sys.mass a •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) a
  have hmom : DifferentiableAt ℝ (trajMomentum sys q) t := by
    rw [show trajMomentum sys q = fun s ↦ mw (configVel sys (fullPhasePoint q s)) from by
      ext s a c; simp [mw, trajMomentum_def, linearMomentum_def, massWeight_apply]]
    exact mw.differentiableAt.comp t ((configVel_differentiableAt sys (p := fullPhasePoint q t)
      (by simpa only [fullPhasePoint_fst_fst, fullPhasePoint_snd] using hsys)).comp t
      (fullPhasePoint_differentiableAt hq))
  have hdQ := hasDerivAt_comp_configTime_full (differentiableAt_partialQ j hsys) hqd
  refine ((hasDerivAt_euclidDot hmom.hasDerivAt hdQ).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [trajMomentumRate_def, trajMomentum_def, phasePartialQ_kineticEnergy_eq_dot sys
    (p := fullPhasePoint q t)
    (by simpa only [fullPhasePoint_fst_fst, fullPhasePoint_snd] using hsys) j]
  simp only [fullPhasePoint_fst_fst, fullPhasePoint_fst_snd, fullPhasePoint_snd]
  congr 2; congr 1
  · exact Finset.sum_congr rfl fun l _ ↦ by rw [partialQ_comm hsys l j]
  · exact (partialQ_partialT_comm hsys j).symm

/-- Euler–Lagrange momentum-projection identity `Q̇ · (∂X/∂q_j) = d/dt (∂T/∂q̇_j) - ∂T/∂q_j`. -/
theorem trajMomentumRate_dot_partialQ_eq_eulerLagrange {N n : ℕ} (sys : HolonomicSystem N n)
    {q : ℝ → Fin n → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t)
    (hsys : ContDiffAt ℝ 2 sys.config (q t, t)) (j : Fin n) :
    euclidDot (trajMomentumRate sys q t) (partialQ sys.config j (q t, t)) =
      deriv (fun s ↦ phasePartialV (kineticEnergy sys) j (fullPhasePoint q s)) t -
        phasePartialQ (kineticEnergy sys) j (fullPhasePoint q t) := by
  linarith [(hasDerivAt_phasePartialV_kineticEnergy_fullPhasePoint sys hq hsys j).deriv]
/-- Total-derivative representation of the Voronec coefficient `coeffB` along a `C^2` constrained
trajectory. -/
theorem coeffB_eq_deriv_sub {m k : ℕ} {α : Fin k → PhaseTime (m + k) m → ℝ}
    {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ} {ν : Fin k} (i : Fin m)
    (hcon : SatisfiesConstraints α q I) (ht : t ∈ I)
    (hq : ContDiffAt ℝ 2 q t) (hα : ContDiffAt ℝ 2 (α ν) (phasePoint q t)) :
    coeffB α i ν (phasePoint q t) (indepAccel q t) =
      deriv (fun s ↦ phasePartialV (α ν) i (phasePoint q s)) t -
        phasePartialQ (α ν) (Fin.castAdd k i) (phasePoint q t) -
        ∑ μ : Fin k, phasePartialV (α μ) i (phasePoint q t) *
          phasePartialQ (α ν) (Fin.natAdd m μ) (phasePoint q t) := by
  have hd := deriv_comp_phaseTime_real (differentiableAt_phasePartialV i hα)
    (hq.differentiableAt (by simp)) (differentiableAt_indepVel hq) hcon ht
  rw [hd, coeffB_def, phasePoint_fst_snd]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring

/-- Identity equating the left-hand side of the nonlinear Voronec equations with `Q̇ · X_i`. -/
theorem voronec_lhs_eq_dot_virtualBasis {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    {α : Fin k → PhaseTime (m + k) m → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints α q I) (hIt : I ∈ 𝓝 t) (hq : ContDiffAt ℝ 2 q t)
    (hsys : ContDiffAt ℝ 2 sys.config (q t, t))
    (hα : ∀ ν : Fin k, ContDiffAt ℝ 2 (α ν) (phasePoint q t)) (i : Fin m) :
    deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy sys) α) i (phasePoint q s)) t -
      phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.castAdd k i) (phasePoint q t) -
      (∑ ν : Fin k, phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.natAdd m ν)
        (phasePoint q t) * phasePartialV (α ν) i (phasePoint q t)) -
      (∑ ν : Fin k, coeffB α i ν (phasePoint q t) (indepAccel q t) *
        depMomentum (kineticEnergy sys) α ν (phasePoint q t)) =
    euclidDot (trajMomentumRate sys q t) (virtualBasis sys α i (phasePoint q t)) := by
  set T := kineticEnergy sys; set Tstar := restrictedKinetic T α; set p := phasePoint q t
  have ht : t ∈ I := mem_of_mem_nhds hIt
  have hct : ContinuousAt (fun s ↦ (q s, s)) t :=
    (hq.differentiableAt (by simp)).continuousAt.prodMk continuousAt_id
  have hα_ev : ∀ ν : Fin k, ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (α ν) (phasePoint q s) := fun ν ↦
    (continuousAt_phasePoint hq).eventually
      (((hα ν).eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp))
  have hT_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ T (fullPhasePoint q s) :=
    (hct.eventually (hsys.eventually (by simp))).mono fun _ hs ↦
      differentiableAt_kineticEnergy_fullPhasePoint sys hs
  have hev : (fun s ↦ phasePartialV Tstar i (phasePoint q s)) =ᶠ[𝓝 t] fun s ↦
      phasePartialV T (Fin.castAdd k i) (fullPhasePoint q s) +
        ∑ ν : Fin k, phasePartialV T (Fin.natAdd m ν) (fullPhasePoint q s) *
          phasePartialV (α ν) i (phasePoint q s) := by
    filter_upwards [hIt, hT_ev, Filter.eventually_all.mpr hα_ev] with s hs hTs hαs
    have hfp_s := fullPhasePoint_eq_of_satisfiesConstraints hcon hs
    have hTs' : DifferentiableAt ℝ T (((phasePoint q s).1.1,
        liftVel (phasePoint q s).1.2 (fun ν ↦ α ν (phasePoint q s))), (phasePoint q s).2) := by
      simpa only [phasePoint_fst_fst, phasePoint_fst_snd, phasePoint_snd, ← hfp_s] using hTs
    rw [show Tstar = restrictToConstraints T α from restrictedKinetic_def T α,
      phasePartialV_restrictToConstraints hTs' hαs i]
    simp only [phasePoint_fst_fst, phasePoint_fst_snd, phasePoint_snd, ← hfp_s]
  have hd_full : ∀ j : Fin (m + k), HasDerivAt (fun s ↦ phasePartialV T j (fullPhasePoint q s))
      (deriv (fun s ↦ phasePartialV T j (fullPhasePoint q s)) t) t := fun j ↦ by
    have h := hasDerivAt_phasePartialV_kineticEnergy_fullPhasePoint sys hq hsys j; exact h.deriv ▸ h
  have hd_αv : ∀ ν : Fin k, HasDerivAt (fun s ↦ phasePartialV (α ν) i (phasePoint q s))
      (deriv (fun s ↦ phasePartialV (α ν) i (phasePoint q s)) t) t := fun ν ↦ by
    have h := ((differentiableAt_phasePartialV i (hα ν)).comp t
      (differentiableAt_phasePoint hq)).hasDerivAt
    exact h.deriv ▸ h
  have hd_sum : HasDerivAt (fun s ↦ ∑ ν : Fin k,
        phasePartialV T (Fin.natAdd m ν) (fullPhasePoint q s) *
          phasePartialV (α ν) i (phasePoint q s))
      (∑ ν : Fin k, (deriv (fun s ↦ phasePartialV T (Fin.natAdd m ν) (fullPhasePoint q s)) t *
          phasePartialV (α ν) i p +
        phasePartialV T (Fin.natAdd m ν) (fullPhasePoint q t) *
          deriv (fun s ↦ phasePartialV (α ν) i (phasePoint q s)) t)) t := by
    rw [show (fun s ↦ ∑ ν : Fin k, phasePartialV T (Fin.natAdd m ν) (fullPhasePoint q s) *
        phasePartialV (α ν) i (phasePoint q s)) =
      ∑ ν : Fin k, fun s ↦ phasePartialV T (Fin.natAdd m ν) (fullPhasePoint q s) *
        phasePartialV (α ν) i (phasePoint q s) by ext s; simp]
    exact HasDerivAt.sum fun ν _ ↦ (hd_full (Fin.natAdd m ν)).mul (hd_αv ν)
  have hderiv : deriv (fun s ↦ phasePartialV Tstar i (phasePoint q s)) t =
      deriv (fun s ↦ phasePartialV T (Fin.castAdd k i) (fullPhasePoint q s)) t +
        ∑ ν : Fin k, (deriv (fun s ↦ phasePartialV T (Fin.natAdd m ν) (fullPhasePoint q s)) t *
            phasePartialV (α ν) i p +
          phasePartialV T (Fin.natAdd m ν) (fullPhasePoint q t) *
            deriv (fun s ↦ phasePartialV (α ν) i (phasePoint q s)) t) := by
    rw [hev.deriv_eq]; exact ((hd_full (Fin.castAdd k i)).add hd_sum).deriv
  have hfp_t := fullPhasePoint_eq_of_satisfiesConstraints hcon ht
  have hTt : DifferentiableAt ℝ T ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2) := by
    simpa only [p, phasePoint_fst_fst, phasePoint_fst_snd, phasePoint_snd, ← hfp_t] using
      differentiableAt_kineticEnergy_fullPhasePoint sys hsys
  have hαt : ∀ ν : Fin k, DifferentiableAt ℝ (α ν) p := fun ν ↦ (hα ν).differentiableAt (by simp)
  have hq_exp : ∀ j : Fin (m + k), phasePartialQ Tstar j p =
      phasePartialQ T j (fullPhasePoint q t) +
        ∑ ν : Fin k, phasePartialV T (Fin.natAdd m ν) (fullPhasePoint q t) *
          phasePartialQ (α ν) j p := fun j ↦ by
    rw [show Tstar = restrictToConstraints T α from restrictedKinetic_def T α,
      phasePartialQ_restrictToConstraints hTt hαt j]
    simp only [p, phasePoint_fst_fst, phasePoint_fst_snd, phasePoint_snd, ← hfp_t]
  have hdep : ∀ ν : Fin k, depMomentum T α ν p =
      phasePartialV T (Fin.natAdd m ν) (fullPhasePoint q t) := fun ν ↦ by
    rw [depMomentum_def]
    simp only [p, phasePoint_fst_fst, phasePoint_fst_snd, phasePoint_snd, ← hfp_t]
  have hB := fun ν ↦ coeffB_eq_deriv_sub i hcon ht hq (hα ν)
  have hel := fun j ↦ trajMomentumRate_dot_partialQ_eq_eulerLagrange sys hq hsys j
  rw [virtualBasis_def, euclidDot_add_right, euclidDot_sum_right, hderiv, hq_exp (Fin.castAdd k i)]
  simp_rw [hq_exp, hdep, euclidDot_smul_right]
  dsimp only [p]; simp only [phasePoint_fst_fst, phasePoint_snd]; simp_rw [hel, hB]
  have hswap : (∑ ν : Fin k, (∑ μ : Fin k, phasePartialV T (Fin.natAdd m μ) (fullPhasePoint q t) *
        phasePartialQ (α μ) (Fin.natAdd m ν) (phasePoint q t)) *
        phasePartialV (α ν) i (phasePoint q t)) =
      ∑ ν : Fin k, (∑ μ : Fin k, phasePartialV (α μ) i (phasePoint q t) *
        phasePartialQ (α ν) (Fin.natAdd m μ) (phasePoint q t)) *
        phasePartialV T (Fin.natAdd m ν) (fullPhasePoint q t) := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcomm : ∀ (f g : Fin k → ℝ), (∑ x, f x * g x) = ∑ x, g x * f x :=
    fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  dsimp only [T] at hswap ⊢
  simp only [add_mul, sub_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith [hswap,
    hcomm (fun x ↦ phasePartialV (α x) i (phasePoint q t)) fun x ↦
      deriv (fun s ↦ phasePartialV (kineticEnergy sys) (Fin.natAdd m x) (fullPhasePoint q s)) t,
    hcomm (fun x ↦ phasePartialV (α x) i (phasePoint q t)) fun x ↦
      phasePartialQ (kineticEnergy sys) (Fin.natAdd m x) (fullPhasePoint q t),
    hcomm (fun x ↦ deriv (fun s ↦ phasePartialV (α x) i (phasePoint q s)) t) fun x ↦
      phasePartialV (kineticEnergy sys) (Fin.natAdd m x) (fullPhasePoint q t),
    hcomm (fun x ↦ phasePartialQ (α x) (Fin.castAdd k i) (phasePoint q t)) fun x ↦
      phasePartialV (kineticEnergy sys) (Fin.natAdd m x) (fullPhasePoint q t)]
/-- Equivalence between projected Newton–d'Alembert equations and nonlinear Voronec equations. -/
theorem projected_newton_iff_voronec {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    {α : Fin k → PhaseTime (m + k) m → ℝ} {q : ℝ → Fin (m + k) → ℝ}
    (F_act : ℝ → ParticleSpace N) {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints α q I) (hIt : I ∈ 𝓝 t) (hq : ContDiffAt ℝ 2 q t)
    (hsys : ContDiffAt ℝ 2 sys.config (q t, t))
    (hα : ∀ ν : Fin k, ContDiffAt ℝ 2 (α ν) (phasePoint q t)) :
    (∀ i : Fin m, euclidDot (trajMomentumRate sys q t - F_act t)
        (virtualBasis sys α i (phasePoint q t)) = 0) ↔
      ∀ i : Fin m,
        deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy sys) α) i
            (phasePoint q s)) t -
          phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.castAdd k i)
            (phasePoint q t) -
          (∑ ν : Fin k, phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.natAdd m ν)
            (phasePoint q t) * phasePartialV (α ν) i (phasePoint q t)) -
          (∑ ν : Fin k, coeffB α i ν (phasePoint q t) (indepAccel q t) *
            depMomentum (kineticEnergy sys) α ν (phasePoint q t)) =
        genForce sys (F_act t) (Fin.castAdd k i) (q t, t) +
          ∑ ν : Fin k, phasePartialV (α ν) i (phasePoint q t) *
            genForce sys (F_act t) (Fin.natAdd m ν) (q t, t) := by
  refine forall_congr' fun i ↦ ?_
  rw [euclidDot_sub_left, sub_eq_zero, ← voronec_lhs_eq_dot_virtualBasis sys hcon hIt hq hsys hα i,
    euclidDot_virtualBasis_eq_genForce]
  simp only [phasePoint_fst_fst, phasePoint_snd]
/-- Equivalence between nonlinear Voronec equations and explicit second-order equations of motion
in terms of `coeffC`, `coeffD`, `coeffE`, and `coeffG`. -/
theorem voronec_iff_vnl2 {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    {α : Fin k → PhaseTime (m + k) m → ℝ} {q : ℝ → Fin (m + k) → ℝ}
    (F_act : ℝ → ParticleSpace N) {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints α q I) (hIt : I ∈ 𝓝 t) (hq : ContDiffAt ℝ 2 q t)
    (hsys : ContDiffAt ℝ 2 sys.config (q t, t))
    (hα : ∀ ν : Fin k, ContDiffAt ℝ 2 (α ν) (phasePoint q t)) :
    (∀ i : Fin m,
      deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy sys) α) i (phasePoint q s)) t -
        phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.castAdd k i) (phasePoint q t) -
        (∑ ν : Fin k, phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.natAdd m ν)
          (phasePoint q t) * phasePartialV (α ν) i (phasePoint q t)) -
        (∑ ν : Fin k, coeffB α i ν (phasePoint q t) (indepAccel q t) *
          depMomentum (kineticEnergy sys) α ν (phasePoint q t)) =
      genForce sys (F_act t) (Fin.castAdd k i) (q t, t) +
        ∑ ν : Fin k, phasePartialV (α ν) i (phasePoint q t) *
          genForce sys (F_act t) (Fin.natAdd m ν) (q t, t)) ↔
      ∀ i : Fin m, (∑ r : Fin m, (coeffC sys α (phasePoint q t) i r * indepAccel q t r +
          (∑ s : Fin m, coeffD sys α i r s (phasePoint q t) * indepVel q t r * indepVel q t s) +
          coeffE sys α i r (phasePoint q t) * indepVel q t r)) + coeffG sys α i (phasePoint q t) =
        genForce sys (F_act t) (Fin.castAdd k i) (q t, t) +
          ∑ ν : Fin k, phasePartialV (α ν) i (phasePoint q t) *
            genForce sys (F_act t) (Fin.natAdd m ν) (q t, t) :=
  (projected_newton_iff_voronec sys F_act hcon hIt hq hsys hα).symm.trans
    (projected_newton_iff_vnl2 sys F_act hcon hIt hq hsys
      fun ν ↦ (hα ν).of_le (by norm_num))
/-- End-to-end mechanical energy balance directly from the Newton–d'Alembert principle
`(Q̇ - F_act - R) · X̂̇(w) = 0` under ideal constraint force `R` and ambient potential `U_amb`. -/
theorem energy_balance_of_newton_dalembert {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    {α : Fin k → PhaseTime (m + k) m → ℝ} {U_amb : ParticleSpace N × ℝ → ℝ}
    {F_act R : ℝ → ParticleSpace N} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints α q I) (hIt : I ∈ 𝓝 t)
    (hq : ContDiffAt ℝ 2 q t) (hsys : ContDiffAt ℝ 3 sys.config (q t, t))
    (hα : ∀ ν : Fin k, ContDiffAt ℝ 2 (α ν) (phasePoint q t))
    (hU : ContDiffAt ℝ 1 U_amb (sys.config (q t, t), t))
    (hgrad : ∀ W : ParticleSpace N,
      euclidDot (F_act t) W = fderiv ℝ U_amb (sys.config (q t, t), t) (W, 0))
    (hIdeal : IsIdealConstraintForce sys α (phasePoint q t) (R t))
    (hnda : ∀ w : Fin m → ℝ,
      euclidDot (trajMomentumRate sys q t - F_act t - R t)
        (virtualDisp sys α (phasePoint q t) w) = 0) :
    deriv (fun s ↦ systemEnergy (constrainedLagrangian (kineticEnergy sys) α
        (restrictedPotential sys U_amb)) (phasePoint q s)) t -
        (∑ ν : Fin k, (barAlpha α ν (phasePoint q t) - α ν (phasePoint q t)) *
          phasePartialQ (constrainedLagrangian (kineticEnergy sys) α
            (restrictedPotential sys U_amb)) (Fin.natAdd m ν) (phasePoint q t)) -
        (∑ ν : Fin k, barB α ν (phasePoint q t) (indepAccel q t) *
          depMomentum (kineticEnergy sys) α ν (phasePoint q t)) =
      -phasePartialT (constrainedLagrangian (kineticEnergy sys) α
        (restrictedPotential sys U_amb)) (phasePoint q t) := by
  have hproj := (newton_dalembert_iff_projected sys α q F_act R t hIdeal).mp hnda
  have hvor := (projected_newton_iff_voronec sys F_act hcon hIt hq
    (hsys.of_le (by norm_num)) hα).mp hproj
  exact energy_balance_voronec_system sys hcon (mem_of_mem_nhds hIt) hq hsys hα hU hgrad hvor

/-! ### Gibbs–Appell acceleration energy, linear Voronec, and Čaplygin equations -/

/-- Gibbs–Appell acceleration energy `S = (1/2) Ẍ^{(M)} · Ẍ` as a function of `accel`. -/
noncomputable def accelEnergy {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (p : PhaseTime (m + k) m) (accel : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * euclidDot (massWeight sys.mass (spatialAccel sys α p accel))
    (spatialAccel sys α p accel)
/-- Definitional formula for `accelEnergy`. -/
theorem accelEnergy_def {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (p : PhaseTime (m + k) m) (accel : Fin m → ℝ) :
    accelEnergy sys α p accel =
      (1 / 2 : ℝ) * euclidDot (massWeight sys.mass (spatialAccel sys α p accel))
        (spatialAccel sys α p accel) := by rfl
/-- Partial derivative of `accelEnergy` with respect to `accel i`: `∂S/∂q̈_i = Ẍ^{(M)} · X_i`. -/
theorem fderiv_accelEnergy {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    (α : Fin k → PhaseTime (m + k) m → ℝ) (p : PhaseTime (m + k) m)
    (accel : Fin m → ℝ) (i : Fin m) :
    fderiv ℝ (accelEnergy sys α p) accel (Pi.single i 1) =
      euclidDot (massWeight sys.mass (spatialAccel sys α p accel)) (virtualBasis sys α i p) := by
  let L : (Fin m → ℝ) →L[ℝ] ParticleSpace N :=
    ∑ r : Fin m, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) r).smulRight
      (virtualBasis sys α r p)
  have hL : ∀ w : Fin m → ℝ, L w = virtualDisp sys α p w := fun w ↦ by simp [L, virtualDisp_def]
  have hA : spatialAccel sys α p = fun w ↦ L w + spatialAccel sys α p 0 := funext fun w ↦ by
    have h0 : virtualDisp sys α p (0 : Fin m → ℝ) = 0 := by simp [virtualDisp_def]
    simp only [spatialAccel_def, h0, zero_add, hL]; abel
  have hAd : HasFDerivAt (spatialAccel sys α p) L accel := hA ▸ L.hasFDerivAt.add_const _
  have ha : ∀ a : Fin N, HasFDerivAt (fun u ↦ spatialAccel sys α p u a)
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) a).comp L) accel := fun a ↦
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) a).hasFDerivAt.comp accel hAd
  have hfn : accelEnergy sys α p = fun u ↦ (1 / 2 : ℝ) * ∑ a : Fin N,
      sys.mass a * inner ℝ (spatialAccel sys α p u a) (spatialAccel sys α p u a) := by
    ext u; simp [accelEnergy_def, euclidDot_def, massWeight_apply, inner_smul_left, Finset.mul_sum]
  have hterm : ∀ a : Fin N, DifferentiableAt ℝ
      (fun u ↦ sys.mass a * inner ℝ (spatialAccel sys α p u a) (spatialAccel sys α p u a)) accel :=
    fun a ↦ ((ha a).differentiableAt.inner ℝ (ha a).differentiableAt).const_mul (sys.mass a)
  have hsum : HasFDerivAt (fun u ↦ ∑ a : Fin N,
      sys.mass a * inner ℝ (spatialAccel sys α p u a) (spatialAccel sys α p u a))
      (∑ a : Fin N, fderiv ℝ (fun u ↦ sys.mass a *
        inner ℝ (spatialAccel sys α p u a) (spatialAccel sys α p u a)) accel) accel := by
    convert HasFDerivAt.sum fun a _ ↦ (hterm a).hasFDerivAt using 1; ext u; simp
  rw [hfn, (hsum.const_mul (1 / 2 : ℝ)).fderiv, smul_apply, smul_eq_mul, sum_apply,
    Finset.mul_sum, euclidDot_def]
  have hvi : L (Pi.single i 1) = virtualBasis sys α i p := by
    rw [hL]; simp [virtualDisp_def, Pi.single_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have had := (ha a).differentiableAt
  rw [(((had.inner ℝ had).hasFDerivAt.const_mul (sys.mass a)).fderiv), smul_apply, smul_eq_mul,
    fderiv_inner_apply (𝕜 := ℝ) had had, (ha a).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, hvi, massWeight_apply, inner_smul_left, RCLike.conj_to_real,
    real_inner_comm (virtualBasis sys α i p a)]
  ring
/-- Gibbs–Appell identity along a `C^2` constrained trajectory: `∂S/∂q̈_i = Q̇ · X_i`. -/
theorem partialAccel_accelEnergy_eq {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    {α : Fin k → PhaseTime (m + k) m → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints α q I) (hIt : I ∈ 𝓝 t) (hq : ContDiffAt ℝ 2 q t)
    (hsys : ContDiffAt ℝ 2 sys.config (q t, t))
    (hα : ∀ ν : Fin k, ContDiffAt ℝ 1 (α ν) (phasePoint q t)) (i : Fin m) :
    fderiv ℝ (accelEnergy sys α (phasePoint q t)) (indepAccel q t) (Pi.single i 1) =
      euclidDot (trajMomentumRate sys q t) (virtualBasis sys α i (phasePoint q t)) := by
  rw [fderiv_accelEnergy, ← trajAccel_eq_spatialAccel sys hcon hIt hq hsys hα,
    ← trajMomentumRate_eq_massWeight_trajAccel]

/-- Skew-symmetric linear Voronec coefficient `β_{ir}^ν` associated with linear nonholonomic
constraints `a`. -/
noncomputable def voronecBeta {m k : ℕ} (a : Fin k → Fin m → ConfigTime (m + k) → ℝ)
    (i r : Fin m) (ν : Fin k) (pc : ConfigTime (m + k)) : ℝ :=
  partialQ (a ν i) (Fin.castAdd k r) pc - partialQ (a ν r) (Fin.castAdd k i) pc +
    ∑ μ : Fin k, (partialQ (a ν i) (Fin.natAdd m μ) pc * a μ r pc -
      partialQ (a ν r) (Fin.natAdd m μ) pc * a μ i pc)
/-- Definitional formula for `voronecBeta`. -/
theorem voronecBeta_def {m k : ℕ} (a : Fin k → Fin m → ConfigTime (m + k) → ℝ)
    (i r : Fin m) (ν : Fin k) (pc : ConfigTime (m + k)) :
    voronecBeta a i r ν pc =
      partialQ (a ν i) (Fin.castAdd k r) pc - partialQ (a ν r) (Fin.castAdd k i) pc +
        ∑ μ : Fin k, (partialQ (a ν i) (Fin.natAdd m μ) pc * a μ r pc -
          partialQ (a ν r) (Fin.natAdd m μ) pc * a μ i pc) := by rfl
private lemma phasePartialV_linearConstraint_at {m k : ℕ}
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {ν : Fin k} {p : PhaseTime (m + k) m}
    (ha : ∀ j : Fin m, DifferentiableAt ℝ (a ν j) (p.1.1, p.2)) (i : Fin m) :
    phasePartialV (linearConstraint a ν) i p = a ν i (p.1.1, p.2) := by
  have hproj : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ (x.1.1, x.2)) p :=
    (differentiableAt_fst.fst).prodMk differentiableAt_snd
  have ha' : ∀ j : Fin m, DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦
      a ν j (x.1.1, x.2)) p := fun j ↦ (ha j).comp p hproj
  have hv : ∀ j : Fin m, DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ x.1.2 j) p :=
    fun _ ↦ by fun_prop
  rw [linearConstraint_def, phasePartialV_sum (F := fun j x ↦ a ν j (x.1.1, x.2) * x.1.2 j) i
    (fun j _ ↦ (ha' j).mul (hv j))]
  have hterm : ∀ j : Fin m, phasePartialV (fun x ↦ a ν j (x.1.1, x.2) * x.1.2 j) i p =
      a ν j (p.1.1, p.2) * (if i = j then 1 else 0) := fun j ↦ by
    rw [phasePartialV_mul i (ha' j) (hv j), phasePartialV_comp_configTime, phasePartialV_vel,
      zero_mul, zero_add]
  simp [hterm]
private lemma phasePartialQ_linearConstraint_at {m k : ℕ}
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {ν : Fin k} {p : PhaseTime (m + k) m}
    (ha : ∀ j : Fin m, DifferentiableAt ℝ (a ν j) (p.1.1, p.2)) (l : Fin (m + k)) :
    phasePartialQ (linearConstraint a ν) l p =
      ∑ r : Fin m, partialQ (a ν r) l (p.1.1, p.2) * p.1.2 r := by
  have hproj : DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ (x.1.1, x.2)) p :=
    (differentiableAt_fst.fst).prodMk differentiableAt_snd
  have ha' : ∀ j : Fin m, DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦
      a ν j (x.1.1, x.2)) p := fun j ↦ (ha j).comp p hproj
  have hv : ∀ j : Fin m, DifferentiableAt ℝ (fun x : PhaseTime (m + k) m ↦ x.1.2 j) p :=
    fun _ ↦ by fun_prop
  rw [linearConstraint_def, phasePartialQ_sum (F := fun j x ↦ a ν j (x.1.1, x.2) * x.1.2 j) l
    (fun j _ ↦ (ha' j).mul (hv j))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [phasePartialQ_mul l (ha' r) (hv r), phasePartialQ_comp_configTime, phasePartialQ_vel,
    mul_zero, add_zero]
private lemma contDiffAt_linearConstraint {m k : ℕ} {a : Fin k → Fin m → ConfigTime (m + k) → ℝ}
    {r : ℕ∞ω} {p : PhaseTime (m + k) m}
    (ha : ∀ ν : Fin k, ∀ j : Fin m, ContDiffAt ℝ r (a ν j) (p.1.1, p.2)) (ν : Fin k) :
    ContDiffAt ℝ r (linearConstraint a ν) p := by
  rw [linearConstraint_def]
  have hproj : ContDiffAt ℝ r (fun x : PhaseTime (m + k) m ↦ (x.1.1, x.2)) p :=
    (contDiffAt_fst.fst).prodMk contDiffAt_snd
  exact ContDiffAt.sum fun j _ ↦ ((ha ν j).comp p hproj).mul (by fun_prop)

/-- Reduction of `coeffB` for linear nonholonomic constraints `linearConstraint a`. -/
theorem coeffB_linearConstraint_eq {m k : ℕ} (a : Fin k → Fin m → ConfigTime (m + k) → ℝ)
    {p : PhaseTime (m + k) m}
    (ha : ∀ ν : Fin k, ∀ j : Fin m, ContDiffAt ℝ 1 (a ν j) (p.1.1, p.2))
    (i : Fin m) (ν : Fin k) (accel : Fin m → ℝ) :
    coeffB (linearConstraint a) i ν p accel =
      (∑ r : Fin m, voronecBeta a i r ν (p.1.1, p.2) * p.1.2 r) +
        partialT (a ν i) (p.1.1, p.2) := by
  have hproj : ContinuousAt (fun x : PhaseTime (m + k) m ↦ (x.1.1, x.2)) p :=
    continuousAt_fst.fst.prodMk continuousAt_snd
  have hev_a : ∀ j : Fin m, ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ (a ν j) (x.1.1, x.2) := fun j ↦
    hproj.eventually (((ha ν j).eventually (by simp)).mono fun _ h ↦ h.differentiableAt one_ne_zero)
  have hev : phasePartialV (linearConstraint a ν) i =ᶠ[𝓝 p] fun x ↦ a ν i (x.1.1, x.2) := by
    filter_upwards [Filter.eventually_all.mpr hev_a] with x hx
    exact phasePartialV_linearConstraint_at hx i
  have hq : ∀ l : Fin (m + k), phasePartialQ (phasePartialV (linearConstraint a ν) i) l p =
      partialQ (a ν i) l (p.1.1, p.2) := fun l ↦ by
    rw [phasePartialQ_apply, hev.fderiv_eq, ← phasePartialQ_apply, phasePartialQ_comp_configTime]
  have hv : ∀ r : Fin m, phasePartialV (phasePartialV (linearConstraint a ν) i) r p = 0 :=
    fun r ↦ by
      rw [phasePartialV_apply, hev.fderiv_eq, ← phasePartialV_apply, phasePartialV_comp_configTime]
  have ht : phasePartialT (phasePartialV (linearConstraint a ν) i) p =
      partialT (a ν i) (p.1.1, p.2) := by
    rw [phasePartialT_apply, hev.fderiv_eq, ← phasePartialT_apply, phasePartialT_comp_configTime]
  have hd : ∀ μ j, DifferentiableAt ℝ (a μ j) (p.1.1, p.2) := fun μ j ↦
    (ha μ j).differentiableAt one_ne_zero
  rw [coeffB_def]
  simp only [hq, hv, ht, mul_zero, add_zero, phasePartialV_linearConstraint_at (fun j ↦ hd _ j),
    phasePartialQ_linearConstraint_at (fun j ↦ hd _ j)]
  simp only [linearConstraint_apply, voronecBeta_def, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  have hs1 : (∑ μ : Fin k, ∑ r : Fin m, a μ r (p.1.1, p.2) * p.1.2 r *
        partialQ (a ν i) (Fin.natAdd m μ) (p.1.1, p.2)) =
      ∑ r : Fin m, ∑ μ : Fin k, partialQ (a ν i) (Fin.natAdd m μ) (p.1.1, p.2) *
        a μ r (p.1.1, p.2) * p.1.2 r :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hs2 : (∑ μ : Fin k, ∑ r : Fin m, a μ i (p.1.1, p.2) *
        (partialQ (a ν r) (Fin.natAdd m μ) (p.1.1, p.2) * p.1.2 r)) =
      ∑ r : Fin m, ∑ μ : Fin k, partialQ (a ν r) (Fin.natAdd m μ) (p.1.1, p.2) *
        a μ i (p.1.1, p.2) * p.1.2 r :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hs0 : (∑ r : Fin m, p.1.2 r * partialQ (a ν i) (Fin.castAdd k r) (p.1.1, p.2)) =
      ∑ r : Fin m, partialQ (a ν i) (Fin.castAdd k r) (p.1.1, p.2) * p.1.2 r :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  linarith [hs0, hs1, hs2]
/-- Linear Voronec equations of motion for rheonomic linear nonholonomic constraints `a`. -/
theorem voronec_linear_eq {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {q : ℝ → Fin (m + k) → ℝ}
    (F_act : ℝ → ParticleSpace N) {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints (linearConstraint a) q I) (hIt : I ∈ 𝓝 t)
    (hq : ContDiffAt ℝ 2 q t) (hsys : ContDiffAt ℝ 2 sys.config (q t, t))
    (ha : ∀ ν : Fin k, ∀ j : Fin m, ContDiffAt ℝ 2 (a ν j) (q t, t)) :
    (∀ i : Fin m, euclidDot (trajMomentumRate sys q t - F_act t)
        (virtualBasis sys (linearConstraint a) i (phasePoint q t)) = 0) ↔
      ∀ i : Fin m,
        deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy sys) (linearConstraint a))
            i (phasePoint q s)) t -
          phasePartialQ (restrictedKinetic (kineticEnergy sys) (linearConstraint a))
            (Fin.castAdd k i) (phasePoint q t) -
          (∑ ν : Fin k, a ν i (q t, t) *
            phasePartialQ (restrictedKinetic (kineticEnergy sys) (linearConstraint a))
              (Fin.natAdd m ν) (phasePoint q t)) -
          (∑ ν : Fin k, ((∑ r : Fin m, voronecBeta a i r ν (q t, t) * indepVel q t r) +
              partialT (a ν i) (q t, t)) *
            depMomentum (kineticEnergy sys) (linearConstraint a) ν (phasePoint q t)) =
        genForce sys (F_act t) (Fin.castAdd k i) (q t, t) +
          ∑ ν : Fin k, a ν i (q t, t) * genForce sys (F_act t) (Fin.natAdd m ν) (q t, t) := by
  have hα : ∀ ν : Fin k, ContDiffAt ℝ 2 (linearConstraint a ν) (phasePoint q t) := fun ν ↦
    contDiffAt_linearConstraint (by simpa only [phasePoint_fst_fst, phasePoint_snd] using ha) ν
  have ha1 : ∀ ν : Fin k, ∀ j : Fin m, ContDiffAt ℝ 1 (a ν j)
      ((phasePoint q t).1.1, (phasePoint q t).2) := fun ν j ↦
    by simpa only [phasePoint_fst_fst, phasePoint_snd] using (ha ν j).of_le (by norm_num)
  have hpv : ∀ ν : Fin k, ∀ i : Fin m,
      phasePartialV (linearConstraint a ν) i (phasePoint q t) = a ν i (q t, t) := fun ν i ↦ by
    simpa only [phasePoint_fst_fst, phasePoint_snd] using
      phasePartialV_linearConstraint_at (a := a) (ν := ν) (p := phasePoint q t)
        (fun j ↦ by simpa only [phasePoint_fst_fst, phasePoint_snd] using
          (ha ν j).differentiableAt (by simp)) i
  have hB : ∀ i : Fin m, ∀ ν : Fin k,
      coeffB (linearConstraint a) i ν (phasePoint q t) (indepAccel q t) =
        (∑ r : Fin m, voronecBeta a i r ν (q t, t) * indepVel q t r) +
          partialT (a ν i) (q t, t) := fun i ν ↦ by
    simpa only [phasePoint_fst_fst, phasePoint_fst_snd, phasePoint_snd] using
      coeffB_linearConstraint_eq a ha1 i ν (indepAccel q t)
  rw [projected_newton_iff_voronec sys F_act hcon hIt hq hsys hα]
  exact forall_congr' fun i ↦ by simp only [hpv, hB, mul_comm (phasePartialQ _ _ _)]
/-- Stationary linear Voronec equations of motion when `partialT (a ν i) (q t, t) = 0`. -/
theorem voronec_linear_stationary_eq {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {q : ℝ → Fin (m + k) → ℝ}
    (F_act : ℝ → ParticleSpace N) {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints (linearConstraint a) q I) (hIt : I ∈ 𝓝 t)
    (hq : ContDiffAt ℝ 2 q t) (hsys : ContDiffAt ℝ 2 sys.config (q t, t))
    (ha : ∀ ν : Fin k, ∀ j : Fin m, ContDiffAt ℝ 2 (a ν j) (q t, t))
    (hat : ∀ ν : Fin k, ∀ i : Fin m, partialT (a ν i) (q t, t) = 0) :
    (∀ i : Fin m, euclidDot (trajMomentumRate sys q t - F_act t)
        (virtualBasis sys (linearConstraint a) i (phasePoint q t)) = 0) ↔
      ∀ i : Fin m,
        deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy sys) (linearConstraint a))
            i (phasePoint q s)) t -
          phasePartialQ (restrictedKinetic (kineticEnergy sys) (linearConstraint a))
            (Fin.castAdd k i) (phasePoint q t) -
          (∑ ν : Fin k, a ν i (q t, t) *
            phasePartialQ (restrictedKinetic (kineticEnergy sys) (linearConstraint a))
              (Fin.natAdd m ν) (phasePoint q t)) -
          (∑ ν : Fin k, ∑ r : Fin m, voronecBeta a i r ν (q t, t) * indepVel q t r *
            depMomentum (kineticEnergy sys) (linearConstraint a) ν (phasePoint q t)) =
        genForce sys (F_act t) (Fin.castAdd k i) (q t, t) +
          ∑ ν : Fin k, a ν i (q t, t) * genForce sys (F_act t) (Fin.natAdd m ν) (q t, t) := by
  rw [voronec_linear_eq sys F_act hcon hIt hq hsys ha]
  exact forall_congr' fun i ↦ by simp only [hat, add_zero, Finset.sum_mul]
/-- Nonlinear Čaplygin equations of motion when `kineticEnergy sys` at `fullPhasePoint q t` and
each constraint `α ν` near `phasePoint q t` have vanishing partial derivatives in all dependent
coordinates `q_{m+μ}`. -/
theorem chaplygin_nonlinear_eq {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    {α : Fin k → PhaseTime (m + k) m → ℝ} {q : ℝ → Fin (m + k) → ℝ}
    (F_act : ℝ → ParticleSpace N) {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints α q I) (hIt : I ∈ 𝓝 t) (hq : ContDiffAt ℝ 2 q t)
    (hsys : ContDiffAt ℝ 2 sys.config (q t, t))
    (hα : ∀ ν : Fin k, ContDiffAt ℝ 2 (α ν) (phasePoint q t))
    (hTq : ∀ μ : Fin k,
      phasePartialQ (kineticEnergy sys) (Fin.natAdd m μ) (fullPhasePoint q t) = 0)
    (hαq : ∀ ν μ : Fin k, ∀ᶠ x in 𝓝 (phasePoint q t),
      phasePartialQ (α ν) (Fin.natAdd m μ) x = 0) :
    (∀ i : Fin m, euclidDot (trajMomentumRate sys q t - F_act t)
        (virtualBasis sys α i (phasePoint q t)) = 0) ↔
      ∀ i : Fin m,
        deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy sys) α) i
            (phasePoint q s)) t -
          phasePartialQ (restrictedKinetic (kineticEnergy sys) α)
            (Fin.castAdd k i) (phasePoint q t) -
          (∑ ν : Fin k, ((∑ r : Fin m,
              (indepVel q t r * phasePartialQ (phasePartialV (α ν) i) (Fin.castAdd k r)
                  (phasePoint q t) +
                indepAccel q t r * phasePartialV (phasePartialV (α ν) i) r (phasePoint q t))) -
            phasePartialQ (α ν) (Fin.castAdd k i) (phasePoint q t) +
            phasePartialT (phasePartialV (α ν) i) (phasePoint q t)) *
            depMomentum (kineticEnergy sys) α ν (phasePoint q t)) =
        genForce sys (F_act t) (Fin.castAdd k i) (q t, t) +
          ∑ ν : Fin k, phasePartialV (α ν) i (phasePoint q t) *
            genForce sys (F_act t) (Fin.natAdd m ν) (q t, t) := by
  set p := phasePoint q t
  have ht : t ∈ I := mem_of_mem_nhds hIt
  have hfp := fullPhasePoint_eq_of_satisfiesConstraints hcon ht
  have hTt : DifferentiableAt ℝ (kineticEnergy sys) ((p.1.1, liftVel p.1.2 (fun ν ↦ α ν p)), p.2) :=
    by simpa only [p, phasePoint_fst_fst, phasePoint_fst_snd, phasePoint_snd, ← hfp] using
      differentiableAt_kineticEnergy_fullPhasePoint sys hsys
  have hαt : ∀ ν : Fin k, DifferentiableAt ℝ (α ν) p := fun ν ↦ (hα ν).differentiableAt (by simp)
  have hαq0 : ∀ ν μ : Fin k, phasePartialQ (α ν) (Fin.natAdd m μ) p = 0 := fun ν μ ↦
    (hαq ν μ).self_of_nhds
  have hTqstar : ∀ ν : Fin k,
      phasePartialQ (restrictedKinetic (kineticEnergy sys) α) (Fin.natAdd m ν) p = 0 := fun ν ↦ by
    rw [restrictedKinetic_def, phasePartialQ_restrictToConstraints hTt hαt (Fin.natAdd m ν)]
    have h1 : phasePartialQ (kineticEnergy sys) (Fin.natAdd m ν)
        ((p.1.1, liftVel p.1.2 (fun μ ↦ α μ p)), p.2) = 0 := by
      simpa only [p, phasePoint_fst_fst, phasePoint_fst_snd, phasePoint_snd, ← hfp] using hTq ν
    simp only [h1, hαq0, mul_zero, Finset.sum_const_zero, add_zero]
  have hαvq : ∀ i : Fin m, ∀ ν μ : Fin k,
      phasePartialQ (phasePartialV (α ν) i) (Fin.natAdd m μ) p = 0 := fun i ν μ ↦ by
    have hev : phasePartialQ (α ν) (Fin.natAdd m μ) =ᶠ[𝓝 p] 0 := hαq ν μ
    rw [← phasePartialV_phasePartialQ_comm (hα ν) i (Fin.natAdd m μ),
      phasePartialV_apply, hev.fderiv_eq]; simp
  have hB : ∀ i : Fin m, ∀ ν : Fin k, coeffB α i ν p (indepAccel q t) =
      (∑ r : Fin m, (indepVel q t r * phasePartialQ (phasePartialV (α ν) i) (Fin.castAdd k r) p +
          indepAccel q t r * phasePartialV (phasePartialV (α ν) i) r p)) -
        phasePartialQ (α ν) (Fin.castAdd k i) p +
        phasePartialT (phasePartialV (α ν) i) p := fun i ν ↦ by
    rw [coeffB_def, phasePoint_fst_snd]; simp [hαq0, hαvq]
  rw [projected_newton_iff_voronec sys F_act hcon hIt hq hsys hα]
  exact forall_congr' fun i ↦ by
    simp only [p, hTqstar, zero_mul, Finset.sum_const_zero, sub_zero, hB]
/-- Linear stationary Čaplygin equations of motion. -/
theorem chaplygin_linear_eq {N m k : ℕ} (sys : HolonomicSystem N (m + k))
    {a : Fin k → Fin m → ConfigTime (m + k) → ℝ} {q : ℝ → Fin (m + k) → ℝ}
    (F_act : ℝ → ParticleSpace N) {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints (linearConstraint a) q I) (hIt : I ∈ 𝓝 t)
    (hq : ContDiffAt ℝ 2 q t) (hsys : ContDiffAt ℝ 2 sys.config (q t, t))
    (ha : ∀ ν : Fin k, ∀ j : Fin m, ContDiffAt ℝ 2 (a ν j) (q t, t))
    (hTq : ∀ μ : Fin k,
      phasePartialQ (kineticEnergy sys) (Fin.natAdd m μ) (fullPhasePoint q t) = 0)
    (haq : ∀ ν μ : Fin k, ∀ j : Fin m, partialQ (a ν j) (Fin.natAdd m μ) (q t, t) = 0)
    (hat : ∀ ν : Fin k, ∀ j : Fin m, partialT (a ν j) (q t, t) = 0) :
    (∀ i : Fin m, euclidDot (trajMomentumRate sys q t - F_act t)
        (virtualBasis sys (linearConstraint a) i (phasePoint q t)) = 0) ↔
      ∀ i : Fin m,
        deriv (fun s ↦ phasePartialV (restrictedKinetic (kineticEnergy sys) (linearConstraint a))
            i (phasePoint q s)) t -
          phasePartialQ (restrictedKinetic (kineticEnergy sys) (linearConstraint a))
            (Fin.castAdd k i) (phasePoint q t) -
          (∑ ν : Fin k, ∑ r : Fin m,
            (partialQ (a ν i) (Fin.castAdd k r) (q t, t) -
              partialQ (a ν r) (Fin.castAdd k i) (q t, t)) * indepVel q t r *
            depMomentum (kineticEnergy sys) (linearConstraint a) ν (phasePoint q t)) =
        genForce sys (F_act t) (Fin.castAdd k i) (q t, t) +
          ∑ ν : Fin k, a ν i (q t, t) * genForce sys (F_act t) (Fin.natAdd m ν) (q t, t) := by
  set p := phasePoint q t
  have ht : t ∈ I := mem_of_mem_nhds hIt
  have hfp := fullPhasePoint_eq_of_satisfiesConstraints hcon ht
  have hTt : DifferentiableAt ℝ (kineticEnergy sys)
      ((p.1.1, liftVel p.1.2 (fun ν ↦ linearConstraint a ν p)), p.2) := by
    simpa only [p, phasePoint_fst_fst, phasePoint_fst_snd, phasePoint_snd, ← hfp] using
      differentiableAt_kineticEnergy_fullPhasePoint sys hsys
  have hαt : ∀ ν : Fin k, DifferentiableAt ℝ (linearConstraint a ν) p := fun ν ↦
    (contDiffAt_linearConstraint
      (by simpa only [p, phasePoint_fst_fst, phasePoint_snd] using ha) ν).differentiableAt
      (by simp)
  have hαq0 : ∀ ν μ : Fin k, phasePartialQ (linearConstraint a ν) (Fin.natAdd m μ) p = 0 :=
    fun ν μ ↦ by
      rw [phasePartialQ_linearConstraint_at
        (by simpa only [p, phasePoint_fst_fst, phasePoint_snd] using
          fun j ↦ (ha ν j).differentiableAt (by simp)) (Fin.natAdd m μ)]
      simp [p, phasePoint_fst_fst, phasePoint_snd, haq ν μ]
  have hTqstar : ∀ ν : Fin k,
      phasePartialQ (restrictedKinetic (kineticEnergy sys) (linearConstraint a))
        (Fin.natAdd m ν) p = 0 := fun ν ↦ by
    rw [restrictedKinetic_def, phasePartialQ_restrictToConstraints hTt hαt (Fin.natAdd m ν)]
    have h1 : phasePartialQ (kineticEnergy sys) (Fin.natAdd m ν)
        ((p.1.1, liftVel p.1.2 (fun μ ↦ linearConstraint a μ p)), p.2) = 0 := by
      simpa only [p, phasePoint_fst_fst, phasePoint_fst_snd, phasePoint_snd, ← hfp] using hTq ν
    simp only [h1, hαq0, mul_zero, Finset.sum_const_zero, add_zero]
  rw [voronec_linear_stationary_eq sys F_act hcon hIt hq hsys ha hat]
  refine forall_congr' fun i ↦ ?_
  have hβ : ∀ ν : Fin k, ∀ r : Fin m, voronecBeta a i r ν (q t, t) =
      partialQ (a ν i) (Fin.castAdd k r) (q t, t) -
        partialQ (a ν r) (Fin.castAdd k i) (q t, t) := fun ν r ↦ by
    simp [voronecBeta_def, haq]
  simp only [p, hTqstar, mul_zero, Finset.sum_const_zero, sub_zero, hβ]

end
end Papers.arxiv_2107_04595
