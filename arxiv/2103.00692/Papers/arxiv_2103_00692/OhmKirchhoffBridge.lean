module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Ranjan Jha, Anamika Dubey,
   "Network-Level Optimization for Unbalanced Power Distribution System: Approximation and
   Relaxation", arXiv:2103.00692v1, https://arxiv.org/abs/2103.00692v1. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00692.BranchFlow

/-!
# Exact Bridge from Three-Phase Ohm–Kirchhoff Flows to Per-Phase BFM

Formalizes the analytical derivation connecting exact three-phase complex Ohm–Kirchhoff circuit
equations (`IsOhmKirchhoffFlow`) under 120-degree bus voltage phase separation and radial phase
support to the reduced per-phase linear-quadratic Branch Flow Model (`(5)`–`(9)`) and NLP
feasibility (`IsNLPFeasible`) in Section II-B of Rahul Ranjan Jha and Anamika Dubey,
*Network-Level Optimization for Unbalanced Power Distribution System: Approximation and Relaxation*
(`arXiv:2103.00692v1`, 2021-02-28).

## Main declarations

- `Papers.arxiv_2103_00692.isNLPFeasible_of_ohmKirchhoff_phaseShift`.

## Source correspondence

Anchored to `main.tex`:
- Section II-B (Equations `(5)`–`(9)`, lines 188–240):
  `isNLPFeasible_of_ohmKirchhoff_phaseShift`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `Papers/arxiv_2103_00692/WitnessesAndErrata.lean`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2103_00692

section OhmKirchhoffBridge

private lemma normSq_sub_eq_add_sub_two_mul_re (a b : ℂ) :
    Complex.normSq (a - b) = Complex.normSq a - 2 * (a * star b).re + Complex.normSq b := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma normSq_sum_eq_diag_add_offdiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℂ) :
    Complex.normSq (∑ q : ι, f q) =
      ∑ q : ι, Complex.normSq (f q) +
        ∑ q₁ : ι, ∑ q₂ : ι, if q₁ = q₂ then 0 else (f q₁ * star (f q₂)).re := by
  have hre : Complex.normSq (∑ q : ι, f q) = ((∑ q₁ : ι, f q₁) * star (∑ q₂ : ι, f q₂)).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [hre, star_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum]
  calc
    ∑ q₁ : ι, ∑ q₂ : ι, (f q₁ * star (f q₂)).re
        = ∑ q₁ : ι, ((f q₁ * star (f q₁)).re +
            ∑ q₂ : ι, if q₁ = q₂ then 0 else (f q₁ * star (f q₂)).re) := by
          refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
          rw [← Finset.add_sum_erase Finset.univ
            (fun q₂ ↦ if q₁ = q₂ then 0 else (f q₁ * star (f q₂)).re) (Finset.mem_univ q₁)]
          simp only [↓reduceIte, zero_add]
          have heq : (f q₁ * star (f q₁)).re +
              ∑ q₂ ∈ Finset.univ.erase q₁,
                (if q₁ = q₂ then 0 else (f q₁ * star (f q₂)).re) =
              (f q₁ * star (f q₁)).re +
                ∑ q₂ ∈ Finset.univ.erase q₁, (f q₁ * star (f q₂)).re := by
            congr 1
            refine Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
            simp [(Finset.mem_erase.mp hq₂).1.symm]
          rw [heq, Finset.add_sum_erase Finset.univ (fun q₂ ↦ (f q₁ * star (f q₂)).re)
            (Finset.mem_univ q₁)]
    _ = ∑ q : ι, Complex.normSq (f q) +
          ∑ q₁ : ι, ∑ q₂ : ι, if q₁ = q₂ then 0 else (f q₁ * star (f q₂)).re := by
        rw [Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- **Exact bridge from three-phase Ohm–Kirchhoff circuit flows to Section II-B**:
under 120-degree bus phase separation, radial phase support, and `currentAngleDiff = δ_p - δ_q`,
the induced vector `x : DistOPFVec net` satisfies `(5)`–`(7)` and `(8)`–`(9)` identically, and
`IsNLPFeasible net x` whenever operational bounds `(13)`–`(16)` hold. -/
theorem isNLPFeasible_of_ohmKirchhoff_phaseShift {V : Type*} [Finite V]
    {net : RadialDistNetwork V} {Vbus : V → Fin 3 → ℂ} {Ibranch : Branch net → Fin 3 → ℂ}
    {sL sDG : V → Fin 3 → ℂ} {vMag θ : V → ℝ} {iMag δ : Branch net → Fin 3 → ℝ}
    (hflow : IsOhmKirchhoffFlow net Vbus Ibranch sL sDG)
    (hV : ∀ (e : Branch net) p, p ∈ net.phases e.child →
      Vbus e.parent p =
        (vMag e.parent : ℂ) *
          Complex.exp (((θ e.parent + nominalPhaseAngle p : ℝ) : ℂ) * Complex.I))
    (hI : ∀ (e : Branch net) p, p ∈ net.phases e.child →
      Ibranch e p = (iMag e p : ℂ) * Complex.exp (((δ e p : ℝ) : ℂ) * Complex.I))
    (hI_zero : ∀ (e : Branch net) q, q ∉ net.phases e.child → Ibranch e q = 0)
    (hδ : ∀ (e : Branch net) p q, p ∈ net.phases e.child → q ∈ net.phases e.child →
      net.currentAngleDiff e.parent e.child p q = δ e p - δ e q)
    (hloadP : ∀ (e : Branch net) p, p ∈ net.phases e.child →
      (sL e.child p).re = cvrLoadP net e.child p (Complex.normSq (Vbus e.child p)))
    (hloadQ : ∀ (e : Branch net) p, p ∈ net.phases e.child →
      (sL e.child p).im = cvrLoadQ net e.child p (Complex.normSq (Vbus e.child p)))
    (hpDG : ∀ (e : Branch net) p, p ∈ net.phases e.child →
      (sDG e.child p).re = net.pDG e.child p) :
    let x : DistOPFVec net := WithLp.toLp 2 fun idx ↦ match idx with
      | .qDG j p _ => (sDG j p).im
      | .v j p _ => Complex.normSq (Vbus j p)
      | .P e p _ => (Vbus e.parent p * star (Ibranch e p)).re
      | .Q e p _ => (Vbus e.parent p * star (Ibranch e p)).im
      | .lDiag e p _ => iMag e p ^ 2
      | .lCross e p q _ _ _ => iMag e p * iMag e q
    IsLinearPowerFlowFeasible net x ∧
      (∀ (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child),
        branchPowerGap net e p hp x = 0) ∧
      (∀ (e : Branch net) (p q : Fin 3) (hp : p ∈ net.phases e.child)
        (hq : q ∈ net.phases e.child), branchCrossGap net e p q hp hq x = 0) ∧
      (IsOperationalFeasible net x → IsNLPFeasible net x) := by
  intro x
  classical
  have hx_v : ∀ i p (hp : p ∈ net.phases i), vProj i p hp x = Complex.normSq (Vbus i p) :=
    fun _ _ _ ↦ rfl
  have hx_qDG : ∀ i p (hp : p ∈ net.phases i), qDGProj i p hp x = (sDG i p).im :=
    fun _ _ _ ↦ rfl
  have hx_P : ∀ e p (hp : p ∈ net.phases e.child),
      PProj e p hp x = (Vbus e.parent p * star (Ibranch e p)).re := fun _ _ _ ↦ rfl
  have hx_Q : ∀ e p (hp : p ∈ net.phases e.child),
      QProj e p hp x = (Vbus e.parent p * star (Ibranch e p)).im := fun _ _ _ ↦ rfl
  have hx_lDiag : ∀ e p (hp : p ∈ net.phases e.child),
      lDiagProj e p hp x = iMag e p ^ 2 := fun _ _ _ ↦ rfl
  have hx_lCross : ∀ e p q (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child),
      lCrossProj e p q hp hq x = iMag e p * iMag e q := by
    intro e p q hp hq
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · simp [lCrossProj_apply_lt e hpq hp hq, x]
    · simp [lCrossProj_self, x, sq]
    · rw [lCrossProj_symm, lCrossProj_apply_lt e hqp hq hp]
      simp [x, mul_comm]
  have hnormSq_V : ∀ (e : Branch net) p (hp : p ∈ net.phases e.child),
      Complex.normSq (Vbus e.parent p) = vMag e.parent ^ 2 := by
    intro e p hp
    rw [hV e p hp, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
  have hS_shift : ∀ (e : Branch net) p q (hp : p ∈ net.phases e.child)
      (hq : q ∈ net.phases e.child),
      Vbus e.parent p * star (Ibranch e q) =
        phaseShiftFactor p q * (Vbus e.parent q * star (Ibranch e q)) := by
    intro e p q hp hq
    rw [hV e p hp, hV e q hq, phaseShiftFactor_def]
    have hexp : Complex.exp (((θ e.parent + nominalPhaseAngle p : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((nominalPhaseAngle p - nominalPhaseAngle q : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((θ e.parent + nominalPhaseAngle q : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  have hflow_re_im : ∀ (e : Branch net) p q (hp : p ∈ net.phases e.child)
      (hq : q ∈ net.phases e.child),
      flowReCLM e p q hq x = (Vbus e.parent p * star (Ibranch e q)).re ∧
        flowImCLM e p q hq x = (Vbus e.parent p * star (Ibranch e q)).im := by
    intro e p q hp hq
    have hmk : (⟨PProj e q hq x, QProj e q hq x⟩ : ℂ) = Vbus e.parent q * star (Ibranch e q) :=
      Complex.ext (hx_P e q hq) (hx_Q e q hq)
    have hbpf : branchPowerFlow e p q hq x = Vbus e.parent p * star (Ibranch e q) := by
      rw [branchPowerFlow_def, hmk, hS_shift e p q hp hq]
    obtain ⟨hr, hi⟩ := branchPowerFlow_re_im e p q hq x
    exact ⟨hr.symm.trans (congrArg Complex.re hbpf), hi.symm.trans (congrArg Complex.im hbpf)⟩
  have hohm_phase : ∀ (e : Branch net) (p : Fin 3),
      Vbus e.child p =
        Vbus e.parent p - ∑ q : Fin 3, net.impedance e.parent e.child p q * Ibranch e q := by
    intro e p
    have h1 := congrFun (hflow.1 e) p
    have hsub : Vbus e.child p = Vbus e.parent p -
        ((net.impedance e.parent e.child).mulVec (Ibranch e)) p :=
      eq_sub_of_add_eq' ((eq_add_of_sub_eq h1).symm)
    simpa [Matrix.mulVec, dotProduct] using hsub
  have hlpf : IsLinearPowerFlowFeasible net x := by
    refine ⟨fun e p hp ↦ ?_, fun e p hp ↦ ?_, fun e p hp ↦ ?_⟩
    · have hk := congrArg Complex.re (hflow.2 e p)
      have hrecv : Vbus e.child p * star (Ibranch e p) =
          Vbus e.parent p * star (Ibranch e p) -
            ∑ q : Fin 3,
              net.impedance e.parent e.child p q * (Ibranch e q * star (Ibranch e p)) := by
        rw [hohm_phase e p, sub_mul, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun q _ ↦ by ring
      have hsum_z : (∑ q : Fin 3,
          (net.impedance e.parent e.child p q * (Ibranch e q * star (Ibranch e p))).re) =
          ∑ hq : {q : Fin 3 // q ∈ net.phases e.child},
            lCrossProj e p hq.1 hp hq.2 x *
              ((net.impedance e.parent e.child p hq.1).re *
                  Real.cos (net.currentAngleDiff e.parent e.child p hq.1) +
                (net.impedance e.parent e.child p hq.1).im *
                  Real.sin (net.currentAngleDiff e.parent e.child p hq.1)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun q : Fin 3 ↦ q ∈ net.phases e.child)]
        have hzero_out : ∑ q ∈ Finset.univ.filter (fun q : Fin 3 ↦ q ∉ net.phases e.child),
            (net.impedance e.parent e.child p q * (Ibranch e q * star (Ibranch e p))).re = 0 :=
          Finset.sum_eq_zero fun q hq ↦ by simp [hI_zero e q (Finset.mem_filter.mp hq).2]
        rw [hzero_out, add_zero]
        refine Finset.sum_bij (fun q hq ↦ ⟨q, (Finset.mem_filter.mp hq).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun ⟨q, hq⟩ _ ↦ ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩)
          fun q hq ↦ ?_
        have hq' : q ∈ net.phases e.child := (Finset.mem_filter.mp hq).2
        rw [hx_lCross e p q hp hq', hδ e p q hp hq', hI e p hp, hI e q hq']
        exact (polar_diag_impedance_current (net.impedance e.parent e.child p q).re
          (net.impedance e.parent e.child p q).im (iMag e p) (iMag e q) (δ e p) (δ e q)).1
      have hsum_out :
          (∑ e' ∈ outBranches net e.child, (Vbus e.child p * star (Ibranch e' p)).re) =
            ∑ he' : {e' : Branch net // e' ∈ outBranches net e.child ∧ p ∈ net.phases e'.child},
              PProj he'.1 p he'.2.2 x := by
        rw [← Finset.sum_filter_add_sum_filter_not (outBranches net e.child)
          (fun e' : Branch net ↦ p ∈ net.phases e'.child)]
        have hzero_out : ∑ e' ∈ (outBranches net e.child).filter
            (fun e' : Branch net ↦ p ∉ net.phases e'.child),
            (Vbus e.child p * star (Ibranch e' p)).re = 0 :=
          Finset.sum_eq_zero fun e' he' ↦ by simp [hI_zero e' p (Finset.mem_filter.mp he').2]
        rw [hzero_out, add_zero]
        refine Finset.sum_bij (fun e' he' ↦ ⟨e', Finset.mem_filter.mp he'⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun ⟨e', he'⟩ _ ↦ ⟨e', Finset.mem_filter.mpr he', rfl⟩)
          fun e' he' ↦ ?_
        have hp' : p ∈ net.phases e'.child := (Finset.mem_filter.mp he').2
        have hep : e'.parent = e.child := mem_outBranches_iff.mp (Finset.mem_filter.mp he').1
        rw [hx_P e' p hp', hep]
      simp only [Complex.add_re, Complex.sub_re, hrecv, Complex.re_sum, hsum_z, hloadP e p hp,
        hpDG e p hp, ← hx_v e.child p hp, ← hx_P e p hp] at hk
      have hSout : ∀ (i :
          Fintype {e' : Branch net // e' ∈ outBranches net e.child ∧ p ∈ net.phases e'.child}),
          @Finset.sum _ ℝ _ (@Finset.univ _ i) (fun he' ↦ PProj he'.1 p he'.2.2 x) =
            (∑ e' ∈ outBranches net e.child, (Vbus e.child p * star (Ibranch e' p)).re) := by
        intro i
        rw [hsum_out]
        congr 2
        exact Subsingleton.elim i _
      rw [activeBalanceResidual_def]
      dsimp only
      rw [hSout _]
      linarith
    · have hk := congrArg Complex.im (hflow.2 e p)
      have hrecv : Vbus e.child p * star (Ibranch e p) =
          Vbus e.parent p * star (Ibranch e p) -
            ∑ q : Fin 3,
              net.impedance e.parent e.child p q * (Ibranch e q * star (Ibranch e p)) := by
        rw [hohm_phase e p, sub_mul, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun q _ ↦ by ring
      have hsum_z : (∑ q : Fin 3,
          (net.impedance e.parent e.child p q * (Ibranch e q * star (Ibranch e p))).im) =
          ∑ hq : {q : Fin 3 // q ∈ net.phases e.child},
            lCrossProj e p hq.1 hp hq.2 x *
              ((net.impedance e.parent e.child p hq.1).im *
                  Real.cos (net.currentAngleDiff e.parent e.child p hq.1) -
                (net.impedance e.parent e.child p hq.1).re *
                  Real.sin (net.currentAngleDiff e.parent e.child p hq.1)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun q : Fin 3 ↦ q ∈ net.phases e.child)]
        have hzero_out : ∑ q ∈ Finset.univ.filter (fun q : Fin 3 ↦ q ∉ net.phases e.child),
            (net.impedance e.parent e.child p q * (Ibranch e q * star (Ibranch e p))).im = 0 :=
          Finset.sum_eq_zero fun q hq ↦ by simp [hI_zero e q (Finset.mem_filter.mp hq).2]
        rw [hzero_out, add_zero]
        refine Finset.sum_bij (fun q hq ↦ ⟨q, (Finset.mem_filter.mp hq).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun ⟨q, hq⟩ _ ↦ ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩)
          fun q hq ↦ ?_
        have hq' : q ∈ net.phases e.child := (Finset.mem_filter.mp hq).2
        rw [hx_lCross e p q hp hq', hδ e p q hp hq', hI e p hp, hI e q hq']
        exact (polar_diag_impedance_current (net.impedance e.parent e.child p q).re
          (net.impedance e.parent e.child p q).im (iMag e p) (iMag e q) (δ e p) (δ e q)).2
      have hsum_out :
          (∑ e' ∈ outBranches net e.child, (Vbus e.child p * star (Ibranch e' p)).im) =
            ∑ he' : {e' : Branch net // e' ∈ outBranches net e.child ∧ p ∈ net.phases e'.child},
              QProj he'.1 p he'.2.2 x := by
        rw [← Finset.sum_filter_add_sum_filter_not (outBranches net e.child)
          (fun e' : Branch net ↦ p ∈ net.phases e'.child)]
        have hzero_out : ∑ e' ∈ (outBranches net e.child).filter
            (fun e' : Branch net ↦ p ∉ net.phases e'.child),
            (Vbus e.child p * star (Ibranch e' p)).im = 0 :=
          Finset.sum_eq_zero fun e' he' ↦ by simp [hI_zero e' p (Finset.mem_filter.mp he').2]
        rw [hzero_out, add_zero]
        refine Finset.sum_bij (fun e' he' ↦ ⟨e', Finset.mem_filter.mp he'⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun ⟨e', he'⟩ _ ↦ ⟨e', Finset.mem_filter.mpr he', rfl⟩)
          fun e' he' ↦ ?_
        have hp' : p ∈ net.phases e'.child := (Finset.mem_filter.mp he').2
        have hep : e'.parent = e.child := mem_outBranches_iff.mp (Finset.mem_filter.mp he').1
        rw [hx_Q e' p hp', hep]
      simp only [Complex.add_im, Complex.sub_im, hrecv, Complex.im_sum, hsum_z, hloadQ e p hp,
        ← hx_v e.child p hp, ← hx_qDG e.child p hp, ← hx_Q e p hp] at hk
      have hSout : ∀ (i :
          Fintype {e' : Branch net // e' ∈ outBranches net e.child ∧ p ∈ net.phases e'.child}),
          @Finset.sum _ ℝ _ (@Finset.univ _ i) (fun he' ↦ QProj he'.1 p he'.2.2 x) =
            (∑ e' ∈ outBranches net e.child, (Vbus e.child p * star (Ibranch e' p)).im) := by
        intro i
        rw [hsum_out]
        congr 2
        exact Subsingleton.elim i _
      rw [reactiveBalanceResidual_def]
      dsimp only
      rw [hSout _]
      linarith
    · have hdrop_eq := congrArg Complex.normSq (hohm_phase e p)
      rw [normSq_sub_eq_add_sub_two_mul_re] at hdrop_eq
      have hS_term :
          (Vbus e.parent p *
              star (∑ q : Fin 3, net.impedance e.parent e.child p q * Ibranch e q)).re =
            ∑ hq : {q : Fin 3 // q ∈ net.phases e.child},
              (flowReCLM e p hq.1 hq.2 x * (net.impedance e.parent e.child p hq.1).re +
                flowImCLM e p hq.1 hq.2 x * (net.impedance e.parent e.child p hq.1).im) := by
        rw [star_sum, Finset.mul_sum, Complex.re_sum,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun q : Fin 3 ↦ q ∈ net.phases e.child)]
        have hzero_out : ∑ q ∈ Finset.univ.filter (fun q : Fin 3 ↦ q ∉ net.phases e.child),
            (Vbus e.parent p * star (net.impedance e.parent e.child p q * Ibranch e q)).re = 0 :=
          Finset.sum_eq_zero fun q hq ↦ by simp [hI_zero e q (Finset.mem_filter.mp hq).2]
        rw [hzero_out, add_zero]
        refine Finset.sum_bij (fun q hq ↦ ⟨q, (Finset.mem_filter.mp hq).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun ⟨q, hq⟩ _ ↦ ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩)
          fun q hq ↦ ?_
        have hq' : q ∈ net.phases e.child := (Finset.mem_filter.mp hq).2
        obtain ⟨hre, him⟩ := hflow_re_im e p q hp hq'
        rw [hre, him, star_mul,
          show Vbus e.parent p * (star (Ibranch e q) * star (net.impedance e.parent e.child p q)) =
            (Vbus e.parent p * star (Ibranch e q)) * star (net.impedance e.parent e.child p q) by
              ring]
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      have hZI_sum :
          (∑ q : Fin 3, net.impedance e.parent e.child p q * Ibranch e q) =
            ∑ hq : {q : Fin 3 // q ∈ net.phases e.child},
              net.impedance e.parent e.child p hq.1 * Ibranch e hq.1 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun q : Fin 3 ↦ q ∈ net.phases e.child)]
        have hzero_out : ∑ q ∈ Finset.univ.filter (fun q : Fin 3 ↦ q ∉ net.phases e.child),
            net.impedance e.parent e.child p q * Ibranch e q = 0 :=
          Finset.sum_eq_zero fun q hq ↦ by simp [hI_zero e q (Finset.mem_filter.mp hq).2]
        rw [hzero_out, add_zero]
        refine Finset.sum_bij (fun q hq ↦ ⟨q, (Finset.mem_filter.mp hq).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun ⟨q, hq⟩ _ ↦ ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩)
          fun _ _ ↦ rfl
      have hnorm_ZI :
          Complex.normSq (∑ q : Fin 3, net.impedance e.parent e.child p q * Ibranch e q) =
            (∑ hq : {q : Fin 3 // q ∈ net.phases e.child},
              Complex.normSq (net.impedance e.parent e.child p hq.1) * lDiagProj e hq.1 hq.2 x) +
            (∑ hq₁ : {q₁ : Fin 3 // q₁ ∈ net.phases e.child},
              ∑ hq₂ : {q₂ : Fin 3 // q₂ ∈ net.phases e.child},
                if hq₁.1 = hq₂.1 then 0 else
                  lCrossProj e hq₁.1 hq₂.1 hq₁.2 hq₂.2 x *
                    (net.impedance e.parent e.child p hq₁.1 *
                      Complex.exp (((net.currentAngleDiff e.parent e.child hq₁.1 hq₂.1 : ℝ) : ℂ) *
                        Complex.I) * star (net.impedance e.parent e.child p hq₂.1)).re) := by
        rw [hZI_sum, normSq_sum_eq_diag_add_offdiag]
        congr 1
        · refine Finset.sum_congr rfl fun hq _ ↦ ?_
          rw [Complex.normSq_mul, hx_lDiag e hq.1 hq.2, hI e hq.1 hq.2, Complex.normSq_mul,
            Complex.normSq_ofReal, Complex.normSq_eq_norm_sq (Complex.exp _),
            Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, sq]
        · refine Finset.sum_congr rfl fun hq₁ _ ↦ Finset.sum_congr rfl fun hq₂ _ ↦ ?_
          by_cases heq : hq₁.1 = hq₂.1
          · have hsubeq : hq₁ = hq₂ := Subtype.ext heq
            simp only [hsubeq, ↓reduceIte]
          · have hsubne : hq₁ ≠ hq₂ := fun h ↦ heq (congrArg Subtype.val h)
            simp only [heq, hsubne, ↓reduceIte]
            rw [hx_lCross e hq₁.1 hq₂.1 hq₁.2 hq₂.2, hδ e hq₁.1 hq₂.1 hq₁.2 hq₂.2,
              hI e hq₁.1 hq₁.2, hI e hq₂.1 hq₂.2, star_mul, star_mul]
            have hconj : star (Complex.exp (((δ e hq₂.1 : ℝ) : ℂ) * Complex.I)) =
                Complex.exp (((-δ e hq₂.1 : ℝ) : ℂ) * Complex.I) := by
              change starRingEnd ℂ (Complex.exp (((δ e hq₂.1 : ℝ) : ℂ) * Complex.I)) = _
              rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
                Complex.ofReal_neg, neg_mul]
            have hstarR : star ((iMag e hq₂.1 : ℂ)) = (iMag e hq₂.1 : ℂ) := by
              rw [Complex.star_def, Complex.conj_ofReal]
            rw [hconj, hstarR]
            have hexp :
                Complex.exp (((δ e hq₁.1 : ℝ) : ℂ) * Complex.I) *
                    Complex.exp (((-δ e hq₂.1 : ℝ) : ℂ) * Complex.I) =
                  Complex.exp (((δ e hq₁.1 - δ e hq₂.1 : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            have hre_mul :
                (net.impedance e.parent e.child p hq₁.1 *
                    ((iMag e hq₁.1 : ℂ) * Complex.exp (((δ e hq₁.1 : ℝ) : ℂ) * Complex.I)) *
                    ((Complex.exp (((-δ e hq₂.1 : ℝ) : ℂ) * Complex.I) *
                      (iMag e hq₂.1 : ℂ)) *
                      star (net.impedance e.parent e.child p hq₂.1))).re =
                  (iMag e hq₁.1 * iMag e hq₂.1) *
                    (net.impedance e.parent e.child p hq₁.1 *
                      Complex.exp (((δ e hq₁.1 - δ e hq₂.1 : ℝ) : ℂ) * Complex.I) *
                      star (net.impedance e.parent e.child p hq₂.1)).re := by
              have hc :
                  net.impedance e.parent e.child p hq₁.1 *
                      ((iMag e hq₁.1 : ℂ) * Complex.exp (((δ e hq₁.1 : ℝ) : ℂ) * Complex.I)) *
                      ((Complex.exp (((-δ e hq₂.1 : ℝ) : ℂ) * Complex.I) *
                        (iMag e hq₂.1 : ℂ)) *
                        star (net.impedance e.parent e.child p hq₂.1)) =
                    ((iMag e hq₁.1 * iMag e hq₂.1 : ℝ) : ℂ) *
                      (net.impedance e.parent e.child p hq₁.1 *
                        Complex.exp (((δ e hq₁.1 - δ e hq₂.1 : ℝ) : ℂ) * Complex.I) *
                        star (net.impedance e.parent e.child p hq₂.1)) := by
                rw [← hexp]; push_cast; ring
              rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            exact hre_mul
      rw [hS_term, hnorm_ZI, Finset.mul_sum] at hdrop_eq
      rw [voltageDropResidual_def]
      dsimp only
      rw [hx_v e.parent p (net.phases_mono e.adj hp), hx_v e.child p hp]
      linarith
  refine ⟨hlpf, fun e p hp ↦ ?_, fun e p q hp hq ↦ ?_, fun hop ↦ ?_⟩
  · rw [branchPowerGap_def, hx_P e p hp, hx_Q e p hp, hx_v e.parent p (net.phases_mono e.adj hp),
      hx_lDiag e p hp, hnormSq_V e p hp, hV e p hp, hI e p hp]
    linarith [polar_diag_power_sq (vMag e.parent) (iMag e p) (θ e.parent + nominalPhaseAngle p)
      (δ e p)]
  · rw [branchCrossGap_def, hx_lCross e p q hp hq, hx_lDiag e p hp, hx_lDiag e q hq]
    ring
  · exact (isNLPFeasible_iff_operational net x).mpr ⟨hlpf, fun e p hp ↦ by
      rw [branchPowerGap_def, hx_P e p hp, hx_Q e p hp, hx_v e.parent p (net.phases_mono e.adj hp),
        hx_lDiag e p hp, hnormSq_V e p hp, hV e p hp, hI e p hp]
      linarith [polar_diag_power_sq (vMag e.parent) (iMag e p) (θ e.parent + nominalPhaseAngle p)
        (δ e p)],
      fun e p q hp hq ↦ by
        rw [branchCrossGap_def, hx_lCross e p q hp hq, hx_lDiag e p hp, hx_lDiag e q hq]
        ring,
      hop⟩

end OhmKirchhoffBridge

end Papers.arxiv_2103_00692
