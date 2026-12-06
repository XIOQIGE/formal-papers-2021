module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Milano, "Complex Frequency",
   arXiv:2105.07769 (v2), https://arxiv.org/abs/2105.07769, DOI:
   https://doi.org/10.1109/TPWRS.2021.3107501. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2105_07769.ComplexPowerDynamics
public import Papers.arxiv_2105_07769.SpecialCasesAndDecoupling

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complex Frequency: Synchronous Machine, Block System, and Voltage-Dependent Load Models

This module formalizes the analytical device-modeling and network-solver derivations of Milano's
complex-frequency framework: the synchronous machine stator voltage transformation, fourth-order
stator algebraic inversion, stator current time derivative, stator complex power rate, the
$2n \times 2n$ block linear system $\mathbf{A} \boldsymbol{\chi} = \mathbf{b}$ for
$(\boldsymbol{\varrho}, \boldsymbol{\omega})$, voltage-dependent load exponent identification, and
converter-interfaced generator (CIG) current-lag and active/reactive droop controllers.

## Main declarations

* `Papers.arxiv_2105_07769.statorVoltage`,
  `Papers.arxiv_2105_07769.hasDerivAt_statorVoltage`, and
  `Papers.arxiv_2105_07769.statorVoltage_deriv_components`: synchronous machine stator voltage
  $\bar{v}_s = \bar{v}_h \angle (\frac{\pi}{2} - \delta_r)$ and its derivative
  $\dot{\bar{v}}_s = \bar{v}_s (\bar{\eta}_h - \jmath \omega_r)$.
* `Papers.arxiv_2105_07769.statorImpedanceMatrix`,
  `Papers.arxiv_2105_07769.statorCurrent_solve`, and
  `Papers.arxiv_2105_07769.hasDerivAt_statorCurrent`: explicit $2 \times 2$ inversion of the
  fourth-order synchronous machine stator algebraic equations when $X'_d X'_q + R_a^2 \neq 0$ and
  the resulting chain-rule expansion of $(\dot{\imath}_{s,d}, \dot{\imath}_{s,q})$ in terms of
  $\varrho_h, \omega_h, \omega_r, \dot{e}'_{r,d}, \dot{e}'_{r,q}$.
* `Papers.arxiv_2105_07769.stator_complexPowerRate` and
  `Papers.arxiv_2105_07769.counterexample_eq_syn_sdot`: stator complex power rate in
  $\mathrm{dq}$ coordinates, exact transformation $\bar{v}_s \dot{\bar{\imath}}_s^* =
  \bar{v}_h \dot{\bar{\imath}}_h^* + \jmath \omega_r \bar{s}_h$ to the network frame, and
  counterexample showing the rotor-speed rotation term.
* `Papers.arxiv_2105_07769.networkFrequencySystemMatrix` and
  `Papers.arxiv_2105_07769.networkFrequencySystem_iff_master_eq`: equivalence between the
  $2n \times 2n$ real block linear system
  $\mathbf{A} [\boldsymbol{\varrho}^T, \boldsymbol{\omega}^T]^T = \mathbf{b}$ and the master
  complex power differential equation.
* `Papers.arxiv_2105_07769.vdlComplexPower`,
  `Papers.arxiv_2105_07769.hasDerivAt_vdlComplexPower`,
  `Papers.arxiv_2105_07769.vdl_exponent_identification`, and
  `Papers.arxiv_2105_07769.vdl_discrete_exponent_scale_invariance`: voltage-dependent load power
  derivative, exact exponent identification formulas, and discrete $\Delta t$-cancellation.
* `Papers.arxiv_2105_07769.converterLagRate`,
  `Papers.arxiv_2105_07769.cigControl1Rate`,
  `Papers.arxiv_2105_07769.cigControl2Rate`,
  `Papers.arxiv_2105_07769.cigControl1_ode_iff`,
  `Papers.arxiv_2105_07769.cigControl2_ode_iff`, and
  `Papers.arxiv_2105_07769.cig_master_eq_balance`: converter current-lag dynamics and Control 1
  (frequency-active / voltage-reactive droop) vs. Control 2 (frequency-active / frequency-reactive
  droop) CIG differential equations and their coupling to the master complex power balance.

## Source correspondence

Formalizes Section IV-B (`sub:syn`, equations `(68)`–`(77)` / `eq:vg`–`eq:syn:sdot` and the
$2n \times 2n$ block system), Section IV-C (`sub:vdl`, equations `(78)`–`(82)` /
`eq:vdl1`–`eq:vdl5`), and Section IV-D (`sub:cig`, equation `(83)` / `eq:cig1` and block diagrams
`figs/converter.pdf`, `figs/cig1.pdf`, `figs/cig2.pdf`) of Federico Milano, *Complex Frequency*,
`arXiv:2105.07769v2` (`freqcomplex.tex`, lines 1536–2005).

## Formalization Notes

1. In `freqcomplex.tex` (Section IV-B, equation `(75)` / `eq:syn:sdot`, lines 1651–1659),
   transforming both $\bar{v}_s = \bar{v}_h e^{\jmath(\pi/2 - \delta_r)}$ and
   $\bar{\imath}_s = \bar{\imath}_h e^{\jmath(\pi/2 - \delta_r)}$ to the rotor frame rotating at
   speed $\dot{\delta}_r = \omega_r$ yields $\bar{v}_s \dot{\bar{\imath}}_s^* =
   \bar{v}_h \dot{\bar{\imath}}_h^* + \jmath \omega_r \bar{s}_h$, so
   $\bar{v}_s \dot{\bar{\imath}}_s^*$ and $\bar{v}_h \dot{\bar{\imath}}_h^*$ agree only when
   $\omega_r = 0$ or $\bar{s}_h = 0$. `counterexample_eq_syn_sdot` verifies this discrepancy and
   `stator_complexPowerRate` records the exact identity.
2. In `freqcomplex.tex` (Section IV-D, lines 1969–1988, equation `(83)` / `eq:cig1` and Fig. 5 /
   `figs/cig2.pdf`), the prose introduces equation `(83)` as the differential equations of Fig. 5
   (Control 2, where reactive power regulates frequency via $\omega^{\mathrm{ref}} - \omega_h$),
   whereas the second line of `(83)` states the Control 1 voltage-droop equation
   $T_q \dot{q}_h = K_q (v^{\mathrm{ref}} - v_h) - q_h$ from Fig. 3 (`figs/cig1.pdf`). Both
   Control 1 (`cigControl1Rate`) and Control 2 (`cigControl2Rate`) are formalized below, and
   `counterexample_cig_control1_vs_control2` records their non-equivalence whenever $K_q \neq 0$
   and $v^{\mathrm{ref}} - v_h \neq \omega^{\mathrm{ref}} - \omega_h$.
-/

public section

namespace Papers.arxiv_2105_07769

open Complex Real Matrix Finset

/-! ### Synchronous Machine Stator Transformation -/

/-- Stator voltage $\bar{v}_s = \bar{v}_h \angle (\frac{\pi}{2} - \delta_r)$ in the machine rotor
$\mathrm{dq}$ reference frame. -/
@[expose] noncomputable def statorVoltage (vh : ℂ) (δr : ℝ) : ℂ :=
  vh * polarVoltage 1 (Real.pi / 2 - δr)

/-- Unfolding lemma for `statorVoltage`. -/
theorem statorVoltage_def (vh : ℂ) (δr : ℝ) :
    statorVoltage vh δr = vh * polarVoltage 1 (Real.pi / 2 - δr) :=
  rfl

/-- Time derivative $\dot{\bar{v}}_s = \bar{v}_s (\bar{\eta}_h - \jmath \omega_r)$ of the
synchronous machine stator voltage when $\dot{\bar{v}}_h = \bar{v}_h \bar{\eta}_h$ and
$\dot{\delta}_r = \omega_r$. -/
theorem hasDerivAt_statorVoltage {vh : ℝ → ℂ} {δr : ℝ → ℝ} {ηh : ℂ} {ωr t : ℝ}
    (hvh : HasDerivAt vh (vh t * ηh) t) (hδ : HasDerivAt δr ωr t) :
    HasDerivAt (fun s ↦ statorVoltage (vh s) (δr s))
      (statorVoltage (vh t) (δr t) * (ηh - (ωr : ℂ) * Complex.I)) t := by
  have hang : HasDerivAt (fun s ↦ Real.pi / 2 - δr s) (-ωr) t := by
    convert (hasDerivAt_const t (Real.pi / 2)).sub hδ using 1
    ring
  have hrot := hasDerivAt_polarVoltage (hasDerivAt_const t (1 : ℝ)) hang one_ne_zero
  convert hvh.mul hrot using 1
  · rfl
  · simp only [statorVoltage_def, complexFreqOfDeriv_def, complexFreq_def, zero_div,
      Complex.ofReal_zero, zero_add, Complex.ofReal_neg]
    ring

/-- Real and imaginary components $\dot{v}_{s,d} = v_{s,d} \varrho_h - v_{s,q} \omega_h +
v_{s,q} \omega_r$ and $\dot{v}_{s,q} = v_{s,q} \varrho_h + v_{s,d} \omega_h - v_{s,d} \omega_r$
of $\dot{\bar{v}}_s = \bar{v}_s (\bar{\eta}_h - \jmath \omega_r)$. -/
theorem statorVoltage_deriv_components (vs : ℂ) (ρh ωh ωr : ℝ) :
    let vs' := vs * (complexFreq ρh ωh - (ωr : ℂ) * Complex.I)
    vs'.re = vs.re * ρh - vs.im * ωh + vs.im * ωr ∧
    vs'.im = vs.im * ρh + vs.re * ωh - vs.re * ωr := by
  intro vs'
  refine ⟨?_, ?_⟩
  · simp only [vs', complexFreq_def, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  · simp only [vs', complexFreq_def, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring

/-! ### Fourth-Order Stator Algebraic and Differential Equations -/

/-- Stator impedance matrix $\begin{bmatrix} X'_d & R_a \\ R_a & -X'_q \end{bmatrix}$ of the
fourth-order synchronous machine model. -/
@[expose] def statorImpedanceMatrix (Xd' Xq' Ra : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => Xd'
    | ⟨0, _⟩, ⟨1, _⟩ => Ra
    | ⟨1, _⟩, ⟨0, _⟩ => Ra
    | ⟨1, _⟩, ⟨1, _⟩ => -Xq'

/-- Unfolding lemma for `statorImpedanceMatrix`. -/
theorem statorImpedanceMatrix_def (Xd' Xq' Ra : ℝ) :
    statorImpedanceMatrix Xd' Xq' Ra =
      Matrix.of fun i j ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => Xd'
        | ⟨0, _⟩, ⟨1, _⟩ => Ra
        | ⟨1, _⟩, ⟨0, _⟩ => Ra
        | ⟨1, _⟩, ⟨1, _⟩ => -Xq' :=
  rfl

/-- Explicit inversion of the fourth-order synchronous machine stator algebraic equations whenever
$X'_d X'_q + R_a^2 \neq 0$. -/
theorem statorCurrent_solve {Xd' Xq' Ra vsd vsq erd' erq' id iq : ℝ}
    (hdet : Xd' * Xq' + Ra ^ 2 ≠ 0) :
    statorImpedanceMatrix Xd' Xq' Ra *ᵥ ![id, iq] = ![-vsq + erq', -vsd + erd'] ↔
      id = (Xq' * (-vsq + erq') + Ra * (-vsd + erd')) / (Xd' * Xq' + Ra ^ 2) ∧
      iq = (Ra * (-vsq + erq') - Xd' * (-vsd + erd')) / (Xd' * Xq' + Ra ^ 2) := by
  have hvec : statorImpedanceMatrix Xd' Xq' Ra *ᵥ ![id, iq] = ![-vsq + erq', -vsd + erd'] ↔
      Xd' * id + Ra * iq = -vsq + erq' ∧ Ra * id + -Xq' * iq = -vsd + erd' := by
    rw [funext_iff, Fin.forall_fin_two]
    simp [statorImpedanceMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hvec]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [eq_div_iff hdet]
      linear_combination Xq' * h1 + Ra * h2
    · rw [eq_div_iff hdet]
      linear_combination Ra * h1 - Xd' * h2
  · rintro ⟨hid, hiq⟩
    rw [hid, hiq]
    refine ⟨?_, ?_⟩
    · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]
      ring
    · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]
      ring

/-- Chain-rule expansion of the synchronous machine stator current derivatives $\dot{\imath}_{s,d}$
and $\dot{\imath}_{s,q}$ as linear combinations of $\varrho_h$, $\omega_h$, $\omega_r$,
$\dot{e}'_{r,d}$, and $\dot{e}'_{r,q}$. -/
theorem hasDerivAt_statorCurrent {vsd vsq erd' erq' : ℝ → ℝ}
    {ρh ωh ωr erd_dot erq_dot t : ℝ} (kv_dd kv_dq ke_dd ke_dq kv_qd kv_qq ke_qd ke_qq : ℝ)
    (hvsd : HasDerivAt vsd (vsd t * ρh - vsq t * ωh + vsq t * ωr) t)
    (hvsq : HasDerivAt vsq (vsq t * ρh + vsd t * ωh - vsd t * ωr) t)
    (herd : HasDerivAt erd' erd_dot t)
    (herq : HasDerivAt erq' erq_dot t) :
    HasDerivAt
      (fun s ↦ kv_dd * vsd s + kv_dq * vsq s + ke_dd * erd' s + ke_dq * erq' s)
      ((kv_dd * vsd t + kv_dq * vsq t) * ρh +
        (-kv_dd * vsq t + kv_dq * vsd t) * ωh +
        (kv_dd * vsq t - kv_dq * vsd t) * ωr +
        ke_dd * erd_dot + ke_dq * erq_dot) t ∧
    HasDerivAt
      (fun s ↦ kv_qd * vsd s + kv_qq * vsq s + ke_qd * erd' s + ke_qq * erq' s)
      ((kv_qd * vsd t + kv_qq * vsq t) * ρh +
        (-kv_qd * vsq t + kv_qq * vsd t) * ωh +
        (kv_qd * vsq t - kv_qq * vsd t) * ωr +
        ke_qd * erd_dot + ke_qq * erq_dot) t := by
  refine ⟨?_, ?_⟩
  · convert (((hvsd.const_mul kv_dd).add (hvsq.const_mul kv_dq)).add
        (herd.const_mul ke_dd)).add (herq.const_mul ke_dq) using 1
    ring
  · convert (((hvsd.const_mul kv_qd).add (hvsq.const_mul kv_qq)).add
        (herd.const_mul ke_qd)).add (herq.const_mul ke_qq) using 1
    ring

/-- Stator complex power rate $\bar{v}_s \dot{\bar{\imath}}_s^*$ in $\mathrm{dq}$ coordinates and
its exact transformation $\bar{v}_s \dot{\bar{\imath}}_s^* =
\bar{v}_h \dot{\bar{\imath}}_h^* + \jmath \omega_r \bar{s}_h$ to the network frame. -/
theorem stator_complexPowerRate (vs is' vh ih ih' : ℂ) (δr ωr : ℝ)
    (hvs : vs = vh * polarVoltage 1 (Real.pi / 2 - δr))
    (his' : is' = ih' * polarVoltage 1 (Real.pi / 2 - δr) -
      (ωr : ℂ) * Complex.I * (ih * polarVoltage 1 (Real.pi / 2 - δr))) :
    (vs * star is').re = vs.re * is'.re + vs.im * is'.im ∧
    (vs * star is').im = vs.im * is'.re - vs.re * is'.im ∧
    vs * star is' = vh * star ih' + (ωr : ℂ) * Complex.I * (vh * star ih) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Complex.mul_re]
  · simp [Complex.mul_im]
    ring
  · have hunit : polarVoltage 1 (Real.pi / 2 - δr) *
        star (polarVoltage 1 (Real.pi / 2 - δr)) = 1 := by
      have hp := constAdmittance_power (-1) 1 (Real.pi / 2 - δr)
      simpa using hp
    simp only [hvs, his', star_sub, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I]
    calc (vh * polarVoltage 1 (Real.pi / 2 - δr)) *
          ((starRingEnd ℂ) (polarVoltage 1 (Real.pi / 2 - δr)) * (starRingEnd ℂ) ih' -
            (starRingEnd ℂ) (polarVoltage 1 (Real.pi / 2 - δr)) * (starRingEnd ℂ) ih *
              (-Complex.I * (ωr : ℂ)))
        = (vh * (starRingEnd ℂ) ih' + (ωr : ℂ) * Complex.I * (vh * (starRingEnd ℂ) ih)) *
            (polarVoltage 1 (Real.pi / 2 - δr) *
              (starRingEnd ℂ) (polarVoltage 1 (Real.pi / 2 - δr))) := by
          ring
      _ = vh * star ih' + (ωr : ℂ) * Complex.I * (vh * star ih) := by
          simpa [Complex.star_def] using
            congr_arg ((vh * star ih' + (ωr : ℂ) * Complex.I * (vh * star ih)) * ·) hunit

/-- Counterexample showing that the transformation between $\bar{v}_s \dot{\bar{\imath}}_s^*$ and
$\bar{v}_h \dot{\bar{\imath}}_h^*$ requires the rotor-speed rotation term
$\jmath \omega_r \bar{s}_h$: for $\bar{v}_h = 1$, $\bar{\imath}_h = 1$, $\dot{\bar{\imath}}_h = 0$,
$\delta_r = 0$, and $\omega_r = 1$, we have $\bar{v}_s = \jmath$,
$\dot{\bar{\imath}}_s = -\jmath \omega_r \bar{\imath}_s = 1$, so
$\bar{v}_s \dot{\bar{\imath}}_s^* = \jmath \neq 0 = \bar{v}_h \dot{\bar{\imath}}_h^*$. -/
theorem counterexample_eq_syn_sdot :
    let vh : ℂ := 1
    let ih : ℂ := 1
    let ih' : ℂ := 0
    let δr : ℝ := 0
    let ωr : ℝ := 1
    let vs := statorVoltage vh δr
    let is' := ih' * polarVoltage 1 (Real.pi / 2 - δr) -
      (ωr : ℂ) * Complex.I * (ih * polarVoltage 1 (Real.pi / 2 - δr))
    vs * star is' ≠ vh * star ih' := by
  intro vh ih ih' δr ωr vs is'
  have hp : polarVoltage 1 (Real.pi / 2 - δr) = Complex.I := by
    simp [δr, polarVoltage_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp [vs, is', statorVoltage_def, hp, vh, ih, ih', ωr]

/-! ### Block Linear System $\mathbf{A} \boldsymbol{\chi} = \mathbf{b}$ -/

/-- The $2n \times 2n$ real block matrix
$\mathbf{A} = \begin{bmatrix}
\mathbf{H} + \mathrm{diag}(\boldsymbol{p}) - \mathbf{P}_{\boldsymbol{\varrho}} &
\mathbf{K} - \mathrm{diag}(\boldsymbol{q}) - \mathbf{P}_{\boldsymbol{\omega}} \\
\mathbf{K} + \mathrm{diag}(\boldsymbol{q}) - \mathbf{Q}_{\boldsymbol{\varrho}} &
-(\mathbf{H} - \mathrm{diag}(\boldsymbol{p}) + \mathbf{Q}_{\boldsymbol{\omega}}) \end{bmatrix}$
determining $[\boldsymbol{\varrho}^T, \boldsymbol{\omega}^T]^T$ at each simulation step. -/
@[expose] noncomputable def networkFrequencySystemMatrix {n : ℕ} (p q : Fin n → ℝ)
    (H K Pρ Pω Qρ Qω : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (H + Matrix.diagonal p - Pρ)
    (K - Matrix.diagonal q - Pω)
    (K + Matrix.diagonal q - Qρ)
    (-(H - Matrix.diagonal p + Qω))

/-- Unfolding lemma for `networkFrequencySystemMatrix`. -/
theorem networkFrequencySystemMatrix_def {n : ℕ} (p q : Fin n → ℝ)
    (H K Pρ Pω Qρ Qω : Matrix (Fin n) (Fin n) ℝ) :
    networkFrequencySystemMatrix p q H K Pρ Pω Qρ Qω =
      Matrix.fromBlocks
        (H + Matrix.diagonal p - Pρ)
        (K - Matrix.diagonal q - Pω)
        (K + Matrix.diagonal q - Qρ)
        (-(H - Matrix.diagonal p + Qω)) :=
  rfl

/-- Equivalence between the $2n \times 2n$ real linear system $\mathbf{A} \boldsymbol{\chi} =
\mathbf{b}$ and the master complex power differential equation
$\dot{\bar{\boldsymbol{s}}} - \bar{\boldsymbol{s}} \circ \bar{\boldsymbol{\eta}} =
\bar{\mathbf{S}} \, \bar{\boldsymbol{\eta}}^*$. -/
theorem networkFrequencySystem_iff_master_eq {n : ℕ} (p q ρ ω bx bq : Fin n → ℝ)
    (H K Pρ Pω Qρ Qω : Matrix (Fin n) (Fin n) ℝ) :
    let s : Fin n → ℂ := fun h ↦ (p h : ℂ) + (q h : ℂ) * Complex.I
    let S : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun h k ↦ (H h k : ℂ) + (K h k : ℂ) * Complex.I
    let η : Fin n → ℂ := fun h ↦ complexFreq (ρ h) (ω h)
    let s' : Fin n → ℂ := fun h ↦
      ((Pρ *ᵥ ρ + Pω *ᵥ ω + bx) h : ℂ) + ((Qρ *ᵥ ρ + Qω *ᵥ ω + bq) h : ℂ) * Complex.I
    networkFrequencySystemMatrix p q H K Pρ Pω Qρ Qω *ᵥ Sum.elim ρ ω = Sum.elim bx bq ↔
      s' - hadamardVec s η = S *ᵥ star η := by
  intro s S η s'
  rw [networkFrequencySystemMatrix_def, Matrix.fromBlocks_mulVec]
  constructor
  · intro heq
    ext h
    have h1 := congr_fun heq (Sum.inl h)
    have h2 := congr_fun heq (Sum.inr h)
    simp only [Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec,
      Matrix.mulVec_diagonal] at h1 h2
    apply Complex.ext
    · simp [Pi.sub_apply, hadamardVec_apply, complexFreq_def, s, S, η, s', Matrix.mulVec,
        dotProduct, Finset.sum_add_distrib] at h1 ⊢
      linarith
    · simp [Pi.sub_apply, hadamardVec_apply, complexFreq_def, s, S, η, s', Matrix.mulVec,
        dotProduct, Finset.sum_add_distrib, Finset.sum_neg_distrib] at h2 ⊢
      linarith
  · intro hall
    ext x
    cases x with
    | inl h =>
      have hre := congr_arg Complex.re (congr_fun hall h)
      simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, Pi.sub_apply,
        Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_diagonal]
      simp [Pi.sub_apply, hadamardVec_apply, complexFreq_def, s, S, η, s', Matrix.mulVec,
        dotProduct, Finset.sum_add_distrib] at hre ⊢
      linarith
    | inr h =>
      have him := congr_arg Complex.im (congr_fun hall h)
      simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, Pi.sub_apply,
        Pi.neg_apply, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec,
        Matrix.mulVec_diagonal]
      simp [Pi.sub_apply, hadamardVec_apply, complexFreq_def, s, S, η, s', Matrix.mulVec,
        dotProduct, Finset.sum_add_distrib, Finset.sum_neg_distrib] at him ⊢
      linarith

/-! ### Voltage-Dependent Load -/

/-- Complex power consumption $\bar{s}_h = -p_o v_h^{\gamma_p} - \jmath q_o v_h^{\gamma_q}$ of a
voltage-dependent load. -/
@[expose] noncomputable def vdlComplexPower (po qo γp γq v : ℝ) : ℂ :=
  ((-po * v ^ γp : ℝ) : ℂ) + ((-qo * v ^ γq : ℝ) : ℂ) * Complex.I

/-- Unfolding lemma for `vdlComplexPower`. -/
theorem vdlComplexPower_def (po qo γp γq v : ℝ) :
    vdlComplexPower po qo γp γq v =
      ((-po * v ^ γp : ℝ) : ℂ) + ((-qo * v ^ γq : ℝ) : ℂ) * Complex.I :=
  rfl

/-- Time derivative $\dot{\bar{s}}_h = (\gamma_p p_h + \jmath \gamma_q q_h) \varrho_h$ of a
voltage-dependent load for $v_h(t) > 0$ and constant exponents $\gamma_p, \gamma_q$. -/
theorem hasDerivAt_vdlComplexPower {v : ℝ → ℝ} {v' t : ℝ}
    (hv : HasDerivAt v v' t) (hv_pos : 0 < v t) (po qo γp γq : ℝ) :
    let ph := -po * v t ^ γp
    let qh := -qo * v t ^ γq
    let ρh := v' / v t
    HasDerivAt (fun s ↦ vdlComplexPower po qo γp γq (v s))
      (((γp * ph : ℝ) : ℂ) * (ρh : ℂ) + (((γq * qh : ℝ) : ℂ) * Complex.I) * (ρh : ℂ)) t := by
  intro ph qh ρh
  have hv_ne : v t ≠ 0 := hv_pos.ne'
  have hrp : HasDerivAt (fun s ↦ v s ^ γp) (γp * v t ^ (γp - 1) * v') t :=
    (Real.hasDerivAt_rpow_const (Or.inl hv_ne)).comp t hv
  have hrq : HasDerivAt (fun s ↦ v s ^ γq) (γq * v t ^ (γq - 1) * v') t :=
    (Real.hasDerivAt_rpow_const (Or.inl hv_ne)).comp t hv
  have hre : HasDerivAt (fun s ↦ ((-po * v s ^ γp : ℝ) : ℂ))
      (((-po * (γp * v t ^ (γp - 1) * v') : ℝ) : ℂ)) t :=
    (hrp.const_mul (-po)).ofReal_comp
  have him : HasDerivAt (fun s ↦ ((-qo * v s ^ γq : ℝ) : ℂ) * Complex.I)
      (((-qo * (γq * v t ^ (γq - 1) * v') : ℝ) : ℂ) * Complex.I) t :=
    ((hrq.const_mul (-qo)).ofReal_comp).mul_const Complex.I
  have hp_id : -po * (γp * v t ^ (γp - 1) * v') = γp * ph * ρh := by
    have hpow : v t ^ (γp - 1) * v t = v t ^ γp := by
      rw [← Real.rpow_add_one hv_pos.ne', sub_add_cancel]
    dsimp only [ph, ρh]
    calc -po * (γp * v t ^ (γp - 1) * v')
        = γp * (-po * (v t ^ (γp - 1) * v t)) * (v' / v t) := by
          field_simp [hv_ne]
      _ = γp * (-po * v t ^ γp) * (v' / v t) := by rw [hpow]
  have hq_id : -qo * (γq * v t ^ (γq - 1) * v') = γq * qh * ρh := by
    have hpow : v t ^ (γq - 1) * v t = v t ^ γq := by
      rw [← Real.rpow_add_one hv_pos.ne', sub_add_cancel]
    dsimp only [qh, ρh]
    calc -qo * (γq * v t ^ (γq - 1) * v')
        = γq * (-qo * (v t ^ (γq - 1) * v t)) * (v' / v t) := by
          field_simp [hv_ne]
      _ = γq * (-qo * v t ^ γq) * (v' / v t) := by rw [hpow]
  convert hre.add him using 1
  · rfl
  · rw [hp_id, hq_id]
    push_cast
    ring

/-- Voltage-dependent load network balance
$(\gamma_p p_h + \jmath \gamma_q q_h) \varrho_h =
\sum_{k=1}^n \bar{s}_{hk} (\bar{\eta}_h + \bar{\eta}_k^*)$
and algebraic exponent identification formulas for $\gamma_p$ and $\gamma_q$. -/
theorem vdl_exponent_identification {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ}
    {η : Fin n → ℂ} (h : Fin n) (ph qh ρh γp γq : ℝ)
    (hsum : (ph : ℂ) + (qh : ℂ) * Complex.I = ∑ k : Fin n, S h k)
    (hmaster : (((γp * ph : ℝ) : ℂ) + ((γq * qh : ℝ) : ℂ) * Complex.I) * (ρh : ℂ) -
        ((ph : ℂ) + (qh : ℂ) * Complex.I) * η h =
      ∑ k : Fin n, S h k * star (η k)) :
    (((γp * ph : ℝ) : ℂ) + ((γq * qh : ℝ) : ℂ) * Complex.I) * (ρh : ℂ) =
      ∑ k : Fin n, S h k * (η h + star (η k)) ∧
    (ph * ρh ≠ 0 →
      γp = (ph * ρh)⁻¹ * (∑ k : Fin n, S h k * (η h + star (η k))).re) ∧
    (qh * ρh ≠ 0 →
      γq = (qh * ρh)⁻¹ * (∑ k : Fin n, S h k * (η h + star (η k))).im) := by
  have hbal : (((γp * ph : ℝ) : ℂ) + ((γq * qh : ℝ) : ℂ) * Complex.I) * (ρh : ℂ) =
      ∑ k : Fin n, S h k * (η h + star (η k)) := by
    have h1 := eq_add_of_sub_eq hmaster
    rw [h1, hsum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  refine ⟨hbal, ?_, ?_⟩
  · intro hp
    have hre := congr_arg Complex.re hbal
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      sub_zero, add_zero, zero_mul] at hre
    rw [← hre]
    calc γp = (ph * ρh)⁻¹ * (ph * ρh) * γp := by rw [inv_mul_cancel₀ hp, one_mul]
      _ = (ph * ρh)⁻¹ * (γp * ph * ρh) := by ring
  · intro hq
    have him := congr_arg Complex.im hbal
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      sub_zero, add_zero, zero_mul] at him
    rw [← him]
    calc γq = (qh * ρh)⁻¹ * (qh * ρh) * γq := by rw [inv_mul_cancel₀ hq, one_mul]
      _ = (qh * ρh)⁻¹ * (0 + (0 + γq * qh * 1) * ρh) := by ring

/-- Exact cancellation of the time step $\Delta t \neq 0$ when substituting finite-difference
rates $\bar{\eta}_k = \Delta \bar{\zeta}_k / \Delta t$ and $\varrho_h = \Delta u_h / \Delta t$ into
the voltage-dependent load exponent estimator. -/
theorem vdl_discrete_exponent_scale_invariance {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ)
    (Δζ : Fin n → ℂ) (h : Fin n) (ph qh Δuh Δt : ℝ) (hΔt : Δt ≠ 0) :
    let η := fun k ↦ Δζ k / (Δt : ℂ)
    let ρh := Δuh / Δt
    (ph * ρh)⁻¹ * (∑ k : Fin n, S h k * (η h + star (η k))).re =
      (ph * Δuh)⁻¹ * (∑ k : Fin n, S h k * (Δζ h + star (Δζ k))).re ∧
    (qh * ρh)⁻¹ * (∑ k : Fin n, S h k * (η h + star (η k))).im =
      (qh * Δuh)⁻¹ * (∑ k : Fin n, S h k * (Δζ h + star (Δζ k))).im := by
  intro η ρh
  have hsum : (∑ k : Fin n, S h k * (η h + star (η k))) =
      ((Δt⁻¹ : ℝ) : ℂ) * ∑ k : Fin n, S h k * (Δζ h + star (Δζ k)) := by
    simp only [η, div_eq_mul_inv, star_mul, Complex.star_def, Complex.conj_inv,
      Complex.conj_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · rw [hsum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    dsimp only [ρh]
    rw [mul_div_assoc', inv_div]
    calc Δt / (ph * Δuh) * (Δt⁻¹ * (∑ k : Fin n, S h k * (Δζ h + star (Δζ k))).re)
        = (Δt * Δt⁻¹) * ((ph * Δuh)⁻¹ * (∑ k : Fin n, S h k * (Δζ h + star (Δζ k))).re) := by
          ring
      _ = (ph * Δuh)⁻¹ * (∑ k : Fin n, S h k * (Δζ h + star (Δζ k))).re := by
          rw [mul_inv_cancel₀ hΔt, one_mul]
  · rw [hsum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    dsimp only [ρh]
    rw [mul_div_assoc', inv_div]
    calc Δt / (qh * Δuh) * (Δt⁻¹ * (∑ k : Fin n, S h k * (Δζ h + star (Δζ k))).im)
        = (Δt * Δt⁻¹) * ((qh * Δuh)⁻¹ * (∑ k : Fin n, S h k * (Δζ h + star (Δζ k))).im) := by
          ring
      _ = (qh * Δuh)⁻¹ * (∑ k : Fin n, S h k * (Δζ h + star (Δζ k))).im := by
          rw [mul_inv_cancel₀ hΔt, one_mul]

/-! ### Converter-Interfaced Generation (CIG) Controllers -/

/-- First-order converter current-lag state derivative $\dot{\bar{\imath}}_h =
(\bar{\imath}_h^{\mathrm{ref}} - \bar{\imath}_h) / T$ with $\bar{\imath}_h^{\mathrm{ref}} =
(\bar{s}_h^{\mathrm{ref}} / \bar{v}_h)^*$ corresponding to transfer function $\frac{1}{1 + s T}$ in
each $\mathrm{dq}$ axis. -/
@[expose] noncomputable def converterLagRate (T : ℝ) (vh sref ih : ℂ) : ℂ :=
  (star (sref / vh) - ih) / (T : ℂ)

/-- Unfolding lemma for `converterLagRate`. -/
theorem converterLagRate_def (T : ℝ) (vh sref ih : ℂ) :
    converterLagRate T vh sref ih = (star (sref / vh) - ih) / (T : ℂ) :=
  rfl

/-- Equivalence between the first-order converter lag differential equation
$T \dot{\bar{\imath}}_h = (\bar{s}_h^{\mathrm{ref}} / \bar{v}_h)^* - \bar{\imath}_h$ and
`converterLagRate` for $T \neq 0$, together with steady-state complex power tracking
$\bar{v}_h \bar{\imath}_h^* = \bar{s}_h^{\mathrm{ref}}$ when $\dot{\bar{\imath}}_h = 0$ and
$\bar{v}_h \neq 0$. -/
theorem converterLag_ode_iff {T : ℝ} (hT : T ≠ 0) (vh sref ih ih' : ℂ) :
    ((T : ℂ) * ih' = star (sref / vh) - ih ↔ ih' = converterLagRate T vh sref ih) ∧
    (vh ≠ 0 → converterLagRate T vh sref ih = 0 → vh * star ih = sref) := by
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  refine ⟨?_, ?_⟩
  · rw [converterLagRate_def, eq_div_iff hTc, mul_comm]
  · intro hvh h0
    rw [converterLagRate_def, div_eq_zero_iff] at h0
    have hsub : star (sref / vh) - ih = 0 := h0.resolve_right hTc
    have hih : ih = star (sref / vh) := (sub_eq_zero.mp hsub).symm
    rw [hih, star_star, mul_div_cancel₀ _ hvh]

/-- Complex power rate $\dot{\bar{s}}_h = \dot{p}_h + \jmath \dot{q}_h$ of the CIG Control 1 scheme
(frequency-droop active power $T_p \dot{p}_h = K_p (\omega^{\mathrm{ref}} - \omega_h) - p_h$ and
voltage-droop reactive power $T_q \dot{q}_h = K_q (v^{\mathrm{ref}} - v_h) - q_h$). -/
@[expose] noncomputable def cigControl1Rate (Tp Tq Kp Kq ωref vref ωh vh ph qh : ℝ) : ℂ :=
  (((Kp * (ωref - ωh) - ph) / Tp : ℝ) : ℂ) +
    (((Kq * (vref - vh) - qh) / Tq : ℝ) : ℂ) * Complex.I

/-- Unfolding lemma for `cigControl1Rate`. -/
theorem cigControl1Rate_def (Tp Tq Kp Kq ωref vref ωh vh ph qh : ℝ) :
    cigControl1Rate Tp Tq Kp Kq ωref vref ωh vh ph qh =
      (((Kp * (ωref - ωh) - ph) / Tp : ℝ) : ℂ) +
        (((Kq * (vref - vh) - qh) / Tq : ℝ) : ℂ) * Complex.I :=
  rfl

/-- Complex power rate $\dot{\bar{s}}_h = \dot{p}_h + \jmath \dot{q}_h$ of the CIG Control 2 scheme
(simultaneous active and reactive frequency droop:
$T_p \dot{p}_h = K_p (\omega^{\mathrm{ref}} - \omega_h) - p_h$ and
$T_q \dot{q}_h = K_q (\omega^{\mathrm{ref}} - \omega_h) - q_h$). -/
@[expose] noncomputable def cigControl2Rate (Tp Tq Kp Kq ωref ωh ph qh : ℝ) : ℂ :=
  (((Kp * (ωref - ωh) - ph) / Tp : ℝ) : ℂ) +
    (((Kq * (ωref - ωh) - qh) / Tq : ℝ) : ℂ) * Complex.I

/-- Unfolding lemma for `cigControl2Rate`. -/
theorem cigControl2Rate_def (Tp Tq Kp Kq ωref ωh ph qh : ℝ) :
    cigControl2Rate Tp Tq Kp Kq ωref ωh ph qh =
      (((Kp * (ωref - ωh) - ph) / Tp : ℝ) : ℂ) +
        (((Kq * (ωref - ωh) - qh) / Tq : ℝ) : ℂ) * Complex.I :=
  rfl

/-- Equivalence between the scalar Control 1 droop ODEs
$T_p \dot{p}_h = K_p (\omega^{\mathrm{ref}} - \omega_h) - p_h$,
$T_q \dot{q}_h = K_q (v^{\mathrm{ref}} - v_h) - q_h$ and the complex power rate `cigControl1Rate`
when $T_p \neq 0$ and $T_q \neq 0$. -/
theorem cigControl1_ode_iff {Tp Tq : ℝ} (hTp : Tp ≠ 0) (hTq : Tq ≠ 0)
    (Kp Kq ωref vref ωh vh ph qh ph' qh' : ℝ) :
    (Tp * ph' = Kp * (ωref - ωh) - ph ∧ Tq * qh' = Kq * (vref - vh) - qh) ↔
      (ph' : ℂ) + (qh' : ℂ) * Complex.I =
        cigControl1Rate Tp Tq Kp Kq ωref vref ωh vh ph qh := by
  rw [cigControl1Rate_def]
  constructor
  · rintro ⟨hp, hq⟩
    have hp' : ph' = (Kp * (ωref - ωh) - ph) / Tp := by
      rw [eq_div_iff hTp]; linarith
    have hq' : qh' = (Kq * (vref - vh) - qh) / Tq := by
      rw [eq_div_iff hTq]; linarith
    rw [hp', hq']
  · intro heq
    have hre := congr_arg Complex.re heq
    have him := congr_arg Complex.im heq
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one,
      zero_add] at hre him
    refine ⟨?_, ?_⟩
    · rw [hre, mul_div_cancel₀ _ hTp]
    · rw [him, mul_div_cancel₀ _ hTq]

/-- Equivalence between the scalar Control 2 frequency-droop ODEs
$T_p \dot{p}_h = K_p (\omega^{\mathrm{ref}} - \omega_h) - p_h$,
$T_q \dot{q}_h = K_q (\omega^{\mathrm{ref}} - \omega_h) - q_h$ and `cigControl2Rate` when
$T_p \neq 0$ and $T_q \neq 0$. -/
theorem cigControl2_ode_iff {Tp Tq : ℝ} (hTp : Tp ≠ 0) (hTq : Tq ≠ 0)
    (Kp Kq ωref ωh ph qh ph' qh' : ℝ) :
    (Tp * ph' = Kp * (ωref - ωh) - ph ∧ Tq * qh' = Kq * (ωref - ωh) - qh) ↔
      (ph' : ℂ) + (qh' : ℂ) * Complex.I =
        cigControl2Rate Tp Tq Kp Kq ωref ωh ph qh := by
  rw [cigControl2Rate_def]
  constructor
  · rintro ⟨hp, hq⟩
    have hp' : ph' = (Kp * (ωref - ωh) - ph) / Tp := by
      rw [eq_div_iff hTp]; linarith
    have hq' : qh' = (Kq * (ωref - ωh) - qh) / Tq := by
      rw [eq_div_iff hTq]; linarith
    rw [hp', hq']
  · intro heq
    have hre := congr_arg Complex.re heq
    have him := congr_arg Complex.im heq
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one,
      zero_add] at hre him
    refine ⟨?_, ?_⟩
    · rw [hre, mul_div_cancel₀ _ hTp]
    · rw [him, mul_div_cancel₀ _ hTq]

/-- Linear sensitivity decomposition of the Control 1 and Control 2 CIG complex power rates with
respect to $(\varrho_h, \omega_h)$, matching the Jacobian structure
$\dot{p}_h = P_{\omega,hh} \omega_h + b_{p,h}$ and $\dot{q}_h = Q_{\omega,hh} \omega_h + b_{q,h}$
inserted into $\mathbf{A} \boldsymbol{\chi} = \mathbf{b}$ and the master complex power balance. -/
theorem cig_master_eq_balance {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ} {ρ ω : Fin n → ℝ}
    (h : Fin n) {Tp Tq : ℝ} (hTp : Tp ≠ 0) (hTq : Tq ≠ 0)
    (Kp Kq ωref vref vh ph qh : ℝ) :
    let sh : ℂ := (ph : ℂ) + (qh : ℂ) * Complex.I
    let η : Fin n → ℂ := fun k ↦ complexFreq (ρ k) (ω k)
    (cigControl1Rate Tp Tq Kp Kq ωref vref (ω h) vh ph qh - sh * η h =
        ∑ k : Fin n, S h k * star (η k) ↔
      (((-Kp / Tp) * ω h + (Kp * ωref - ph) / Tp : ℝ) : ℂ) +
        (((Kq * (vref - vh) - qh) / Tq : ℝ) : ℂ) * Complex.I - sh * η h =
        ∑ k : Fin n, S h k * star (η k)) ∧
    (cigControl2Rate Tp Tq Kp Kq ωref (ω h) ph qh - sh * η h =
        ∑ k : Fin n, S h k * star (η k) ↔
      (((-Kp / Tp) * ω h + (Kp * ωref - ph) / Tp : ℝ) : ℂ) +
        (((-Kq / Tq) * ω h + (Kq * ωref - qh) / Tq : ℝ) : ℂ) * Complex.I - sh * η h =
        ∑ k : Fin n, S h k * star (η k)) := by
  intro sh η
  have hp_lin : (Kp * (ωref - ω h) - ph) / Tp = (-Kp / Tp) * ω h + (Kp * ωref - ph) / Tp := by
    field_simp [hTp]; ring
  have hq_lin : (Kq * (ωref - ω h) - qh) / Tq = (-Kq / Tq) * ω h + (Kq * ωref - qh) / Tq := by
    field_simp [hTq]; ring
  refine ⟨?_, ?_⟩
  · rw [cigControl1Rate_def, hp_lin]
  · rw [cigControl2Rate_def, hp_lin, hq_lin]

/-- Non-equivalence between the reactive-power voltage droop of Control 1 (`cigControl1Rate`) and
the reactive-power frequency droop of Control 2 (`cigControl2Rate`) whenever $T_q \neq 0$,
$K_q \neq 0$, and $v^{\mathrm{ref}} - v_h \neq \omega^{\mathrm{ref}} - \omega_h$. -/
theorem counterexample_cig_control1_vs_control2 :
    cigControl1Rate 1 1 1 1 0 1 1 1 0 0 ≠ cigControl2Rate 1 1 1 1 0 1 0 0 := by
  intro hcontra
  have him := congr_arg Complex.im hcontra
  simp [cigControl1Rate_def, cigControl2Rate_def] at him

end Papers.arxiv_2105_07769
