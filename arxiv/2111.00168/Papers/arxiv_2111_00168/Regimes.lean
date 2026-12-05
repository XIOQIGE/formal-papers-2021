module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. O. Fatoyinbo, R. G. Brown, D. J. W.
   Simpson, B. van Brunt, "Pattern Formation in a Spatially-Extended Model of Pacemaker Dynamics
   in Smooth Muscle Cells", arXiv:2111.00168 (v1), https://arxiv.org/abs/2111.00168. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00168.LinearStability
public import Papers.arxiv_2111_00168.SingleCell
public import Papers.arxiv_2111_00168.TravellingWave

/-!
# Concrete Parameter Regimes, Initial Perturbations, and Travelling-Wave Spectral Synthesis

This module formalizes, under standard Lean axioms, the concrete parameter-regime proofs and
end-to-end synthesis connecting single-cell equilibrium stability, spatial diffusivity rescaling,
initial perturbation symmetry, absence of Turing instability, and travelling-wave Jacobian
hyperbolic eigenvalue counts across the simulation regimes of `arXiv:2111.00168v1`:

1. **Potassium half-activation (`\bar{v}_3`) sweep regimes (`fig53aParams`, `fig53fParams`)**:
   rigorous rational Taylor enclosures proving that both `fig53aParams` ($\bar{v}_3 = -0.3462$) and
   `fig53fParams` ($\bar{v}_3 = -0.05565$) admit linearly stable single-cell equilibria (locally
   asymptotically stable for the $D = 0$ ODE and free of Turing instability for all $D > 0$).
2. **Simulation constants, initial perturbations, and diffusivity rescaling**:
   `simDiffusivity` ($D = 0.0001$), `gaussAmp` ($A_0 = 0.3$), `gaussWidth` ($\sigma = 0.1$),
   `linearSlope` ($\varepsilon = 0.025$), `pulseWaveSpeed` ($c = 0.006116$), and `frontWaveSpeed`
   ($c = 0.0043$), together with symmetry, positivity, decay, and unit-diffusivity rescaling
   (`[-L, L]` at $D = 0.0001$ to `[-100 L, 100 L]` at $D = 1$).
3. **End-to-end travelling-wave Jacobian spectral synthesis (`pulseParams`, `frontParams`)**:
   hyperbolic `(1, 2)` forward / `(2, 1)` backward eigenvalue counts at the lower stable node of
   `pulseParams` ($\bar{v}_1 = -0.24, \psi = 0.1$) and at both outer stable equilibria of
   `frontParams` ($\bar{v}_1 = -0.24, \psi = 0.5$), alongside the `(2, 1)` forward eigenvalue
   count at the middle dissipative saddle of `frontParams`.

## Main declarations

* **Concrete $\bar{v}_3$ equilibrium and stability theorems**:
  `exists_stableEquilibrium_fig53aParams`, `exists_stableEquilibrium_fig53fParams`.
* **Simulation constants, perturbation properties, and diffusivity rescaling**:
  `simDiffusivity`, `gaussAmp`, `gaussWidth`, `linearSlope`, `pulseWaveSpeed`, `frontWaveSpeed`,
  `perturbedInitialV_gaussian_symm`, `perturbedInitialV_gaussian_bounds`,
  `tendsto_perturbedInitialV_gaussian_atTop`, `tendsto_perturbedInitialV_gaussian_atBot`,
  `perturbedInitialV_linear_zero_and_anti`, `simDiffusivity_rescale_unit_iff`.
* **Travelling-wave Jacobian spectral synthesis for pulses and fronts**:
  `pulseParams_travellingWave_hyperbolicity`, `frontParams_travellingWave_heteroclinic_spectra`.

## Source correspondence

- `BMB_II.tex`:
  - `\label{sec:3}`, `\label{fig:SPT_v3}`: stable
    equilibria below $\mathrm{HB}_1$ ($\bar{v}_3 = -0.3462$) and above $\mathrm{HB}_2$
    ($\bar{v}_3 = -0.05565$).
  - `\label{sec:5}`, `\label{eq:init2}`: diffusivity
    $D = 0.0001$, linear spatial rescaling of $D > 0$, Gaussian perturbation ($A_0 = 0.3$,
    $\sigma = 0.1$), and linear perturbation ($\varepsilon = 0.025$).
  - `\label{sec:6}`, `\label{fig:front}`: travelling
    pulse speed $c = 0.006116$ at $\psi = 0.1$, travelling front speed $c = 0.0043$ at $\psi = 0.5$,
    and hyperbolic eigenvalue counts of the travelling-wave Jacobian at the asymptotic equilibria.

## Formalization Notes

- As formalized in `TravellingWave.lean` and instantiated concretely in
  `pulseParams_travellingWave_hyperbolicity` and `frontParams_travellingWave_heteroclinic_spectra`,
  at `simDiffusivity = 0.0001` and positive wave speeds `pulseWaveSpeed = 0.006116` and
  `frontWaveSpeed = 0.0043`, the linearly stable asymptotic equilibria of `pulseParams` and
  `frontParams` have `1` negative real eigenvalue and `2` eigenvalues with positive real part in
  forward $\zeta = X - c\tau$ (and `2` stable, `1` unstable in backward $\zeta$). See
  `README.md#formalization-notes`.
-/

@[expose] public noncomputable section

open Filter Matrix Set Topology

namespace Papers.arxiv_2111_00168

/-! ### 1. Rational Taylor Enclosures and Concrete `\bar{v}_3` Equilibrium Stability -/

@[simp] private lemma fig53aParams_gL : fig53aParams.gL = 25 / 100 := rfl
@[simp] private lemma fig53aParams_gK : fig53aParams.gK = 1 := rfl
@[simp] private lemma fig53aParams_gCa : fig53aParams.gCa = 4997 / 10000 := rfl
@[simp] private lemma fig53aParams_vL : fig53aParams.vL = -875 / 1000 := rfl
@[simp] private lemma fig53aParams_vK : fig53aParams.vK = -1125 / 1000 := rfl
@[simp] private lemma fig53aParams_vCa : fig53aParams.vCa = 1 := rfl
@[simp] private lemma fig53aParams_v1 : fig53aParams.v1 = -2813 / 10000 := rfl
@[simp] private lemma fig53aParams_v2 : fig53aParams.v2 = 3125 / 10000 := rfl
@[simp] private lemma fig53aParams_v3 : fig53aParams.v3 = -3462 / 10000 := rfl
@[simp] private lemma fig53aParams_v4 : fig53aParams.v4 = 1812 / 10000 := rfl
@[simp] private lemma fig53aParams_psi : fig53aParams.psi = 1665 / 10000 := rfl

@[simp] private lemma fig53fParams_gL : fig53fParams.gL = 25 / 100 := rfl
@[simp] private lemma fig53fParams_gK : fig53fParams.gK = 1 := rfl
@[simp] private lemma fig53fParams_gCa : fig53fParams.gCa = 4997 / 10000 := rfl
@[simp] private lemma fig53fParams_vL : fig53fParams.vL = -875 / 1000 := rfl
@[simp] private lemma fig53fParams_vK : fig53fParams.vK = -1125 / 1000 := rfl
@[simp] private lemma fig53fParams_vCa : fig53fParams.vCa = 1 := rfl
@[simp] private lemma fig53fParams_v1 : fig53fParams.v1 = -2813 / 10000 := rfl
@[simp] private lemma fig53fParams_v2 : fig53fParams.v2 = 3125 / 10000 := rfl
@[simp] private lemma fig53fParams_v3 : fig53fParams.v3 = -5565 / 100000 := rfl
@[simp] private lemma fig53fParams_v4 : fig53fParams.v4 = 1812 / 10000 := rfl
@[simp] private lemma fig53fParams_psi : fig53fParams.psi = 1665 / 10000 := rfl

private def taylorExpLo (z : ℝ) : ℝ :=
  1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 + z ^ 6 / 720
private def taylorExpHi (z : ℝ) : ℝ := taylorExpLo z + z ^ 7 / 4410

private lemma taylorExp_bounds {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    taylorExpLo z ≤ Real.exp z ∧ Real.exp z ≤ taylorExpHi z := by
  have hsum : (∑ m ∈ Finset.range 7, z ^ m / (m.factorial : ℝ)) = taylorExpLo z := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num [taylorExpLo]
  refine ⟨by rw [← hsum]; exact Real.sum_le_exp_of_nonneg hz0 7, ?_⟩
  have hb := Real.exp_bound' hz0 hz1 (n := 7) (by norm_num)
  rw [hsum] at hb
  exact hb.trans_eq (by norm_num [taylorExpHi, Nat.factorial]; ring)

private lemma exp_pow_box {y r_lo r_hi : ℝ} {k : ℕ} (hk : k ≠ 0)
    (hy0 : 0 ≤ y) (hyk : y / k ≤ 1) (hr_pos : 0 ≤ r_lo) (hr_lo : r_lo ≤ taylorExpLo (y / k))
    (hr_hi : taylorExpHi (y / k) ≤ r_hi) :
    r_lo ^ k ≤ Real.exp y ∧ Real.exp y ≤ r_hi ^ k := by
  obtain ⟨hlo, hhi⟩ := taylorExp_bounds (div_nonneg hy0 (Nat.cast_nonneg k)) hyk
  rw [← mul_div_cancel₀ y (Nat.cast_ne_zero.mpr hk), Real.exp_nat_mul]
  exact ⟨pow_le_pow_left₀ hr_pos (hr_lo.trans hlo) k,
    pow_le_pow_left₀ (Real.exp_nonneg _) (hhi.trans hr_hi) k⟩

private def sigmoidHalf (u : ℝ) : ℝ := (1 / 2) * (1 + Real.tanh u)

private lemma sigmoidHalf_eq_inv (u : ℝ) : sigmoidHalf u = (1 + Real.exp (-2 * u))⁻¹ := by
  have he1 : Real.exp u * Real.exp (-2 * u) = Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hden1 : (Real.exp u + Real.exp (-u)) ≠ 0 :=
    (add_pos (Real.exp_pos u) (Real.exp_pos (-u))).ne'
  have hden2 : (1 + Real.exp (-2 * u)) ≠ 0 := by linarith [Real.exp_pos (-2 * u)]
  rw [sigmoidHalf, Real.tanh_eq, ← one_div, eq_div_iff hden2]
  field_simp [hden1]; rw [show -(2 * u) = -2 * u by ring]; linear_combination 2 * he1

private lemma sigmoidHalf_neg (u : ℝ) : sigmoidHalf (-u) = 1 - sigmoidHalf u := by
  rw [sigmoidHalf, sigmoidHalf, Real.tanh_neg]; ring

private lemma mInf_box_neg (p : MorrisLecarParams) (V mlo mhi r_lo r_hi : ℝ) (k : ℕ)
    (hcert : (V - p.v1) / p.v2 ≤ 0 ∧ (-2 * ((V - p.v1) / p.v2)) / k ≤ 1 ∧
      0 ≤ r_lo ∧ r_lo ≤ taylorExpLo ((-2 * ((V - p.v1) / p.v2)) / k) ∧
      taylorExpHi ((-2 * ((V - p.v1) / p.v2)) / k) ≤ r_hi ∧
      0 ≤ mlo ∧ mlo * (1 + r_hi ^ k) ≤ 1 ∧ 1 ≤ mhi * (1 + r_lo ^ k) := by
        norm_num [taylorExpLo, taylorExpHi])
    (hk : k ≠ 0 := by decide) : mlo ≤ p.mInf V ∧ p.mInf V ≤ mhi := by
  rcases hcert with ⟨hu, hyk, hr_pos, hr_lo, hr_hi, hmlo0, hmlo, hmhi⟩
  obtain ⟨he_lo, he_hi⟩ := exp_pow_box hk (by linarith) hyk hr_pos hr_lo hr_hi
  have hden : 0 < 1 + Real.exp (-2 * ((V - p.v1) / p.v2)) := by
    linarith [Real.exp_pos (-2 * ((V - p.v1) / p.v2))]
  have hden_lo : 0 < 1 + r_lo ^ k := by positivity
  have hmhi0 : 0 < mhi := by nlinarith
  change mlo ≤ sigmoidHalf ((V - p.v1) / p.v2) ∧ sigmoidHalf ((V - p.v1) / p.v2) ≤ mhi
  rw [sigmoidHalf_eq_inv, ← one_div]
  exact ⟨(le_div_iff₀ hden).mpr (by nlinarith), (div_le_iff₀ hden).mpr (by nlinarith)⟩

private lemma mInf_box_pos (p : MorrisLecarParams) (V mlo mhi r_lo r_hi : ℝ) (k : ℕ)
    (hcert : 0 ≤ (V - p.v1) / p.v2 ∧ (2 * ((V - p.v1) / p.v2)) / k ≤ 1 ∧
      0 ≤ r_lo ∧ r_lo ≤ taylorExpLo ((2 * ((V - p.v1) / p.v2)) / k) ∧
      taylorExpHi ((2 * ((V - p.v1) / p.v2)) / k) ≤ r_hi ∧
      mlo * (1 + r_lo ^ k) ≤ r_lo ^ k ∧ 0 ≤ mhi ∧ r_hi ^ k ≤ mhi * (1 + r_hi ^ k) := by
        norm_num [taylorExpLo, taylorExpHi])
    (hk : k ≠ 0 := by decide) : mlo ≤ p.mInf V ∧ p.mInf V ≤ mhi := by
  rcases hcert with ⟨hu, hyk, hr_pos, hr_lo, hr_hi, hmlo, hmhi0, hmhi⟩
  obtain ⟨he_lo, he_hi⟩ := exp_pow_box hk (by linarith) hyk hr_pos hr_lo hr_hi
  let u := (V - p.v1) / p.v2
  have hinv : sigmoidHalf u = Real.exp (2 * u) / (1 + Real.exp (2 * u)) := by
    have h := sigmoidHalf_neg u
    rw [sigmoidHalf_eq_inv, show -2 * (-u) = 2 * u by ring] at h
    have hden : (1 + Real.exp (2 * u)) ≠ 0 := by linarith [Real.exp_pos (2 * u)]
    rw [show sigmoidHalf u = 1 - (1 + Real.exp (2 * u))⁻¹ by linarith]; field_simp [hden]; ring
  change mlo ≤ sigmoidHalf u ∧ sigmoidHalf u ≤ mhi
  rw [hinv]
  have hden : 0 < 1 + Real.exp (2 * u) := by linarith [Real.exp_pos (2 * u)]
  have hA : 0 ≤ r_lo ^ k := pow_nonneg hr_pos k
  refine ⟨(le_div_iff₀ hden).mpr ?_, (div_le_iff₀ hden).mpr ?_⟩
  · have hmlo_le_one : mlo ≤ 1 := by
      by_contra hgt; linarith [show r_lo ^ k < mlo * (1 + r_lo ^ k) by nlinarith]
    nlinarith
  · by_cases h1 : mhi ≤ 1 <;> nlinarith [Real.exp_pos (2 * u)]

private lemma nInf_box_neg (p : MorrisLecarParams) (V nlo nhi r_lo r_hi : ℝ) (k : ℕ)
    (hcert : (V - p.v3) / p.v4 ≤ 0 ∧ (-2 * ((V - p.v3) / p.v4)) / k ≤ 1 ∧
      0 ≤ r_lo ∧ r_lo ≤ taylorExpLo ((-2 * ((V - p.v3) / p.v4)) / k) ∧
      taylorExpHi ((-2 * ((V - p.v3) / p.v4)) / k) ≤ r_hi ∧
      0 ≤ nlo ∧ nlo * (1 + r_hi ^ k) ≤ 1 ∧ 1 ≤ nhi * (1 + r_lo ^ k) := by
        norm_num [taylorExpLo, taylorExpHi])
    (hk : k ≠ 0 := by decide) : nlo ≤ p.nInf V ∧ p.nInf V ≤ nhi := by
  rcases hcert with ⟨hu, hyk, hr_pos, hr_lo, hr_hi, hnlo0, hnlo, hnhi⟩
  obtain ⟨he_lo, he_hi⟩ := exp_pow_box hk (by linarith) hyk hr_pos hr_lo hr_hi
  have hden : 0 < 1 + Real.exp (-2 * ((V - p.v3) / p.v4)) := by
    linarith [Real.exp_pos (-2 * ((V - p.v3) / p.v4))]
  have hden_lo : 0 < 1 + r_lo ^ k := by positivity
  have hnhi0 : 0 < nhi := by nlinarith
  change nlo ≤ sigmoidHalf ((V - p.v3) / p.v4) ∧ sigmoidHalf ((V - p.v3) / p.v4) ≤ nhi
  rw [sigmoidHalf_eq_inv, ← one_div]
  exact ⟨(le_div_iff₀ hden).mpr (by nlinarith), (div_le_iff₀ hden).mpr (by nlinarith)⟩

private lemma interval_equilibrium_stability {p : MorrisLecarParams} {a b : ℝ}
    {ma_lo ma_hi mb_lo mb_hi na_lo na_hi nb_lo nb_hi : ℝ}
    (hp : 0 < p.gL ∧ 0 < p.gK ∧ 0 < p.gCa ∧ 0 < p.v2 ∧ 0 < p.v4 ∧ 0 < p.psi ∧
      p.vK ≤ a ∧ a < b ∧ b ≤ p.v3 ∧ p.v3 ≤ p.vCa)
    (hbounds : 0 ≤ ma_lo ∧ mb_hi ≤ 1 ∧ 0 ≤ na_lo ∧ nb_hi ≤ 1)
    (hma : ma_lo ≤ p.mInf a ∧ p.mInf a ≤ ma_hi) (hmb : mb_lo ≤ p.mInf b ∧ p.mInf b ≤ mb_hi)
    (hna : na_lo ≤ p.nInf a ∧ p.nInf a ≤ na_hi) (hnb : nb_lo ≤ p.nInf b ∧ p.nInf b ≤ nb_hi)
    (hIa : 0 < -p.gL * (a - p.vL) - p.gK * na_hi * (a - p.vK) + p.gCa * ma_lo * (p.vCa - a))
    (hIb : -p.gL * (b - p.vL) - p.gK * nb_lo * (b - p.vK) + p.gCa * mb_hi * (p.vCa - b) < 0)
    (hfV_ub : -p.gL - p.gK * na_lo +
      (p.gCa / (2 * p.v2)) * (4 * mb_hi * (1 - ma_lo)) * (p.vCa - a) - p.gCa * ma_lo < p.psi)
    (hd_ub : -p.gL - p.gK * na_lo +
      (p.gCa / (2 * p.v2)) * (4 * mb_hi * (1 - ma_lo)) * (p.vCa - a) - p.gCa * ma_lo -
      (p.gK / (2 * p.v4)) * (a - p.vK) * (4 * na_lo * (1 - nb_hi)) < 0) :
    ∃ Vstar Nstar : ℝ,
      Vstar ∈ Set.Ioo a b ∧
      p.IsLinearlyStableEquilibrium Vstar Nstar ∧
      ODE.IsLocallyAsymptoticallyStable p.reactionVec (Vstar, Nstar) ∧
      ¬ HasTuringInstability p Vstar Nstar := by
  rcases hp with ⟨hgL, hgK, hgCa, hv2, hv4, hpsi, hvK, hab, hbv3, hv3Ca⟩
  rcases hbounds with ⟨hma0, hmb1, hna0, hnb1⟩
  have hIa_pos : 0 < p.steadyCurrent a := by
    rw [p.steadyCurrent_def, p.voltageReaction_def]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hna.2 hgK.le)
        (show 0 ≤ a - p.vK by linarith),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hma.1 hgCa.le)
        (show 0 ≤ p.vCa - a by linarith)]
  have hIb_neg : p.steadyCurrent b < 0 := by
    rw [p.steadyCurrent_def, p.voltageReaction_def]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnb.1 hgK.le)
        (show 0 ≤ b - p.vK by linarith),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmb.2 hgCa.le)
        (show 0 ≤ p.vCa - b by linarith)]
  obtain ⟨Vstar, hV_mem, hI_zero⟩ := intermediate_value_Ioo' hab.le
    p.contDiff_steadyCurrent.continuous.continuousOn ⟨hIb_neg, hIa_pos⟩
  have hm_lo : ma_lo ≤ p.mInf Vstar := hma.1.trans ((p.strictMono_mInf hv2).monotone hV_mem.1.le)
  have hm_hi : p.mInf Vstar ≤ mb_hi := ((p.strictMono_mInf hv2).monotone hV_mem.2.le).trans hmb.2
  have hn_lo : na_lo ≤ p.nInf Vstar := hna.1.trans ((p.strictMono_nInf hv4).monotone hV_mem.1.le)
  have hn_hi : p.nInf Vstar ≤ nb_hi := ((p.strictMono_nInf hv4).monotone hV_mem.2.le).trans hnb.2
  have hm0 : 0 ≤ p.mInf Vstar := (p.mInf_pos Vstar).le
  have hm1 : 0 ≤ 1 - p.mInf Vstar := sub_nonneg.mpr (p.mInf_lt_one Vstar).le
  have hn0 : 0 ≤ p.nInf Vstar := (p.nInf_pos Vstar).le
  have hn1 : 0 ≤ 1 - p.nInf Vstar := sub_nonneg.mpr (p.nInf_lt_one Vstar).le
  have hsm_hi : 4 * p.mInf Vstar * (1 - p.mInf Vstar) ≤ 4 * mb_hi * (1 - ma_lo) := by
    linarith [mul_le_mul hm_hi (show 1 - p.mInf Vstar ≤ 1 - ma_lo by linarith) hm1 (by linarith)]
  have hsn_lo : 4 * na_lo * (1 - nb_hi) ≤ 4 * p.nInf Vstar * (1 - p.nInf Vstar) := by
    linarith [mul_le_mul hn_lo (show 1 - nb_hi ≤ 1 - p.nInf Vstar by linarith) (by linarith) hn0]
  have hfV_eq : p.fV Vstar (p.nInf Vstar) = -p.gL - p.gK * p.nInf Vstar +
      (p.gCa / (2 * p.v2)) * (4 * p.mInf Vstar * (1 - p.mInf Vstar)) * (p.vCa - Vstar) -
      p.gCa * p.mInf Vstar := by
    rw [p.fV_def, p.mInf_def]; ring
  have hgCa_v2 : 0 ≤ p.gCa / (2 * p.v2) := by positivity
  have hfV_le : p.fV Vstar (p.nInf Vstar) ≤ -p.gL - p.gK * na_lo +
      (p.gCa / (2 * p.v2)) * (4 * mb_hi * (1 - ma_lo)) * (p.vCa - a) - p.gCa * ma_lo := by
    rw [hfV_eq]
    have hmul := mul_le_mul hsm_hi (show p.vCa - Vstar ≤ p.vCa - a by linarith [hV_mem.1])
      (by linarith [hV_mem.2])
      (mul_nonneg (mul_nonneg (by norm_num) (by linarith [hmb.1])) (by linarith))
    linarith [mul_le_mul_of_nonneg_left hmul hgCa_v2,
      mul_le_mul_of_nonneg_left hn_lo hgK.le, mul_le_mul_of_nonneg_left hm_lo hgCa.le]
  have hd_eq : deriv p.steadyCurrent Vstar = p.fV Vstar (p.nInf Vstar) -
      (p.gK / (2 * p.v4)) * (Vstar - p.vK) * (4 * p.nInf Vstar * (1 - p.nInf Vstar)) := by
    rw [(p.hasDerivAt_steadyCurrent hv2.ne' hv4.ne' Vstar).deriv, p.fN_def, p.nInf_def]; ring
  have hgK_v4 : 0 ≤ p.gK / (2 * p.v4) := by positivity
  have hd_neg : deriv p.steadyCurrent Vstar < 0 := by
    rw [hd_eq]
    have hmul := mul_le_mul (show a - p.vK ≤ Vstar - p.vK by linarith [hV_mem.1]) hsn_lo
      (mul_nonneg (by positivity) (by linarith)) (by linarith [hV_mem.1])
    linarith [mul_le_mul_of_nonneg_left hmul hgK_v4]
  have heq : p.IsSingleCellEquilibrium Vstar (p.nInf Vstar) :=
    (p.isSingleCellEquilibrium_iff_steadyCurrent_eq_zero hpsi.ne').mpr ⟨hI_zero, rfl⟩
  have htr : p.fV Vstar (p.nInf Vstar) + p.gN Vstar < 0 := by
    linarith [p.gN_le_neg_psi hpsi.le Vstar]
  have hdet : 0 < p.fV Vstar (p.nInf Vstar) * p.gN Vstar -
      p.fN Vstar * p.gV Vstar (p.nInf Vstar) := by
    rw [← p.det_reactionJacobian,
      p.det_reactionJacobian_nInf_pos_iff hpsi hv2.ne' hv4.ne' Vstar]
    exact hd_neg
  have hstab : p.IsLinearlyStableEquilibrium Vstar (p.nInf Vstar) :=
    MorrisLecarParams.isLinearlyStableEquilibrium_iff.mpr ⟨heq, htr, hdet⟩
  exact ⟨Vstar, p.nInf Vstar, hV_mem, hstab,
    hstab.isLocallyAsymptoticallyStable hv2.ne' hv4.ne',
    not_hasTuringInstability hpsi Vstar (p.nInf Vstar)⟩

/-- **Low-$\bar{v}_3$ stable equilibrium (`fig53aParams`, $\bar{v}_3 = -0.3462$)**: below the
supercritical Hopf bifurcation $\mathrm{HB}_1$, `fig53aParams` admits a linearly stable single-cell
equilibrium `(Vstar, Nstar)` with `Vstar ∈ (-84 / 125, -33 / 50)`, which is locally asymptotically
stable for $D = 0$ and free of Turing instability for all $D > 0$. -/
theorem exists_stableEquilibrium_fig53aParams :
    ∃ Vstar Nstar : ℝ,
      Vstar ∈ Set.Ioo (-84 / 125) (-33 / 50) ∧
      fig53aParams.IsLinearlyStableEquilibrium Vstar Nstar ∧
      ODE.IsLocallyAsymptoticallyStable fig53aParams.reactionVec (Vstar, Nstar) ∧
      ¬ HasTuringInstability fig53aParams Vstar Nstar := by
  have hma := mInf_box_neg fig53aParams (-84 / 125) (7580 / 100000) (7583 / 100000)
    (136691 / 100000) (136693 / 100000) 8
  have hmb := mInf_box_neg fig53aParams (-33 / 50) (8137 / 100000) (8139 / 100000)
    (135385 / 100000) (135387 / 100000) 8
  have hna := nInf_box_neg fig53aParams (-84 / 125) (2669 / 100000) (2672 / 100000)
    (156752 / 100000) (156754 / 100000) 8
  have hnb := nInf_box_neg fig53aParams (-33 / 50) (3035 / 100000) (3038 / 100000)
    (154178 / 100000) (154180 / 100000) 8
  exact interval_equilibrium_stability (by simp; norm_num) (by norm_num) hma hmb hna hnb
    (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)

/-- **High-$\bar{v}_3$ post-Hopf stable equilibrium (`fig53fParams`, $\bar{v}_3 = -0.05565$)**:
above the subcritical Hopf bifurcation $\mathrm{HB}_2$, `fig53fParams` admits a linearly stable
single-cell equilibrium `(Vstar, Nstar)` with `Vstar ∈ (-17 / 100, -4 / 25)`, which is locally
asymptotically stable for $D = 0$ and free of Turing instability for all $D > 0$. -/
theorem exists_stableEquilibrium_fig53fParams :
    ∃ Vstar Nstar : ℝ,
      Vstar ∈ Set.Ioo (-17 / 100) (-4 / 25) ∧
      fig53fParams.IsLinearlyStableEquilibrium Vstar Nstar ∧
      ODE.IsLocallyAsymptoticallyStable fig53fParams.reactionVec (Vstar, Nstar) ∧
      ¬ HasTuringInstability fig53fParams Vstar Nstar := by
  have hma := mInf_box_pos fig53fParams (-17 / 100) (6709 / 10000) (6710 / 10000)
    (142783 / 100000) (142785 / 100000) 2
  have hmb := mInf_box_pos fig53fParams (-4 / 25) (6848 / 10000) (6850 / 10000)
    (147426 / 100000) (147428 / 100000) 2
  have hna := nInf_box_neg fig53fParams (-17 / 100) (2205 / 10000) (2207 / 10000)
    (137098 / 100000) (137100 / 100000) 4
  have hnb := nInf_box_neg fig53fParams (-4 / 25) (2401 / 10000) (2403 / 10000)
    (133367 / 100000) (133369 / 100000) 4
  exact interval_equilibrium_stability (by simp; norm_num) (by norm_num) hma hmb hna hnb
    (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)

/-! ### 2. Simulation Constants, Initial Perturbations, and Diffusivity Rescaling -/

/-- Nondimensionalised diffusion coefficient $D = 0.0001$ used in the PDE simulations. -/
def simDiffusivity : ℝ := 1 / 10000

theorem simDiffusivity_def : simDiffusivity = 1 / 10000 := rfl

theorem simDiffusivity_pos : 0 < simDiffusivity := by
  rw [simDiffusivity_def]; norm_num

/-- Gaussian initial perturbation amplitude $A_0 = 0.3$. -/
def gaussAmp : ℝ := 3 / 10

theorem gaussAmp_def : gaussAmp = 3 / 10 := rfl

/-- Gaussian initial perturbation standard deviation $\sigma = 0.1$. -/
def gaussWidth : ℝ := 1 / 10

theorem gaussWidth_def : gaussWidth = 1 / 10 := rfl

/-- Linear initial perturbation slope $\varepsilon = 0.025$. -/
def linearSlope : ℝ := 25 / 1000

theorem linearSlope_def : linearSlope = 25 / 1000 := rfl

/-- Travelling-pulse wave speed $c = 0.006116$ found by shooting at $\psi = 0.1$. -/
def pulseWaveSpeed : ℝ := 6116 / 1000000

theorem pulseWaveSpeed_def : pulseWaveSpeed = 6116 / 1000000 := rfl

theorem pulseWaveSpeed_pos : 0 < pulseWaveSpeed := by
  rw [pulseWaveSpeed_def]; norm_num

/-- Travelling-front wave speed $c = 0.0043$ found by backward shooting at $\psi = 0.5$. -/
def frontWaveSpeed : ℝ := 43 / 10000

theorem frontWaveSpeed_def : frontWaveSpeed = 43 / 10000 := rfl

theorem frontWaveSpeed_pos : 0 < frontWaveSpeed := by
  rw [frontWaveSpeed_def]; norm_num

/-- Even spatial reflection symmetry of the paper's Gaussian initial condition
$V(X, 0) = V^* + A_0 \exp(-X^2 / (2 \sigma^2))$. -/
theorem perturbedInitialV_gaussian_symm (Vstar X : ℝ) :
    perturbedInitialV Vstar (gaussianPerturbation gaussAmp gaussWidth) (-X) =
      perturbedInitialV Vstar (gaussianPerturbation gaussAmp gaussWidth) X := by
  simp [gaussianPerturbation_neg]

/-- Pointwise bounds and peak value at `X = 0` for the paper's Gaussian initial condition:
`Vstar < V(X, 0) ≤ Vstar + 3 / 10` for all `X : ℝ` and `V(0, 0) = Vstar + 3 / 10`. -/
theorem perturbedInitialV_gaussian_bounds (Vstar X : ℝ) :
    Vstar < perturbedInitialV Vstar (gaussianPerturbation gaussAmp gaussWidth) X ∧
      perturbedInitialV Vstar (gaussianPerturbation gaussAmp gaussWidth) X ≤ Vstar + 3 / 10 ∧
      perturbedInitialV Vstar (gaussianPerturbation gaussAmp gaussWidth) 0 = Vstar + 3 / 10 := by
  have hpos : 0 < gaussianPerturbation gaussAmp gaussWidth X :=
    gaussianPerturbation_pos (by rw [gaussAmp_def]; norm_num) gaussWidth X
  have hle : gaussianPerturbation gaussAmp gaussWidth X ≤ 3 / 10 := by
    simpa [gaussAmp_def] using
      gaussianPerturbation_le (A0 := gaussAmp) (by rw [gaussAmp_def]; norm_num) gaussWidth X
  refine ⟨?_, ?_, ?_⟩
  · rw [perturbedInitialV_def]; linarith
  · rw [perturbedInitialV_def]; linarith
  · simp [gaussAmp_def]

/-- Far-field decay `V(X, 0) → Vstar` as `X → +∞` for the paper's Gaussian initial condition. -/
theorem tendsto_perturbedInitialV_gaussian_atTop (Vstar : ℝ) :
    Tendsto (perturbedInitialV Vstar (gaussianPerturbation gaussAmp gaussWidth))
      atTop (𝓝 Vstar) := by
  have hw : gaussWidth ≠ 0 := by rw [gaussWidth_def]; norm_num
  have h0 := (tendsto_const_nhds (x := Vstar)).add
    (tendsto_gaussianPerturbation_atTop gaussAmp hw)
  simpa only [funext (perturbedInitialV_def Vstar _), add_zero] using h0

/-- Far-field decay `V(X, 0) → Vstar` as `X → -∞` for the paper's Gaussian initial condition. -/
theorem tendsto_perturbedInitialV_gaussian_atBot (Vstar : ℝ) :
    Tendsto (perturbedInitialV Vstar (gaussianPerturbation gaussAmp gaussWidth))
      atBot (𝓝 Vstar) := by
  have hw : gaussWidth ≠ 0 := by rw [gaussWidth_def]; norm_num
  have h0 := (tendsto_const_nhds (x := Vstar)).add
    (tendsto_gaussianPerturbation_atBot gaussAmp hw)
  simpa only [funext (perturbedInitialV_def Vstar _), add_zero] using h0

/-- Center evaluation and odd antisymmetry around `Vstar` of the linear initial condition
$V(X, 0) = V^* + \varepsilon X$ with $\varepsilon = 0.025$. -/
theorem perturbedInitialV_linear_zero_and_anti (Vstar X : ℝ) :
    perturbedInitialV Vstar (linearPerturbation linearSlope) 0 = Vstar ∧
      perturbedInitialV Vstar (linearPerturbation linearSlope) (-X) - Vstar =
        -(perturbedInitialV Vstar (linearPerturbation linearSlope) X - Vstar) := by
  simp [linearPerturbation_def]

/-- Exact spatial rescaling equivalence between the paper's simulation diffusivity
`simDiffusivity = 0.0001` on `[-L, L]` and unit diffusivity `D = 1` on `[-100 * L, 100 * L]`. -/
theorem simDiffusivity_rescale_unit_iff (p : MorrisLecarParams) (L : ℝ) (I : Set ℝ)
    (V N : ℝ → ℝ → ℝ) :
    IsReactionDiffusionSolOn p 1 (100 * L) I
        (fun X τ ↦ V ((1 / 100 : ℝ) * X) τ) (fun X τ ↦ N ((1 / 100 : ℝ) * X) τ) ↔
      IsReactionDiffusionSolOn p simDiffusivity L I V N := by
  have hs1 : spatialScale 1 simDiffusivity = 100 := by
    rw [spatialScale_def, simDiffusivity_def, show (1 : ℝ) / (1 / 10000) = 100 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs2 : spatialScale simDiffusivity 1 = 1 / 100 := by
    rw [spatialScale_def, simDiffusivity_def, show (1 / 10000 : ℝ) / 1 = (1 / 100) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have heq := isReactionDiffusionSolOn_rescale_iff p simDiffusivity_pos zero_lt_one L I V N
  rwa [hs1, hs2] at heq

/-! ### 3. End-to-End Travelling-Wave Jacobian Spectral Synthesis -/

/-- **Pulse-regime spectral synthesis (`pulseParams`, `simDiffusivity`, `pulseWaveSpeed`)**:
at $\bar{v}_1 = -0.24$, $\psi = 0.1$, $D = 0.0001$, and $c = 0.006116$, the lower-branch stable
node `(Vlow, Nlow)` is free of Turing instability and its `3 × 3` travelling-wave Jacobian has
`1` negative real eigenvalue and `2` eigenvalues with positive real part in forward $\zeta$
(and `2` stable, `1` unstable eigenvalues for `-pulseWaveSpeed`). -/
theorem pulseParams_travellingWave_hyperbolicity :
    ∃ Vlow Nlow : ℝ,
      Vlow ∈ Set.Ioo (-75 / 100) (-74 / 100) ∧
      pulseParams.IsLinearlyStableEquilibrium Vlow Nlow ∧
      ¬ HasTuringInstability pulseParams Vlow Nlow ∧
      ((travellingWaveJacobian pulseParams simDiffusivity pulseWaveSpeed Vlow Nlow).charpoly.map
        (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ z.re < 0) = 1 ∧
      ((travellingWaveJacobian pulseParams simDiffusivity pulseWaveSpeed Vlow Nlow).charpoly.map
        (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ 0 < z.re) = 2 ∧
      ((travellingWaveJacobian pulseParams simDiffusivity (-pulseWaveSpeed) Vlow Nlow).charpoly.map
        (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ z.re < 0) = 2 ∧
      ((travellingWaveJacobian pulseParams simDiffusivity (-pulseWaveSpeed) Vlow Nlow).charpoly.map
        (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ 0 < z.re) = 1 := by
  obtain ⟨Vlow, Nlow, hV_mem, hstab, _⟩ := exists_stableNode_pulseParams
  obtain ⟨_, _, _, hfwd_neg, hfwd_pos, _⟩ :=
    travellingWaveJacobian_stable_one_neg_two_pos simDiffusivity_pos pulseWaveSpeed_pos hstab
  obtain ⟨_, _, _, hbwd_neg, hbwd_pos, _⟩ :=
    travellingWaveJacobian_neg_speed_two_neg_one_pos simDiffusivity_pos
      (neg_lt_zero.mpr pulseWaveSpeed_pos) hstab
  exact ⟨Vlow, Nlow, hV_mem, hstab,
    isBiophysical_pulseParams.not_hasTuringInstability Vlow Nlow,
    hfwd_neg, hfwd_pos, hbwd_neg, hbwd_pos⟩

/-- **Front-regime heteroclinic spectral synthesis (`frontParams`, `simDiffusivity`,
`frontWaveSpeed`)**: at $\bar{v}_1 = -0.24$, $\psi = 0.5$, $D = 0.0001$, and $c = 0.0043$,
both outer linearly stable equilibria `(Vlow, Nlow)` and `(Vhigh, Nhigh)` have `(1, 2)`
stable/unstable eigenvalue counts in forward $\zeta$ and `(2, 1)` in backward $\zeta$, while the
middle dissipative saddle `(Vmid, Nmid)` has `(2, 1)` stable/unstable eigenvalue counts in forward
$\zeta$. -/
theorem frontParams_travellingWave_heteroclinic_spectra :
    ∃ Vlow Nlow Vmid Nmid Vhigh Nhigh : ℝ,
      Vlow < Vmid ∧ Vmid < Vhigh ∧
      frontParams.IsLinearlyStableEquilibrium Vlow Nlow ∧
      frontParams.IsLinearlyStableEquilibrium Vhigh Nhigh ∧
      frontParams.IsSingleCellEquilibrium Vmid Nmid ∧
      ((travellingWaveJacobian frontParams simDiffusivity frontWaveSpeed Vlow Nlow).charpoly.map
        (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ z.re < 0) = 1 ∧
      ((travellingWaveJacobian frontParams simDiffusivity frontWaveSpeed Vlow Nlow).charpoly.map
        (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ 0 < z.re) = 2 ∧
      ((travellingWaveJacobian frontParams simDiffusivity frontWaveSpeed Vhigh Nhigh).charpoly.map
        (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ z.re < 0) = 1 ∧
      ((travellingWaveJacobian frontParams simDiffusivity frontWaveSpeed Vhigh Nhigh).charpoly.map
        (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ 0 < z.re) = 2 ∧
      ((travellingWaveJacobian frontParams simDiffusivity (-frontWaveSpeed) Vhigh
        Nhigh).charpoly.map (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ z.re < 0) = 2 ∧
      ((travellingWaveJacobian frontParams simDiffusivity (-frontWaveSpeed) Vhigh
        Nhigh).charpoly.map (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ 0 < z.re) = 1 ∧
      ((travellingWaveJacobian frontParams simDiffusivity frontWaveSpeed Vmid Nmid).charpoly.map
        (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ z.re < 0) = 2 ∧
      ((travellingWaveJacobian frontParams simDiffusivity frontWaveSpeed Vmid Nmid).charpoly.map
        (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ 0 < z.re) = 1 := by
  obtain ⟨Vlow, Nlow, Vmid, Nmid, Vhigh, Nhigh, _, _, _, hVM, hMH,
    hstabL, hstabH, heqM, htrM, hdetM, _⟩ := exists_bistable_and_saddle_frontParams
  obtain ⟨_, _, _, hL_neg, hL_pos, _⟩ :=
    travellingWaveJacobian_stable_one_neg_two_pos simDiffusivity_pos frontWaveSpeed_pos hstabL
  obtain ⟨_, _, _, hH_neg, hH_pos, _⟩ :=
    travellingWaveJacobian_stable_one_neg_two_pos simDiffusivity_pos frontWaveSpeed_pos hstabH
  obtain ⟨_, _, _, hHb_neg, hHb_pos, _⟩ :=
    travellingWaveJacobian_neg_speed_two_neg_one_pos simDiffusivity_pos
      (neg_lt_zero.mpr frontWaveSpeed_pos) hstabH
  obtain ⟨_, _, _, hM_neg, hM_pos, _⟩ :=
    travellingWaveJacobian_saddle_two_neg_one_pos simDiffusivity_pos frontWaveSpeed_pos
      htrM.le (by simpa using hdetM)
  exact ⟨Vlow, Nlow, Vmid, Nmid, Vhigh, Nhigh, hVM, hMH, hstabL, hstabH, heqM,
    hL_neg, hL_pos, hH_neg, hH_pos, hHb_neg, hHb_pos, hM_neg, hM_pos⟩

end Papers.arxiv_2111_00168
