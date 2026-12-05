module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roya Paridar, Nader Mokari, Eduard
   Jorswieck, Mohammad Reza Javan, "On the Reception Process of Molecular Communication-Based
   Drug Delivery", arXiv:2112.12485 (v1), https://arxiv.org/abs/2112.12485. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Queuing-Theoretic Reception Model for Molecular Communication Drug Delivery: Definitions

Core definitions for the 3D free-diffusion molecular communication drug-delivery queuing model
of Paridar, Mokari, Jorswieck, and Javan (`arXiv:2112.12485v1`).

## Main declarations

- `Papers.arxiv_2112_12485.bcskWaveform`: Binary concentration shift-keying (BCSK) pulse train
  emitted by the point-source transmitter.
- `Papers.arxiv_2112_12485.diffusionImpulseResponse`,
  `Papers.arxiv_2112_12485.diffusionConcentrationSum`,
  `Papers.arxiv_2112_12485.diffusionConcentration`,
  `Papers.arxiv_2112_12485.enterRate`: 3D diffusion Green's function, Riemann-sum and
  complementary error function concentration, and steady-state arrival rate $\lambda$.
- `Papers.arxiv_2112_12485.mm11StationaryZero`,
  `Papers.arxiv_2112_12485.mm11StationaryOne`,
  `Papers.arxiv_2112_12485.rejectionProb`,
  `Papers.arxiv_2112_12485.rejectionRate`,
  `Papers.arxiv_2112_12485.activeOnlyRejectionRate`: $M/M/1/1$ steady-state probabilities,
  rejection probability, closed-form rejection rate $\gamma$, and active-receptor-only rate
  $\gamma'$.
- `Papers.arxiv_2112_12485.mmNrNmUnbindingRate`,
  `Papers.arxiv_2112_12485.mmNrNmRejectionRate`,
  `Papers.arxiv_2112_12485.mmNrNmDeathRate`: state-dependent unbinding and rejection rates
  $\mu_i, \gamma_i$ in the $M/M/N_r/N_m$ birth-death model.
- `Papers.arxiv_2112_12485.receptionSpaceVolume`,
  `Papers.arxiv_2112_12485.receptionCapacity`: spherical-shell reception volume and finite
  molecule capacity $N_m$.
- `Papers.arxiv_2112_12485.occupancyFactor`,
  `Papers.arxiv_2112_12485.effectiveConcentration`,
  `Papers.arxiv_2112_12485.minReleaseRate`,
  `Papers.arxiv_2112_12485.noRejectionMinReleaseRate`,
  `Papers.arxiv_2112_12485.maxReleaseRate`,
  `Papers.arxiv_2112_12485.IsAdmissibleReleaseRate`: rate-theory lower bound, occupancy-theory
  upper bound, and admissible drug release interval.
- `Papers.arxiv_2112_12485.rejectionRateActive`,
  `Papers.arxiv_2112_12485.rejectionRateOther`: decomposition $\gamma = \gamma_a + \gamma_b$.

## Source correspondence

Compiled source `Queuing_theory.tex` (`arXiv:2112.12485v1`):
- Section II, Eq. `\eqref{eq:BCSK}`: `bcskWaveform`.
- Section III.A, Eq. `\eqref{eq:prob-density}`: `mmNrNmDeathRate`.
- Section III.B.1, Eqs. `\eqref{eq:impulse}`, `\eqref{eq:concentraion}`,
  `\eqref{eq:concentraion2}`, `\eqref{eq:entering_rate}`: `diffusionImpulseResponse`,
  `diffusionConcentrationSum`, `diffusionConcentration`, `enterRate`.
- Section III.B.2, Eqs. `\eqref{eq:single_relation}`–`\eqref{eq:gammaaaa}`:
  `mm11StationaryZero`, `mm11StationaryOne`, `rejectionProb`, `rejectionRate`.
- Section III.B.4, Eqs. `\eqref{eq:params1}`, `\eqref{eq:params2}`: `mmNrNmUnbindingRate`,
  `mmNrNmRejectionRate`.
- Section III.C, Eq. `\eqref{eq:num_molecule}`: `receptionSpaceVolume`, `receptionCapacity`.
- Section IV, Eqs. `\eqref{eq:f_factor}`, `\eqref{eq:least_effective}`, `\eqref{eq:Q_min}`,
  `\eqref{eq:Q_max}`, `\eqref{eq:bound}`: `occupancyFactor`, `effectiveConcentration`,
  `minReleaseRate`, `maxReleaseRate`, `IsAdmissibleReleaseRate`.
- Section V.B & V.D–E, Eq. `\eqref{eq:alanyse}`: `activeOnlyRejectionRate`,
  `noRejectionMinReleaseRate`, `rejectionRateActive`, `rejectionRateOther`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_12485

/-! ### Section II: BCSK Transmitter Waveform -/

/-- Binary concentration shift-keying (BCSK) emitted ligand concentration $Q_{TX}(t)$, taking
value $Q$ on open pulse slots $(j T_s, (j + 1) T_s)$ for $j \in \mathbb{N}_0$ and $0$
otherwise. -/
noncomputable def bcskWaveform (Q Ts t : ℝ) : ℝ := by
  classical
  exact if ∃ j : ℕ, (j : ℝ) * Ts < t ∧ t < ((j + 1 : ℕ) : ℝ) * Ts then Q else 0

theorem bcskWaveform_of_slot {Q Ts t : ℝ} (j : ℕ)
    (hj₁ : (j : ℝ) * Ts < t) (hj₂ : t < ((j + 1 : ℕ) : ℝ) * Ts) :
    bcskWaveform Q Ts t = Q := by
  classical
  unfold bcskWaveform
  simp only [ite_eq_left_iff, not_exists, not_and]
  intro h
  exact False.elim (h j hj₁ hj₂)

theorem bcskWaveform_of_not_slot {Q Ts t : ℝ}
    (h : ∀ j : ℕ, ¬((j : ℝ) * Ts < t ∧ t < ((j + 1 : ℕ) : ℝ) * Ts)) :
    bcskWaveform Q Ts t = 0 := by
  classical
  unfold bcskWaveform
  simp only [ite_eq_right_iff, forall_exists_index, and_imp]
  intro j hj₁ hj₂
  exact False.elim (h j ⟨hj₁, hj₂⟩)

/-! ### Section III.B.1: 3D Free Diffusion and Steady-State Enter Rate -/

/-- Impulse response $h(t, r) = \frac{Q}{(4\pi D t)^{3/2}} \exp\left(-\frac{r^2}{4 D t}\right)$
of the 3D free-diffusion channel at time $t$ and radial distance $r$. -/
noncomputable def diffusionImpulseResponse (Q D t r : ℝ) : ℝ :=
  Q / (4 * Real.pi * D * t) ^ ((3 : ℝ) / 2) * Real.exp (-(r ^ 2) / (4 * D * t))

theorem diffusionImpulseResponse_def (Q D t r : ℝ) :
    diffusionImpulseResponse Q D t r =
      Q / (4 * Real.pi * D * t) ^ ((3 : ℝ) / 2) * Real.exp (-(r ^ 2) / (4 * D * t)) := by
  unfold diffusionImpulseResponse
  rfl

@[simp]
theorem diffusionImpulseResponse_apply (Q D t r : ℝ) :
    diffusionImpulseResponse Q D t r =
      Q / (4 * Real.pi * D * t) ^ ((3 : ℝ) / 2) * Real.exp (-(r ^ 2) / (4 * D * t)) :=
  diffusionImpulseResponse_def Q D t r

/-- Discrete Riemann-sum concentration
$c_{\mathrm{sum}}(r, t) = \sum_{i=0}^{\lfloor t/\Delta t \rfloor} h(t - i\Delta t, r)$
for continuous pulse releases spaced by $\Delta t$. -/
noncomputable def diffusionConcentrationSum (Q D dt t r : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (⌊t / dt⌋₊ + 1),
    diffusionImpulseResponse Q D (t - (i : ℝ) * dt) r

theorem diffusionConcentrationSum_def (Q D dt t r : ℝ) :
    diffusionConcentrationSum Q D dt t r =
      ∑ i ∈ Finset.range (⌊t / dt⌋₊ + 1),
        diffusionImpulseResponse Q D (t - (i : ℝ) * dt) r := by
  unfold diffusionConcentrationSum
  rfl

/-- Closed-form continuous-release concentration
$c(r, t) = \frac{Q}{\Delta t \cdot 4\pi D r}\,\mathrm{erfc}\!\left(\frac{r}{\sqrt{4 D t}}\right)$
at distance $r$ and time $t$. -/
noncomputable def diffusionConcentration (Q D dt r t : ℝ) : ℝ :=
  Q / (dt * 4 * Real.pi * D * r) * TauCeti.Real.erfc (r / Real.sqrt (4 * D * t))

theorem diffusionConcentration_def (Q D dt r t : ℝ) :
    diffusionConcentration Q D dt r t =
      Q / (dt * 4 * Real.pi * D * r) * TauCeti.Real.erfc (r / Real.sqrt (4 * D * t)) := by
  unfold diffusionConcentration
  rfl

@[simp]
theorem diffusionConcentration_apply (Q D dt r t : ℝ) :
    diffusionConcentration Q D dt r t =
      Q / (dt * 4 * Real.pi * D * r) * TauCeti.Real.erfc (r / Real.sqrt (4 * D * t)) :=
  diffusionConcentration_def Q D dt r t

/-- Steady-state arrival (enter) rate $\lambda = \frac{Q}{4\pi D R \Delta t}$ of ligand
molecules into the reception space at receiver distance $R$. -/
noncomputable def enterRate (Q D R dt : ℝ) : ℝ :=
  Q / (4 * Real.pi * D * R * dt)

theorem enterRate_def (Q D R dt : ℝ) :
    enterRate Q D R dt = Q / (4 * Real.pi * D * R * dt) := by
  unfold enterRate
  rfl

@[simp]
theorem enterRate_apply (Q D R dt : ℝ) :
    enterRate Q D R dt = Q / (4 * Real.pi * D * R * dt) :=
  enterRate_def Q D R dt

/-! ### Section III.B.2 & Section V.B: $M/M/1/1$ Balance and Rejection Rates -/

/-- Steady-state empty-system probability $P_0 = \frac{\mu + \gamma}{\mu + \gamma + \lambda}$ in
the single-receptor $M/M/1/1$ birth-death system. -/
noncomputable def mm11StationaryZero (lam mu gamma : ℝ) : ℝ :=
  (mu + gamma) / (mu + gamma + lam)

theorem mm11StationaryZero_def (lam mu gamma : ℝ) :
    mm11StationaryZero lam mu gamma = (mu + gamma) / (mu + gamma + lam) := by
  unfold mm11StationaryZero
  rfl

@[simp]
theorem mm11StationaryZero_apply (lam mu gamma : ℝ) :
    mm11StationaryZero lam mu gamma = (mu + gamma) / (mu + gamma + lam) :=
  mm11StationaryZero_def lam mu gamma

/-- Steady-state occupied probability $P_1 = \frac{\lambda}{\mu + \gamma + \lambda}$ in the
single-receptor $M/M/1/1$ birth-death system. -/
noncomputable def mm11StationaryOne (lam mu gamma : ℝ) : ℝ :=
  lam / (mu + gamma + lam)

theorem mm11StationaryOne_def (lam mu gamma : ℝ) :
    mm11StationaryOne lam mu gamma = lam / (mu + gamma + lam) := by
  unfold mm11StationaryOne
  rfl

@[simp]
theorem mm11StationaryOne_apply (lam mu gamma : ℝ) :
    mm11StationaryOne lam mu gamma = lam / (mu + gamma + lam) :=
  mm11StationaryOne_def lam mu gamma

/-- Rejection probability $P_{\mathrm{rej}} = \frac{\gamma + \lambda}{\mu + \gamma + \lambda}$
in the single-receptor $M/M/1/1$ system. -/
noncomputable def rejectionProb (lam mu gamma : ℝ) : ℝ :=
  (gamma + lam) / (mu + gamma + lam)

theorem rejectionProb_def (lam mu gamma : ℝ) :
    rejectionProb lam mu gamma = (gamma + lam) / (mu + gamma + lam) := by
  unfold rejectionProb
  rfl

@[simp]
theorem rejectionProb_apply (lam mu gamma : ℝ) :
    rejectionProb lam mu gamma = (gamma + lam) / (mu + gamma + lam) :=
  rejectionProb_def lam mu gamma

/-- Closed-form rejection rate $\gamma = \frac{1}{2}\left(\sqrt{\mu^2 + 4\lambda^2} - \mu\right)$
solving the steady-state self-consistency quadratic $\gamma^2 + \mu\gamma - \lambda^2 = 0$. -/
noncomputable def rejectionRate (lam mu : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.sqrt (mu ^ 2 + 4 * lam ^ 2) - mu)

theorem rejectionRate_def (lam mu : ℝ) :
    rejectionRate lam mu = (1 / 2 : ℝ) * (Real.sqrt (mu ^ 2 + 4 * lam ^ 2) - mu) := by
  unfold rejectionRate
  rfl

@[simp]
theorem rejectionRate_apply (lam mu : ℝ) :
    rejectionRate lam mu = (1 / 2 : ℝ) * (Real.sqrt (mu ^ 2 + 4 * lam ^ 2) - mu) :=
  rejectionRate_def lam mu

/-- Baseline active-receptor-only rejection rate $\gamma' = \frac{\lambda^2}{\mu + \lambda}$
from the model without inactive-receptor rejection. -/
noncomputable def activeOnlyRejectionRate (lam mu : ℝ) : ℝ :=
  lam ^ 2 / (mu + lam)

theorem activeOnlyRejectionRate_def (lam mu : ℝ) :
    activeOnlyRejectionRate lam mu = lam ^ 2 / (mu + lam) := by
  unfold activeOnlyRejectionRate
  rfl

@[simp]
theorem activeOnlyRejectionRate_apply (lam mu : ℝ) :
    activeOnlyRejectionRate lam mu = lam ^ 2 / (mu + lam) :=
  activeOnlyRejectionRate_def lam mu

/-! ### Section III.A & III.B.4: $M/M/N_r/N_m$ State-Dependent Transition Rates -/

/-- State-dependent unbinding exit rate $\mu_i$ at occupancy state $i$ with $N_r$ receptors:
$\sum_{k=0}^{i} (i - k)\mu$ for $i \le N_r$ and $\sum_{k=0}^{N_r} (N_r - k)\mu$ for $i > N_r$. -/
def mmNrNmUnbindingRate (Nr : ℕ) (mu : ℝ) (i : ℕ) : ℝ :=
  if i ≤ Nr then
    ∑ k ∈ Finset.range (i + 1), ((i - k : ℕ) : ℝ) * mu
  else
    ∑ k ∈ Finset.range (Nr + 1), ((Nr - k : ℕ) : ℝ) * mu

theorem mmNrNmUnbindingRate_def (Nr : ℕ) (mu : ℝ) (i : ℕ) :
    mmNrNmUnbindingRate Nr mu i =
      if i ≤ Nr then
        ∑ k ∈ Finset.range (i + 1), ((i - k : ℕ) : ℝ) * mu
      else
        ∑ k ∈ Finset.range (Nr + 1), ((Nr - k : ℕ) : ℝ) * mu := by
  unfold mmNrNmUnbindingRate
  rfl

@[simp]
theorem mmNrNmUnbindingRate_of_le {Nr i : ℕ} (mu : ℝ) (hi : i ≤ Nr) :
    mmNrNmUnbindingRate Nr mu i =
      ∑ k ∈ Finset.range (i + 1), ((i - k : ℕ) : ℝ) * mu := by
  unfold mmNrNmUnbindingRate
  exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi))

@[simp]
theorem mmNrNmUnbindingRate_of_gt {Nr i : ℕ} (mu : ℝ) (hi : Nr < i) :
    mmNrNmUnbindingRate Nr mu i =
      ∑ k ∈ Finset.range (Nr + 1), ((Nr - k : ℕ) : ℝ) * mu := by
  unfold mmNrNmUnbindingRate
  exact ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.not_le_of_gt hi h))

/-- State-dependent rejection exit rate $\gamma_i$ at occupancy state $i$ with $N_r$ receptors:
$\sum_{k=0}^{i} (i - k)\gamma$ for $i \le N_r$ and $\sum_{k=0}^{N_r} (i - k)\gamma$ for
$i > N_r$. -/
def mmNrNmRejectionRate (Nr : ℕ) (gamma : ℝ) (i : ℕ) : ℝ :=
  if i ≤ Nr then
    ∑ k ∈ Finset.range (i + 1), ((i - k : ℕ) : ℝ) * gamma
  else
    ∑ k ∈ Finset.range (Nr + 1), ((i - k : ℕ) : ℝ) * gamma

theorem mmNrNmRejectionRate_def (Nr : ℕ) (gamma : ℝ) (i : ℕ) :
    mmNrNmRejectionRate Nr gamma i =
      if i ≤ Nr then
        ∑ k ∈ Finset.range (i + 1), ((i - k : ℕ) : ℝ) * gamma
      else
        ∑ k ∈ Finset.range (Nr + 1), ((i - k : ℕ) : ℝ) * gamma := by
  unfold mmNrNmRejectionRate
  rfl

@[simp]
theorem mmNrNmRejectionRate_of_le {Nr i : ℕ} (gamma : ℝ) (hi : i ≤ Nr) :
    mmNrNmRejectionRate Nr gamma i =
      ∑ k ∈ Finset.range (i + 1), ((i - k : ℕ) : ℝ) * gamma := by
  unfold mmNrNmRejectionRate
  exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi))

@[simp]
theorem mmNrNmRejectionRate_of_gt {Nr i : ℕ} (gamma : ℝ) (hi : Nr < i) :
    mmNrNmRejectionRate Nr gamma i =
      ∑ k ∈ Finset.range (Nr + 1), ((i - k : ℕ) : ℝ) * gamma := by
  unfold mmNrNmRejectionRate
  exact ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.not_le_of_gt hi h))

/-- Total death transition rate $\lambda_{i, i-1} = \mu_i + \gamma_i$ from state $i$ to
state $i - 1$ in the $M/M/N_r/N_m$ birth-death process. -/
def mmNrNmDeathRate (Nr : ℕ) (mu gamma : ℝ) (i : ℕ) : ℝ :=
  mmNrNmUnbindingRate Nr mu i + mmNrNmRejectionRate Nr gamma i

theorem mmNrNmDeathRate_def (Nr : ℕ) (mu gamma : ℝ) (i : ℕ) :
    mmNrNmDeathRate Nr mu gamma i =
      mmNrNmUnbindingRate Nr mu i + mmNrNmRejectionRate Nr gamma i := by
  unfold mmNrNmDeathRate
  rfl

@[simp]
theorem mmNrNmDeathRate_apply (Nr : ℕ) (mu gamma : ℝ) (i : ℕ) :
    mmNrNmDeathRate Nr mu gamma i =
      mmNrNmUnbindingRate Nr mu i + mmNrNmRejectionRate Nr gamma i :=
  mmNrNmDeathRate_def Nr mu gamma i

/-! ### Section III.C: Finite Spherical-Shell Capacity -/

/-- Volume $\frac{4\pi}{3}(R_e^3 - R_r^3)$ of the spherical-shell reception space around a
receiver of radius $R_r$ with outer reception radius $R_e$. -/
noncomputable def receptionSpaceVolume (Re Rr : ℝ) : ℝ :=
  (4 * Real.pi / 3) * (Re ^ 3 - Rr ^ 3)

theorem receptionSpaceVolume_def (Re Rr : ℝ) :
    receptionSpaceVolume Re Rr = (4 * Real.pi / 3) * (Re ^ 3 - Rr ^ 3) := by
  unfold receptionSpaceVolume
  rfl

@[simp]
theorem receptionSpaceVolume_apply (Re Rr : ℝ) :
    receptionSpaceVolume Re Rr = (4 * Real.pi / 3) * (Re ^ 3 - Rr ^ 3) :=
  receptionSpaceVolume_def Re Rr

/-- Finite molecule capacity $N_m = \left\lfloor \frac{R_e^3 - R_r^3}{R_a^3} \right\rfloor$
of the spherical-shell reception space for ligand molecules of radius $R_a$. -/
noncomputable def receptionCapacity (Re Rr Ra : ℝ) : ℕ :=
  ⌊(Re ^ 3 - Rr ^ 3) / Ra ^ 3⌋₊

theorem receptionCapacity_def (Re Rr Ra : ℝ) :
    receptionCapacity Re Rr Ra = ⌊(Re ^ 3 - Rr ^ 3) / Ra ^ 3⌋₊ := by
  unfold receptionCapacity
  rfl

@[simp]
theorem receptionCapacity_apply (Re Rr Ra : ℝ) :
    receptionCapacity Re Rr Ra = ⌊(Re ^ 3 - Rr ^ 3) / Ra ^ 3⌋₊ :=
  receptionCapacity_def Re Rr Ra

/-! ### Section IV & Section V.D: Rate-Theory and Occupancy-Theory Release Bounds -/

/-- Steady-state receptor occupancy factor $f = \frac{K^+ C}{K^+ C + \mu + \gamma}$ under
binding constant $K^+$, ligand concentration $C$, unbinding rate $\mu$, and rejection rate
$\gamma$. -/
noncomputable def occupancyFactor (KPlus C mu gamma : ℝ) : ℝ :=
  (KPlus * C) / (KPlus * C + mu + gamma)

theorem occupancyFactor_def (KPlus C mu gamma : ℝ) :
    occupancyFactor KPlus C mu gamma = (KPlus * C) / (KPlus * C + mu + gamma) := by
  unfold occupancyFactor
  rfl

@[simp]
theorem occupancyFactor_apply (KPlus C mu gamma : ℝ) :
    occupancyFactor KPlus C mu gamma = (KPlus * C) / (KPlus * C + mu + gamma) :=
  occupancyFactor_def KPlus C mu gamma

/-- Minimum effective ligand concentration $C = \frac{f(\mu + \gamma)}{K^+(1 - f)}$ required
to achieve occupancy factor $f$. -/
noncomputable def effectiveConcentration (KPlus f mu gamma : ℝ) : ℝ :=
  (f * (mu + gamma)) / (KPlus * (1 - f))

theorem effectiveConcentration_def (KPlus f mu gamma : ℝ) :
    effectiveConcentration KPlus f mu gamma = (f * (mu + gamma)) / (KPlus * (1 - f)) := by
  unfold effectiveConcentration
  rfl

@[simp]
theorem effectiveConcentration_apply (KPlus f mu gamma : ℝ) :
    effectiveConcentration KPlus f mu gamma = (f * (mu + gamma)) / (KPlus * (1 - f)) :=
  effectiveConcentration_def KPlus f mu gamma

/-- Minimum effective molecule release rate
$\frac{Q_{\min}}{\Delta t} = \frac{4\pi D R \mu f (1 - f)}{K^+(1 - f)^2 - f^2 / K^+}$
accounting for both active-receptor and random-movement rejection. -/
noncomputable def minReleaseRate (D R mu f KPlus : ℝ) : ℝ :=
  (4 * Real.pi * D * R * mu * f * (1 - f)) / (KPlus * (1 - f) ^ 2 - f ^ 2 / KPlus)

theorem minReleaseRate_def (D R mu f KPlus : ℝ) :
    minReleaseRate D R mu f KPlus =
      (4 * Real.pi * D * R * mu * f * (1 - f)) / (KPlus * (1 - f) ^ 2 - f ^ 2 / KPlus) := by
  unfold minReleaseRate
  rfl

@[simp]
theorem minReleaseRate_apply (D R mu f KPlus : ℝ) :
    minReleaseRate D R mu f KPlus =
      (4 * Real.pi * D * R * mu * f * (1 - f)) / (KPlus * (1 - f) ^ 2 - f ^ 2 / KPlus) :=
  minReleaseRate_def D R mu f KPlus

/-- Baseline minimum release rate
$\frac{Q^{[28]}_{\min}}{\Delta t} = \frac{4\pi D R \mu f}{K^+(1 - f)}$
in the reception model without rejection ($\gamma = 0$). -/
noncomputable def noRejectionMinReleaseRate (D R mu f KPlus : ℝ) : ℝ :=
  (4 * Real.pi * D * R * mu * f) / (KPlus * (1 - f))

theorem noRejectionMinReleaseRate_def (D R mu f KPlus : ℝ) :
    noRejectionMinReleaseRate D R mu f KPlus =
      (4 * Real.pi * D * R * mu * f) / (KPlus * (1 - f)) := by
  unfold noRejectionMinReleaseRate
  rfl

@[simp]
theorem noRejectionMinReleaseRate_apply (D R mu f KPlus : ℝ) :
    noRejectionMinReleaseRate D R mu f KPlus =
      (4 * Real.pi * D * R * mu * f) / (KPlus * (1 - f)) :=
  noRejectionMinReleaseRate_def D R mu f KPlus

/-- Maximum safe molecule release rate $\frac{Q_{\max}}{\Delta t} = 4\pi D R N_m$ bounded by
the finite reception-space capacity $N_m$. -/
noncomputable def maxReleaseRate (D R : ℝ) (Nm : ℕ) : ℝ :=
  4 * Real.pi * D * R * (Nm : ℝ)

theorem maxReleaseRate_def (D R : ℝ) (Nm : ℕ) :
    maxReleaseRate D R Nm = 4 * Real.pi * D * R * (Nm : ℝ) := by
  unfold maxReleaseRate
  rfl

@[simp]
theorem maxReleaseRate_apply (D R : ℝ) (Nm : ℕ) :
    maxReleaseRate D R Nm = 4 * Real.pi * D * R * (Nm : ℝ) :=
  maxReleaseRate_def D R Nm

/-- Admissibility predicate $Q_{\min}/\Delta t \le \mathrm{rate} \le Q_{\max}/\Delta t$ for
a drug molecule release rate $\mathrm{rate} = Q / \Delta t$. -/
def IsAdmissibleReleaseRate (D R mu f KPlus : ℝ) (Nm : ℕ) (rate : ℝ) : Prop :=
  minReleaseRate D R mu f KPlus ≤ rate ∧ rate ≤ maxReleaseRate D R Nm

theorem isAdmissibleReleaseRate_def (D R mu f KPlus : ℝ) (Nm : ℕ) (rate : ℝ) :
    IsAdmissibleReleaseRate D R mu f KPlus Nm rate ↔
      minReleaseRate D R mu f KPlus ≤ rate ∧ rate ≤ maxReleaseRate D R Nm := by
  unfold IsAdmissibleReleaseRate
  exact Iff.rfl

@[simp]
theorem isAdmissibleReleaseRate_iff (D R mu f KPlus : ℝ) (Nm : ℕ) (rate : ℝ) :
    IsAdmissibleReleaseRate D R mu f KPlus Nm rate ↔
      minReleaseRate D R mu f KPlus ≤ rate ∧ rate ≤ maxReleaseRate D R Nm :=
  isAdmissibleReleaseRate_def D R mu f KPlus Nm rate

/-! ### Section V.E: Decomposition of Rejection Rate into Active-Receptor and Other Causes -/

/-- Rejection rate component $\gamma_a = \alpha \gamma$ attributed to active receptors. -/
noncomputable def rejectionRateActive (alpha lam mu : ℝ) : ℝ :=
  alpha * rejectionRate lam mu

theorem rejectionRateActive_def (alpha lam mu : ℝ) :
    rejectionRateActive alpha lam mu = alpha * rejectionRate lam mu := by
  unfold rejectionRateActive
  rfl

@[simp]
theorem rejectionRateActive_apply (alpha lam mu : ℝ) :
    rejectionRateActive alpha lam mu = alpha * rejectionRate lam mu :=
  rejectionRateActive_def alpha lam mu

/-- Rejection rate component $\gamma_b = (1 - \alpha)\gamma$ attributed to non-receptor causes
such as random ligand motion. -/
noncomputable def rejectionRateOther (alpha lam mu : ℝ) : ℝ :=
  (1 - alpha) * rejectionRate lam mu

theorem rejectionRateOther_def (alpha lam mu : ℝ) :
    rejectionRateOther alpha lam mu = (1 - alpha) * rejectionRate lam mu := by
  unfold rejectionRateOther
  rfl

@[simp]
theorem rejectionRateOther_apply (alpha lam mu : ℝ) :
    rejectionRateOther alpha lam mu = (1 - alpha) * rejectionRate lam mu :=
  rejectionRateOther_def alpha lam mu

end Papers.arxiv_2112_12485
