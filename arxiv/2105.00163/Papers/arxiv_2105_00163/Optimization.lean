module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Konstantinos Ntontin, Alexandros-Apostolos A. Boulogeorgos, Emil Björnson, Dimitrios Selimis,
Wallace Alves Martins, Sergi Abadal, Angeliki Alexiou, Fotis Lazarakis, Steven Kisseleff, and
Symeon Chatzinotas, "Autonomous Reconfigurable Intelligent Surfaces Through Wireless Energy
Harvesting", arXiv:2105.00163v1, https://arxiv.org/abs/2105.00163. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2105_00163.Model

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Optimal Placement and Element Response for Autonomous RISs

This module formalizes the constrained SNR maximization problem (Eq. (13)),
the closed-form optimal phase and amplitude response, the reduced one-dimensional placement
objective, the Cauchy–Schwarz upper bound, and Proposition 1 (`Paper.tex`, lines 773–799,
sufficiency and strengthened converse characterizing optimal placement, amplitudes, and phases)
for the autonomous RIS link model (`arXiv:2105.00163v1`, Section IV.C and Appendix).

## Main declarations

- `Papers.arxiv_2105_00163.AutonomousRISLink.IsFeasibleConfig`,
  `Papers.arxiv_2105_00163.AutonomousRISLink.IsFeasiblePlacement`: feasibility predicates for
  RU amplitude configurations and horizontal RIS placements.
- `Papers.arxiv_2105_00163.AutonomousRISLink.optPhase`, `optAmp`, `reducedSnrFactor`,
  `cophasedPositionCoeff`: closed-form optimal phase response $\varphi_{p,l}^*$, optimal
  amplitude response $A_{p,l}^*$, reduced placement objective $G(r_{1,h})$, and position-dependent
  SNR prefactor $F(r_{1,h})$ (Eq. (18)).
- `Papers.arxiv_2105_00163.AutonomousRISLink.snr_optConfig_eq`, `snr_le_reducedSnrFactor`:
  exact evaluation at the optimal configuration and global Cauchy–Schwarz + triangle-inequality
  SNR upper bound.
- `Papers.arxiv_2105_00163.AutonomousRISLink.proposition_problem_solution_on`,
  `proposition_problem_solution`, `proposition_problem_solution_converse`: sufficiency and
  necessity of Proposition 1 (`Paper.tex`, lines 773–799), including uniqueness of optimal
  amplitudes and co-phasing of optimal phases up to a common global phase shift.

## Source correspondence

Anchored to `Paper.tex` (`arXiv:2105.00163v1`):
- Section IV.C (`IsFeasibleConfig` Eq. (13), `optPhase`
  Eq. (15), `optAmp` Eq. (16),
  `reducedSnrFactor` Eq. (17),
  `proposition_problem_solution_on`, `proposition_problem_solution`,
  `proposition_problem_solution_converse` Proposition 1).
- Appendix (`cophasedPositionCoeff` Eq. (18)).

## Formalization Notes

In Proposition 1 (`Paper.tex`, lines 773–799), feasibility of Eq. (13)
($0 < P_{\mathrm{RIS}} < P_{\mathrm{harv}}^{\max}(0)$) is required for $A_{p,l}^* \in (0, 1)$
and for $G(r_{1,h})$ to attain a global maximum on $\mathbb{R}$. A counterexample to the literal
unconditioned statement is formalized in `Papers/arxiv_2105_00163/Errata.lean`.
-/

public section

namespace Papers.arxiv_2105_00163

section Definitions

variable (L : AutonomousRISLink)

/-- Feasibility predicate for Eq. (13):
$P_{\mathrm{harv}}(r_{1,h}, \mathbf{A}) = P_{\mathrm{RIS}}$ and $0 < A_{p,l} < 1$ for all
$(p, l)$. -/
def AutonomousRISLink.IsFeasibleConfig (r1h : ℝ) (amp : Fin L.mx → Fin L.my → ℝ) : Prop :=
  L.harvestedPower r1h amp = L.risPower ∧ ∀ p l, 0 < amp p l ∧ amp p l < 1

lemma AutonomousRISLink.isFeasibleConfig_iff (r1h : ℝ) (amp : Fin L.mx → Fin L.my → ℝ) :
    L.IsFeasibleConfig r1h amp ↔
      L.harvestedPower r1h amp = L.risPower ∧ ∀ p l, 0 < amp p l ∧ amp p l < 1 :=
  Iff.rfl

/-- Feasibility of horizontal RIS placement $r_{1,h}$:
$0 < P_{\mathrm{RIS}} < M_s H(r_{1,h})$. -/
def AutonomousRISLink.IsFeasiblePlacement (r1h : ℝ) : Prop :=
  0 < L.risPower ∧ L.risPower < L.maxHarvestedPower r1h

lemma AutonomousRISLink.isFeasiblePlacement_iff (r1h : ℝ) :
    L.IsFeasiblePlacement r1h ↔ 0 < L.risPower ∧ L.risPower < L.maxHarvestedPower r1h :=
  Iff.rfl

/-- Any feasible configuration at $r_{1,h}$ witnesses `IsFeasiblePlacement r1h`. -/
lemma AutonomousRISLink.IsFeasibleConfig.isFeasiblePlacement {r1h : ℝ}
    {amp : Fin L.mx → Fin L.my → ℝ} (h : L.IsFeasibleConfig r1h amp) :
    L.IsFeasiblePlacement r1h := by
  rw [L.isFeasibleConfig_iff] at h
  rw [L.isFeasiblePlacement_iff]
  refine ⟨?_, ?_⟩
  · rw [← h.1]
    exact L.harvestedPower_pos_of_mem_Ioo r1h h.2
  · rw [← h.1]
    exact L.harvestedPower_lt_maxHarvestedPower_of_mem_Ioo r1h h.2

/-- Optimal RU phase response $\varphi_{p,l}^*(r_{1,h}) =
-\frac{2\pi(r_{1_{p,l}} + r_{2_{p,l}})}{\lambda}$ (Eq. (15)). -/
noncomputable def AutonomousRISLink.optPhase (r1h : ℝ) (p : Fin L.mx) (l : Fin L.my) : ℝ :=
  -(2 * Real.pi * (L.txElementDist r1h p l + L.rxElementDist r1h p l) / L.wavelength)

lemma AutonomousRISLink.optPhase_def (r1h : ℝ) (p : Fin L.mx) (l : Fin L.my) :
    L.optPhase r1h p l =
      -(2 * Real.pi * (L.txElementDist r1h p l + L.rxElementDist r1h p l) / L.wavelength) := by
  rfl

/-- Optimal common RU amplitude response $A_{p,l}^*(r_{1,h})$
(Eq. (16)). -/
noncomputable def AutonomousRISLink.optAmp (r1h : ℝ) : ℝ :=
  √(1 -
      L.risPower * (r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) /
        (4 * (L.totalElements : ℝ) * L.convEff * (L.wavelength / (4 * Real.pi)) ^ 2 *
          L.txPower * L.txMaxGain * Real.cos (L.incidenceAngle r1h)))

lemma AutonomousRISLink.optAmp_def (r1h : ℝ) :
    L.optAmp r1h =
      √(1 -
          L.risPower * (r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) /
            (4 * (L.totalElements : ℝ) * L.convEff * (L.wavelength / (4 * Real.pi)) ^ 2 *
              L.txPower * L.txMaxGain * Real.cos (L.incidenceAngle r1h))) := by
  rfl

/-- Reduced one-dimensional SNR placement objective $G(r_{1,h})$
(Eq. (17)). -/
noncomputable def AutonomousRISLink.reducedSnrFactor (r1h : ℝ) : ℝ :=
  (Real.cos (L.incidenceAngle r1h) * Real.cos (L.departureAngle r1h) /
      ((r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
        ((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) *
        L.noisePowerWatts)) *
    (1 -
      L.risPower * (r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) /
        (4 * (L.totalElements : ℝ) * L.convEff * (L.wavelength / (4 * Real.pi)) ^ 2 *
          L.txPower * L.txMaxGain * Real.cos (L.incidenceAngle r1h)))

lemma AutonomousRISLink.reducedSnrFactor_def (r1h : ℝ) :
    L.reducedSnrFactor r1h =
      (Real.cos (L.incidenceAngle r1h) * Real.cos (L.departureAngle r1h) /
          ((r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
            ((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) *
            L.noisePowerWatts)) *
        (1 -
          L.risPower * (r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) /
            (4 * (L.totalElements : ℝ) * L.convEff * (L.wavelength / (4 * Real.pi)) ^ 2 *
              L.txPower * L.txMaxGain * Real.cos (L.incidenceAngle r1h))) := by
  rfl

/-- Positive position-dependent SNR prefactor $F(r_{1,h})$ from
Eq. (18). -/
noncomputable def AutonomousRISLink.cophasedPositionCoeff (r1h : ℝ) : ℝ :=
  16 * L.txPower * L.txMaxGain * L.rxMaxGain * (L.wavelength / (4 * Real.pi)) ^ 4 *
    (Real.cos (L.incidenceAngle r1h) * Real.cos (L.departureAngle r1h) /
      ((r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
        ((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) *
        L.noisePowerWatts))

lemma AutonomousRISLink.cophasedPositionCoeff_def (r1h : ℝ) :
    L.cophasedPositionCoeff r1h =
      16 * L.txPower * L.txMaxGain * L.rxMaxGain * (L.wavelength / (4 * Real.pi)) ^ 4 *
        (Real.cos (L.incidenceAngle r1h) * Real.cos (L.departureAngle r1h) /
          ((r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
            ((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) *
            L.noisePowerWatts)) := by
  rfl

end Definitions

/-! ### 1. Algebraic Identities, Feasibility Characterization, and Cauchy–Schwarz Bound -/

section AlgebraicReduction

variable (L : AutonomousRISLink)

private lemma scaleCoeff_pos (L : AutonomousRISLink) :
    0 <
      16 * L.txPower * L.txMaxGain * L.rxMaxGain * (L.wavelength / (4 * Real.pi)) ^ 4 *
        (L.totalElements : ℝ) ^ 2 := by
  have hPt := L.txPower_pos
  have hGt := L.txMaxGain_pos
  have hGr := L.rxMaxGain_pos
  have hlam := L.wavelength_pos
  have hpi := Real.pi_pos
  have hMs : (0 : ℝ) < L.totalElements := Nat.cast_pos.mpr L.totalElements_pos
  positivity

/-- Positivity of $F(r_{1,h})$ for every $r_{1,h} \in \mathbb{R}$. -/
@[simp]
lemma AutonomousRISLink.cophasedPositionCoeff_pos (r1h : ℝ) : 0 < L.cophasedPositionCoeff r1h := by
  rw [L.cophasedPositionCoeff_def]
  have hPt := L.txPower_pos
  have hGt := L.txMaxGain_pos
  have hGr := L.rxMaxGain_pos
  have hlam := L.wavelength_pos
  have hpi := Real.pi_pos
  have hci := L.cos_incidenceAngle_pos r1h
  have hcr := L.cos_departureAngle_pos r1h
  have hy := L.risPerpDist_pos
  have hn := L.noisePowerWatts_pos
  positivity

/-- Quotient identity expressing $A_{p,l}^*(r_{1,h})$ in terms of `maxHarvestedPower`. -/
lemma AutonomousRISLink.optAmp_eq_sqrt (r1h : ℝ) :
    L.optAmp r1h = √(1 - L.risPower / L.maxHarvestedPower r1h) := by
  rw [L.optAmp_def, L.maxHarvestedPower_def, L.perRuHarvestedCoeff_def, ← mul_div_assoc,
    div_div_eq_mul_div]
  congr 2
  ring

/-- Quotient identity expressing $G(r_{1,h})$ in terms of `maxHarvestedPower`. -/
lemma AutonomousRISLink.reducedSnrFactor_eq (r1h : ℝ) :
    L.reducedSnrFactor r1h =
      (Real.cos (L.incidenceAngle r1h) * Real.cos (L.departureAngle r1h) /
          ((r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
            ((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) *
            L.noisePowerWatts)) *
        (1 - L.risPower / L.maxHarvestedPower r1h) := by
  rw [L.reducedSnrFactor_def, L.maxHarvestedPower_def, L.perRuHarvestedCoeff_def,
    ← mul_div_assoc, div_div_eq_mul_div]
  congr 2
  ring

/-- When $0 < P_{\mathrm{RIS}}$, positivity of $G(r_{1,h})$ is equivalent to placement
feasibility `IsFeasiblePlacement r1h`. -/
lemma AutonomousRISLink.reducedSnrFactor_pos_iff {r1h : ℝ} (hris : 0 < L.risPower) :
    0 < L.reducedSnrFactor r1h ↔ L.IsFeasiblePlacement r1h := by
  rw [L.reducedSnrFactor_eq, L.isFeasiblePlacement_iff]
  have hci := L.cos_incidenceAngle_pos r1h
  have hcr := L.cos_departureAngle_pos r1h
  have hy := L.risPerpDist_pos
  have hn := L.noisePowerWatts_pos
  have hpref :
      0 <
        Real.cos (L.incidenceAngle r1h) * Real.cos (L.departureAngle r1h) /
          ((r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
            ((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) *
            L.noisePowerWatts) := by
    positivity
  rw [mul_pos_iff_of_pos_left hpref, sub_pos, div_lt_one (L.maxHarvestedPower_pos r1h)]
  exact ⟨fun h ↦ ⟨hris, h⟩, fun h ↦ h.2⟩

/-- Under `IsFeasiblePlacement r1h`, $(A_{p,l}^*(r_{1,h}))^2 = 1 - P_{\mathrm{RIS}} /
(M_s H(r_{1,h}))$. -/
lemma AutonomousRISLink.optAmp_sq {r1h : ℝ} (h : L.IsFeasiblePlacement r1h) :
    L.optAmp r1h ^ 2 = 1 - L.risPower / L.maxHarvestedPower r1h := by
  rw [L.optAmp_eq_sqrt, Real.sq_sqrt]
  rw [L.isFeasiblePlacement_iff] at h
  have hlt : L.risPower / L.maxHarvestedPower r1h < 1 :=
    (div_lt_one (L.maxHarvestedPower_pos r1h)).mpr h.2
  linarith

/-- Under `IsFeasiblePlacement r1h`, $0 < A_{p,l}^*(r_{1,h}) < 1$. -/
lemma AutonomousRISLink.optAmp_mem_Ioo {r1h : ℝ} (h : L.IsFeasiblePlacement r1h) :
    0 < L.optAmp r1h ∧ L.optAmp r1h < 1 := by
  rw [L.isFeasiblePlacement_iff] at h
  have hmax := L.maxHarvestedPower_pos r1h
  have hdiv_pos : 0 < L.risPower / L.maxHarvestedPower r1h := div_pos h.1 hmax
  have hdiv_lt : L.risPower / L.maxHarvestedPower r1h < 1 := (div_lt_one hmax).mpr h.2
  rw [L.optAmp_eq_sqrt, Real.sqrt_pos, Real.sqrt_lt' (by norm_num)]
  exact ⟨by linarith, by linarith⟩

/-- Under `IsFeasiblePlacement r1h`, the uniform amplitude `fun _ _ ↦ L.optAmp r1h` satisfies
`IsFeasibleConfig`. -/
lemma AutonomousRISLink.isFeasibleConfig_optAmp {r1h : ℝ} (h : L.IsFeasiblePlacement r1h) :
    L.IsFeasibleConfig r1h (fun _ _ ↦ L.optAmp r1h) := by
  rw [L.isFeasibleConfig_iff]
  refine ⟨?_, fun _ _ ↦ L.optAmp_mem_Ioo h⟩
  rw [L.harvestedPower_const, L.optAmp_sq h]
  have hne : L.maxHarvestedPower r1h ≠ 0 := (L.maxHarvestedPower_pos r1h).ne'
  field_simp
  ring

/-- Existence of a feasible amplitude configuration at $r_{1,h}$ is equivalent to
`IsFeasiblePlacement r1h`. -/
theorem AutonomousRISLink.exists_isFeasibleConfig_iff (r1h : ℝ) :
    (∃ amp, L.IsFeasibleConfig r1h amp) ↔ L.IsFeasiblePlacement r1h :=
  ⟨fun ⟨_, h⟩ ↦ h.isFeasiblePlacement,
   fun h ↦ ⟨fun _ _ ↦ L.optAmp r1h, L.isFeasibleConfig_optAmp h⟩⟩

/-- Maximum harvestable power is maximized at $r_{1,h} = 0$ (directly abreast of TX). -/
lemma AutonomousRISLink.maxHarvestedPower_le_zero (r1h : ℝ) :
    L.maxHarvestedPower r1h ≤ L.maxHarvestedPower 0 := by
  rw [L.maxHarvestedPower_eq, L.maxHarvestedPower_eq]
  have hPt := L.txPower_pos
  have hGt := L.txMaxGain_pos
  have hlam := L.wavelength_pos
  have hpi := Real.pi_pos
  have hec := L.convEff_pos
  have hy := L.risPerpDist_pos
  have hnum_nonneg :
      0 ≤ 4 * (L.totalElements : ℝ) * L.convEff * (L.wavelength / (4 * Real.pi)) ^ 2 *
        L.txPower * L.txMaxGain * L.risPerpDist := by
    positivity
  have hden0 : 0 < (0 ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) ^ (3 / 2 : ℝ) := by
    positivity
  have hden_le :
      (0 ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) ^ (3 / 2 : ℝ) ≤
        (r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) ^ (3 / 2 : ℝ) := by
    exact Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg r1h]) (by norm_num)
  exact div_le_div_of_nonneg_left hnum_nonneg hden0 hden_le

/-- Existence of a feasible placement on $\mathbb{R}$ is equivalent to
$0 < P_{\mathrm{RIS}} < M_s H(0)$. -/
theorem AutonomousRISLink.exists_isFeasiblePlacement_iff :
    (∃ r1h, L.IsFeasiblePlacement r1h) ↔ 0 < L.risPower ∧ L.risPower < L.maxHarvestedPower 0 :=
  ⟨fun ⟨r1h, hr⟩ ↦ ⟨hr.1, lt_of_lt_of_le hr.2 (L.maxHarvestedPower_le_zero r1h)⟩,
   fun h ↦ ⟨0, h⟩⟩

/-- Existence of a feasible placement on $[0, r_h]$ is equivalent to
$0 < P_{\mathrm{RIS}} < M_s H(0)$. -/
theorem AutonomousRISLink.exists_isFeasiblePlacement_Icc_iff :
    (∃ r1h ∈ Set.Icc 0 L.txRxHorizDist, L.IsFeasiblePlacement r1h) ↔
      0 < L.risPower ∧ L.risPower < L.maxHarvestedPower 0 :=
  ⟨fun ⟨r1h, _, hr⟩ ↦ ⟨hr.1, lt_of_lt_of_le hr.2 (L.maxHarvestedPower_le_zero r1h)⟩,
   fun h ↦ ⟨0, ⟨le_rfl, L.txRxHorizDist_pos.le⟩, h⟩⟩

private lemma sq_sum_prod_le_card_mul_sum_sq {mx my : ℕ} (f : Fin mx → Fin my → ℝ) :
    (∑ p : Fin mx, ∑ l : Fin my, f p l) ^ 2 ≤
      ((mx * my : ℕ) : ℝ) * ∑ p : Fin mx, ∑ l : Fin my, f p l ^ 2 := by
  have hcs :=
    sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin mx × Fin my)))
      (f := fun x : Fin mx × Fin my ↦ f x.1 x.2)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcs
  simpa only [Fintype.sum_prod_type] using hcs

private lemma eq_const_of_sq_sum_eq_card_mul_sum_sq {mx my : ℕ} (hmx : 0 < mx) (hmy : 0 < my)
    (f : Fin mx → Fin my → ℝ)
    (heq :
      (∑ p : Fin mx, ∑ l : Fin my, f p l) ^ 2 =
        ((mx * my : ℕ) : ℝ) * ∑ p : Fin mx, ∑ l : Fin my, f p l ^ 2) :
    ∀ p l, f p l = f ⟨0, hmx⟩ ⟨0, hmy⟩ := by
  let s : Finset (Fin mx × Fin my) := Finset.univ
  have hsum_id :
      ∑ x ∈ s, ∑ y ∈ s, (f x.1 x.2 - f y.1 y.2) ^ 2 =
        2 * (((s.card : ℕ) : ℝ) * ∑ x ∈ s, f x.1 x.2 ^ 2 -
          (∑ x ∈ s, f x.1 x.2) ^ 2) := by
    have hexp :
        ∑ x ∈ s, ∑ y ∈ s, (f x.1 x.2 - f y.1 y.2) ^ 2 =
          ∑ x ∈ s, ∑ y ∈ s, (f x.1 x.2 ^ 2 - 2 * (f x.1 x.2 * f y.1 y.2) + f y.1 y.2 ^ 2) := by
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    rw [hexp]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hcard : s.card = mx * my := by
    simp [s]
  have hsum_prod :
      ∑ x ∈ s, f x.1 x.2 = ∑ p : Fin mx, ∑ l : Fin my, f p l := by
    simpa [s] using (Fintype.sum_prod_type (fun x : Fin mx × Fin my ↦ f x.1 x.2))
  have hsum_prod_sq :
      ∑ x ∈ s, f x.1 x.2 ^ 2 = ∑ p : Fin mx, ∑ l : Fin my, f p l ^ 2 := by
    simpa [s] using (Fintype.sum_prod_type (fun x : Fin mx × Fin my ↦ f x.1 x.2 ^ 2))
  rw [hcard, hsum_prod, hsum_prod_sq, heq, sub_self, mul_zero] at hsum_id
  have hzero :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      Finset.sum_nonneg fun y _ ↦ sq_nonneg (f x.1 x.2 - f y.1 y.2)).mp hsum_id
  intro p l
  have hp := hzero (p, l) (Finset.mem_univ _)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
    sq_nonneg (f p l - f y.1 y.2)).mp hp (⟨0, hmx⟩, ⟨0, hmy⟩) (Finset.mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)

private lemma eq_one_of_norm_eq_one_of_re_eq_one {z : ℂ} (hnorm : ‖z‖ = 1) (hre : z.re = 1) :
    z = 1 := by
  have hsq : z.re * z.re + z.im * z.im = 1 := by
    have hns := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, hnorm, one_pow] at hns
    exact hns
  have him : z.im = 0 := by
    nlinarith [hre, hsq]
  exact Complex.ext hre him

private lemma exp_neg_mul_I_eq_const_of_norm_sum_eq {mx my : ℕ} (hmx : 0 < mx) (hmy : 0 < my)
    (a : Fin mx → Fin my → ℝ) (ha : ∀ p l, 0 < a p l) (φ : Fin mx → Fin my → ℝ)
    (hnorm :
      ‖∑ p : Fin mx, ∑ l : Fin my, (a p l : ℂ) * Complex.exp (-(φ p l : ℂ) * Complex.I)‖ =
        ∑ p : Fin mx, ∑ l : Fin my, a p l) :
    ∀ p l,
      Complex.exp (-(φ p l : ℂ) * Complex.I) =
        Complex.exp (-(φ ⟨0, hmx⟩ ⟨0, hmy⟩ : ℂ) * Complex.I) := by
  let u : Fin mx → Fin my → ℂ := fun p l ↦ Complex.exp (-(φ p l : ℂ) * Complex.I)
  let S : ℂ := ∑ p : Fin mx, ∑ l : Fin my, (a p l : ℂ) * u p l
  let w : ℂ := Complex.exp (-(Complex.arg S : ℂ) * Complex.I)
  have hu_norm : ∀ p l, ‖u p l‖ = 1 := fun p l ↦ by
    dsimp [u]
    rw [← Complex.ofReal_neg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]
    rw [← Complex.ofReal_neg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hSw : S * w = (‖S‖ : ℂ) := by
    calc
      S * w = ((‖S‖ : ℂ) * Complex.exp ((Complex.arg S : ℂ) * Complex.I)) * w := by
        rw [Complex.norm_mul_exp_arg_mul_I]
      _ = (‖S‖ : ℂ) * (Complex.exp ((Complex.arg S : ℂ) * Complex.I) * w) := by
        ring
      _ = (‖S‖ : ℂ) *
          Complex.exp ((Complex.arg S : ℂ) * Complex.I + -(Complex.arg S : ℂ) * Complex.I) := by
        dsimp [w]
        rw [← Complex.exp_add]
      _ = (‖S‖ : ℂ) := by
        have harg : (Complex.arg S : ℂ) * Complex.I + -(Complex.arg S : ℂ) * Complex.I = 0 := by
          ring
        rw [harg, Complex.exp_zero, mul_one]
  have hSw_re : ∑ p : Fin mx, ∑ l : Fin my, a p l * (u p l * w).re = ‖S‖ := by
    have hmul : S * w = ∑ p : Fin mx, ∑ l : Fin my, (a p l : ℂ) * (u p l * w) := by
      dsimp [S]
      simp only [Finset.sum_mul, mul_assoc]
    have hre := congrArg Complex.re (hmul.symm.trans hSw)
    simpa only [Complex.re_sum, Complex.re_ofReal_mul, Complex.ofReal_re] using hre
  have hsum_zero : ∑ p : Fin mx, ∑ l : Fin my, a p l * (1 - (u p l * w).re) = 0 := by
    have hsub :
        ∑ p : Fin mx, ∑ l : Fin my, a p l * (1 - (u p l * w).re) =
          (∑ p : Fin mx, ∑ l : Fin my, a p l) -
            ∑ p : Fin mx, ∑ l : Fin my, a p l * (u p l * w).re := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [hsub, hSw_re, hnorm, sub_self]
  have hterm_nonneg : ∀ p l, 0 ≤ a p l * (1 - (u p l * w).re) := fun p l ↦ by
    have hle : (u p l * w).re ≤ 1 := by
      calc
        (u p l * w).re ≤ ‖u p l * w‖ := Complex.re_le_norm _
        _ = ‖u p l‖ * ‖w‖ := norm_mul _ _
        _ = 1 := by rw [hu_norm p l, hw_norm, mul_one]
    exact mul_nonneg (ha p l).le (sub_nonneg.mpr hle)
  have hzero_outer :=
    (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦
      Finset.sum_nonneg fun l _ ↦ hterm_nonneg p l).mp hsum_zero
  have huw_eq_one : ∀ p l, u p l * w = 1 := fun p l ↦ by
    have hzero_inner :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦ hterm_nonneg p l').mp
        (hzero_outer p (Finset.mem_univ _)) l (Finset.mem_univ _)
    have hre_eq : (u p l * w).re = 1 := by
      have hsub0 : 1 - (u p l * w).re = 0 :=
        (mul_eq_zero.mp hzero_inner).resolve_left (ha p l).ne'
      linarith
    have hnorm_uw : ‖u p l * w‖ = 1 := by
      rw [norm_mul, hu_norm p l, hw_norm, mul_one]
    exact eq_one_of_norm_eq_one_of_re_eq_one hnorm_uw hre_eq
  intro p l
  exact mul_right_cancel₀ (Complex.exp_ne_zero _)
    ((huw_eq_one p l).trans (huw_eq_one ⟨0, hmx⟩ ⟨0, hmy⟩).symm)

/-- Exact evaluation of `snr` at `(r1h, fun _ _ ↦ L.optAmp r1h, L.optPhase r1h)` in terms of
`reducedSnrFactor r1h`. -/
lemma AutonomousRISLink.snr_optConfig_eq {r1h : ℝ} (h : L.IsFeasiblePlacement r1h) :
    L.snr r1h (fun _ _ ↦ L.optAmp r1h) (L.optPhase r1h) =
      16 * L.txPower * L.txMaxGain * L.rxMaxGain * (L.wavelength / (4 * Real.pi)) ^ 4 *
        (L.totalElements : ℝ) ^ 2 * L.reducedSnrFactor r1h := by
  have hamp_nonneg : ∀ (p : Fin L.mx) (l : Fin L.my), 0 ≤ L.optAmp r1h :=
    fun _ _ ↦ (L.optAmp_mem_Ioo h).1.le
  have hnorm :
      ‖L.arrayFactor r1h (fun _ _ ↦ L.optAmp r1h) (L.optPhase r1h)‖ =
        (L.totalElements : ℝ) * L.optAmp r1h := by
    have hcoph :
        ‖L.arrayFactor r1h (fun _ _ ↦ L.optAmp r1h) (L.optPhase r1h)‖ =
          ∑ _p : Fin L.mx, ∑ _l : Fin L.my, L.optAmp r1h :=
      L.norm_arrayFactor_cophased r1h hamp_nonneg
    rw [hcoph]
    simp [AutonomousRISLink.totalElements_def, mul_assoc]
  rw [L.snr_eq_expanded, hnorm, mul_pow, L.optAmp_sq h, L.reducedSnrFactor_eq]
  ring

/-- Global Cauchy–Schwarz + triangle-inequality upper bound on `L.snr r1h amp phase` for any
feasible configuration `amp` at $r_{1,h}$. -/
lemma AutonomousRISLink.snr_le_reducedSnrFactor (r1h : ℝ)
    {amp : Fin L.mx → Fin L.my → ℝ} (hamp : L.IsFeasibleConfig r1h amp)
    (phase : Fin L.mx → Fin L.my → ℝ) :
    L.snr r1h amp phase ≤
      16 * L.txPower * L.txMaxGain * L.rxMaxGain * (L.wavelength / (4 * Real.pi)) ^ 4 *
        (L.totalElements : ℝ) ^ 2 * L.reducedSnrFactor r1h := by
  rw [L.isFeasibleConfig_iff] at hamp
  have hpos_amp : ∀ p l, 0 ≤ amp p l := fun p l ↦ (hamp.2 p l).1.le
  have htri : ‖L.arrayFactor r1h amp phase‖ ^ 2 ≤ (∑ p : Fin L.mx, ∑ l : Fin L.my, amp p l) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (L.norm_arrayFactor_le r1h hpos_amp phase) 2
  have hcs :
      (∑ p : Fin L.mx, ∑ l : Fin L.my, amp p l) ^ 2 ≤
        (L.totalElements : ℝ) * ∑ p : Fin L.mx, ∑ l : Fin L.my, amp p l ^ 2 := by
    rw [AutonomousRISLink.totalElements_def]
    exact sq_sum_prod_le_card_mul_sum_sq amp
  have hharv :
      ∑ p : Fin L.mx, ∑ l : Fin L.my, amp p l ^ 2 =
        (L.totalElements : ℝ) - L.risPower / L.perRuHarvestedCoeff r1h := by
    have h1 := hamp.1
    rw [L.harvestedPower_eq_sum_sq] at h1
    have hH : L.perRuHarvestedCoeff r1h ≠ 0 := (L.perRuHarvestedCoeff_pos r1h).ne'
    field_simp [hH] at h1 ⊢
    linarith
  have hbound :
      ‖L.arrayFactor r1h amp phase‖ ^ 2 ≤
        (L.totalElements : ℝ) ^ 2 * (1 - L.risPower / L.maxHarvestedPower r1h) := by
    refine htri.trans (hcs.trans_eq ?_)
    rw [hharv, L.maxHarvestedPower_def]
    have hMs : (L.totalElements : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr L.totalElements_pos.ne'
    have hH : L.perRuHarvestedCoeff r1h ≠ 0 := (L.perRuHarvestedCoeff_pos r1h).ne'
    field_simp
  rw [L.snr_eq_expanded, L.reducedSnrFactor_eq]
  have hpref : 0 < L.cophasedPositionCoeff r1h := L.cophasedPositionCoeff_pos r1h
  rw [L.cophasedPositionCoeff_def] at hpref
  calc
    16 * L.txPower * L.txMaxGain * L.rxMaxGain * (L.wavelength / (4 * Real.pi)) ^ 4 *
        (Real.cos (L.incidenceAngle r1h) * Real.cos (L.departureAngle r1h) /
          ((r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
            ((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) *
            L.noisePowerWatts)) *
        ‖L.arrayFactor r1h amp phase‖ ^ 2
      ≤
        16 * L.txPower * L.txMaxGain * L.rxMaxGain * (L.wavelength / (4 * Real.pi)) ^ 4 *
          (Real.cos (L.incidenceAngle r1h) * Real.cos (L.departureAngle r1h) /
            ((r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
              ((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.rxHeight) ^ 2) *
              L.noisePowerWatts)) *
          ((L.totalElements : ℝ) ^ 2 * (1 - L.risPower / L.maxHarvestedPower r1h)) := by
        gcongr
    _ =
        16 * L.txPower * L.txMaxGain * L.rxMaxGain * (L.wavelength / (4 * Real.pi)) ^ 4 *
          (L.totalElements : ℝ) ^ 2 *
          ((Real.cos (L.incidenceAngle r1h) * Real.cos (L.departureAngle r1h) /
              ((r1h ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
                ((L.txRxHorizDist - r1h) ^ 2 + L.risPerpDist ^ 2 +
                  (L.risHeight - L.rxHeight) ^ 2) *
                L.noisePowerWatts)) *
            (1 - L.risPower / L.maxHarvestedPower r1h)) := by
        ring

end AlgebraicReduction

/-! ### 2. Proposition 1 (`Paper.tex`, lines 773–799): Global Optimality and Necessity -/

section MainProposition

variable (L : AutonomousRISLink)

/-- **Proposition 1 (`Paper.tex`, lines 773–799, domain-general form)**:
For any placement domain $S \subseteq \mathbb{R}$ containing at least one feasible RIS placement,
if $r_{1,h}^* \in S$ maximizes $G(r_{1,h})$ on $S$, then $(r_{1,h}^*, A_{p,l}^*(r_{1,h}^*),
\varphi_{p,l}^*(r_{1,h}^*))$ is feasible for Eq. (13) and globally maximizes
$\rho_s(r_{1,h}, \mathbf{A}, \boldsymbol{\varphi})$ over all $r_{1,h} \in S$ and all feasible
$(\mathbf{A}, \boldsymbol{\varphi})$. -/
theorem AutonomousRISLink.proposition_problem_solution_on (S : Set ℝ)
    (hFeas : ∃ r0 ∈ S, L.IsFeasiblePlacement r0)
    {r1hStar : ℝ} (hMax : IsMaxOn L.reducedSnrFactor S r1hStar) :
    L.IsFeasibleConfig r1hStar (fun _ _ ↦ L.optAmp r1hStar) ∧
      ∀ r1h ∈ S, ∀ amp phase, L.IsFeasibleConfig r1h amp →
        L.snr r1h amp phase ≤
          L.snr r1hStar (fun _ _ ↦ L.optAmp r1hStar) (L.optPhase r1hStar) := by
  rcases hFeas with ⟨r0, hr0S, hr0Feas⟩
  have hr0_pos : 0 < L.reducedSnrFactor r0 :=
    (L.reducedSnrFactor_pos_iff hr0Feas.1).mpr hr0Feas
  have hStar_pos : 0 < L.reducedSnrFactor r1hStar :=
    lt_of_lt_of_le hr0_pos (hMax hr0S)
  have hStarFeas : L.IsFeasiblePlacement r1hStar :=
    (L.reducedSnrFactor_pos_iff hr0Feas.1).mp hStar_pos
  refine ⟨L.isFeasibleConfig_optAmp hStarFeas, fun r1h hr1hS amp phase hamp ↦ ?_⟩
  rw [L.snr_optConfig_eq hStarFeas]
  refine (L.snr_le_reducedSnrFactor r1h hamp phase).trans ?_
  exact mul_le_mul_of_nonneg_left (hMax hr1hS) (scaleCoeff_pos L).le

/-- **Proposition 1 (`Paper.tex`, lines 773–799, unconstrained horizontal coordinate)**:
Whenever the optimization problem Eq. (13) is feasible
(`∃ r0 amp0, L.IsFeasibleConfig r0 amp0`), any global maximizer $r_{1,h}^*$ of $G(r_{1,h})$
yields a feasible configuration
$(r_{1,h}^*, \mathbf{A}^*(r_{1,h}^*), \boldsymbol{\varphi}^*(r_{1,h}^*))$
that globally maximizes $\rho_s(r_{1,h}, \mathbf{A}, \boldsymbol{\varphi})$ over all feasible
configurations. -/
theorem AutonomousRISLink.proposition_problem_solution
    (hFeas : ∃ r0 amp0, L.IsFeasibleConfig r0 amp0)
    {r1hStar : ℝ} (hMax : IsMaxOn L.reducedSnrFactor Set.univ r1hStar) :
    L.IsFeasibleConfig r1hStar (fun _ _ ↦ L.optAmp r1hStar) ∧
      ∀ r1h amp phase, L.IsFeasibleConfig r1h amp →
        L.snr r1h amp phase ≤
          L.snr r1hStar (fun _ _ ↦ L.optAmp r1hStar) (L.optPhase r1hStar) := by
  rcases hFeas with ⟨r0, _, hr0⟩
  have h :=
    L.proposition_problem_solution_on Set.univ ⟨r0, Set.mem_univ r0, hr0.isFeasiblePlacement⟩ hMax
  exact ⟨h.1, fun r1h amp phase hamp ↦ h.2 r1h (Set.mem_univ r1h) amp phase hamp⟩

/-- **Converse of Proposition 1 (`Paper.tex`, lines 773–799, necessity)**:
If $(r_{1,h}^*, \mathbf{A}^*, \boldsymbol{\varphi}^*)$ with $r_{1,h}^* \in S$ is feasible and
globally maximizes $\rho_s$ over all feasible configurations in $S$, then $r_{1,h}^*$ maximizes
$G(r_{1,h})$ on $S$, $A_{p,l}^* = A_{p,l}^*(r_{1,h}^*)$ for every RU $(p, l)$, and the RU phases
are co-phased with $\varphi_{p,l}^*(r_{1,h}^*)$ up to a single common phase shift $\theta \in
\mathbb{R}$. -/
theorem AutonomousRISLink.proposition_problem_solution_converse (S : Set ℝ)
    {r1hStar : ℝ} (hr1hStarS : r1hStar ∈ S)
    {ampStar phaseStar : Fin L.mx → Fin L.my → ℝ}
    (hFeasStar : L.IsFeasibleConfig r1hStar ampStar)
    (hOpt :
      ∀ r1h ∈ S, ∀ amp phase, L.IsFeasibleConfig r1h amp →
        L.snr r1h amp phase ≤ L.snr r1hStar ampStar phaseStar) :
    IsMaxOn L.reducedSnrFactor S r1hStar ∧
      (∀ p l, ampStar p l = L.optAmp r1hStar) ∧
      ∃ θ : ℝ, ∀ p l,
        Complex.exp (-((phaseStar p l - L.optPhase r1hStar p l : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-(θ : ℂ) * Complex.I) := by
  have hPlaceStar : L.IsFeasiblePlacement r1hStar := hFeasStar.isFeasiblePlacement
  have hStar_pos : 0 < L.reducedSnrFactor r1hStar :=
    (L.reducedSnrFactor_pos_iff hPlaceStar.1).mpr hPlaceStar
  have hSnrStar_le := L.snr_le_reducedSnrFactor r1hStar hFeasStar phaseStar
  have hMaxG : IsMaxOn L.reducedSnrFactor S r1hStar := by
    intro r1h hr1hS
    by_cases hr1hFeas : L.IsFeasiblePlacement r1h
    · have hcmp :=
        hOpt r1h hr1hS (fun _ _ ↦ L.optAmp r1h) (L.optPhase r1h)
          (L.isFeasibleConfig_optAmp hr1hFeas)
      rw [L.snr_optConfig_eq hr1hFeas] at hcmp
      exact le_of_mul_le_mul_left (hcmp.trans hSnrStar_le) (scaleCoeff_pos L)
    · have hnonpos : L.reducedSnrFactor r1h ≤ 0 := by
        by_contra! hgt
        exact hr1hFeas ((L.reducedSnrFactor_pos_iff hPlaceStar.1).mp hgt)
      exact hnonpos.trans hStar_pos.le
  have hOptGe :=
    hOpt r1hStar hr1hStarS (fun _ _ ↦ L.optAmp r1hStar) (L.optPhase r1hStar)
      (L.isFeasibleConfig_optAmp hPlaceStar)
  rw [L.snr_optConfig_eq hPlaceStar] at hOptGe
  have hSnrEq :
      L.snr r1hStar ampStar phaseStar =
        16 * L.txPower * L.txMaxGain * L.rxMaxGain * (L.wavelength / (4 * Real.pi)) ^ 4 *
          (L.totalElements : ℝ) ^ 2 * L.reducedSnrFactor r1hStar :=
    le_antisymm hSnrStar_le hOptGe
  rw [L.isFeasibleConfig_iff] at hFeasStar
  have hpos_amp : ∀ p l, 0 ≤ ampStar p l := fun p l ↦ (hFeasStar.2 p l).1.le
  have htri :
      ‖L.arrayFactor r1hStar ampStar phaseStar‖ ^ 2 ≤
        (∑ p : Fin L.mx, ∑ l : Fin L.my, ampStar p l) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (L.norm_arrayFactor_le r1hStar hpos_amp phaseStar) 2
  have hcs :
      (∑ p : Fin L.mx, ∑ l : Fin L.my, ampStar p l) ^ 2 ≤
        (L.totalElements : ℝ) * ∑ p : Fin L.mx, ∑ l : Fin L.my, ampStar p l ^ 2 := by
    rw [AutonomousRISLink.totalElements_def]
    exact sq_sum_prod_le_card_mul_sum_sq ampStar
  have hharv :
      ∑ p : Fin L.mx, ∑ l : Fin L.my, ampStar p l ^ 2 =
        (L.totalElements : ℝ) - L.risPower / L.perRuHarvestedCoeff r1hStar := by
    have h1 := hFeasStar.1
    rw [L.harvestedPower_eq_sum_sq] at h1
    have hH : L.perRuHarvestedCoeff r1hStar ≠ 0 := (L.perRuHarvestedCoeff_pos r1hStar).ne'
    field_simp [hH] at h1 ⊢
    linarith
  have hrhs_eq :
      (L.totalElements : ℝ) * ∑ p : Fin L.mx, ∑ l : Fin L.my, ampStar p l ^ 2 =
        (L.totalElements : ℝ) ^ 2 * (1 - L.risPower / L.maxHarvestedPower r1hStar) := by
    rw [hharv, L.maxHarvestedPower_def]
    have hMs : (L.totalElements : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr L.totalElements_pos.ne'
    have hH : L.perRuHarvestedCoeff r1hStar ≠ 0 := (L.perRuHarvestedCoeff_pos r1hStar).ne'
    field_simp
  have hnorm_eq :
      ‖L.arrayFactor r1hStar ampStar phaseStar‖ ^ 2 =
        (L.totalElements : ℝ) ^ 2 * (1 - L.risPower / L.maxHarvestedPower r1hStar) := by
    have hpref : 0 < L.cophasedPositionCoeff r1hStar := L.cophasedPositionCoeff_pos r1hStar
    rw [L.cophasedPositionCoeff_def] at hpref
    have hSnrEq' :
        (16 * L.txPower * L.txMaxGain * L.rxMaxGain * (L.wavelength / (4 * Real.pi)) ^ 4 *
            (Real.cos (L.incidenceAngle r1hStar) * Real.cos (L.departureAngle r1hStar) /
              ((r1hStar ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
                ((L.txRxHorizDist - r1hStar) ^ 2 + L.risPerpDist ^ 2 +
                  (L.risHeight - L.rxHeight) ^ 2) *
                L.noisePowerWatts))) *
          ‖L.arrayFactor r1hStar ampStar phaseStar‖ ^ 2 =
          (16 * L.txPower * L.txMaxGain * L.rxMaxGain * (L.wavelength / (4 * Real.pi)) ^ 4 *
            (Real.cos (L.incidenceAngle r1hStar) * Real.cos (L.departureAngle r1hStar) /
              ((r1hStar ^ 2 + L.risPerpDist ^ 2 + (L.risHeight - L.txHeight) ^ 2) *
                ((L.txRxHorizDist - r1hStar) ^ 2 + L.risPerpDist ^ 2 +
                  (L.risHeight - L.rxHeight) ^ 2) *
                L.noisePowerWatts))) *
            ((L.totalElements : ℝ) ^ 2 * (1 - L.risPower / L.maxHarvestedPower r1hStar)) := by
      calc
        _ = L.snr r1hStar ampStar phaseStar := by rw [L.snr_eq_expanded]
        _ = 16 * L.txPower * L.txMaxGain * L.rxMaxGain * (L.wavelength / (4 * Real.pi)) ^ 4 *
              (L.totalElements : ℝ) ^ 2 * L.reducedSnrFactor r1hStar := hSnrEq
        _ = _ := by rw [L.reducedSnrFactor_eq]; ring
    exact mul_left_cancel₀ hpref.ne' hSnrEq'
  have hcs_eq :
      (∑ p : Fin L.mx, ∑ l : Fin L.my, ampStar p l) ^ 2 =
        ((L.mx * L.my : ℕ) : ℝ) * ∑ p : Fin L.mx, ∑ l : Fin L.my, ampStar p l ^ 2 := by
    rw [← AutonomousRISLink.totalElements_def]
    linarith [htri, hcs, hrhs_eq, hnorm_eq]
  have hall_eq :=
    eq_const_of_sq_sum_eq_card_mul_sum_sq L.mx_pos L.my_pos ampStar hcs_eq
  set a0 : ℝ := ampStar ⟨0, L.mx_pos⟩ ⟨0, L.my_pos⟩
  have ha0_pos : 0 < a0 := (hFeasStar.2 ⟨0, L.mx_pos⟩ ⟨0, L.my_pos⟩).1
  have hconst : ampStar = fun _ _ ↦ a0 := funext fun p ↦ funext fun l ↦ hall_eq p l
  have hharv0 : L.harvestedPower r1hStar (fun _ _ ↦ a0) = L.risPower := by
    simpa [hconst] using hFeasStar.1
  rw [L.harvestedPower_const] at hharv0
  have ha0_sq : a0 ^ 2 = 1 - L.risPower / L.maxHarvestedPower r1hStar := by
    have hmax_ne : L.maxHarvestedPower r1hStar ≠ 0 := (L.maxHarvestedPower_pos r1hStar).ne'
    field_simp [hmax_ne] at hharv0 ⊢
    linarith
  have ha0_opt : a0 = L.optAmp r1hStar := by
    rw [L.optAmp_eq_sqrt, ← ha0_sq, Real.sqrt_sq ha0_pos.le]
  have hamp_opt : ∀ p l, ampStar p l = L.optAmp r1hStar := fun p l ↦ by
    rw [hall_eq p l, ha0_opt]
  have htri_eq :
      ‖L.arrayFactor r1hStar ampStar phaseStar‖ =
        ∑ p : Fin L.mx, ∑ l : Fin L.my, ampStar p l := by
    have hsq_eq :
        ‖L.arrayFactor r1hStar ampStar phaseStar‖ ^ 2 =
          (∑ p : Fin L.mx, ∑ l : Fin L.my, ampStar p l) ^ 2 := by
      rw [hnorm_eq, ← hrhs_eq, AutonomousRISLink.totalElements_def, hcs_eq]
    have hsum_nonneg : 0 ≤ ∑ p : Fin L.mx, ∑ l : Fin L.my, ampStar p l :=
      Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun l _ ↦ hpos_amp p l
    exact (sq_eq_sq₀ (norm_nonneg _) hsum_nonneg).mp hsq_eq
  have haf_eq :
      L.arrayFactor r1hStar ampStar phaseStar =
        ∑ p : Fin L.mx, ∑ l : Fin L.my,
          (ampStar p l : ℂ) *
            Complex.exp (-((phaseStar p l - L.optPhase r1hStar p l : ℝ) : ℂ) * Complex.I) := by
    rw [L.arrayFactor_def]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [L.optPhase_def, sub_neg_eq_add]
  rw [haf_eq] at htri_eq
  have hphase_eq :=
    exp_neg_mul_I_eq_const_of_norm_sum_eq L.mx_pos L.my_pos ampStar
      (fun p l ↦ (hFeasStar.2 p l).1)
      (fun p l ↦ phaseStar p l - L.optPhase r1hStar p l) htri_eq
  refine ⟨hMaxG, hamp_opt,
    phaseStar ⟨0, L.mx_pos⟩ ⟨0, L.my_pos⟩ - L.optPhase r1hStar ⟨0, L.mx_pos⟩ ⟨0, L.my_pos⟩,
    hphase_eq⟩

end MainProposition

end Papers.arxiv_2105_00163
