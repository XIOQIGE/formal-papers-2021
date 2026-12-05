module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Pandolfi, Kerstin Weinberg, Michael
   Ortiz, "A comparative accuracy and convergence study of eigenerosion and phase-field models
   of fracture", arXiv:2101.12520, https://arxiv.org/abs/2101.12520, DOI:
   https://doi.org/10.1016/j.cma.2021.114078. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12520.DiscretePhaseField
public import Papers.arxiv_2101_12520.EigenerosionAsymptotics
public import Papers.arxiv_2101_12520.WestergaardEnergies

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Griffith Criticality, Scaling Laws, Convergence Comparison, and Table 1 Parameters

Formalization of the remaining analytical statements in Sections 4.2 and 5 of Pandolfi, Weinberg,
and Ortiz (`arXiv:2101.12520v1`, `eigenphase.tex`, lines 605--682) under standard Lean axioms:

1. **Griffith criticality condition (`\ref{criticalGc}`, lines 606--609)**:
   criticality predicate `isCriticalGriffith`, equivalence with the two-tip Irwin energy release
   rate `irwinEnergyReleaseRate`, total Griffith potential `griffithTotalPotential`, and
   exact stationarity equivalence `hasDerivAt_griffithTotalPotential_zero_iff`.
2. **Heuristic optimal length-scale scaling (`\ref{qub7kw}`, lines 652--659)**:
   `heuristicOptimalEps c L h = √(L h / c)` and biconditional characterization of the fine-mesh
   ($h < \epsilon_h$), coarse-mesh ($\epsilon_h < h$), and commensurate ($h = \epsilon_h$) regimes.
3. **Power-law energy convergence model (`\ref{wXRTZm}`, lines 668--677)**:
   `powerLawEnergyModel`, normalized mesh size $h/(2a)$, normalized energy error
   $(\Pi - \Pi_0)/\Pi_0$, sublinear $\alpha = 1/2$ rate for EE
   (`isBigO_eeOptimalInelasticEnergy_sub_rpow_half`), linear $\alpha = 1$ rate for EE+RE
   (`isBigO_eeREInelasticEnergy_sub_rpow_one`), and rate ratio `eeRE_to_ee_convergenceRate_ratio`.
4. **Table 1 and Section 5 line 632 parameter verification (lines 618--633)**:
   exact Table 1 material/loading/mesh parameters, residual bound `< 10⁻¹¹` at `2a = 0.403125`,
   erratum proof that line 632's transposed `2a = 0.403215` exceeds Table 1's residual by
   `> 1000×`, and a joint `m = 2` non-vacuity witness connecting `eePinnedStiffness2D`,
   `eePotentialEnergy`, `q1NeumannPhaseFieldOperator`, `q1PhaseFieldDispStiffness`,
   `q1PhaseFieldSubproblemOperator`, `heuristicOptimalEps`, and `tableMeshSizes`.

## Source correspondence

- `eigenphase.tex`, Sections 4.2 and 5 (lines 605--682):
  - Eq. `\ref{criticalGc}`: `isCriticalGriffith`, `isCriticalGriffith_iff_irwin`,
    `isCriticalGriffith_iff_pi`, `griffithTotalPotential`, `hasDerivAt_griffithTotalPotential`,
    `hasDerivAt_griffithTotalPotential_zero_iff`.
  - Eq. `\ref{qub7kw}`: `heuristicOptimalEps`, `heuristicOptimalEps_nonneg`,
    `heuristicOptimalEps_pos`, `heuristicOptimalEps_sq_iff`, `eq_heuristicOptimalEps_iff`,
    `fineMesh_h_lt_heuristicOptimalEps`, `coarseMesh_heuristicOptimalEps_lt_h`,
    `commensurate_h_eq_heuristicOptimalEps`.
  - Eq. `\ref{wXRTZm}`: `powerLawEnergyModel`, `normalizedMeshSize`, `normalizedEnergyError`,
    `normalizedEnergyError_powerLawEnergyModel`, `isBigO_eeOptimalInelasticEnergy_sub_rpow_half`,
    `isBigO_eeREInelasticEnergy_sub_rpow_one`, `eeRE_to_ee_convergenceRate_ratio`.
  - Table 1 (`\ref{table:materials}`, line 625) and line 632: `tableYoungModulus`,
    `tablePoissonRatio`, `tableFractureToughness`, `tableAppliedStress`, `tableCrackLength`,
    `proseCrackLength`, `tableDomainSize`, `tableMeshRatios`, `tableMeshSizes`,
    `tableMeshSizes_eq`, `table1_criticality_residual`, `prose_line632_criticality_erratum`,
    `convergenceComparison_twoByTwo_witness`.

## Formalization notes

- **Transposed crack-length digits in Section 5 prose (`eigenphase.tex`, line 632 vs Table 1,
  line 625)**: Table 1 lists $2a = 0.403125$, for which the Griffith criticality residual is below
  $10^{-11}$ (`table1_criticality_residual`), whereas line 632 prints $2a = 0.403215$, yielding
  a criticality discrepancy $> 1.3 \times 10^{-8}$ (`prose_line632_criticality_erratum`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_12520

open Asymptotics Filter Matrix Set
open scoped Topology

/-! ### 1. Griffith Criticality Condition (`\ref{criticalGc}`) -/

section GriffithCriticality

/-- Griffith critical energy-release-rate condition (`\ref{criticalGc}`, line 607):
$G_c = \frac{1 - \nu^2}{E} K_{\mathrm{I}}^2$, where $K_{\mathrm{I}} = \sigma_0 \sqrt{\pi a}$. -/
def isCriticalGriffith (E ν Gc σ₀ a : ℝ) : Prop :=
  Gc = ((1 - ν ^ 2) / E) * modeISIF σ₀ a ^ 2

/-- Definitional unfolding of `isCriticalGriffith`. -/
theorem isCriticalGriffith_def (E ν Gc σ₀ a : ℝ) :
    isCriticalGriffith E ν Gc σ₀ a = (Gc = ((1 - ν ^ 2) / E) * modeISIF σ₀ a ^ 2) := by rfl

/-- Equivalence between `isCriticalGriffith` (`\ref{criticalGc}`) and the two-tip Irwin energy
release rate `irwinEnergyReleaseRate E ν σ₀ a = 2 * Gc` (`\ref{xEXTNj}`). -/
theorem isCriticalGriffith_iff_irwin (E ν Gc σ₀ a : ℝ) :
    isCriticalGriffith E ν Gc σ₀ a ↔ irwinEnergyReleaseRate E ν σ₀ a = 2 * Gc := by
  rw [isCriticalGriffith_def, irwinEnergyReleaseRate_def]
  constructor <;> intro h <;> linarith

/-- Explicit $\pi$-expanded equivalence for `isCriticalGriffith` when $a \ge 0$:
$G_c = \frac{1-\nu^2}{E} K_{\mathrm{I}}^2 \iff
2 \frac{1-\nu^2}{E} \pi a \sigma_0^2 = 2 G_c$. -/
theorem isCriticalGriffith_iff_pi (E ν Gc σ₀ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    isCriticalGriffith E ν Gc σ₀ a ↔
      2 * ((1 - ν ^ 2) / E) * Real.pi * a * σ₀ ^ 2 = 2 * Gc := by
  rw [isCriticalGriffith_iff_irwin, irwinEnergyReleaseRate_eq E ν σ₀ ha]

/-- Total Griffith potential energy $\Pi_{\mathrm{tot}}(a) = \Pi(a) + G_c(2a)$ combining the
Westergaard Clapeyron potential (`\ref{exactPotential}`) and the slit-crack fracture energy
(`\ref{fractureenergyextensioncrack}`). -/
def griffithTotalPotential (E ν Gc σ₀ areaΩ a : ℝ) : ℝ :=
  exactWestergaardPotential E ν σ₀ areaΩ a + slitGriffithFractureEnergy Gc a

/-- Definitional unfolding of `griffithTotalPotential`. -/
theorem griffithTotalPotential_def (E ν Gc σ₀ areaΩ a : ℝ) :
    griffithTotalPotential E ν Gc σ₀ areaΩ a =
      exactWestergaardPotential E ν σ₀ areaΩ a + slitGriffithFractureEnergy Gc a := by rfl

/-- Derivative of the Griffith total potential with respect to half-crack length $a$:
$\frac{\partial}{\partial a}\bigl(\Pi(a) + G_c(2a)\bigr) = -G(a) + 2 G_c$ for $a \ge 0$. -/
theorem hasDerivAt_griffithTotalPotential (E ν Gc σ₀ areaΩ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    HasDerivAt (griffithTotalPotential E ν Gc σ₀ areaΩ)
      (-irwinEnergyReleaseRate E ν σ₀ a + 2 * Gc) a := by
  have hfrac : HasDerivAt (slitGriffithFractureEnergy Gc) (2 * Gc) a := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Gc * (2 * s)) (Gc * (2 * 1)) a :=
      ((hasDerivAt_id a).const_mul 2).const_mul Gc
    rw [funext (slitGriffithFractureEnergy_def Gc)]
    refine h1.congr_deriv ?_
    ring
  rw [funext (griffithTotalPotential_def E ν Gc σ₀ areaΩ)]
  exact (hasDerivAt_exactWestergaardPotential E ν σ₀ areaΩ ha).add hfrac

/-- **Griffith stationarity equivalence** (`\ref{criticalGc}`, lines 606--609): for $a \ge 0$
(in particular $a > 0$), the criticality condition $G_c = \frac{1-\nu^2}{E} K_{\mathrm{I}}^2$
holds if and only if the Griffith total potential $\Pi(a) + G_c(2a)$ has zero derivative at $a$. -/
theorem hasDerivAt_griffithTotalPotential_zero_iff (E ν Gc σ₀ areaΩ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    isCriticalGriffith E ν Gc σ₀ a ↔
      HasDerivAt (griffithTotalPotential E ν Gc σ₀ areaΩ) 0 a := by
  rw [isCriticalGriffith_iff_irwin]
  have hd := hasDerivAt_griffithTotalPotential E ν Gc σ₀ areaΩ ha
  constructor
  · intro h
    refine hd.congr_deriv ?_
    linarith
  · intro h0
    have heq := hd.unique h0
    linarith

end GriffithCriticality

/-! ### 2. Heuristic Length-Scale Law $\epsilon_h \sim \sqrt{L h}$ (`\ref{qub7kw}`) -/

section HeuristicLengthScale

/-- Heuristic optimal phase-field length parameter $\epsilon_h = \sqrt{L h / c}$ balancing bulk
resolution $h \sim c \epsilon^2 / L$ against diffuse-interface width (`\ref{qub7kw}`, lines
652--659). -/
def heuristicOptimalEps (c L h : ℝ) : ℝ :=
  Real.sqrt (L * h / c)

/-- Definitional unfolding of `heuristicOptimalEps`. -/
theorem heuristicOptimalEps_def (c L h : ℝ) :
    heuristicOptimalEps c L h = Real.sqrt (L * h / c) := by rfl

/-- Nonnegativity of `heuristicOptimalEps`. -/
theorem heuristicOptimalEps_nonneg (c L h : ℝ) : 0 ≤ heuristicOptimalEps c L h :=
  Real.sqrt_nonneg _

/-- Positivity of `heuristicOptimalEps` for $c > 0$, $L > 0$, and $h > 0$. -/
theorem heuristicOptimalEps_pos {c L h : ℝ} (hc : 0 < c) (hL : 0 < L) (hh : 0 < h) :
    0 < heuristicOptimalEps c L h :=
  Real.sqrt_pos.mpr (by positivity)

/-- Quadratic scaling relation $h = c \epsilon_h^2 / L$ (`eigenphase.tex`, line 656). -/
theorem heuristicOptimalEps_sq_iff {c L h : ℝ} (hc : 0 < c) (hL : 0 < L) (hh : 0 ≤ h) :
    h = c * heuristicOptimalEps c L h ^ 2 / L := by
  rw [heuristicOptimalEps_def, Real.sq_sqrt (by positivity)]
  field_simp [hc.ne', hL.ne']

/-- Biconditional characterization $\epsilon = \epsilon_h \iff h = c \epsilon^2 / L$ for
$\epsilon \ge 0$, $c > 0$, $L > 0$, and $h \ge 0$ (`\ref{qub7kw}`). -/
theorem eq_heuristicOptimalEps_iff {c L h ε : ℝ}
    (hc : 0 < c) (hL : 0 < L) (hh : 0 ≤ h) (hε : 0 ≤ ε) :
    ε = heuristicOptimalEps c L h ↔ h = c * ε ^ 2 / L := by
  rw [heuristicOptimalEps_def, eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) hε,
    div_eq_iff hc.ne', eq_div_iff hL.ne']
  constructor <;> intro h1 <;> linear_combination h1

/-- **Fine-mesh resolution regime** (`eigenphase.tex`, line 658): when $h < L / c$ ($h \ll L$),
the optimal length parameter satisfies $h < \epsilon_h$, so the mesh finely resolves the crack
width. -/
theorem fineMesh_h_lt_heuristicOptimalEps {c L h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    h < L / c ↔ h < heuristicOptimalEps c L h := by
  rw [heuristicOptimalEps_def, Real.lt_sqrt hh.le, lt_div_iff₀ hc, lt_div_iff₀ hc]
  constructor
  · intro hlt
    have hmul : h * (h * c) < h * L := mul_lt_mul_of_pos_left hlt hh
    linarith [show h ^ 2 * c = h * (h * c) by ring, show L * h = h * L by ring]
  · intro hlt
    have hmul : h * (h * c) < h * L := by
      linarith [show h ^ 2 * c = h * (h * c) by ring, show L * h = h * L by ring]
    exact lt_of_mul_lt_mul_left hmul hh.le

/-- **Coarse-mesh under-resolution regime** (`eigenphase.tex`, lines 658--659): when $L / c < h$
($h \gg L$, e.g. at $h = 0.1$ when $L / c < 0.1$), the optimal length parameter satisfies
$\epsilon_h < h$ and is unresolved by the mesh. -/
theorem coarseMesh_heuristicOptimalEps_lt_h {c L h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    L / c < h ↔ heuristicOptimalEps c L h < h := by
  rw [heuristicOptimalEps_def, Real.sqrt_lt' hh, div_lt_iff₀ hc, div_lt_iff₀ hc]
  constructor
  · intro hlt
    have hmul : h * L < h * (h * c) := mul_lt_mul_of_pos_left hlt hh
    linarith [show h ^ 2 * c = h * (h * c) by ring, show L * h = h * L by ring]
  · intro hlt
    have hmul : h * L < h * (h * c) := by
      linarith [show h ^ 2 * c = h * (h * c) by ring, show L * h = h * L by ring]
    exact lt_of_mul_lt_mul_left hmul hh.le

/-- Commensurate threshold $h = L / c \iff \epsilon_h = h$. -/
theorem commensurate_h_eq_heuristicOptimalEps {c L h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    h = L / c ↔ heuristicOptimalEps c L h = h := by
  constructor
  · intro heq
    have h1 : ¬ h < L / c := by linarith
    have h2 : ¬ L / c < h := by linarith
    rw [fineMesh_h_lt_heuristicOptimalEps hc hh] at h1
    rw [coarseMesh_heuristicOptimalEps_lt_h hc hh] at h2
    linarith
  · intro heq
    have h1 : ¬ h < heuristicOptimalEps c L h := by linarith
    have h2 : ¬ heuristicOptimalEps c L h < h := by linarith
    rw [← fineMesh_h_lt_heuristicOptimalEps hc hh] at h1
    rw [← coarseMesh_heuristicOptimalEps_lt_h hc hh] at h2
    linarith

end HeuristicLengthScale

/-! ### 3. Power-Law Energy Convergence Model (`\ref{wXRTZm}`) -/

section PowerLawConvergence

/-- Power-law potential-energy convergence ansatz $\inf \Pi_{\epsilon_h} = \Pi_0 + C h^\alpha$
(`\ref{wXRTZm}`, line 672). -/
def powerLawEnergyModel (pot₀ C α h : ℝ) : ℝ :=
  pot₀ + C * h ^ α

/-- Definitional unfolding of `powerLawEnergyModel`. -/
theorem powerLawEnergyModel_def (pot₀ C α h : ℝ) :
    powerLawEnergyModel pot₀ C α h = pot₀ + C * h ^ α := by rfl

/-- Normalized mesh size $h / (2a)$ (`eigenphase.tex`, line 674 and Fig. `totalEnergyError.eps`). -/
def normalizedMeshSize (h a : ℝ) : ℝ :=
  h / (2 * a)

/-- Definitional unfolding of `normalizedMeshSize`. -/
theorem normalizedMeshSize_def (h a : ℝ) : normalizedMeshSize h a = h / (2 * a) := by rfl

/-- Normalized potential-energy error $(\Pi - \Pi_0) / \Pi_0$ (`eigenphase.tex`, line 674). -/
def normalizedEnergyError (pot pot₀ : ℝ) : ℝ :=
  (pot - pot₀) / pot₀

/-- Definitional unfolding of `normalizedEnergyError`. -/
theorem normalizedEnergyError_def (pot pot₀ : ℝ) :
    normalizedEnergyError pot pot₀ = (pot - pot₀) / pot₀ := by rfl

/-- Normalized power-law scaling identity: for $\Pi_0 \ne 0$, $a > 0$, and $h \ge 0$,
$\frac{(\Pi_0 + C h^\alpha) - \Pi_0}{\Pi_0} =
\frac{C (2a)^\alpha}{\Pi_0} \left(\frac{h}{2a}\right)^\alpha$. -/
theorem normalizedEnergyError_powerLawEnergyModel {pot₀ C α h a : ℝ}
    (hpot : pot₀ ≠ 0) (ha : 0 < a) (hh : 0 ≤ h) :
    normalizedEnergyError (powerLawEnergyModel pot₀ C α h) pot₀ =
      (C * (2 * a) ^ α / pot₀) * normalizedMeshSize h a ^ α := by
  have h2a : 0 < 2 * a := by positivity
  rw [normalizedEnergyError_def, powerLawEnergyModel_def, normalizedMeshSize_def,
    add_sub_cancel_left, Real.div_rpow hh h2a.le]
  have h2a_pow : (2 * a) ^ α ≠ 0 := (Real.rpow_pos_of_pos h2a α).ne'
  field_simp [hpot, h2a_pow]

/-- **Sublinear ($\alpha = 1/2$) convergence rate of discrete eigenerosion (EE)**:
$E_{\mathrm{EE},h}^i - 2 G_c a = O(h^{1/2})$ as $h \to 0^+$, matching the power-law exponent
$\alpha = 1/2$ in `\ref{wXRTZm}` (`eigenphase.tex`, line 676). -/
theorem isBigO_eeOptimalInelasticEnergy_sub_rpow_half (Gc : ℝ) {a : ℝ} (ha : 0 < a) :
    (fun h ↦ eeOptimalInelasticEnergy Gc a h - Gc * (2 * a)) =O[𝓝[>] (0 : ℝ)]
      (fun h : ℝ ↦ h ^ (1 / 2 : ℝ)) := by
  have h1 := isBigO_eeOptimalInelasticEnergy_sub Gc ha
  have h2 : (id : ℝ → ℝ) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ (1 / 2 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with h hh
    have hh0 : 0 < h := hh.1
    have hh1 : h ≤ 1 := hh.2.le
    rw [id_eq, Real.norm_of_nonneg hh0.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hh0.le _), one_mul]
    calc
      h = h ^ (1 : ℝ) := (Real.rpow_one h).symm
      _ ≤ h ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hh0 hh1 (by norm_num)
  have hrem : (fun h ↦ eeOptimalInelasticEnergy Gc a h -
      (Gc * (2 * a) + Gc * Real.sqrt (2 * Real.pi * a * h))) =O[𝓝[>] (0 : ℝ)]
      (fun h : ℝ ↦ h ^ (1 / 2 : ℝ)) :=
    h1.trans h2
  have hlead : (fun h ↦ Gc * Real.sqrt (2 * Real.pi * a * h)) =O[𝓝[>] (0 : ℝ)]
      (fun h : ℝ ↦ h ^ (1 / 2 : ℝ)) := by
    have hbase : (fun h : ℝ ↦ h ^ (1 / 2 : ℝ)) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ (1 / 2 : ℝ)) :=
      isBigO_refl _ _
    refine (hbase.const_mul_left (Gc * Real.sqrt (2 * Real.pi * a))).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [Real.sqrt_mul (by positivity) h, Real.sqrt_eq_rpow h]
    ring
  refine (hrem.add hlead).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h _
  ring

/-- **Linear ($\alpha = 1$) convergence rate of Richardson-extrapolated eigenerosion (EE+RE)**:
$E_{\mathrm{EE+RE},h}^i - 2 G_c a = O(h^1)$ as $h \to 0^+$, matching the power-law exponent
$\alpha = 1$ in `\ref{wXRTZm}` (`eigenphase.tex`, line 676). -/
theorem isBigO_eeREInelasticEnergy_sub_rpow_one (Gc : ℝ) {a : ℝ} (ha : 0 < a) :
    (fun h ↦ eeREInelasticEnergy Gc a h - Gc * (2 * a)) =O[𝓝[>] (0 : ℝ)]
      (fun h : ℝ ↦ h ^ (1 : ℝ)) := by
  refine (isBigO_eeREInelasticEnergy_sub Gc ha).congr' EventuallyEq.rfl ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  simp [Real.rpow_one]

/-- Ratio of the linear EE+RE convergence exponent ($\alpha = 1$) to the square-root EE
convergence exponent ($\alpha = 1/2$): EE+RE converges at twice the rate (`eigenphase.tex`,
line 676). -/
theorem eeRE_to_ee_convergenceRate_ratio : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by
  norm_num

end PowerLawConvergence

/-! ### 4. Table 1 and Section 5 Parameter Verification -/

section Table1Parameters

/-- Young's modulus $E = 10^6$ from Table 1 (`eigenphase.tex`, line 625). -/
def tableYoungModulus : ℝ := 1e6

/-- Definitional unfolding of `tableYoungModulus`. -/
theorem tableYoungModulus_def : tableYoungModulus = 1e6 := by rfl

/-- Poisson's ratio $\nu = 0.25$ from Table 1 (`eigenphase.tex`, line 625). -/
def tablePoissonRatio : ℝ := 0.25

/-- Definitional unfolding of `tablePoissonRatio`. -/
theorem tablePoissonRatio_def : tablePoissonRatio = 0.25 := by rfl

/-- Critical energy release rate $G_c = 5.936506 \times 10^{-5}$ from Table 1 (`eigenphase.tex`,
line 625). -/
def tableFractureToughness : ℝ := 5.936506e-5

/-- Definitional unfolding of `tableFractureToughness`. -/
theorem tableFractureToughness_def : tableFractureToughness = 5.936506e-5 := by rfl

/-- Applied equibiaxial remote tension $\sigma_0 = 10$ from Table 1 (`eigenphase.tex`, line 625). -/
def tableAppliedStress : ℝ := 10

/-- Definitional unfolding of `tableAppliedStress`. -/
theorem tableAppliedStress_def : tableAppliedStress = 10 := by rfl

/-- Initial crack length $2a = 0.403125$ from Table 1 (`eigenphase.tex`, line 625). -/
def tableCrackLength : ℝ := 0.403125

/-- Definitional unfolding of `tableCrackLength`. -/
theorem tableCrackLength_def : tableCrackLength = 0.403125 := by rfl

/-- Transposed crack length $2a = 0.403215$ printed in the Section 5 prose (`eigenphase.tex`,
line 632). -/
def proseCrackLength : ℝ := 0.403215

/-- Definitional unfolding of `proseCrackLength`. -/
theorem proseCrackLength_def : proseCrackLength = 0.403215 := by rfl

/-- Square domain side length $D = 5$ (`eigenphase.tex`, line 632). -/
def tableDomainSize : ℝ := 5

/-- Definitional unfolding of `tableDomainSize`. -/
theorem tableDomainSize_def : tableDomainSize = 5 := by rfl

/-- Five normalized mesh sizes $h / D \in \{0.02, 0.01, 0.005, 0.0025, 0.00125\}$
(`eigenphase.tex`, line 632). -/
def tableMeshRatios : List ℝ := [0.02, 0.01, 0.005, 0.0025, 0.00125]

/-- Definitional unfolding of `tableMeshRatios`. -/
theorem tableMeshRatios_def : tableMeshRatios = [0.02, 0.01, 0.005, 0.0025, 0.00125] := by rfl

/-- Physical mesh sizes $h = (h / D) \cdot D$ for $D = 5$. -/
def tableMeshSizes : List ℝ := tableMeshRatios.map (fun r ↦ r * tableDomainSize)

/-- Definitional unfolding of `tableMeshSizes`. -/
theorem tableMeshSizes_def :
    tableMeshSizes = tableMeshRatios.map (fun r ↦ r * tableDomainSize) := by rfl

/-- Exact evaluation of the five physical mesh sizes
$h \in \{0.1, 0.05, 0.025, 0.0125, 0.00625\}$. -/
theorem tableMeshSizes_eq :
    tableMeshSizes = [0.1, 0.05, 0.025, 0.0125, 0.00625] := by
  simp only [tableMeshSizes_def, tableMeshRatios_def, tableDomainSize_def, List.map]
  norm_num

/-- **Table 1 Griffith criticality residual bound**: for Table 1's $2a = 0.403125$
($a = \mathrm{tableCrackLength} / 2$), both the single-tip critical release rate
$\frac{1-\nu^2}{E} K_{\mathrm{I}}^2$ (`\ref{criticalGc}`) and the two-tip Irwin energy release
rate $G(a)$ (`\ref{xEXTNj}`) match $G_c$ and $2 G_c$, respectively, to within $10^{-11}$. -/
theorem table1_criticality_residual :
    |((1 - tablePoissonRatio ^ 2) / tableYoungModulus) *
        modeISIF tableAppliedStress (tableCrackLength / 2) ^ 2 - tableFractureToughness| <
      1e-11 ∧
    |irwinEnergyReleaseRate tableYoungModulus tablePoissonRatio
        tableAppliedStress (tableCrackLength / 2) - 2 * tableFractureToughness| < 1e-11 := by
  have ha : 0 ≤ tableCrackLength / 2 := by norm_num [tableCrackLength_def]
  have hpi_lo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hpi_hi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have hsif := modeISIF_sq tableAppliedStress ha
  have hirw := irwinEnergyReleaseRate_eq tableYoungModulus tablePoissonRatio tableAppliedStress ha
  rw [hsif, hirw, abs_lt]
  rw [tableYoungModulus_def, tablePoissonRatio_def, tableFractureToughness_def,
    tableAppliedStress_def, tableCrackLength_def]
  refine ⟨⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- **Section 5 line 632 crack-length typo verification**: replacing Table 1's $2a = 0.403125$
by line 632's transposed $2a = 0.403215$ produces a criticality discrepancy exceeding
$1.3 \times 10^{-8}$ (and $> 2.6 \times 10^{-8}$ for the two-tip Irwin rate), over $1{,}000\times$
larger than Table 1's residual. -/
theorem prose_line632_criticality_erratum :
    1.3e-8 <
      ((1 - tablePoissonRatio ^ 2) / tableYoungModulus) *
        modeISIF tableAppliedStress (proseCrackLength / 2) ^ 2 - tableFractureToughness ∧
    2.6e-8 <
      irwinEnergyReleaseRate tableYoungModulus tablePoissonRatio
        tableAppliedStress (proseCrackLength / 2) - 2 * tableFractureToughness ∧
    1000 * |((1 - tablePoissonRatio ^ 2) / tableYoungModulus) *
        modeISIF tableAppliedStress (tableCrackLength / 2) ^ 2 - tableFractureToughness| <
      ((1 - tablePoissonRatio ^ 2) / tableYoungModulus) *
        modeISIF tableAppliedStress (proseCrackLength / 2) ^ 2 - tableFractureToughness := by
  have ha_prose : 0 ≤ proseCrackLength / 2 := by norm_num [proseCrackLength_def]
  have ha_table : 0 ≤ tableCrackLength / 2 := by norm_num [tableCrackLength_def]
  have hpi_lo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hpi_hi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have hsif_p := modeISIF_sq tableAppliedStress ha_prose
  have hsif_t := modeISIF_sq tableAppliedStress ha_table
  have hirw_p := irwinEnergyReleaseRate_eq tableYoungModulus tablePoissonRatio
    tableAppliedStress ha_prose
  rw [hsif_p, hsif_t, hirw_p]
  rw [tableYoungModulus_def, tablePoissonRatio_def, tableFractureToughness_def,
    tableAppliedStress_def, proseCrackLength_def, tableCrackLength_def]
  have htab : |((1 - (0.25 : ℝ) ^ 2) / 1e6) * (10 ^ 2 * (Real.pi * (0.403125 / 2))) -
      5.936506e-5| < 1e-11 := by
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  ring_nf at htab ⊢
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Concrete joint non-vacuity witness on an `m = 2` grid `[-D/2, D/2]^2`
(`2 * h = tableDomainSize`) connecting Table 1 parameters (`tableYoungModulus`,
`tablePoissonRatio`, `tableFractureToughness`,
`tableAppliedStress`, `tableCrackLength`, `tableDomainSize`) to concrete `Q_1` vector plane-strain
eigenerosion (`eePinnedStiffness2D`, `eePotentialEnergy`), unconstrained Neumann phase-field
alternating minimization (`q1NeumannPhaseFieldOperator`, `q1PhaseFieldDispStiffness`,
`q1PhaseFieldSubproblemOperator`, `alternatingMinIter_antitone`), `heuristicOptimalEps`, and
`tableMeshSizes`. -/
theorem convergenceComparison_twoByTwo_witness :
    let E := tableYoungModulus
    let ν := tablePoissonRatio
    let Gc := tableFractureToughness
    let σ₀ := tableAppliedStress
    let a := tableCrackLength / 2
    let x₀ := -tableDomainSize / 2
    let h := tableDomainSize / 2
    let ε : ℝ := 1 / 100
    let η : ℝ := 1e-6
    let eroded := alignedCrackErodedCells 2 0 1 a h
    let K_ee := eePinnedStiffness2D 2 E ν x₀ h eroded η
    let u_ee := K_ee⁻¹ *ᵥ isoRestrict (q1WestergaardTractionVec 2 a σ₀ x₀ h)
    let crack : Finset (Fin 3 × Fin 3) := {(1, 1)}
    let uSeq := alternatingMinDispSeq 2 E ν Gc a σ₀ x₀ h ε η 0 crack
    let vSeq := alternatingMinPhaseSeq 2 E ν Gc a σ₀ x₀ h ε η 0 crack
    (2 : ℝ) * h = tableDomainSize ∧
    K_ee.PosDef ∧
    (∀ v_pin : IsoDispDOF 2 → ℝ,
      eePotentialEnergy 2 E ν Gc a σ₀ x₀ h (eeOptimalEps a h) η eroded (isoEmbed u_ee) ≤
        eePotentialEnergy 2 E ν Gc a σ₀ x₀ h (eeOptimalEps a h) η eroded (isoEmbed v_pin)) ∧
    (∀ ε' : ℝ, 0 < ε' →
      eePotentialEnergy 2 E ν Gc a σ₀ x₀ h (eeOptimalEps a h) η eroded (isoEmbed u_ee) ≤
        eePotentialEnergy 2 E ν Gc a σ₀ x₀ h ε' η eroded (isoEmbed u_ee)) ∧
    (q1NeumannPhaseFieldOperator 2 Gc ε h).PosDef ∧
    (q1PhaseFieldDispStiffness 2 E ν x₀ h η (vSeq 0)).PosDef ∧
    (q1PhaseFieldSubproblemOperator 2 E ν Gc x₀ h ε (isoEmbed (uSeq 1))).PosDef ∧
    discretePhaseFieldPotential 2 E ν Gc a σ₀ x₀ h ε η (isoEmbed (uSeq 1)) (vSeq 1) ≤
      discretePhaseFieldPotential 2 E ν Gc a σ₀ x₀ h ε η (isoEmbed (uSeq 0)) (vSeq 0) ∧
    heuristicOptimalEps 1 tableCrackLength (1 / 10) = Real.sqrt (tableCrackLength / 10) ∧
    tableMeshSizes = [0.1, 0.05, 0.025, 0.0125, 0.00625] := by
  intro E ν Gc σ₀ a x₀ h ε η eroded K_ee u_ee crack uSeq vSeq
  have hE : 0 < E := by norm_num [E, tableYoungModulus_def]
  have hν1 : -1 < ν := by norm_num [ν, tablePoissonRatio_def]
  have hν2 : ν < 1 / 2 := by norm_num [ν, tablePoissonRatio_def]
  have hGc : 0 < Gc := by norm_num [Gc, tableFractureToughness_def]
  have ha : 0 < a := by norm_num [a, tableCrackLength_def]
  have hh : 0 < h := by norm_num [h, tableDomainSize_def]
  have hε : 0 < ε := by norm_num [ε]
  have hη : 0 < η := by norm_num [η]
  have hx_lo : x₀ < -a := by norm_num [x₀, a, tableDomainSize_def, tableCrackLength_def]
  have hx_hi : a < x₀ + (2 : ℝ) * h := by
    norm_num [x₀, a, h, tableDomainSize_def, tableCrackLength_def]
  have hK_ee : K_ee.PosDef := posDef_eePinnedStiffness2D 2 hE hν1 hν2 x₀ hh hη eroded
  have hsol_ee : K_ee *ᵥ u_ee = isoRestrict (q1WestergaardTractionVec 2 a σ₀ x₀ h) := by
    dsimp [u_ee]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hK_ee.isUnit),
      Matrix.one_mulVec]
  refine ⟨by dsimp [h]; ring, hK_ee,
    fun v_pin ↦ (eePotentialEnergy_pinned_min_u 2 hE hν1 hν2 Gc ha.le σ₀ x₀ hh hx_lo hx_hi
      (eeOptimalEps a h) hη eroded hsol_ee v_pin).1,
    fun ε' hε' ↦ eePotentialEnergy_min_eps 2 E ν σ₀ x₀ η eroded (isoEmbed u_ee) hGc.le ha hh hε',
    posDef_q1NeumannPhaseFieldOperator 2 hGc hε hh,
    posDef_q1PhaseFieldDispStiffness 2 hE hν1 hν2 x₀ hh hη (vSeq 0),
    posDef_q1PhaseFieldSubproblemOperator 2 hE hν1 hν2 hGc x₀ hh hε (isoEmbed (uSeq 1)),
    alternatingMinIter_antitone 2 hE hν1 hν2 hGc ha.le σ₀ x₀ hh hx_lo hx_hi hε hη 0 crack
      (Nat.le_succ 0),
    ?_, tableMeshSizes_eq⟩
  rw [heuristicOptimalEps_def]
  congr 1
  ring

end Table1Parameters

end Papers.arxiv_2101_12520
