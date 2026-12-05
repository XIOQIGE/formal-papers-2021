module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stelios Louka, Christos Kourtellaris,
   Charalambos D. Charalambous, "Feedback Capacity Formulas of AGN Channels Driven by
   Nonstationary Autoregressive Moving Average Noise", arXiv:2106.04969 (v1),
   https://arxiv.org/abs/2106.04969. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04969.RiccatiStability

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Admissible Strategies, Sum-of-Squares Bounds, and Variational Feedback Capacity

Admissible time-invariant strategy sets `${\cal P}^\infty$` and `${\cal P}^\infty(\kappa)$`,
the unique stabilizing ARE solution `uniqueStabilizingARE`, sum-of-squares and uniform
innovation-variance bounds across $|c| < 1$, $|c| = 1$, and $|c| > 1$, Cesàro convergence
independent of initial covariance $K_0 \ge 0$, and the variational `sSup` characterization of
time-invariant feedback capacity for `arXiv:2106.04969v1`.

## Main declarations

- `Papers.arxiv_2106_04969.admissibleSet`,
  `Papers.arxiv_2106_04969.uniqueStabilizingARE`,
  `Papers.arxiv_2106_04969.admissibleSetPower`, `Papers.arxiv_2106_04969.tiRate`,
  `Papers.arxiv_2106_04969.tiFeedbackCapacity`: admissible strategy sets and steady-state
  feedback capacity.
- `Papers.arxiv_2106_04969.are_sos_upper_bound`,
  `Papers.arxiv_2106_04969.innovVar_le_of_admissibleSetPower`,
  `Papers.arxiv_2106_04969.bddAbove_tiRate_image`: sum-of-squares and uniform upper bounds on
  the admissible rate image across all three regimes $|c| < 1$, $|c| = 1$, and $|c| > 1$.
- `Papers.arxiv_2106_04969.thmf_cesaro_convergence`,
  `Papers.arxiv_2106_04969.thmf_capacity_eq_sSup`,
  `Papers.arxiv_2106_04969.thmf_capacity_indep_init`,
  `Papers.arxiv_2106_04969.thmf_eq_max_of_attained`: Cesàro convergence independent of
  initial condition and variational `sSup` characterization of capacity.

## Source correspondence

- Section 2.3 (Riccati and variational parts of Theorem `\ref{thmf}` repaired: `\ref{adm_set}`,
  `\ref{ll_3}`, `\ref{ll_4}`, Cesàro convergence independent of initial state, and `sSup`
  capacity characterization) of
  `FB_Capacity_AGN_ARMA_Noise_2021-02-02.tex`.

## Formalization Notes

- **Theorem `\ref{thmf}` (`arXiv:2106.04969v1`, Section 2.3)**:
  Theorem `\ref{thmf}` assumes $\kappa > 0$ for nonemptiness of ${\cal P}^\infty(\kappa)$ and
  writes the capacity in terms of a maximizing element in ${\cal P}^\infty(\kappa)$. In fact,
  ${\cal P}^\infty(\kappa)$ is already nonempty for all $\kappa \ge 0$ (containing $(a, 0)$), and
  the supremum need not be attained within ${\cal P}^\infty(\kappa)$ when maximizing sequences
  approach the boundary $K_Z^\infty = 0$ with $|\Lambda^\infty - a| \ge 1$. The variational
  characterization holds in general via `sSup` (`thmf_capacity_eq_sSup`) and agrees with the
  maximum whenever a maximizer exists (`thmf_eq_max_of_attained`).
-/

@[expose] public section

namespace Papers.arxiv_2106_04969

open scoped Topology

/-! ### 1. Admissible sets, unique stabilizing ARE solution, and feedback capacity -/

section AdmissibleSets

/-- Admissible time-invariant strategy pairs $(\Lambda^\infty, K_Z^\infty)$ ensuring
$K_Z^\infty \ge 0$, detectability of $\{c, \Lambda^\infty + c - a\}$, and stabilizability of
$\{A^*, B^{*,1/2}\}$. -/
def admissibleSet (a c kW : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ IsDetectable a c p.1 ∧ IsStabilizable a c kW p.1 p.2}

/-- Definitional unfolding of `admissibleSet`. -/
theorem admissibleSet_def (a c kW : ℝ) :
    admissibleSet a c kW =
      {p | 0 ≤ p.2 ∧ IsDetectable a c p.1 ∧ IsStabilizable a c kW p.1 p.2} := rfl

/-- Membership characterization for `admissibleSet`. -/
@[simp, grind =]
theorem mem_admissibleSet {a c kW : ℝ} {p : ℝ × ℝ} :
    p ∈ admissibleSet a c kW ↔
      0 ≤ p.2 ∧ IsDetectable a c p.1 ∧ IsStabilizable a c kW p.1 p.2 := Iff.rfl

/-- Canonical unique stabilizing nonnegative ARE solution $K^\infty(\Lambda, K_Z)$ defined via
the supremum of all nonnegative ARE solutions (which reduces to the unique stabilizing ARE
solution on `admissibleSet`). -/
noncomputable def uniqueStabilizingARE (a c kW lam kZ : ℝ) : ℝ :=
  sSup {K | isARESol a c kW lam kZ K}

/-- Definitional unfolding of `uniqueStabilizingARE`. -/
theorem uniqueStabilizingARE_def (a c kW lam kZ : ℝ) :
    uniqueStabilizingARE a c kW lam kZ = sSup {K | isARESol a c kW lam kZ K} := rfl

/-- Specification of `uniqueStabilizingARE` under detectability and stabilizability: it is a
stabilizing ARE solution and equals every nonnegative ARE solution. -/
theorem uniqueStabilizingARE_spec {a c kW lam kZ : ℝ} (hkW : 0 < kW) (hkZ : 0 ≤ kZ)
    (hdet : IsDetectable a c lam) (hstab : IsStabilizable a c kW lam kZ) :
    isStabilizingARE a c kW lam kZ (uniqueStabilizingARE a c kW lam kZ) ∧
      ∀ K, isARESol a c kW lam kZ K → K = uniqueStabilizingARE a c kW lam kZ := by
  obtain ⟨⟨Kinf, hARE, huniq⟩, hstabARE⟩ :=
    existsUnique_isARESol_of_isDetectable_of_isStabilizable hkW hkZ hdet hstab
  have hset : {K | isARESol a c kW lam kZ K} = {Kinf} := by
    ext K
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hK ↦ huniq K hK, fun hK ↦ hK ▸ hARE⟩
  have hval : uniqueStabilizingARE a c kW lam kZ = Kinf := by
    rw [uniqueStabilizingARE_def, hset, csSup_singleton]
  rw [hval]
  exact ⟨hstabARE Kinf hARE, huniq⟩

/-- `uniqueStabilizingARE` solves the algebraic Riccati equation on the admissible set. -/
theorem uniqueStabilizingARE_aresol {a c kW lam kZ : ℝ} (hkW : 0 < kW) (hkZ : 0 ≤ kZ)
    (hdet : IsDetectable a c lam) (hstab : IsStabilizable a c kW lam kZ) :
    isARESol a c kW lam kZ (uniqueStabilizingARE a c kW lam kZ) :=
  (uniqueStabilizingARE_spec hkW hkZ hdet hstab).1.1

/-- Nonnegativity of `uniqueStabilizingARE` on the admissible set. -/
theorem uniqueStabilizingARE_nonneg {a c kW lam kZ : ℝ} (hkW : 0 < kW) (hkZ : 0 ≤ kZ)
    (hdet : IsDetectable a c lam) (hstab : IsStabilizable a c kW lam kZ) :
    0 ≤ uniqueStabilizingARE a c kW lam kZ :=
  (uniqueStabilizingARE_aresol hkW hkZ hdet hstab).1

/-- `uniqueStabilizingARE` is stabilizing on the admissible set. -/
theorem uniqueStabilizingARE_stabilizing {a c kW lam kZ : ℝ} (hkW : 0 < kW) (hkZ : 0 ≤ kZ)
    (hdet : IsDetectable a c lam) (hstab : IsStabilizable a c kW lam kZ) :
    isStabilizingARE a c kW lam kZ (uniqueStabilizingARE a c kW lam kZ) :=
  (uniqueStabilizingARE_spec hkW hkZ hdet hstab).1

/-- Any nonnegative ARE solution equals `uniqueStabilizingARE` under detectability and
stabilizability. -/
theorem uniqueStabilizingARE_unique {a c kW lam kZ K : ℝ} (hkW : 0 < kW) (hkZ : 0 ≤ kZ)
    (hdet : IsDetectable a c lam) (hstab : IsStabilizable a c kW lam kZ)
    (hK : isARESol a c kW lam kZ K) :
    K = uniqueStabilizingARE a c kW lam kZ :=
  (uniqueStabilizingARE_spec hkW hkZ hdet hstab).2 K hK

/-- Convergence of the time-invariant DRE sequence from any $K_0 \ge 0$ to
`uniqueStabilizingARE`. -/
theorem uniqueStabilizingARE_tendsto {a c kW lam kZ K₀ : ℝ} (hkW : 0 < kW) (hkZ : 0 ≤ kZ)
    (hdet : IsDetectable a c lam) (hstab : IsStabilizable a c kW lam kZ) (hK₀ : 0 ≤ K₀) :
    Filter.Tendsto (tiDreSeq a c kW K₀ lam kZ) Filter.atTop
      (𝓝 (uniqueStabilizingARE a c kW lam kZ)) :=
  tendsto_tiDreSeq_of_isDetectable_of_isStabilizable hkW hkZ hK₀ hdet hstab
    (uniqueStabilizingARE_aresol hkW hkZ hdet hstab)

/-- Evaluation of `uniqueStabilizingARE` at the zero-rate strategy $(a, 0)$. -/
theorem uniqueStabilizingARE_a_zero {a c kW : ℝ} (hkW : 0 < kW) :
    uniqueStabilizingARE a c kW a 0 = 0 := by
  have hdet : IsDetectable a c a := by
    by_cases hc : c = 0
    · refine isDetectable_iff.mpr (Or.inr ?_)
      simp [hc]
    · refine isDetectable_iff.mpr (Or.inl ?_)
      simpa only [obsMatrixC_apply, add_sub_cancel_left] using hc
  have hstab : IsStabilizable a c kW a 0 :=
    (isStabilizable_iff hkW le_rfl).mpr (Or.inr (by simp))
  exact (uniqueStabilizingARE_unique hkW le_rfl hdet hstab (isARESol_zero_kZ_zero hkW)).symm

/-- Power-constrained admissible set ${\cal P}^\infty(\kappa)$ of time-invariant strategies. -/
def admissibleSetPower (a c kW kappa : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ admissibleSet a c kW |
    powerObj p.1 p.2 (uniqueStabilizingARE a c kW p.1 p.2) ≤ kappa}

/-- Definitional unfolding of `admissibleSetPower`. -/
theorem admissibleSetPower_def (a c kW kappa : ℝ) :
    admissibleSetPower a c kW kappa =
      {p ∈ admissibleSet a c kW |
        powerObj p.1 p.2 (uniqueStabilizingARE a c kW p.1 p.2) ≤ kappa} := rfl

/-- Membership characterization for `admissibleSetPower`. -/
@[simp, grind =]
theorem mem_admissibleSetPower {a c kW kappa : ℝ} {p : ℝ × ℝ} :
    p ∈ admissibleSetPower a c kW kappa ↔
      p ∈ admissibleSet a c kW ∧
        powerObj p.1 p.2 (uniqueStabilizingARE a c kW p.1 p.2) ≤ kappa := Iff.rfl

/-- Inclusion of `admissibleSetPower` into `admissibleSet`. -/
theorem admissibleSetPower_subset_admissibleSet (a c kW kappa : ℝ) :
    admissibleSetPower a c kW kappa ⊆ admissibleSet a c kW :=
  fun _ hp ↦ hp.1

/-- For $K_W > 0$ and $\kappa \ge 0$, the strategy $(a, 0)$ lies in `admissibleSetPower`. -/
theorem a_zero_mem_admissibleSetPower {a c kW kappa : ℝ} (hkW : 0 < kW) (hkappa : 0 ≤ kappa) :
    (a, 0) ∈ admissibleSetPower a c kW kappa := by
  have hdet : IsDetectable a c a := by
    by_cases hc : c = 0
    · refine isDetectable_iff.mpr (Or.inr ?_)
      simp [hc]
    · refine isDetectable_iff.mpr (Or.inl ?_)
      simpa only [obsMatrixC_apply, add_sub_cancel_left] using hc
  have hstab : IsStabilizable a c kW a 0 :=
    (isStabilizable_iff hkW le_rfl).mpr (Or.inr (by simp))
  refine ⟨⟨le_rfl, hdet, hstab⟩, ?_⟩
  rw [uniqueStabilizingARE_a_zero hkW, powerObj_apply, mul_zero, add_zero]
  exact hkappa

/-- For $K_W > 0$ and $\kappa \ge 0$, `admissibleSetPower` is nonempty (witnessed by $(a, 0)$). -/
theorem admissibleSetPower_nonempty {a c kW kappa : ℝ} (hkW : 0 < kW) (hkappa : 0 ≤ kappa) :
    (admissibleSetPower a c kW kappa).Nonempty :=
  ⟨(a, 0), a_zero_mem_admissibleSetPower hkW hkappa⟩

/-- Steady-state directed information rate associated with an admissible strategy
$p = (\Lambda^\infty, K_Z^\infty)$. -/
noncomputable def tiRate (a c kW : ℝ) (p : ℝ × ℝ) : ℝ :=
  infoObj a c kW p.1 p.2 (uniqueStabilizingARE a c kW p.1 p.2)

/-- Definitional unfolding of `tiRate`. -/
theorem tiRate_def (a c kW : ℝ) :
    tiRate a c kW = fun p ↦ infoObj a c kW p.1 p.2 (uniqueStabilizingARE a c kW p.1 p.2) := rfl

/-- Evaluation of `tiRate`. -/
@[simp, grind =]
theorem tiRate_apply (a c kW : ℝ) (p : ℝ × ℝ) :
    tiRate a c kW p = infoObj a c kW p.1 p.2 (uniqueStabilizingARE a c kW p.1 p.2) := rfl

/-- Nonnegativity of `tiRate` on `admissibleSet`. -/
theorem tiRate_nonneg {a c kW : ℝ} {p : ℝ × ℝ} (hkW : 0 < kW)
    (hp : p ∈ admissibleSet a c kW) : 0 ≤ tiRate a c kW p := by
  rw [tiRate_apply]
  exact infoObj_nonneg hkW (uniqueStabilizingARE_nonneg hkW hp.1 hp.2.1 hp.2.2) hp.1

/-- Time-invariant feedback capacity defined as the supremum of `tiRate` over
`admissibleSetPower`. -/
noncomputable def tiFeedbackCapacity (a c kW kappa : ℝ) : ℝ :=
  sSup (tiRate a c kW '' admissibleSetPower a c kW kappa)

/-- Definitional unfolding of `tiFeedbackCapacity`. -/
theorem tiFeedbackCapacity_def (a c kW kappa : ℝ) :
    tiFeedbackCapacity a c kW kappa =
      sSup (tiRate a c kW '' admissibleSetPower a c kW kappa) := rfl

end AdmissibleSets

/-! ### 2. Sum-of-squares identity and uniform upper bounds on `innovVar` and `tiRate` -/

section UpperBounds

/-- Exact sum-of-squares identity governing the innovation variance at any ARE fixed point when
$c^2 \neq 1$. -/
theorem are_sos_upper_bound {a c kW K lam kZ : ℝ} (kappa : ℝ) (hc : c ^ 2 - 1 ≠ 0)
    (hI : innovVar a c kW K lam kZ ≠ 0) (hfix : dreStep a c kW K lam kZ = K) :
    (c ^ 2 - 1) * ((c ^ 2 - 1) * K + kW) *
        ((c * kW * (c - 2 * a + a ^ 2 * c) + c ^ 2 * kappa * (c ^ 2 - 1)) / (c ^ 2 - 1) -
          innovVar a c kW K lam kZ) =
      c ^ 2 * (c ^ 2 - 1) * ((c ^ 2 - 1) * K + kW) * (kappa - powerObj lam kZ K) +
        (c * (c ^ 2 - 1) * (lam * K) + kW * (a * c - 1)) ^ 2 := by
  have h1 :
      (c ^ 2 - 1) * ((c ^ 2 - 1) * K + kW) *
          ((c * kW * (c - 2 * a + a ^ 2 * c) + c ^ 2 * kappa * (c ^ 2 - 1)) / (c ^ 2 - 1) -
            innovVar a c kW K lam kZ) =
        ((c ^ 2 - 1) * K + kW) *
          (c * kW * (c - 2 * a + a ^ 2 * c) + c ^ 2 * kappa * (c ^ 2 - 1) -
            (c ^ 2 - 1) * innovVar a c kW K lam kZ) := by
    field_simp [hc]
  rw [h1]
  have hpi := are_power_innov_identity hI hfix
  simp only [innovVar_apply, powerObj_apply] at hpi ⊢
  linear_combination (c ^ 2 - 1) ^ 2 * hpi

/-- Uniform upper bound on `innovVar` over `admissibleSetPower` in the stable pole regime
$|c| < 1$. -/
theorem innovVar_le_of_abs_lt_one {a c kW kappa : ℝ} {p : ℝ × ℝ} (hkW : 0 < kW)
    (hc : |c| < 1) (hp : p ∈ admissibleSetPower a c kW kappa) :
    innovVar a c kW (uniqueStabilizingARE a c kW p.1 p.2) p.1 p.2 ≤
      2 * kappa + 2 * (c - a) ^ 2 * (kW / (1 - c ^ 2)) + kW := by
  set K := uniqueStabilizingARE a c kW p.1 p.2
  have hK : 0 ≤ K := uniqueStabilizingARE_nonneg hkW hp.1.1 hp.1.2.1 hp.1.2.2
  have hfix : dreStep a c kW K p.1 p.2 = K :=
    (uniqueStabilizingARE_aresol hkW hp.1.1 hp.1.2.1 hp.1.2.2).2
  have hlin : K ≤ c ^ 2 * K + kW := by
    have hstep := dreStep_le_linear (a := a) (c := c) (lam := p.1) hkW hK hp.1.1
    rwa [hfix] at hstep
  have hcsq : c ^ 2 < 1 := by
    have h1 : |c| ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hc (abs_nonneg _) (by norm_num)
    simpa [sq_abs] using h1
  have hK_ub : K ≤ kW / (1 - c ^ 2) := (le_div_iff₀ (sub_pos.mpr hcsq)).mpr (by linarith)
  have hpow : p.1 ^ 2 * K + p.2 ≤ kappa := by simpa only [powerObj_apply] using hp.2
  have hkZ : 0 ≤ p.2 := hp.1.1
  have hlamK : p.1 ^ 2 * K ≤ kappa := by linarith
  have hsq : (p.1 + c - a) ^ 2 * K ≤ 2 * p.1 ^ 2 * K + 2 * (c - a) ^ 2 * K := by
    have hnonneg : 0 ≤ (p.1 - (c - a)) ^ 2 * K := mul_nonneg (sq_nonneg _) hK
    linarith
  have hca_ub : (c - a) ^ 2 * K ≤ (c - a) ^ 2 * (kW / (1 - c ^ 2)) :=
    mul_le_mul_of_nonneg_left hK_ub (sq_nonneg _)
  simp only [innovVar_apply]
  linarith

/-- Uniform upper bound on `innovVar` over `admissibleSetPower` on the unit-circle boundary
$|c| = 1$. -/
theorem innovVar_le_of_abs_eq_one {a c kW kappa : ℝ} {p : ℝ × ℝ} (hkW : 0 < kW)
    (hc : |c| = 1) (hp : p ∈ admissibleSetPower a c kW kappa) :
    innovVar a c kW (uniqueStabilizingARE a c kW p.1 p.2) p.1 p.2 ≤
      4 * kappa + 2 * a ^ 2 * kW + kW := by
  set K := uniqueStabilizingARE a c kW p.1 p.2
  have hK : 0 ≤ K := uniqueStabilizingARE_nonneg hkW hp.1.1 hp.1.2.1 hp.1.2.2
  have hkZ : 0 ≤ p.2 := hp.1.1
  have hfix : dreStep a c kW K p.1 p.2 = K :=
    (uniqueStabilizingARE_aresol hkW hp.1.1 hp.1.2.1 hp.1.2.2).2
  have hI : innovVar a c kW K p.1 p.2 ≠ 0 := (innovVar_pos hkW hK hkZ).ne'
  have hpi := are_power_innov_identity hI hfix
  have hcsq : c ^ 2 = 1 := by simpa [sq_abs, hc] using (sq_abs c).symm
  have hpow : powerObj p.1 p.2 K ≤ kappa := hp.2
  have hid :
      kW * powerObj p.1 p.2 K + a ^ 2 * kW ^ 2 =
        (p.1 * K + (c - a) * K + a * kW) ^ 2 + (c - a) ^ 2 * kW * K := by
    have h1 : ((c ^ 2 - 1) * K + kW) * powerObj p.1 p.2 K = kW * powerObj p.1 p.2 K := by
      rw [hcsq]
      ring
    rw [h1, hcsq] at hpi
    have hc2 : (c - a) ^ 2 * kW * K = (1 - 2 * a * c + a ^ 2) * kW * K := by
      calc (c - a) ^ 2 * kW * K = (c ^ 2 - 2 * a * c + a ^ 2) * kW * K := by ring
        _ = (1 - 2 * a * c + a ^ 2) * kW * K := by rw [hcsq]
    rw [hc2]
    simp only [powerObj_apply] at hpi ⊢
    linarith
  have hca_kW : (c - a) ^ 2 * kW * K ≤ kW * (kappa + a ^ 2 * kW) := by
    have hsq1 : 0 ≤ (p.1 * K + (c - a) * K + a * kW) ^ 2 := sq_nonneg _
    have hmul : kW * powerObj p.1 p.2 K ≤ kW * kappa := mul_le_mul_of_nonneg_left hpow hkW.le
    linarith
  have hca_ub : (c - a) ^ 2 * K ≤ kappa + a ^ 2 * kW := by
    have hmul : kW * ((c - a) ^ 2 * K) ≤ kW * (kappa + a ^ 2 * kW) := by linarith
    exact (mul_le_mul_iff_right₀ hkW).mp hmul
  have hlamK : p.1 ^ 2 * K ≤ kappa := by
    simp only [powerObj_apply] at hpow
    linarith
  have hsq : (p.1 + c - a) ^ 2 * K ≤ 2 * p.1 ^ 2 * K + 2 * (c - a) ^ 2 * K := by
    have hnonneg : 0 ≤ (p.1 - (c - a)) ^ 2 * K := mul_nonneg (sq_nonneg _) hK
    linarith
  simp only [innovVar_apply, powerObj_apply] at hpow ⊢
  linarith

/-- Uniform upper bound on `innovVar` over `admissibleSetPower` in the unstable pole regime
$|c| > 1$. -/
theorem innovVar_le_of_one_lt_abs {a c kW kappa : ℝ} {p : ℝ × ℝ} (hkW : 0 < kW)
    (hc : 1 < |c|) (hp : p ∈ admissibleSetPower a c kW kappa) :
    innovVar a c kW (uniqueStabilizingARE a c kW p.1 p.2) p.1 p.2 ≤
      (c * kW * (c - 2 * a + a ^ 2 * c) + c ^ 2 * kappa * (c ^ 2 - 1)) / (c ^ 2 - 1) := by
  set K := uniqueStabilizingARE a c kW p.1 p.2
  have hK : 0 ≤ K := uniqueStabilizingARE_nonneg hkW hp.1.1 hp.1.2.1 hp.1.2.2
  have hkZ : 0 ≤ p.2 := hp.1.1
  have hfix : dreStep a c kW K p.1 p.2 = K :=
    (uniqueStabilizingARE_aresol hkW hp.1.1 hp.1.2.1 hp.1.2.2).2
  have hI : innovVar a c kW K p.1 p.2 ≠ 0 := (innovVar_pos hkW hK hkZ).ne'
  have hcsq : 1 < c ^ 2 := by
    have h1 : 1 ^ 2 < |c| ^ 2 := pow_lt_pow_left₀ hc zero_le_one (by norm_num)
    simpa [sq_abs] using h1
  have hc1 : 0 < c ^ 2 - 1 := sub_pos.mpr hcsq
  have hpref : 0 < (c ^ 2 - 1) * ((c ^ 2 - 1) * K + kW) := by positivity
  have hsos := are_sos_upper_bound kappa hc1.ne' hI hfix
  have hrhs :
      0 ≤ c ^ 2 * (c ^ 2 - 1) * ((c ^ 2 - 1) * K + kW) * (kappa - powerObj p.1 p.2 K) +
        (c * (c ^ 2 - 1) * (p.1 * K) + kW * (a * c - 1)) ^ 2 := by
    have hpow : 0 ≤ kappa - powerObj p.1 p.2 K := sub_nonneg.mpr hp.2
    positivity
  have hdiff :
      0 ≤ (c * kW * (c - 2 * a + a ^ 2 * c) + c ^ 2 * kappa * (c ^ 2 - 1)) / (c ^ 2 - 1) -
        innovVar a c kW K p.1 p.2 :=
    nonneg_of_mul_nonneg_right (hsos.symm ▸ hrhs) hpref
  linarith

/-- Uniform positive upper bound on `innovVar` over `admissibleSetPower` for arbitrary noise
parameters $a, c \in \mathbb{R}$, $K_W > 0$, and $\kappa \ge 0$. -/
theorem innovVar_le_of_admissibleSetPower {a c kW kappa : ℝ} (hkW : 0 < kW)
    (hkappa : 0 ≤ kappa) :
    ∃ M : ℝ, 0 < M ∧ ∀ p ∈ admissibleSetPower a c kW kappa,
      innovVar a c kW (uniqueStabilizingARE a c kW p.1 p.2) p.1 p.2 ≤ M := by
  rcases lt_trichotomy |c| 1 with hc | hc | hc
  · have hcsq : c ^ 2 < 1 := by
      have h1 : |c| ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hc (abs_nonneg _) (by norm_num)
      simpa [sq_abs] using h1
    have hc1 : 0 < 1 - c ^ 2 := sub_pos.mpr hcsq
    exact ⟨2 * kappa + 2 * (c - a) ^ 2 * (kW / (1 - c ^ 2)) + kW, by positivity,
      fun p hp ↦ innovVar_le_of_abs_lt_one hkW hc hp⟩
  · exact ⟨4 * kappa + 2 * a ^ 2 * kW + kW, by positivity,
      fun p hp ↦ innovVar_le_of_abs_eq_one hkW hc hp⟩
  · have hcsq : 1 < c ^ 2 := by
      have h1 : 1 ^ 2 < |c| ^ 2 := pow_lt_pow_left₀ hc zero_le_one (by norm_num)
      simpa [sq_abs] using h1
    have hc1 : 0 < c ^ 2 - 1 := sub_pos.mpr hcsq
    have hident :
        c * kW * (c - 2 * a + a ^ 2 * c) = kW * ((a * c - 1) ^ 2 + (c ^ 2 - 1)) := by ring
    have hpos :
        0 < (c * kW * (c - 2 * a + a ^ 2 * c) + c ^ 2 * kappa * (c ^ 2 - 1)) / (c ^ 2 - 1) := by
      rw [hident]
      positivity
    exact ⟨(c * kW * (c - 2 * a + a ^ 2 * c) + c ^ 2 * kappa * (c ^ 2 - 1)) / (c ^ 2 - 1),
      hpos, fun p hp ↦ innovVar_le_of_one_lt_abs hkW hc hp⟩

/-- Boundedness from above of the admissible rate image for all $a, c \in \mathbb{R}$, $K_W > 0$,
and $\kappa \ge 0$. -/
theorem bddAbove_tiRate_image {a c kW kappa : ℝ} (hkW : 0 < kW) (hkappa : 0 ≤ kappa) :
    BddAbove (tiRate a c kW '' admissibleSetPower a c kW kappa) := by
  obtain ⟨M, _, hM⟩ := innovVar_le_of_admissibleSetPower (a := a) (c := c) hkW hkappa
  refine ⟨(1 / 2 : ℝ) * Real.log (M / kW), ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have hK : 0 ≤ uniqueStabilizingARE a c kW p.1 p.2 :=
    uniqueStabilizingARE_nonneg hkW hp.1.1 hp.1.2.1 hp.1.2.2
  have hI : 0 < innovVar a c kW (uniqueStabilizingARE a c kW p.1 p.2) p.1 p.2 :=
    innovVar_pos hkW hK hp.1.1
  have hlog :
      Real.log (innovVar a c kW (uniqueStabilizingARE a c kW p.1 p.2) p.1 p.2 / kW) ≤
        Real.log (M / kW) :=
    Real.log_le_log (div_pos hI hkW) (div_le_div_of_nonneg_right (hM p hp) hkW.le)
  rw [tiRate_apply, infoObj_apply]
  exact mul_le_mul_of_nonneg_left hlog (by norm_num)

/-- Lower bound on `tiFeedbackCapacity` by the rate of any admissible power-constrained
strategy. -/
theorem le_tiFeedbackCapacity {a c kW kappa : ℝ} {p : ℝ × ℝ} (hkW : 0 < kW) (hkappa : 0 ≤ kappa)
    (hp : p ∈ admissibleSetPower a c kW kappa) :
    tiRate a c kW p ≤ tiFeedbackCapacity a c kW kappa :=
  le_csSup (bddAbove_tiRate_image hkW hkappa) ⟨p, hp, rfl⟩

/-- Upper bound on `tiFeedbackCapacity` from any uniform bound on `admissibleSetPower`. -/
theorem tiFeedbackCapacity_le {a c kW kappa B : ℝ} (hkW : 0 < kW) (hkappa : 0 ≤ kappa)
    (hb : ∀ p ∈ admissibleSetPower a c kW kappa, tiRate a c kW p ≤ B) :
    tiFeedbackCapacity a c kW kappa ≤ B :=
  csSup_le ((admissibleSetPower_nonempty hkW hkappa).image _) (by
    rintro _ ⟨p, hp, rfl⟩
    exact hb p hp)

/-- Nonnegativity of `tiFeedbackCapacity` for $K_W > 0$ and $\kappa \ge 0$. -/
theorem tiFeedbackCapacity_nonneg {a c kW kappa : ℝ} (hkW : 0 < kW) (hkappa : 0 ≤ kappa) :
    0 ≤ tiFeedbackCapacity a c kW kappa :=
  le_trans (tiRate_nonneg hkW (a_zero_mem_admissibleSetPower hkW hkappa).1)
    (le_tiFeedbackCapacity hkW hkappa (a_zero_mem_admissibleSetPower hkW hkappa))

end UpperBounds

/-! ### 3. Cesàro convergence and variational characterization of capacity -/

section VariationalCharacterization

/-- Algebraic rewrite of the Cesàro average of `infoObj` into the half-logarithm Cesàro form. -/
theorem cesaro_infoObj_eq (a c kW lam kZ : ℝ) (Kseq : ℕ → ℝ) (n : ℕ) :
    (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, infoObj a c kW lam kZ (Kseq t) =
      (2 * (n : ℝ))⁻¹ *
        ∑ t ∈ Finset.range n, Real.log (innovVar a c kW (Kseq t) lam kZ / kW) := by
  simp only [infoObj_apply, ← Finset.mul_sum]
  ring

/-- For any admissible strategy $(\Lambda, K_Z)$ and any nonnegative initial covariance $K_0 \ge 0$,
the Cesàro average power converges to the steady-state power and the Cesàro average directed
information converges to `tiRate`, both independent of $K_0$. -/
theorem thmf_cesaro_convergence {a c kW lam kZ K₀ : ℝ} (hkW : 0 < kW) (hK₀ : 0 ≤ K₀)
    (hp : (lam, kZ) ∈ admissibleSet a c kW) :
    Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
          powerObj lam kZ (tiDreSeq a c kW K₀ lam kZ t))
        Filter.atTop (𝓝 (powerObj lam kZ (uniqueStabilizingARE a c kW lam kZ))) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
          infoObj a c kW lam kZ (tiDreSeq a c kW K₀ lam kZ t))
        Filter.atTop (𝓝 (tiRate a c kW (lam, kZ))) := by
  set Kinf := uniqueStabilizingARE a c kW lam kZ
  have htend : Filter.Tendsto (tiDreSeq a c kW K₀ lam kZ) Filter.atTop (𝓝 Kinf) :=
    uniqueStabilizingARE_tendsto hkW hp.1 hp.2.1 hp.2.2 hK₀
  have hpow_seq :
      Filter.Tendsto (fun t ↦ powerObj lam kZ (tiDreSeq a c kW K₀ lam kZ t))
        Filter.atTop (𝓝 (powerObj lam kZ Kinf)) := by
    simp only [powerObj_apply]
    exact ((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto.comp
      htend
  have hinnov_seq :
      Filter.Tendsto (fun t ↦ innovVar a c kW (tiDreSeq a c kW K₀ lam kZ t) lam kZ / kW)
        Filter.atTop (𝓝 (innovVar a c kW Kinf lam kZ / kW)) := by
    simp only [innovVar_apply]
    have hcont : Continuous (fun K : ℝ ↦ ((lam + c - a) ^ 2 * K + kZ + kW) / kW) :=
      (((continuous_const.mul continuous_id).add continuous_const).add continuous_const).div_const
        kW
    exact hcont.continuousAt.tendsto.comp htend
  have hKinf : 0 ≤ Kinf := uniqueStabilizingARE_nonneg hkW hp.1 hp.2.1 hp.2.2
  have hIpos : 0 < innovVar a c kW Kinf lam kZ / kW :=
    div_pos (innovVar_pos hkW hKinf hp.1) hkW
  have hinfo_seq :
      Filter.Tendsto (fun t ↦ infoObj a c kW lam kZ (tiDreSeq a c kW K₀ lam kZ t))
        Filter.atTop (𝓝 (tiRate a c kW (lam, kZ))) := by
    rw [tiRate_apply]
    simp only [infoObj_apply]
    exact tendsto_const_nhds.mul (hinnov_seq.log hIpos.ne')
  exact ⟨hpow_seq.cesaro, hinfo_seq.cesaro⟩

/-- Variational `sSup` characterization of time-invariant feedback capacity: the supremum of
Cesàro information limits over admissible power-constrained time-invariant strategies starting
from any $K_0 \ge 0$ equals `tiFeedbackCapacity`. -/
theorem thmf_capacity_eq_sSup {a c kW kappa K₀ : ℝ} (hkW : 0 < kW) (hK₀ : 0 ≤ K₀) :
    sSup {r : ℝ | ∃ p ∈ admissibleSet a c kW,
      (∃ Pinf : ℝ,
        Filter.Tendsto
          (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
            powerObj p.1 p.2 (tiDreSeq a c kW K₀ p.1 p.2 t))
          Filter.atTop (𝓝 Pinf) ∧ Pinf ≤ kappa) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
          infoObj a c kW p.1 p.2 (tiDreSeq a c kW K₀ p.1 p.2 t))
        Filter.atTop (𝓝 r)} =
    tiFeedbackCapacity a c kW kappa := by
  rw [tiFeedbackCapacity_def]
  congr 1
  ext r
  constructor
  · rintro ⟨p, hp, ⟨Pinf, hpow, hPinf⟩, hinfo⟩
    obtain ⟨hpow', hinfo'⟩ := thmf_cesaro_convergence hkW hK₀ hp
    have hPeq : Pinf = powerObj p.1 p.2 (uniqueStabilizingARE a c kW p.1 p.2) :=
      tendsto_nhds_unique hpow hpow'
    have hreq : r = tiRate a c kW p := tendsto_nhds_unique hinfo hinfo'
    exact ⟨p, ⟨hp, hPeq ▸ hPinf⟩, hreq.symm⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hpow, hinfo⟩ := thmf_cesaro_convergence hkW hK₀ hp.1
    exact ⟨p, hp.1, ⟨powerObj p.1 p.2 (uniqueStabilizingARE a c kW p.1 p.2), hpow, hp.2⟩, hinfo⟩

/-- Independence of the Cesàro time-invariant capacity supremum from the initial covariance
$K_0 \ge 0$ (and hence from the initial noise state). -/
theorem thmf_capacity_indep_init {a c kW kappa K₀ K₁ : ℝ} (hkW : 0 < kW) (hK₀ : 0 ≤ K₀)
    (hK₁ : 0 ≤ K₁) :
    sSup {r : ℝ | ∃ p ∈ admissibleSet a c kW,
      (∃ Pinf : ℝ,
        Filter.Tendsto
          (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
            powerObj p.1 p.2 (tiDreSeq a c kW K₀ p.1 p.2 t))
          Filter.atTop (𝓝 Pinf) ∧ Pinf ≤ kappa) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
          infoObj a c kW p.1 p.2 (tiDreSeq a c kW K₀ p.1 p.2 t))
        Filter.atTop (𝓝 r)} =
    sSup {r : ℝ | ∃ p ∈ admissibleSet a c kW,
      (∃ Pinf : ℝ,
        Filter.Tendsto
          (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
            powerObj p.1 p.2 (tiDreSeq a c kW K₁ p.1 p.2 t))
          Filter.atTop (𝓝 Pinf) ∧ Pinf ≤ kappa) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
          infoObj a c kW p.1 p.2 (tiDreSeq a c kW K₁ p.1 p.2 t))
        Filter.atTop (𝓝 r)} := by
  rw [thmf_capacity_eq_sSup hkW hK₀, thmf_capacity_eq_sSup hkW hK₁]

/-- Whenever a power-constrained admissible strategy $p \in {\cal P}^\infty(\kappa)$ maximizes
`tiRate`, `tiFeedbackCapacity` equals `tiRate a c kW p`. -/
theorem thmf_eq_max_of_attained {a c kW kappa : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ admissibleSetPower a c kW kappa)
    (hmax : ∀ q ∈ admissibleSetPower a c kW kappa, tiRate a c kW q ≤ tiRate a c kW p) :
    tiFeedbackCapacity a c kW kappa = tiRate a c kW p := by
  have hne : (tiRate a c kW '' admissibleSetPower a c kW kappa).Nonempty :=
    ⟨tiRate a c kW p, p, hp, rfl⟩
  have hbdd : BddAbove (tiRate a c kW '' admissibleSetPower a c kW kappa) :=
    ⟨tiRate a c kW p, by rintro _ ⟨q, hq, rfl⟩; exact hmax q hq⟩
  rw [tiFeedbackCapacity_def]
  exact le_antisymm
    (csSup_le hne (by rintro _ ⟨q, hq, rfl⟩; exact hmax q hq))
    (le_csSup hbdd ⟨p, hp, rfl⟩)

end VariationalCharacterization

end Papers.arxiv_2106_04969
