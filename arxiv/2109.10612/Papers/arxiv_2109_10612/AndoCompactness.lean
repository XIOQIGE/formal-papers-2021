module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Law of Large Numbers for
   Risk Measures", arXiv:2109.10612, https://arxiv.org/abs/2109.10612. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_10612.QuantileConvergence
public import Papers.arxiv_2109_10612.OrliczDualityDelta2
public import PaperLib.Analysis.OrliczSobolev.Duality

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Ando's Weak* Compactness Criterion

This module formalizes Ando's weak* compactness criterion from Section 3 (`lines 274–281`) of
Freddy Delbaen's *Law of Large Numbers for Risk Measures* (`arXiv:2109.10612`):

* **Ando's criterion** (`SatisfiesAndoCondition`, `line 278`):
  $A \subset L^\Phi$ satisfies $\lim_{\lambda \to \infty} \sup_{h \in A}
  \lambda \mathbb{E}[\Phi(h / \lambda)] = 0$ (stated without totalized `sSup` or `∫` leaks).
* **Theorem 2 (`lines 276–281`, Ando 1962, sufficiency and $\Delta_2$ criteria)**: On any finite
  measure space, every subset $A \subset L^\Phi$ satisfying Ando's criterion is norm-bounded
  (`exists_luxemburgNorm_le_of_satisfiesAndoCondition`) and $\sigma(L^\Phi, L^\Psi)$-relatively
  sequentially compact (`isWeakStarRelSeqCompact_of_satisfiesAndoCondition`); moreover, when
  $\Psi$ satisfies either global $\Delta_2$ (`satisfiesAndoCondition_of_satisfiesDelta2`) or
  large-$x$ $\Delta_2$ (`satisfiesAndoCondition_of_satisfiesLargeDelta2`), every norm-bounded
  subset of $L^\Phi$ automatically satisfies Ando's criterion.

## Main declarations

* `Papers.arxiv_2109_10612.SatisfiesAndoCondition`
* `Papers.arxiv_2109_10612.exists_luxemburgNorm_le_of_satisfiesAndoCondition`
* `Papers.arxiv_2109_10612.satisfiesAndoCondition_iff`
* `Papers.arxiv_2109_10612.satisfiesAndoCondition_of_satisfiesDelta2`
* `Papers.arxiv_2109_10612.satisfiesAndoCondition_of_satisfiesLargeDelta2`
* `Papers.arxiv_2109_10612.IsWeakStarRelSeqCompact`
* `Papers.arxiv_2109_10612.isWeakStarRelSeqCompact_of_satisfiesAndoCondition`

## Source correspondence

* `main.tex`, Section 3 (`lines 274–281`, Theorem 2
  sufficiency and $\Delta_2$ criteria).

## Formalization notes

None.
-/

public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2109_10612

section AndoCriterion

/-- **Delbaen Section 3 (`line 278`)**: Ando's uniform $\Phi$-modular decay condition on a subset
$A \subset L^\Phi(P)$: every `h ∈ A` lies in $L^\Phi(P)$, and for every $\varepsilon > 0$ there is
$\Lambda > 0$ such that for all $\lambda \ge \Lambda$ and $h \in A$, $\Phi(h / \lambda)$ is
integrable with $\lambda \mathbb{E}[\Phi(h / \lambda)] \le \varepsilon$. -/
def SatisfiesAndoCondition {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Φ : ℝ → ℝ) (A : Set (Ω → ℝ)) : Prop :=
  (∀ h ∈ A, MemOrlicz (toYoungFunction Φ) h P) ∧
    ∀ ε : ℝ, 0 < ε → ∃ Λ : ℝ, 0 < Λ ∧ ∀ lam : ℝ, Λ ≤ lam → ∀ h ∈ A,
      Integrable (fun ω ↦ Φ (h ω / lam)) P ∧ lam * ∫ ω, Φ (h ω / lam) ∂P ≤ ε

/-- Definitional unfolding of `SatisfiesAndoCondition`. -/
theorem satisfiesAndoCondition_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Φ : ℝ → ℝ) (A : Set (Ω → ℝ)) :
    SatisfiesAndoCondition P Φ A ↔
      (∀ h ∈ A, MemOrlicz (toYoungFunction Φ) h P) ∧
        ∀ ε : ℝ, 0 < ε → ∃ Λ : ℝ, 0 < Λ ∧ ∀ lam : ℝ, Λ ≤ lam → ∀ h ∈ A,
          Integrable (fun ω ↦ Φ (h ω / lam)) P ∧ lam * ∫ ω, Φ (h ω / lam) ∂P ≤ ε :=
  Iff.rfl

/-- Any subset `A` satisfying `SatisfiesAndoCondition P Φ A` is uniformly bounded in Luxemburg
norm. -/
theorem exists_luxemburgNorm_le_of_satisfiesAndoCondition {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {A : Set (Ω → ℝ)}
    (hando : SatisfiesAndoCondition P Φ A) :
    ∃ R : ℝ, 0 < R ∧ ∀ h ∈ A,
      MemOrlicz (toYoungFunction Φ) h P ∧ luxemburgNorm Φ h P ≤ R := by
  obtain ⟨Λ, _, hΛ_bound⟩ := hando.2 1 zero_lt_one
  let R : ℝ := max Λ 1
  have hR_pos : 0 < R := by positivity
  refine ⟨R, hR_pos, fun h hh ↦ ⟨hando.1 h hh, ?_⟩⟩
  obtain ⟨hint, hmod⟩ := hΛ_bound R (le_max_left _ _) h hh
  have h1_le : 1 ≤ R := le_max_right _ _
  have hint_le_one : ∫ ω, Φ (h ω / R) ∂P ≤ 1 := by
    have hnn : 0 ≤ ∫ ω, Φ (h ω / R) ∂P := integral_nonneg fun _ ↦ hΦ.nonneg _
    nlinarith
  let c : ℝ≥0 := ⟨R, hR_pos.le⟩
  have hc : 0 < c := hR_pos
  have helux : eLuxemburgNorm (toYoungFunction Φ) h P ≤ (c : ℝ≥0∞) := by
    rw [eLuxemburgNorm_le_coe_iff hΦ.isYoungFunction (hando.1 h hh).aestronglyMeasurable hc]
    have heq : (fun ω ↦ toYoungFunction Φ (‖h ω‖₊ / c)) =
        fun ω ↦ ENNReal.ofReal (Φ (h ω / R)) := by
      ext ω
      rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
        ← hΦ.abs (h ω / R), abs_div, abs_of_pos hR_pos]
      rfl
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ hΦ.nonneg _), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hint_le_one
  rw [luxemburgNorm_def]
  exact (ENNReal.toReal_mono ENNReal.coe_ne_top helux).trans_eq rfl

/-- Modular bound from Luxemburg norm: if `luxemburgNorm Φ h P ≤ R` with `0 < R` and `2 * R ≤ lam`,
then `ω ↦ Φ (h ω / lam)` is integrable and `lam * ∫ ω, Φ (h ω / lam) ∂P ≤ 2 * R`. -/
theorem integrable_and_le_of_luxemburgNorm_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {h : Ω → ℝ}
    (hh : MemOrlicz (toYoungFunction Φ) h P) {R : ℝ} (hR : 0 < R)
    (hnorm : luxemburgNorm Φ h P ≤ R) {lam : ℝ} (hlam : 2 * R ≤ lam) :
    Integrable (fun ω ↦ Φ (h ω / lam)) P ∧
      lam * ∫ ω, Φ (h ω / lam) ∂P ≤ 2 * R := by
  have h2R : 0 < 2 * R := by positivity
  have hlam_pos : 0 < lam := lt_of_lt_of_le h2R hlam
  let c : ℝ≥0 := ⟨2 * R, h2R.le⟩
  have hc_pos : 0 < c := h2R
  have helux_lt : eLuxemburgNorm (toYoungFunction Φ) h P < (c : ℝ≥0∞) := by
    have hfin := hh.eLuxemburgNorm_lt_top
    rw [← ENNReal.ofReal_toReal hfin.ne]
    rw [luxemburgNorm_def] at hnorm
    have hlt : (eLuxemburgNorm (toYoungFunction Φ) h P).toReal < 2 * R := by linarith
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr hlt
  have hlint_le : ∫⁻ ω, toYoungFunction Φ (‖h ω‖₊ / c) ∂P ≤ 1 := by
    have hlt := helux_lt
    simp only [eLuxemburgNorm_def, iInf_lt_iff, exists_prop] at hlt
    obtain ⟨d, hd0, hd_le, hdc⟩ := hlt
    have hdc' : d < c := ENNReal.coe_lt_coe.mp hdc
    calc ∫⁻ ω, toYoungFunction Φ (‖h ω‖₊ / c) ∂P
        ≤ ∫⁻ ω, toYoungFunction Φ (‖h ω‖₊ / d) ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          simp only [toYoungFunction_apply, NNReal.coe_div]
          refine ENNReal.ofReal_le_ofReal (hΦ.strictMonoOn_Ici.monotoneOn
            (div_nonneg (NNReal.coe_nonneg _) hc_pos.le)
            (div_nonneg (NNReal.coe_nonneg _) hd0.le) ?_)
          exact div_le_div_of_nonneg_left (NNReal.coe_nonneg _) hd0 hdc'.le
      _ ≤ 1 := hd_le
  have hmeas_2R : AEStronglyMeasurable (fun ω ↦ Φ (h ω / (2 * R))) P :=
    (hΦ.continuous.comp (continuous_id.div_const (2 * R))).comp_aestronglyMeasurable
      hh.aestronglyMeasurable
  have hcongr_2R : (fun ω ↦ ENNReal.ofReal (Φ (h ω / (2 * R)))) =
      fun ω ↦ toYoungFunction Φ (‖h ω‖₊ / c) := by
    ext ω
    rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
      ← hΦ.abs (h ω / (2 * R)), abs_div, abs_of_pos h2R]
    rfl
  have hint_2R : Integrable (fun ω ↦ Φ (h ω / (2 * R))) P := by
    refine (lintegral_ofReal_ne_top_iff_integrable hmeas_2R
      (Eventually.of_forall fun _ ↦ hΦ.nonneg _)).mp ?_
    rw [hcongr_2R]
    exact (lt_of_le_of_lt hlint_le ENNReal.one_lt_top).ne
  have hint_2R_le : ∫ ω, Φ (h ω / (2 * R)) ∂P ≤ 1 := by
    rw [← ENNReal.ofReal_le_one,
      ofReal_integral_eq_lintegral_ofReal hint_2R (Eventually.of_forall fun _ ↦ hΦ.nonneg _),
      hcongr_2R]
    exact hlint_le
  have hpt : ∀ ω, Φ (h ω / lam) ≤ (2 * R / lam) * Φ (h ω / (2 * R)) := by
    intro ω
    have h0 : 0 ≤ |h ω| / lam := div_nonneg (abs_nonneg _) hlam_pos.le
    have hle : |h ω| / lam ≤ |h ω| / (2 * R) :=
      div_le_div_of_nonneg_left (abs_nonneg _) h2R hlam
    have hpos : 0 < |h ω| / (2 * R) ∨ |h ω| = 0 := by
      rcases eq_or_lt_of_le (abs_nonneg (h ω)) with h0' | hp
      · exact Or.inr h0'.symm
      · exact Or.inl (div_pos hp h2R)
    rcases hpos with hp | h0'
    · have hsec := hΦ.le_div_mul_of_le h0 hle hp
      have hdiv : (|h ω| / lam) / (|h ω| / (2 * R)) = 2 * R / lam := by
        have hne : |h ω| ≠ 0 := by
          intro hz; rw [hz, zero_div] at hp; exact lt_irrefl 0 hp
        field_simp [hne, hlam_pos.ne', h2R.ne']
      rw [hdiv] at hsec
      rw [← hΦ.abs (h ω / lam), abs_div, abs_of_pos hlam_pos,
        ← hΦ.abs (h ω / (2 * R)), abs_div, abs_of_pos h2R]
      exact hsec
    · have hw0 : h ω = 0 := abs_eq_zero.mp h0'
      simp [hw0, hΦ.map_zero]
  have hmeas_lam : AEStronglyMeasurable (fun ω ↦ Φ (h ω / lam)) P :=
    (hΦ.continuous.comp (continuous_id.div_const lam)).comp_aestronglyMeasurable
      hh.aestronglyMeasurable
  have hint_lam : Integrable (fun ω ↦ Φ (h ω / lam)) P := by
    refine (hint_2R.const_mul (2 * R / lam)).mono' hmeas_lam (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hΦ.nonneg _)]
    exact hpt ω
  refine ⟨hint_lam, ?_⟩
  calc lam * ∫ ω, Φ (h ω / lam) ∂P
      ≤ lam * ∫ ω, (2 * R / lam) * Φ (h ω / (2 * R)) ∂P :=
        mul_le_mul_of_nonneg_left (integral_mono hint_lam (hint_2R.const_mul _) hpt) hlam_pos.le
    _ = lam * ((2 * R / lam) * ∫ ω, Φ (h ω / (2 * R)) ∂P) := by rw [integral_const_mul]
    _ = 2 * R * ∫ ω, Φ (h ω / (2 * R)) ∂P := by field_simp [hlam_pos.ne']
    _ ≤ 2 * R * 1 := mul_le_mul_of_nonneg_left hint_2R_le h2R.le
    _ = 2 * R := mul_one _

/-- Equivalence of `SatisfiesAndoCondition P Φ A` with `Tendsto sSup ... atTop (𝓝 0)` for a
nonempty norm-bounded subset $A \subset L^\Phi(P)$. -/
theorem satisfiesAndoCondition_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {A : Set (Ω → ℝ)} (hA_nonempty : A.Nonempty)
    (hA_bdd : ∃ R : ℝ, 0 < R ∧ ∀ h ∈ A, MemOrlicz (toYoungFunction Φ) h P ∧
      luxemburgNorm Φ h P ≤ R) :
    SatisfiesAndoCondition P Φ A ↔
      Tendsto (fun lam : ℝ ↦ sSup ((fun h ↦ lam * ∫ ω, Φ (h ω / lam) ∂P) '' A))
        atTop (𝓝 0) := by
  obtain ⟨R, hR, hR_bdd⟩ := hA_bdd
  have hnonneg : ∀ lam : ℝ, 0 ≤ lam →
      0 ≤ sSup ((fun h ↦ lam * ∫ ω, Φ (h ω / lam) ∂P) '' A) := by
    intro lam hlam
    obtain ⟨h₀, hh₀⟩ := hA_nonempty
    have hmem : lam * ∫ ω, Φ (h₀ ω / lam) ∂P ∈
        (fun h ↦ lam * ∫ ω, Φ (h ω / lam) ∂P) '' A := ⟨h₀, hh₀, rfl⟩
    by_cases hbdd : BddAbove ((fun h ↦ lam * ∫ ω, Φ (h ω / lam) ∂P) '' A)
    · exact le_trans (mul_nonneg hlam (integral_nonneg fun _ ↦ hΦ.nonneg _)) (le_csSup hbdd hmem)
    · simp [Real.sSup_of_not_bddAbove hbdd]
  have hbdd_at : ∀ lam : ℝ, 2 * R ≤ lam →
      BddAbove ((fun h ↦ lam * ∫ ω, Φ (h ω / lam) ∂P) '' A) := by
    intro lam hlam
    refine ⟨2 * R, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    exact (integrable_and_le_of_luxemburgNorm_le hΦ (hR_bdd h hh).1 hR (hR_bdd h hh).2 hlam).2
  constructor
  · intro hando
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨Λ, _, hΛ_bound⟩ := hando.2 (ε / 2) (half_pos hε)
    refine ⟨max Λ (2 * R), fun lam hlam ↦ ?_⟩
    have hlam1 : Λ ≤ lam := (le_max_left _ _).trans hlam
    have hlam2 : 2 * R ≤ lam := (le_max_right _ _).trans hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg lam hlam_pos.le)]
    have hsup_le : sSup ((fun h ↦ lam * ∫ ω, Φ (h ω / lam) ∂P) '' A) ≤ ε / 2 := by
      refine csSup_le (hA_nonempty.image _) ?_
      rintro _ ⟨h, hh, rfl⟩
      exact (hΛ_bound lam hlam1 h hh).2
    exact hsup_le.trans_lt (half_lt_self hε)
  · intro htend
    refine ⟨fun h hh ↦ (hR_bdd h hh).1, fun ε hε ↦ ?_⟩
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨Λ₀, hΛ₀⟩ := htend ε hε
    refine ⟨max (max Λ₀ (2 * R)) 1, by positivity, fun lam hlam h hh ↦ ?_⟩
    have hlam1 : Λ₀ ≤ lam := (le_max_left _ _).trans ((le_max_left _ _).trans hlam)
    have hlam2 : 2 * R ≤ lam := (le_max_right _ _).trans ((le_max_left _ _).trans hlam)
    have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam2
    have hdist := hΛ₀ lam hlam1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg lam hlam_pos.le)] at hdist
    have hint := (integrable_and_le_of_luxemburgNorm_le hΦ (hR_bdd h hh).1 hR
      (hR_bdd h hh).2 hlam2).1
    have hle_sup := le_csSup (hbdd_at lam hlam2) (⟨h, hh, rfl⟩ :
      lam * ∫ ω, Φ (h ω / lam) ∂P ∈ (fun h ↦ lam * ∫ ω, Φ (h ω / lam) ∂P) '' A)
    exact ⟨hint, hle_sup.trans hdist.le⟩

/-- **Delbaen Section 3, Theorem 2 ($\Delta_2$ part, `lines 280–281`)**: If the conjugate Young
function $\Psi = \mathrm{nComplement}\,\Phi$ satisfies the $\Delta_2$ condition, then every
norm-bounded subset $A \subset L^\Phi(P)$ automatically satisfies Ando's condition. -/
theorem satisfiesAndoCondition_of_satisfiesDelta2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hΔ2 : SatisfiesDelta2 (toYoungFunction (nComplement Φ)))
    {A : Set (Ω → ℝ)}
    (hA_bdd : ∃ R : ℝ, 0 < R ∧ ∀ h ∈ A, MemOrlicz (toYoungFunction Φ) h P ∧
      luxemburgNorm Φ h P ≤ R) :
    SatisfiesAndoCondition P Φ A := by
  obtain ⟨K, _, hK⟩ := (satisfiesDelta2_toYoungFunction_iff hΦ.nComplement).mp hΔ2
  let C : ℝ := max K 4
  have hC4 : 4 ≤ C := le_max_right K 4
  have hC_pos : 0 < C := by linarith
  have hC_psi : ∀ t : ℝ, nComplement Φ (2 * t) ≤ C * nComplement Φ t := fun t ↦
    (hK t).trans (mul_le_mul_of_nonneg_right (le_max_left K 4) (hΦ.nComplement_nonneg t))
  have hstep : ∀ x : ℝ, 0 ≤ x → Φ x ≤ C⁻¹ * Φ ((C / 2) * x) := by
    intro x hx
    have hcc := hΦ.nComplement_nComplement
    calc Φ x = nComplement (nComplement Φ) x := by rw [hcc]
      _ ≤ C⁻¹ * nComplement (nComplement Φ) ((C / 2) * x) := by
          rw [nComplement_def (nComplement Φ) x]
          refine csSup_le ⟨0, 0, le_rfl, by simp [hΦ.nComplement.map_zero]⟩ ?_
          rintro _ ⟨t, ht, rfl⟩
          have hpsi_low : C⁻¹ * nComplement Φ (2 * t) ≤ nComplement Φ t := by
            rw [inv_mul_le_iff₀ hC_pos]
            exact hC_psi t
          have hsub := hΦ.nComplement.sub_le_nComplement (mul_nonneg zero_le_two ht) ((C / 2) * x)
          rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hx] at hsub
          have halg : t * |x| - C⁻¹ * nComplement Φ (2 * t) =
              C⁻¹ * (2 * t * (C / 2 * x) - nComplement Φ (2 * t)) := by
            rw [abs_of_nonneg hx]
            field_simp [hC_pos.ne']
          calc t * |x| - nComplement Φ t
              ≤ t * |x| - C⁻¹ * nComplement Φ (2 * t) := by linarith
            _ = C⁻¹ * (2 * t * (C / 2 * x) - nComplement Φ (2 * t)) := halg
            _ ≤ C⁻¹ * nComplement (nComplement Φ) (C / 2 * x) :=
                mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hC_pos.le)
      _ = C⁻¹ * Φ ((C / 2) * x) := by rw [hcc]
  have hiter : ∀ (k : ℕ) (x : ℝ), 0 ≤ x → Φ x ≤ (C⁻¹) ^ k * Φ ((C / 2) ^ k * x) := by
    intro k
    induction k with
    | zero => intro x _; simp
    | succ k ih =>
      intro x hx
      calc Φ x
          ≤ C⁻¹ * Φ ((C / 2) * x) := hstep x hx
        _ ≤ C⁻¹ * ((C⁻¹) ^ k * Φ ((C / 2) ^ k * ((C / 2) * x))) :=
            mul_le_mul_of_nonneg_left (ih _ (mul_nonneg (by positivity) hx))
              (inv_nonneg.mpr hC_pos.le)
        _ = (C⁻¹) ^ (k + 1) * Φ ((C / 2) ^ (k + 1) * x) := by
            rw [pow_succ', pow_succ']; ring_nf
  obtain ⟨R, hR, hR_bdd⟩ := hA_bdd
  refine ⟨fun h hh ↦ (hR_bdd h hh).1, fun ε hε ↦ ?_⟩
  have hpow_zero : Tendsto (fun k : ℕ ↦ 2 * R * ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  obtain ⟨k, hk_lt⟩ := eventually_atTop.mp (hpow_zero.eventually (gt_mem_nhds hε))
  have hk_bound := hk_lt k le_rfl
  let Λ : ℝ := 2 * R * (C / 2) ^ k
  have hΛ_pos : 0 < Λ := by positivity
  refine ⟨Λ, hΛ_pos, fun lam hlam h hh ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le hΛ_pos hlam
  have h2R_le_lam : 2 * R ≤ lam := by
    have hpow1 : (1 : ℝ) ≤ (C / 2) ^ k := one_le_pow₀ (by linarith)
    nlinarith
  have ⟨hint_lam, _⟩ := integrable_and_le_of_luxemburgNorm_le hΦ (hR_bdd h hh).1 hR
    (hR_bdd h hh).2 h2R_le_lam
  have ⟨hint_2R, hle_2R⟩ := integrable_and_le_of_luxemburgNorm_le hΦ (hR_bdd h hh).1 hR
    (hR_bdd h hh).2 le_rfl
  have hpt : ∀ ω, lam * Φ (h ω / lam) ≤ 2 * R * ((1 / 2 : ℝ) ^ k) * Φ (h ω / (2 * R)) := by
    intro ω
    have h0 : 0 ≤ |h ω| / lam := div_nonneg (abs_nonneg _) hlam_pos.le
    have hle : |h ω| / lam ≤ |h ω| / Λ := div_le_div_of_nonneg_left (abs_nonneg _) hΛ_pos hlam
    have h1 : lam * Φ (h ω / lam) ≤ Λ * Φ (h ω / Λ) := by
      rcases eq_or_lt_of_le (abs_nonneg (h ω)) with hz | hp
      · have hw0 : h ω = 0 := abs_eq_zero.mp hz.symm
        simp [hw0, hΦ.map_zero]
      · have hsec := hΦ.le_div_mul_of_le h0 hle (div_pos hp hΛ_pos)
        have hne : |h ω| ≠ 0 := hp.ne'
        have hdiv : (|h ω| / lam) / (|h ω| / Λ) = Λ / lam := by
          field_simp [hne, hlam_pos.ne', hΛ_pos.ne']
        rw [hdiv] at hsec
        rw [← hΦ.abs (h ω / lam), abs_div, abs_of_pos hlam_pos,
          ← hΦ.abs (h ω / Λ), abs_div, abs_of_pos hΛ_pos]
        calc lam * Φ (|h ω| / lam)
            ≤ lam * (Λ / lam * Φ (|h ω| / Λ)) :=
              mul_le_mul_of_nonneg_left hsec hlam_pos.le
          _ = Λ * Φ (|h ω| / Λ) := by field_simp [hlam_pos.ne']
    have h2 := hiter k (|h ω| / Λ) (div_nonneg (abs_nonneg _) hΛ_pos.le)
    have harg : (C / 2) ^ k * (|h ω| / Λ) = |h ω| / (2 * R) := by
      dsimp only [Λ]
      field_simp [hR.ne', (show (C / 2) ^ k ≠ 0 by positivity)]
    have hcoeff : Λ * (C⁻¹) ^ k = 2 * R * ((1 / 2 : ℝ) ^ k) := by
      dsimp only [Λ]
      rw [mul_assoc, ← mul_pow]
      have hC_half : C / 2 * C⁻¹ = 1 / 2 := by field_simp [hC_pos.ne']
      rw [hC_half]
    calc lam * Φ (h ω / lam)
        ≤ Λ * Φ (h ω / Λ) := h1
      _ = Λ * Φ (|h ω| / Λ) := by
          rw [← hΦ.abs (h ω / Λ), abs_div, abs_of_pos hΛ_pos]
      _ ≤ Λ * ((C⁻¹) ^ k * Φ ((C / 2) ^ k * (|h ω| / Λ))) :=
          mul_le_mul_of_nonneg_left h2 hΛ_pos.le
      _ = (Λ * (C⁻¹) ^ k) * Φ (|h ω| / (2 * R)) := by rw [harg]; ring
      _ = 2 * R * ((1 / 2 : ℝ) ^ k) * Φ (h ω / (2 * R)) := by
          rw [hcoeff, ← hΦ.abs (h ω / (2 * R)), abs_div, abs_of_pos (by positivity : 0 < 2 * R)]
  have hint_prod : Integrable (fun ω ↦ lam * Φ (h ω / lam)) P := hint_lam.const_mul lam
  have hint_rhs : Integrable (fun ω ↦ 2 * R * ((1 / 2 : ℝ) ^ k) * Φ (h ω / (2 * R))) P :=
    hint_2R.const_mul _
  refine ⟨hint_lam, ?_⟩
  calc lam * ∫ ω, Φ (h ω / lam) ∂P
      = ∫ ω, lam * Φ (h ω / lam) ∂P := (integral_const_mul _ _).symm
    _ ≤ ∫ ω, 2 * R * ((1 / 2 : ℝ) ^ k) * Φ (h ω / (2 * R)) ∂P :=
        integral_mono hint_prod hint_rhs hpt
    _ = (1 / 2 : ℝ) ^ k * (2 * R * ∫ ω, Φ (h ω / (2 * R)) ∂P) := by
        rw [integral_const_mul]; ring
    _ ≤ (1 / 2 : ℝ) ^ k * (2 * R) :=
        mul_le_mul_of_nonneg_left hle_2R (by positivity)
    _ = 2 * R * ((1 / 2 : ℝ) ^ k) := by ring
    _ ≤ ε := hk_bound.le

/-- **Delbaen Section 3, Theorem 2 (large-$x$ $\Delta_2$ part, `lines 280–281`)**: If `P` is a
finite measure and the conjugate Young function $\Psi = \mathrm{nComplement}\,\Phi$ satisfies the
large-$x$ $\Delta_2$ condition (`SatisfiesLargeDelta2`), then every norm-bounded subset
$A \subset L^\Phi(P)$ satisfies Ando's condition. -/
theorem satisfiesAndoCondition_of_satisfiesLargeDelta2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hΔ2 : SatisfiesLargeDelta2 (nComplement Φ))
    {A : Set (Ω → ℝ)}
    (hA_bdd : ∃ R : ℝ, 0 < R ∧ ∀ h ∈ A, MemOrlicz (toYoungFunction Φ) h P ∧
      luxemburgNorm Φ h P ≤ R) :
    SatisfiesAndoCondition P Φ A := by
  rw [satisfiesLargeDelta2_def] at hΔ2
  obtain ⟨x₀, _, K, _, hK⟩ := hΔ2
  let C : ℝ := max K 4
  have hC4 : 4 ≤ C := le_max_right K 4
  have hC_pos : 0 < C := by linarith
  have hC_psi : ∀ t : ℝ, x₀ ≤ t → nComplement Φ (2 * t) ≤ C * nComplement Φ t := fun t ht ↦
    (hK t ht).trans (mul_le_mul_of_nonneg_right (le_max_left K 4) (hΦ.nComplement_nonneg t))
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (hΦ.tendsto_div_atTop.eventually (eventually_ge_atTop (2 * x₀)))
  let U₀ : ℝ := max U 1
  have hU₀_pos : 0 < U₀ := lt_of_lt_of_le zero_lt_one (le_max_right U 1)
  have hU_bound : ∀ u : ℝ, U₀ ≤ u → 2 * x₀ * u ≤ Φ u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hU₀_pos hu
    have hdiv : 2 * x₀ ≤ Φ u / u := hU u ((le_max_left U 1).trans hu)
    exact (le_div_iff₀ hu_pos).mp hdiv
  let M₀ : ℝ := (2 / C) * U₀
  have hM₀_pos : 0 < M₀ := by positivity
  have hstep : ∀ x : ℝ, M₀ ≤ x → Φ x ≤ C⁻¹ * Φ ((C / 2) * x) := by
    intro x hx
    have hx_nn : 0 ≤ x := hM₀_pos.le.trans hx
    have hCx_ge : U₀ ≤ (C / 2) * x := by
      have heq : U₀ = (C / 2) * M₀ := by
        dsimp only [M₀]
        field_simp [hC_pos.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    have hlin_bound : x₀ * x ≤ C⁻¹ * Φ ((C / 2) * x) := by
      have hmul := mul_le_mul_of_nonneg_left (hU_bound ((C / 2) * x) hCx_ge)
        (inv_nonneg.mpr hC_pos.le)
      have halg : C⁻¹ * (2 * x₀ * ((C / 2) * x)) = x₀ * x := by
        field_simp [hC_pos.ne']
      rwa [halg] at hmul
    have hcc := hΦ.nComplement_nComplement
    calc Φ x = nComplement (nComplement Φ) x := by rw [hcc]
      _ ≤ C⁻¹ * nComplement (nComplement Φ) ((C / 2) * x) := by
          rw [nComplement_def (nComplement Φ) x]
          refine csSup_le ⟨0, 0, le_rfl, by simp [hΦ.nComplement.map_zero]⟩ ?_
          rintro _ ⟨t, ht, rfl⟩
          rcases lt_or_ge t x₀ with ht_lt | ht_ge
          · have h1 : t * |x| - nComplement Φ t ≤ t * x := by
              rw [abs_of_nonneg hx_nn]
              linarith [hΦ.nComplement_nonneg t]
            have h2 : t * x ≤ x₀ * x := mul_le_mul_of_nonneg_right ht_lt.le hx_nn
            exact h1.trans (h2.trans (by simpa only [hcc] using hlin_bound))
          · have hpsi_low : C⁻¹ * nComplement Φ (2 * t) ≤ nComplement Φ t := by
              rw [inv_mul_le_iff₀ hC_pos]
              exact hC_psi t ht_ge
            have hsub := hΦ.nComplement.sub_le_nComplement
              (mul_nonneg zero_le_two ht) ((C / 2) * x)
            rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hx_nn] at hsub
            have halg : t * |x| - C⁻¹ * nComplement Φ (2 * t) =
                C⁻¹ * (2 * t * (C / 2 * x) - nComplement Φ (2 * t)) := by
              rw [abs_of_nonneg hx_nn]
              field_simp [hC_pos.ne']
            calc t * |x| - nComplement Φ t
                ≤ t * |x| - C⁻¹ * nComplement Φ (2 * t) := by linarith
              _ = C⁻¹ * (2 * t * (C / 2 * x) - nComplement Φ (2 * t)) := halg
              _ ≤ C⁻¹ * nComplement (nComplement Φ) (C / 2 * x) :=
                  mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hC_pos.le)
      _ = C⁻¹ * Φ ((C / 2) * x) := by rw [hcc]
  have hiter : ∀ (k : ℕ) (x : ℝ), M₀ ≤ x → Φ x ≤ (C⁻¹) ^ k * Φ ((C / 2) ^ k * x) := by
    intro k
    induction k with
    | zero => intro x _; simp
    | succ k ih =>
      intro x hx
      have hCx : M₀ ≤ (C / 2) * x := by
        have h1_le : (1 : ℝ) ≤ C / 2 := by linarith
        calc M₀ = 1 * M₀ := (one_mul M₀).symm
          _ ≤ (C / 2) * x := mul_le_mul h1_le hx hM₀_pos.le (by positivity)
      calc Φ x
          ≤ C⁻¹ * Φ ((C / 2) * x) := hstep x hx
        _ ≤ C⁻¹ * ((C⁻¹) ^ k * Φ ((C / 2) ^ k * ((C / 2) * x))) :=
            mul_le_mul_of_nonneg_left (ih _ hCx) (inv_nonneg.mpr hC_pos.le)
        _ = (C⁻¹) ^ (k + 1) * Φ ((C / 2) ^ (k + 1) * x) := by
            rw [pow_succ', pow_succ']; ring_nf
  obtain ⟨R, hR, hR_bdd⟩ := hA_bdd
  have h1_psi : MemOrlicz (toYoungFunction (nComplement Φ)) (fun _ : Ω ↦ (1 : ℝ)) P :=
    (memSmallOrlicz_of_memLp_top hΦ.nComplement (memLp_const (1 : ℝ))).memOrlicz hΦ.nComplement
  let B : ℝ := 2 * R * luxemburgNorm (nComplement Φ) (fun _ : Ω ↦ (1 : ℝ)) P + 1
  have hB_pos : 0 < B := by
    have hln := luxemburgNorm_nonneg (nComplement Φ) (fun _ : Ω ↦ (1 : ℝ)) P
    positivity
  have hA_L1 : ∀ h ∈ A, Integrable (fun ω ↦ |h ω|) P ∧ ∫ ω, |h ω| ∂P ≤ B := by
    intro h hh
    have hmul := integrable_mul_of_memOrlicz_nComplement hΦ (hR_bdd h hh).1 h1_psi
    have hh_int : Integrable h P := by simpa only [mul_one] using hmul.1
    have hint_norm := integral_norm_mul_le_two_mul_luxemburgNorm hΦ (hR_bdd h hh).1 h1_psi
    have heq_abs : (fun ω ↦ |h ω|) = fun ω ↦ ‖h ω‖ * ‖(1 : ℝ)‖ := by
      ext ω; simp [Real.norm_eq_abs]
    rw [← heq_abs] at hint_norm
    have h2R : 2 * luxemburgNorm Φ h P *
        luxemburgNorm (nComplement Φ) (fun _ : Ω ↦ (1 : ℝ)) P ≤ B := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hR_bdd h hh).2 zero_le_two)
        (luxemburgNorm_nonneg (nComplement Φ) (fun _ : Ω ↦ (1 : ℝ)) P)
      dsimp only [B]
      linarith
    exact ⟨hh_int.abs, hint_norm.trans h2R⟩
  refine ⟨fun h hh ↦ (hR_bdd h hh).1, fun ε hε ↦ ?_⟩
  have hpow_zero : Tendsto (fun k : ℕ ↦ 2 * R * ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  obtain ⟨k, hk_lt⟩ := eventually_atTop.mp (hpow_zero.eventually (gt_mem_nhds (half_pos hε)))
  have hk_bound := hk_lt k le_rfl
  let Λ₀ : ℝ := 2 * R * (C / 2) ^ k
  have hΛ₀_pos : 0 < Λ₀ := by positivity
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hΦ.tendsto_div_nhdsWithin_zero (ε / (2 * B)) (by positivity)
  have hδ_bound : ∀ u : ℝ, 0 ≤ u → u < δ → Φ u ≤ (ε / (2 * B)) * u := by
    intro u hu_nn hu_lt
    rcases eq_or_lt_of_le hu_nn with rfl | hu_pos
    · simp [hΦ.map_zero]
    · have hdist : dist u 0 < δ := by simpa [Real.dist_eq, abs_of_pos hu_pos] using hu_lt
      have hdiv := hδ_ball hu_pos hdist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hΦ.nonneg u) hu_pos.le)] at hdiv
      exact (div_le_iff₀ hu_pos).mp hdiv.le
  let Λ : ℝ := max Λ₀ (2 * M₀ * Λ₀ / δ)
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le hΛ₀_pos (le_max_left _ _)
  refine ⟨Λ, hΛ_pos, fun lam hlam h hh ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le hΛ_pos hlam
  have hΛ₀_le_lam : Λ₀ ≤ lam := (le_max_left _ _).trans hlam
  have h2R_le_Λ₀ : 2 * R ≤ Λ₀ := by
    have hpow1 : (1 : ℝ) ≤ (C / 2) ^ k := one_le_pow₀ (by linarith)
    nlinarith
  have h2R_le_lam : 2 * R ≤ lam := h2R_le_Λ₀.trans hΛ₀_le_lam
  have ⟨hint_lam, _⟩ := integrable_and_le_of_luxemburgNorm_le hΦ (hR_bdd h hh).1 hR
    (hR_bdd h hh).2 h2R_le_lam
  have ⟨hint_2R, hle_2R⟩ := integrable_and_le_of_luxemburgNorm_le hΦ (hR_bdd h hh).1 hR
    (hR_bdd h hh).2 le_rfl
  obtain ⟨hh_abs_int, hh_abs_le⟩ := hA_L1 h hh
  have hpt : ∀ ω, lam * Φ (h ω / lam) ≤
      2 * R * ((1 / 2 : ℝ) ^ k) * Φ (h ω / (2 * R)) + (ε / (2 * B)) * |h ω| := by
    intro ω
    have htail_nn : 0 ≤ (ε / (2 * B)) * |h ω| := by positivity
    have hhead_nn : 0 ≤ 2 * R * ((1 / 2 : ℝ) ^ k) * Φ (h ω / (2 * R)) :=
      mul_nonneg (by positivity) (hΦ.nonneg _)
    rcases le_or_gt M₀ (|h ω| / Λ₀) with hge | hlt
    · have h0 : 0 ≤ |h ω| / lam := div_nonneg (abs_nonneg _) hlam_pos.le
      have hle : |h ω| / lam ≤ |h ω| / Λ₀ :=
        div_le_div_of_nonneg_left (abs_nonneg _) hΛ₀_pos hΛ₀_le_lam
      have h1 : lam * Φ (h ω / lam) ≤ Λ₀ * Φ (h ω / Λ₀) := by
        rcases eq_or_lt_of_le (abs_nonneg (h ω)) with hz | hp
        · have hw0 : h ω = 0 := abs_eq_zero.mp hz.symm
          simp [hw0, hΦ.map_zero]
        · have hsec := hΦ.le_div_mul_of_le h0 hle (div_pos hp hΛ₀_pos)
          have hne : |h ω| ≠ 0 := hp.ne'
          have hdiv : (|h ω| / lam) / (|h ω| / Λ₀) = Λ₀ / lam := by
            field_simp [hne, hlam_pos.ne', hΛ₀_pos.ne']
          rw [hdiv] at hsec
          rw [← hΦ.abs (h ω / lam), abs_div, abs_of_pos hlam_pos,
            ← hΦ.abs (h ω / Λ₀), abs_div, abs_of_pos hΛ₀_pos]
          calc lam * Φ (|h ω| / lam)
              ≤ lam * (Λ₀ / lam * Φ (|h ω| / Λ₀)) :=
                mul_le_mul_of_nonneg_left hsec hlam_pos.le
            _ = Λ₀ * Φ (|h ω| / Λ₀) := by field_simp [hlam_pos.ne']
      have h2 := hiter k (|h ω| / Λ₀) hge
      have harg : (C / 2) ^ k * (|h ω| / Λ₀) = |h ω| / (2 * R) := by
        dsimp only [Λ₀]
        field_simp [hR.ne', (show (C / 2) ^ k ≠ 0 by positivity)]
      have hcoeff : Λ₀ * (C⁻¹) ^ k = 2 * R * ((1 / 2 : ℝ) ^ k) := by
        dsimp only [Λ₀]
        rw [mul_assoc, ← mul_pow]
        have hC_half : C / 2 * C⁻¹ = 1 / 2 := by field_simp [hC_pos.ne']
        rw [hC_half]
      have hbig : lam * Φ (h ω / lam) ≤ 2 * R * ((1 / 2 : ℝ) ^ k) * Φ (h ω / (2 * R)) := by
        calc lam * Φ (h ω / lam)
            ≤ Λ₀ * Φ (h ω / Λ₀) := h1
          _ = Λ₀ * Φ (|h ω| / Λ₀) := by
              rw [← hΦ.abs (h ω / Λ₀), abs_div, abs_of_pos hΛ₀_pos]
          _ ≤ Λ₀ * ((C⁻¹) ^ k * Φ ((C / 2) ^ k * (|h ω| / Λ₀))) :=
              mul_le_mul_of_nonneg_left h2 hΛ₀_pos.le
          _ = (Λ₀ * (C⁻¹) ^ k) * Φ (|h ω| / (2 * R)) := by rw [harg]; ring
          _ = 2 * R * ((1 / 2 : ℝ) ^ k) * Φ (h ω / (2 * R)) := by
              rw [hcoeff, ← hΦ.abs (h ω / (2 * R)), abs_div,
                abs_of_pos (by positivity : 0 < 2 * R)]
      linarith
    · have hhw_lt : |h ω| < M₀ * Λ₀ := (div_lt_iff₀ hΛ₀_pos).mp hlt
      have hlam_ratio : 2 * M₀ * Λ₀ / δ ≤ lam := (le_max_right _ _).trans hlam
      have hM₀_lam : M₀ * Λ₀ / lam ≤ δ / 2 := by
        rw [div_le_div_iff₀ hlam_pos zero_lt_two]
        have hmul := (div_le_iff₀ hδ_pos).mp hlam_ratio
        nlinarith
      have hu_lt : |h ω| / lam < δ := by
        have hdiv_lt : |h ω| / lam < M₀ * Λ₀ / lam := div_lt_div_of_pos_right hhw_lt hlam_pos
        linarith
      have hsmall := hδ_bound (|h ω| / lam) (div_nonneg (abs_nonneg _) hlam_pos.le) hu_lt
      have hsmall' : lam * Φ (h ω / lam) ≤ (ε / (2 * B)) * |h ω| := by
        rw [← hΦ.abs (h ω / lam), abs_div, abs_of_pos hlam_pos]
        calc lam * Φ (|h ω| / lam)
            ≤ lam * ((ε / (2 * B)) * (|h ω| / lam)) :=
              mul_le_mul_of_nonneg_left hsmall hlam_pos.le
          _ = (ε / (2 * B)) * |h ω| := by field_simp [hlam_pos.ne']
      linarith
  have hint_prod : Integrable (fun ω ↦ lam * Φ (h ω / lam)) P := hint_lam.const_mul lam
  have hint_rhs : Integrable
      (fun ω ↦ 2 * R * ((1 / 2 : ℝ) ^ k) * Φ (h ω / (2 * R)) + (ε / (2 * B)) * |h ω|) P :=
    (hint_2R.const_mul _).add (hh_abs_int.const_mul _)
  refine ⟨hint_lam, ?_⟩
  have hint_split :
      ∫ ω, (2 * R * ((1 / 2 : ℝ) ^ k) * Φ (h ω / (2 * R)) + (ε / (2 * B)) * |h ω|) ∂P =
        (1 / 2 : ℝ) ^ k * (2 * R * ∫ ω, Φ (h ω / (2 * R)) ∂P) +
          (ε / (2 * B)) * ∫ ω, |h ω| ∂P := by
    rw [integral_add (hint_2R.const_mul _) (hh_abs_int.const_mul _),
      integral_const_mul, integral_const_mul]
    ring
  have hterm1 : (1 / 2 : ℝ) ^ k * (2 * R * ∫ ω, Φ (h ω / (2 * R)) ∂P) ≤ ε / 2 := by
    calc (1 / 2 : ℝ) ^ k * (2 * R * ∫ ω, Φ (h ω / (2 * R)) ∂P)
        ≤ (1 / 2 : ℝ) ^ k * (2 * R) := mul_le_mul_of_nonneg_left hle_2R (by positivity)
      _ = 2 * R * ((1 / 2 : ℝ) ^ k) := by ring
      _ ≤ ε / 2 := hk_bound.le
  have hterm2 : (ε / (2 * B)) * ∫ ω, |h ω| ∂P ≤ ε / 2 := by
    calc (ε / (2 * B)) * ∫ ω, |h ω| ∂P
        ≤ (ε / (2 * B)) * B := mul_le_mul_of_nonneg_left hh_abs_le (by positivity)
      _ = ε / 2 := by field_simp [hB_pos.ne']
  calc lam * ∫ ω, Φ (h ω / lam) ∂P
      = ∫ ω, lam * Φ (h ω / lam) ∂P := (integral_const_mul _ _).symm
    _ ≤ ∫ ω, (2 * R * ((1 / 2 : ℝ) ^ k) * Φ (h ω / (2 * R)) + (ε / (2 * B)) * |h ω|) ∂P :=
        integral_mono hint_prod hint_rhs hpt
    _ = (1 / 2 : ℝ) ^ k * (2 * R * ∫ ω, Φ (h ω / (2 * R)) ∂P) +
          (ε / (2 * B)) * ∫ ω, |h ω| ∂P := hint_split
    _ ≤ ε / 2 + ε / 2 := add_le_add hterm1 hterm2
    _ = ε := by ring

end AndoCriterion

section AndoWeakStarCompactness

/-- **Delbaen Section 3 (`line 276`)**: Relative sequential compactness of a subset
$A \subset L^\Phi(P)$ in the weak* topology $\sigma(L^\Phi, L^\Psi)$. -/
def IsWeakStarRelSeqCompact {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Φ : ℝ → ℝ) (A : Set (Ω → ℝ)) : Prop :=
  (∀ h ∈ A, MemOrlicz (toYoungFunction Φ) h P) ∧
    ∀ seq : ℕ → Ω → ℝ, (∀ n, seq n ∈ A) →
      ∃ (φ : ℕ → ℕ) (h₀ : Ω → ℝ),
        StrictMono φ ∧ MemOrlicz (toYoungFunction Φ) h₀ P ∧
        ∀ η : Ω → ℝ, MemOrlicz (toYoungFunction (nComplement Φ)) η P →
          Tendsto (fun n ↦ ∫ ω, seq (φ n) ω * η ω ∂P) atTop
            (𝓝 (∫ ω, h₀ ω * η ω ∂P))

/-- Definitional unfolding of `IsWeakStarRelSeqCompact`. -/
theorem isWeakStarRelSeqCompact_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Φ : ℝ → ℝ) (A : Set (Ω → ℝ)) :
    IsWeakStarRelSeqCompact P Φ A ↔
      (∀ h ∈ A, MemOrlicz (toYoungFunction Φ) h P) ∧
        ∀ seq : ℕ → Ω → ℝ, (∀ n, seq n ∈ A) →
          ∃ (φ : ℕ → ℕ) (h₀ : Ω → ℝ),
            StrictMono φ ∧ MemOrlicz (toYoungFunction Φ) h₀ P ∧
            ∀ η : Ω → ℝ, MemOrlicz (toYoungFunction (nComplement Φ)) η P →
              Tendsto (fun n ↦ ∫ ω, seq (φ n) ω * η ω ∂P) atTop
                (𝓝 (∫ ω, h₀ ω * η ω ∂P)) :=
  Iff.rfl

private lemma exists_subseq_weakStar_of_isSeparable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [IsSeparable P] {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {A : Set (Ω → ℝ)} (hando : SatisfiesAndoCondition P Φ A)
    (seq : ℕ → Ω → ℝ) (hseq : ∀ n, seq n ∈ A) :
    ∃ (φ : ℕ → ℕ) (h₀ : Ω → ℝ),
      StrictMono φ ∧ StronglyMeasurable h₀ ∧ MemOrlicz (toYoungFunction Φ) h₀ P ∧
      (∀ η : Ω → ℝ, MemOrlicz (toYoungFunction (nComplement Φ)) η P →
        Tendsto (fun n ↦ ∫ ω, seq (φ n) ω * η ω ∂P) atTop (𝓝 (∫ ω, h₀ ω * η ω ∂P))) ∧
      (∀ {lam ε : ℝ}, 0 < lam →
        (∀ n, Integrable (fun ω ↦ Φ (seq (φ n) ω / lam)) P ∧
          lam * ∫ ω, Φ (seq (φ n) ω / lam) ∂P ≤ ε) →
        Integrable (fun ω ↦ Φ (h₀ ω / lam)) P ∧ lam * ∫ ω, Φ (h₀ ω / lam) ∂P ≤ ε) := by
  obtain ⟨R, _, hR_bdd⟩ := exists_luxemburgNorm_le_of_satisfiesAndoCondition hΦ hando
  have : Fact (IsNFunction Φ) := ⟨hΦ⟩
  let u : ℕ → OrliczSpace ℝ Φ P := fun n ↦
    (hR_bdd (seq n) (hseq n)).1.toOrliczSpace (seq n)
  have hu_bdd : ∃ R₀ : ℝ, ∀ n, ‖u n‖ ≤ R₀ := by
    refine ⟨R, fun n ↦ ?_⟩
    rw [OrliczSpace.norm_toOrliczSpace]
    exact (hR_bdd (seq n) (hseq n)).2
  obtain ⟨φ, u₀, hφ_mono, hu₀_weak⟩ := OrliczSpace.exists_subseq_weakStar_tendsto hu_bdd
  let h₀ : Ω → ℝ := ⇑u₀
  refine ⟨φ, h₀, hφ_mono, OrliczSpace.stronglyMeasurable u₀, OrliczSpace.memOrlicz u₀,
    fun η hη ↦ ?_, fun hlam_pos hlam_seq ↦ ?_⟩
  · obtain ⟨k, hk_pos, hk_int⟩ := exists_integrable_mul_of_memOrlicz hΦ.nComplement hη
    let η' : Ω → ℝ := fun ω ↦ k * hη.aestronglyMeasurable.mk η ω
    have hη'_meas : Measurable η' :=
      measurable_const.mul hη.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hη'_ae : η' =ᵐ[P] fun ω ↦ k * η ω :=
      hη.aestronglyMeasurable.ae_eq_mk.mono fun ω hω ↦ by simp [η', hω]
    have hpsi_int : Integrable (fun ω ↦ nComplement Φ (η' ω)) P :=
      hk_int.congr (hη'_ae.symm.mono fun ω hω ↦ by simp [hω])
    suffices hscaled : Tendsto (fun n ↦ ∫ ω, seq (φ n) ω * η' ω ∂P) atTop
        (𝓝 (∫ ω, h₀ ω * η' ω ∂P)) by
      have h1 : (fun n ↦ ∫ ω, seq (φ n) ω * η' ω ∂P) =
          fun n ↦ k * ∫ ω, seq (φ n) ω * η ω ∂P := by
        ext n
        have hae : (fun ω ↦ seq (φ n) ω * η' ω) =ᵐ[P] fun ω ↦ k * (seq (φ n) ω * η ω) :=
          hη'_ae.mono fun ω hω ↦ by simp [hω]; ring
        rw [integral_congr_ae hae, integral_const_mul]
      have h2 : ∫ ω, h₀ ω * η' ω ∂P = k * ∫ ω, h₀ ω * η ω ∂P := by
        have hae : (fun ω ↦ h₀ ω * η' ω) =ᵐ[P] fun ω ↦ k * (h₀ ω * η ω) :=
          hη'_ae.mono fun ω hω ↦ by simp [hω]; ring
        rw [integral_congr_ae hae, integral_const_mul]
      rw [h1, h2] at hscaled
      simpa [hk_pos.ne'] using hscaled.const_mul k⁻¹
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨Λ, _, hΛ_bound⟩ := hando.2 (ε / 8) (by positivity)
    let lam : ℝ := max Λ (2 * R)
    have hlam_pos : 0 < lam := by positivity
    have hlam_seq : ∀ n, Integrable (fun ω ↦ Φ (seq (φ n) ω / lam)) P ∧
        lam * ∫ ω, Φ (seq (φ n) ω / lam) ∂P ≤ ε / 8 :=
      fun n ↦ hΛ_bound lam (le_max_left _ _) _ (hseq (φ n))
    have hh₀_mod : Integrable (fun ω ↦ Φ (h₀ ω / lam)) P ∧
        lam * ∫ ω, Φ (h₀ ω / lam) ∂P ≤ ε / 8 := by
      let w : ℕ → OrliczSpace ℝ Φ P := fun n ↦ (lam⁻¹ : ℝ) • u (φ n)
      let w₀ : OrliczSpace ℝ Φ P := (lam⁻¹ : ℝ) • u₀
      have hw_weak : ∀ v : orliczClosure ℝ (nComplement Φ) P,
          Tendsto (fun n ↦ OrliczSpace.orliczClosurePairing (w n) v) atTop
            (𝓝 (OrliczSpace.orliczClosurePairing w₀ v)) := by
        intro v
        have hlin : (fun n ↦ OrliczSpace.orliczClosurePairing (w n) v) =
            fun n ↦ lam⁻¹ * OrliczSpace.orliczClosurePairing (u (φ n)) v := by
          ext n; simp [w, map_smul, smul_eq_mul]
        rw [hlin]
        simpa [w₀, map_smul, smul_eq_mul] using (hu₀_weak v).const_mul lam⁻¹
      have hw_int : ∀ n, Integrable (fun ω ↦ Φ (w n ω)) P := by
        intro n
        refine (hlam_seq n).1.congr ?_
        have hae1 := OrliczSpace.coeFn_smul (lam⁻¹ : ℝ) (u (φ n))
        have hae2 := OrliczSpace.coeFn_toOrliczSpace (hR_bdd _ (hseq (φ n))).1
        filter_upwards [hae1, hae2] with ω h1 h2
        dsimp only [w, u]
        rw [h1, Pi.smul_apply, h2, smul_eq_mul, div_eq_inv_mul]
      have hw_int_norm : ∀ n, Integrable (fun ω ↦ Φ ‖w n ω‖) P := fun n ↦
        (hw_int n).congr
          (Eventually.of_forall fun ω ↦ by dsimp only; rw [Real.norm_eq_abs, hΦ.abs])
      have hw_norm_le : ∀ n, ∫ ω, Φ ‖w n ω‖ ∂P ≤ (ε / 8) / lam := by
        intro n
        have hcongr : (fun ω ↦ Φ ‖w n ω‖) =ᵐ[P] fun ω ↦ Φ (seq (φ n) ω / lam) := by
          have hae1 := OrliczSpace.coeFn_smul (lam⁻¹ : ℝ) (u (φ n))
          have hae2 := OrliczSpace.coeFn_toOrliczSpace (hR_bdd _ (hseq (φ n))).1
          filter_upwards [hae1, hae2] with ω h1 h2
          dsimp only [w, u]
          rw [Real.norm_eq_abs, hΦ.abs, h1, Pi.smul_apply, h2, smul_eq_mul, div_eq_inv_mul]
        rw [integral_congr_ae hcongr, le_div_iff₀' hlam_pos]
        exact (hlam_seq n).2
      have hw_liminf := OrliczSpace.integral_le_liminf_of_weakStar hw_weak hw_int_norm hw_norm_le
      have hw₀_congr : (fun ω ↦ Φ (w₀ ω)) =ᵐ[P] fun ω ↦ Φ (h₀ ω / lam) := by
        filter_upwards [OrliczSpace.coeFn_smul (lam⁻¹ : ℝ) u₀] with ω hω
        dsimp only [w₀, h₀]
        rw [hω, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
      have hint_w₀ : Integrable (fun ω ↦ Φ (h₀ ω / lam)) P := by
        refine hw_liminf.1.congr ?_
        filter_upwards [hw₀_congr] with ω hω
        rw [Real.norm_eq_abs, hΦ.abs, hω]
      refine ⟨hint_w₀, ?_⟩
      have hle_liminf : liminf (fun n ↦ ∫ ω, Φ ‖w n ω‖ ∂P) atTop ≤ (ε / 8) / lam :=
        liminf_le_of_frequently_le (Eventually.of_forall hw_norm_le).frequently
          (isBoundedUnder_of_eventually_ge
            (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ hΦ.nonneg _))
      have h0_eq : ∫ ω, Φ (h₀ ω / lam) ∂P = ∫ ω, Φ ‖w₀ ω‖ ∂P :=
        integral_congr_ae (hw₀_congr.symm.mono fun ω hω ↦ by
          dsimp only; rw [Real.norm_eq_abs, hΦ.abs]; exact hω)
      rw [h0_eq, ← le_div_iff₀' hlam_pos]
      exact hw_liminf.2.trans hle_liminf
    let tail : ℕ → Ω → ℝ := fun M ω ↦ nComplement Φ (if |η' ω| ≤ (M : ℝ) then 0 else η' ω)
    have htail_tend : Tendsto (fun M : ℕ ↦ ∫ ω, tail M ω ∂P) atTop (𝓝 0) := by
      have h0 : (∫ _ : Ω, (0 : ℝ) ∂P) = 0 := integral_zero _ _
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ nComplement Φ (η' ω))
        (fun M ↦ ?_) hpsi_int (fun M ↦ Eventually.of_forall fun ω ↦ ?_)
        (Eventually.of_forall fun ω ↦ ?_)
      · have hm : Measurable (fun ω ↦ if |η' ω| ≤ (M : ℝ) then (0 : ℝ) else η' ω) :=
          Measurable.ite (measurableSet_le hη'_meas.norm measurable_const) measurable_const hη'_meas
        exact (hΦ.nComplement.continuous.measurable.comp hm).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (hΦ.nComplement.nonneg _)]
        split_ifs
        · rw [hΦ.nComplement.map_zero]
          exact hΦ.nComplement.nonneg _
        · exact le_rfl
      · obtain ⟨M₀, hM₀⟩ := exists_nat_gt |η' ω|
        refine tendsto_atTop_of_eventually_const (i₀ := M₀) fun M hM ↦ ?_
        have hle : |η' ω| ≤ (M : ℝ) := hM₀.le.trans (Nat.cast_le.mpr hM)
        simp [tail, hle, hΦ.nComplement.map_zero]
    obtain ⟨M, hM_lt⟩ := eventually_atTop.mp
      ((htail_tend.const_mul lam).eventually
        (gt_mem_nhds (by simp only [mul_zero]; positivity : lam * 0 < ε / 8)))
    have hM_bound := hM_lt M le_rfl
    let ηM : Ω → ℝ := fun ω ↦ if |η' ω| ≤ (M : ℝ) then η' ω else 0
    have hηM_meas : Measurable ηM :=
      Measurable.ite (measurableSet_le hη'_meas.norm measurable_const) hη'_meas measurable_const
    have hηM_bdd : ∀ ω, ‖ηM ω‖ ≤ (M : ℝ) := by
      intro ω
      dsimp only [ηM]
      split_ifs with hle
      · simpa [Real.norm_eq_abs] using hle
      · simp
    have hηM_mem : MemOrlicz (toYoungFunction (nComplement Φ)) ηM P :=
      memOrlicz_of_bdd_support hηM_meas.aestronglyMeasurable MeasurableSet.univ
        (measure_ne_top P univ) (Nat.cast_nonneg M) hηM_bdd
        (fun _ hx ↦ False.elim (hx (mem_univ _)))
    have hηM_cl : hηM_mem.toOrliczSpace ηM ∈ orliczClosure ℝ (nComplement Φ) P := by
      refine mem_orliczClosure_of_ae_bound_of_support MeasurableSet.univ (measure_ne_top P univ)
        (Nat.cast_nonneg M) ?_
        (Eventually.of_forall fun _ hx ↦ False.elim (hx (mem_univ _)))
      filter_upwards [OrliczSpace.coeFn_toOrliczSpace hηM_mem] with ω hω
      rw [hω]
      exact hηM_bdd ω
    let vM : orliczClosure ℝ (nComplement Φ) P := ⟨hηM_mem.toOrliczSpace ηM, hηM_cl⟩
    have hvM_tend := hu₀_weak vM
    rw [Metric.tendsto_atTop] at hvM_tend
    obtain ⟨N, hN⟩ := hvM_tend (ε / 4) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have htail_fun : (fun ω ↦ η' ω - ηM ω) =
        fun ω ↦ if |η' ω| ≤ (M : ℝ) then 0 else η' ω := by
      ext ω; dsimp only [ηM]; split_ifs <;> ring
    have hint_tail : Integrable (tail M) P := by
      refine hpsi_int.mono'
        ((hΦ.nComplement.continuous.measurable.comp
          (Measurable.ite (measurableSet_le hη'_meas.norm measurable_const) measurable_const
            hη'_meas)).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hΦ.nComplement.nonneg _)]
      split_ifs
      · rw [hΦ.nComplement.map_zero]; exact hΦ.nComplement.nonneg _
      · exact le_rfl
    have htail_mem : MemOrlicz (toYoungFunction (nComplement Φ)) (fun ω ↦ η' ω - ηM ω) P := by
      refine memOrlicz_of_integrable_mul hΦ.nComplement
        (hη'_meas.sub hηM_meas).aestronglyMeasurable zero_lt_one ?_
      refine hint_tail.congr (Eventually.of_forall fun ω ↦ ?_)
      change nComplement Φ (if |η' ω| ≤ (M : ℝ) then 0 else η' ω) =
        nComplement Φ (1 * (η' ω - ηM ω))
      rw [one_mul, congr_fun htail_fun ω]
    have htail_err : ∀ g : Ω → ℝ, MemOrlicz (toYoungFunction Φ) g P →
        Integrable (fun ω ↦ Φ (g ω / lam)) P → lam * ∫ ω, Φ (g ω / lam) ∂P ≤ ε / 8 →
        |∫ ω, g ω * η' ω ∂P - ∫ ω, g ω * ηM ω ∂P| ≤ ε / 4 := by
      intro g hg hint_g hmod_g
      have hint_prod1 := (integrable_mul_of_memOrlicz_nComplement hΦ hg
        (hηM_mem.add hΦ.nComplement.isYoungFunction htail_mem)).1
      have hint_prod2 := (integrable_mul_of_memOrlicz_nComplement hΦ hg hηM_mem).1
      have hint_prod3 := (integrable_mul_of_memOrlicz_nComplement hΦ hg htail_mem).1
      have hsub_eq : ∫ ω, g ω * η' ω ∂P - ∫ ω, g ω * ηM ω ∂P =
          ∫ ω, g ω * (η' ω - ηM ω) ∂P := by
        rw [← integral_sub]
        · congr 1 with ω; ring
        · have heq : (fun ω ↦ g ω * η' ω) = fun ω ↦ g ω * (ηM ω + (η' ω - ηM ω)) := by
            ext ω; ring
          rw [heq]; exact hint_prod1
        · exact hint_prod2
      rw [hsub_eq]
      have hpt_young : ∀ ω, |g ω * (η' ω - ηM ω)| ≤ lam * Φ (g ω / lam) + lam * tail M ω := by
        intro ω
        have hy :=
          abs_mul_le_add_nComplement hΦ (g ω / lam) (if |η' ω| ≤ (M : ℝ) then 0 else η' ω)
        have hmul : |g ω * (η' ω - ηM ω)| = lam * |(g ω / lam) * (η' ω - ηM ω)| := by
          rw [abs_mul, abs_mul, abs_div, abs_of_pos hlam_pos]
          field_simp [hlam_pos.ne']
        rw [hmul, congr_fun htail_fun ω]
        change lam * |(g ω / lam) * (if |η' ω| ≤ (M : ℝ) then 0 else η' ω)| ≤
          lam * Φ (g ω / lam) + lam * nComplement Φ (if |η' ω| ≤ (M : ℝ) then 0 else η' ω)
        calc lam * |(g ω / lam) * (if |η' ω| ≤ (M : ℝ) then 0 else η' ω)|
            ≤ lam * (Φ (g ω / lam) + nComplement Φ (if |η' ω| ≤ (M : ℝ) then 0 else η' ω)) :=
              mul_le_mul_of_nonneg_left hy hlam_pos.le
          _ = lam * Φ (g ω / lam) +
                lam * nComplement Φ (if |η' ω| ≤ (M : ℝ) then 0 else η' ω) := by ring
      calc |∫ ω, g ω * (η' ω - ηM ω) ∂P|
          ≤ ∫ ω, |g ω * (η' ω - ηM ω)| ∂P := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (μ := P) (fun ω ↦ g ω * (η' ω - ηM ω))
        _ ≤ ∫ ω, (lam * Φ (g ω / lam) + lam * tail M ω) ∂P :=
            integral_mono hint_prod3.abs ((hint_g.const_mul lam).add (hint_tail.const_mul lam))
              hpt_young
        _ = lam * ∫ ω, Φ (g ω / lam) ∂P + lam * ∫ ω, tail M ω ∂P := by
            rw [integral_add (hint_g.const_mul lam) (hint_tail.const_mul lam),
              integral_const_mul, integral_const_mul]
        _ ≤ ε / 8 + ε / 8 := by linarith
        _ = ε / 4 := by ring
    have hp1 : OrliczSpace.orliczClosurePairing (u (φ n)) vM = ∫ ω, seq (φ n) ω * ηM ω ∂P := by
      rw [OrliczSpace.orliczClosurePairing_apply]
      refine integral_congr_ae ?_
      filter_upwards [OrliczSpace.coeFn_toOrliczSpace (hR_bdd _ (hseq (φ n))).1,
        OrliczSpace.coeFn_toOrliczSpace hηM_mem] with ω h1 h2
      simp [u, vM, h1, h2, mul_comm]
    have hp0 : OrliczSpace.orliczClosurePairing u₀ vM = ∫ ω, h₀ ω * ηM ω ∂P := by
      rw [OrliczSpace.orliczClosurePairing_apply]
      refine integral_congr_ae ?_
      filter_upwards [OrliczSpace.coeFn_toOrliczSpace hηM_mem] with ω h2
      simp [h₀, vM, h2, mul_comm]
    dsimp only [OrliczSpace.orliczClosurePairing_apply] at hp1 hp0
    have hmid := hN n hn
    rw [Real.dist_eq, hp1, hp0] at hmid
    have he1 := htail_err (seq (φ n)) (hR_bdd _ (hseq (φ n))).1 (hlam_seq n).1 (hlam_seq n).2
    have he0 := htail_err h₀ (OrliczSpace.memOrlicz u₀) hh₀_mod.1 hh₀_mod.2
    rw [Real.dist_eq]
    have htri1 := abs_sub_le (∫ ω, seq (φ n) ω * η' ω ∂P) (∫ ω, seq (φ n) ω * ηM ω ∂P)
      (∫ ω, h₀ ω * η' ω ∂P)
    have htri2 := abs_sub_le (∫ ω, seq (φ n) ω * ηM ω ∂P) (∫ ω, h₀ ω * ηM ω ∂P)
      (∫ ω, h₀ ω * η' ω ∂P)
    rw [abs_sub_comm (∫ ω, h₀ ω * ηM ω ∂P)] at htri2
    linarith
  · rename_i lam ε
    let w : ℕ → OrliczSpace ℝ Φ P := fun n ↦ (lam⁻¹ : ℝ) • u (φ n)
    let w₀ : OrliczSpace ℝ Φ P := (lam⁻¹ : ℝ) • u₀
    have hw_weak : ∀ v : orliczClosure ℝ (nComplement Φ) P,
        Tendsto (fun n ↦ OrliczSpace.orliczClosurePairing (w n) v) atTop
          (𝓝 (OrliczSpace.orliczClosurePairing w₀ v)) := by
      intro v
      have hlin : (fun n ↦ OrliczSpace.orliczClosurePairing (w n) v) =
          fun n ↦ lam⁻¹ * OrliczSpace.orliczClosurePairing (u (φ n)) v := by
        ext n; simp [w, map_smul, smul_eq_mul]
      rw [hlin]
      simpa [w₀, map_smul, smul_eq_mul] using (hu₀_weak v).const_mul lam⁻¹
    have hw_int : ∀ n, Integrable (fun ω ↦ Φ (w n ω)) P := by
      intro n
      refine (hlam_seq n).1.congr ?_
      have hae1 := OrliczSpace.coeFn_smul (lam⁻¹ : ℝ) (u (φ n))
      have hae2 := OrliczSpace.coeFn_toOrliczSpace (hR_bdd _ (hseq (φ n))).1
      filter_upwards [hae1, hae2] with ω h1 h2
      dsimp only [w, u]
      rw [h1, Pi.smul_apply, h2, smul_eq_mul, div_eq_inv_mul]
    have hw_int_norm : ∀ n, Integrable (fun ω ↦ Φ ‖w n ω‖) P := fun n ↦
      (hw_int n).congr
        (Eventually.of_forall fun ω ↦ by dsimp only; rw [Real.norm_eq_abs, hΦ.abs])
    have hw_norm_le : ∀ n, ∫ ω, Φ ‖w n ω‖ ∂P ≤ ε / lam := by
      intro n
      have hcongr : (fun ω ↦ Φ ‖w n ω‖) =ᵐ[P] fun ω ↦ Φ (seq (φ n) ω / lam) := by
        have hae1 := OrliczSpace.coeFn_smul (lam⁻¹ : ℝ) (u (φ n))
        have hae2 := OrliczSpace.coeFn_toOrliczSpace (hR_bdd _ (hseq (φ n))).1
        filter_upwards [hae1, hae2] with ω h1 h2
        dsimp only [w, u]
        rw [Real.norm_eq_abs, hΦ.abs, h1, Pi.smul_apply, h2, smul_eq_mul, div_eq_inv_mul]
      rw [integral_congr_ae hcongr, le_div_iff₀' hlam_pos]
      exact (hlam_seq n).2
    have hw_liminf := OrliczSpace.integral_le_liminf_of_weakStar hw_weak hw_int_norm hw_norm_le
    have hw₀_congr : (fun ω ↦ Φ (w₀ ω)) =ᵐ[P] fun ω ↦ Φ (h₀ ω / lam) := by
      filter_upwards [OrliczSpace.coeFn_smul (lam⁻¹ : ℝ) u₀] with ω hω
      dsimp only [w₀, h₀]
      rw [hω, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    have hint_w₀ : Integrable (fun ω ↦ Φ (h₀ ω / lam)) P := by
      refine hw_liminf.1.congr ?_
      filter_upwards [hw₀_congr] with ω hω
      rw [Real.norm_eq_abs, hΦ.abs, hω]
    refine ⟨hint_w₀, ?_⟩
    have hle_liminf : liminf (fun n ↦ ∫ ω, Φ ‖w n ω‖ ∂P) atTop ≤ ε / lam :=
      liminf_le_of_frequently_le (Eventually.of_forall hw_norm_le).frequently
        (isBoundedUnder_of_eventually_ge
          (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ hΦ.nonneg _))
    have h0_eq : ∫ ω, Φ (h₀ ω / lam) ∂P = ∫ ω, Φ ‖w₀ ω‖ ∂P :=
      integral_congr_ae (hw₀_congr.symm.mono fun ω hω ↦ by
        dsimp only; rw [Real.norm_eq_abs, hΦ.abs]; exact hω)
    rw [h0_eq, ← le_div_iff₀' hlam_pos]
    exact hw_liminf.2.trans hle_liminf

private abbrev seqSigma {Ω : Type*} (rep : ℕ → Ω → ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom
    (⋃ n : ℕ, (fun s : Set ℝ ↦ rep n ⁻¹' s) '' MeasurableSpace.countableGeneratingSet ℝ)

private lemma seqSigma_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {rep : ℕ → Ω → ℝ}
    (hrep : ∀ n, Measurable (rep n)) : seqSigma rep ≤ mΩ :=
  MeasurableSpace.generateFrom_le fun _ hs ↦ by
    rcases mem_iUnion.mp hs with ⟨n, t, ht, rfl⟩
    exact hrep n (MeasurableSpace.measurableSet_countableGeneratingSet ht)

private lemma measurable_seqSigma {Ω : Type*} (rep : ℕ → Ω → ℝ) (n : ℕ) :
    @Measurable Ω ℝ (seqSigma rep) _ (rep n) := by
  have hm_r := MeasurableSpace.generateFrom_countableGeneratingSet (α := ℝ)
  rw [← hm_r]
  exact @measurable_generateFrom Ω ℝ (seqSigma rep) (MeasurableSpace.countableGeneratingSet ℝ)
    (rep n) fun t ht ↦
      @MeasurableSpace.measurableSet_generateFrom Ω _ _ (mem_iUnion.mpr ⟨n, t, ht, rfl⟩)

private lemma countablyGenerated_seqSigma {Ω : Type*} (rep : ℕ → Ω → ℝ) :
    @MeasurableSpace.CountablyGenerated Ω (seqSigma rep) := by
  refine @MeasurableSpace.CountablyGenerated.mk Ω (seqSigma rep) ?_
  refine ⟨_, countable_iUnion fun n ↦ (MeasurableSpace.countable_countableGeneratingSet).image _,
    rfl⟩

private theorem exists_subseq_seqSigma {Ω : Type*} [MeasurableSpace Ω]
    {P₁ : Measure Ω} [IsFiniteMeasure P₁] [MeasurableSpace.CountablyGenerated Ω]
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (rep : ℕ → Ω → ℝ)
    (hando₁ : SatisfiesAndoCondition P₁ Φ (Set.range rep)) :
    ∃ (φ : ℕ → ℕ) (h₀ : Ω → ℝ), StrictMono φ ∧ StronglyMeasurable h₀ ∧
      MemOrlicz (toYoungFunction Φ) h₀ P₁ ∧
      (∀ η : Ω → ℝ, MemOrlicz (toYoungFunction (nComplement Φ)) η P₁ →
        Tendsto (fun n ↦ ∫ ω, rep (φ n) ω * η ω ∂P₁) atTop
          (𝓝 (∫ ω, h₀ ω * η ω ∂P₁))) ∧
      (∀ {lam ε : ℝ}, 0 < lam →
        (∀ n, Integrable (fun ω ↦ Φ (rep (φ n) ω / lam)) P₁ ∧
          lam * ∫ ω, Φ (rep (φ n) ω / lam) ∂P₁ ≤ ε) →
        Integrable (fun ω ↦ Φ (h₀ ω / lam)) P₁ ∧
          lam * ∫ ω, Φ (h₀ ω / lam) ∂P₁ ≤ ε) := by
  have : IsSeparable P₁ := MeasureTheory.isSeparable_of_sigmaFinite P₁
  exact exists_subseq_weakStar_of_isSeparable hΦ hando₁ rep (fun n ↦ mem_range_self n)

/-- **Sufficiency in Ando's Theorem (`lines 276–279`)**: On any finite measure space, every
subset $A \subset L^\Phi(P)$ satisfying Ando's criterion is $\sigma(L^\Phi, L^\Psi)$-relatively
sequentially compact. -/
theorem isWeakStarRelSeqCompact_of_satisfiesAndoCondition {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {A : Set (Ω → ℝ)} (hando : SatisfiesAndoCondition P Φ A) :
    IsWeakStarRelSeqCompact P Φ A := by
  refine ⟨hando.1, fun seq hseq ↦ ?_⟩
  let rep : ℕ → Ω → ℝ := fun n ↦ (hando.1 (seq n) (hseq n)).aestronglyMeasurable.mk (seq n)
  have hrep_meas : ∀ n, Measurable (rep n) := fun n ↦
    (hando.1 (seq n) (hseq n)).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hrep_ae : ∀ n, seq n =ᵐ[P] rep n := fun n ↦
    (hando.1 (seq n) (hseq n)).aestronglyMeasurable.ae_eq_mk
  have hm₁ : seqSigma rep ≤ mΩ := seqSigma_le hrep_meas
  have hrep_meas₁ : ∀ n, @Measurable Ω ℝ (seqSigma rep) _ (rep n) := measurable_seqSigma rep
  have hrep_sm₁ : ∀ n, @StronglyMeasurable Ω ℝ _ (seqSigma rep) (rep n) := fun n ↦
    Measurable.stronglyMeasurable (mα := seqSigma rep) (hrep_meas₁ n)
  let P₁ : @Measure Ω (seqSigma rep) := P.trim hm₁
  have hP₁_fin : @IsFiniteMeasure Ω (seqSigma rep) P₁ :=
    @IsFiniteMeasure.mk Ω (seqSigma rep) P₁ (by
      change (P.trim hm₁) univ < ∞
      rw [trim_measurableSet_eq hm₁ MeasurableSet.univ]
      exact measure_lt_top P univ)
  have hm₁_cg : @MeasurableSpace.CountablyGenerated Ω (seqSigma rep) :=
    countablyGenerated_seqSigma rep
  have hrep_mem₁ : ∀ n, @MemOrlicz Ω ℝ (seqSigma rep) _ (toYoungFunction Φ) (rep n) P₁ := by
    intro n
    have hmem := (hando.1 (seq n) (hseq n)).congr_ae (hrep_ae n)
    have hmem_e : eLuxemburgNorm (toYoungFunction Φ) (rep n) P < ∞ := hmem.eLuxemburgNorm_lt_top
    let _ : MeasurableSpace Ω := seqSigma rep
    rw [memOrlicz_iff]
    refine ⟨(hrep_sm₁ n).aestronglyMeasurable, ?_⟩
    have he_eq : eLuxemburgNorm (toYoungFunction Φ) (rep n) P₁ =
        @eLuxemburgNorm Ω ℝ mΩ _ (toYoungFunction Φ) (rep n) P := by
      simp only [eLuxemburgNorm_def]
      refine iInf_congr fun c ↦ iInf_congr fun _ ↦ ?_
      have hf_m₁ : Measurable (fun ω ↦ toYoungFunction Φ (‖rep n ω‖₊ / c)) :=
        hΦ.isYoungFunction.measurable.comp ((hrep_meas₁ n).nnNorm.div_const c)
      dsimp only [P₁]
      simp_rw [lintegral_trim hm₁ hf_m₁]
    rw [he_eq]
    exact hmem_e
  have hando₁ : @SatisfiesAndoCondition Ω (seqSigma rep) P₁ Φ (Set.range rep) := by
    refine ⟨?_, fun ε hε ↦ ?_⟩
    · rintro _ ⟨n, rfl⟩; exact hrep_mem₁ n
    · obtain ⟨Λ, hΛ, hΛ_bound⟩ := hando.2 ε hε
      refine ⟨Λ, hΛ, fun lam hlam g hg ↦ ?_⟩
      rcases hg with ⟨n, rfl⟩
      obtain ⟨hint_s, hmod_s⟩ := hΛ_bound lam hlam (seq n) (hseq n)
      have hint_r : Integrable (fun ω ↦ Φ (rep n ω / lam)) P :=
        hint_s.congr ((hrep_ae n).mono fun ω hω ↦ by simp [hω])
      have heq_ae : ∫ ω, Φ (seq n ω / lam) ∂P = ∫ ω, Φ (rep n ω / lam) ∂P :=
        integral_congr_ae ((hrep_ae n).mono fun ω hω ↦ by simp [hω])
      have hsm_r₁ : @StronglyMeasurable Ω ℝ _ (seqSigma rep) (fun ω ↦ Φ (rep n ω / lam)) := by
        let _ : MeasurableSpace Ω := seqSigma rep
        exact (hΦ.continuous.comp (continuous_id.div_const lam)).stronglyMeasurable.comp_measurable
          (hrep_meas₁ n)
      have hint_r₁ : @Integrable ℝ _ _ Ω (seqSigma rep) (fun ω ↦ Φ (rep n ω / lam)) P₁ := by
        let _ : MeasurableSpace Ω := seqSigma rep
        refine (lintegral_ofReal_ne_top_iff_integrable hsm_r₁.aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ hΦ.nonneg _)).mp ?_
        have hfm₁ : Measurable (fun ω ↦ ENNReal.ofReal (Φ (rep n ω / lam))) :=
          ENNReal.measurable_ofReal.comp hsm_r₁.measurable
        rw [@lintegral_trim Ω (seqSigma rep) mΩ P hm₁ _ hfm₁,
          ← @ofReal_integral_eq_lintegral_ofReal Ω mΩ P _ hint_r
            (Eventually.of_forall fun _ ↦ hΦ.nonneg _)]
        exact ENNReal.ofReal_ne_top
      refine ⟨hint_r₁, ?_⟩
      have heq_trim : ∫ ω, Φ (rep n ω / lam) ∂P = ∫ ω, Φ (rep n ω / lam) ∂P₁ :=
        integral_trim hm₁ hsm_r₁
      rw [← heq_trim, ← heq_ae]
      exact hmod_s
  obtain ⟨φ, h₀, hφ_mono, hh₀_sm₁, hh₀_mem₁, hh₀_weak₁, hh₀_mod₁⟩ :=
    @exists_subseq_seqSigma Ω (seqSigma rep) P₁ hP₁_fin hm₁_cg Φ hΦ rep hando₁
  have hh₀_meas₁ : @Measurable Ω ℝ (seqSigma rep) _ h₀ := by
    let _ : MeasurableSpace Ω := seqSigma rep
    exact hh₀_sm₁.measurable
  have hh₀_sm : StronglyMeasurable h₀ :=
    StronglyMeasurable.mono (m' := seqSigma rep) (m := mΩ) hh₀_sm₁ hm₁
  have hh₀_mem : MemOrlicz (toYoungFunction Φ) h₀ P := by
    have hh₀_e₁ : @eLuxemburgNorm Ω ℝ (seqSigma rep) _ (toYoungFunction Φ) h₀ P₁ < ∞ :=
      (@memOrlicz_iff Ω ℝ (seqSigma rep) _ (toYoungFunction Φ) h₀ P₁).mp hh₀_mem₁ |>.2
    rw [memOrlicz_iff]
    refine ⟨hh₀_sm.aestronglyMeasurable, ?_⟩
    have he_eq : eLuxemburgNorm (toYoungFunction Φ) h₀ P =
        @eLuxemburgNorm Ω ℝ (seqSigma rep) _ (toYoungFunction Φ) h₀ P₁ := by
      simp only [eLuxemburgNorm_def]
      refine iInf_congr fun c ↦ iInf_congr fun _ ↦ ?_
      have hf_m₁ : @Measurable Ω ℝ≥0∞ (seqSigma rep) _
          (fun ω ↦ toYoungFunction Φ (‖h₀ ω‖₊ / c)) := by
        let _ : MeasurableSpace Ω := seqSigma rep
        exact hΦ.isYoungFunction.measurable.comp (hh₀_meas₁.nnNorm.div_const c)
      dsimp only [P₁]
      simp_rw [lintegral_trim hm₁ hf_m₁]
    rw [he_eq]
    exact hh₀_e₁
  refine ⟨φ, h₀, hφ_mono, hh₀_mem, fun η hη ↦ ?_⟩
  obtain ⟨k, hk_pos, hk_int⟩ := exists_integrable_mul_of_memOrlicz hΦ.nComplement hη
  let η' : Ω → ℝ := fun ω ↦ k * hη.aestronglyMeasurable.mk η ω
  have hη'_meas : Measurable η' :=
    measurable_const.mul hη.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hη'_ae : η' =ᵐ[P] fun ω ↦ k * η ω :=
    hη.aestronglyMeasurable.ae_eq_mk.mono fun ω hω ↦ by simp [η', hω]
  have hpsi_int : Integrable (fun ω ↦ nComplement Φ (η' ω)) P :=
    hk_int.congr (hη'_ae.symm.mono fun ω hω ↦ by simp [hω])
  suffices hscaled : Tendsto (fun n ↦ ∫ ω, seq (φ n) ω * η' ω ∂P) atTop
      (𝓝 (∫ ω, h₀ ω * η' ω ∂P)) by
    have h1 : (fun n ↦ ∫ ω, seq (φ n) ω * η' ω ∂P) =
        fun n ↦ k * ∫ ω, seq (φ n) ω * η ω ∂P := by
      ext n
      have hae : (fun ω ↦ seq (φ n) ω * η' ω) =ᵐ[P] fun ω ↦ k * (seq (φ n) ω * η ω) :=
        hη'_ae.mono fun ω hω ↦ by simp [hω]; ring
      rw [integral_congr_ae hae, integral_const_mul]
    have h2 : ∫ ω, h₀ ω * η' ω ∂P = k * ∫ ω, h₀ ω * η ω ∂P := by
      have hae : (fun ω ↦ h₀ ω * η' ω) =ᵐ[P] fun ω ↦ k * (h₀ ω * η ω) :=
        hη'_ae.mono fun ω hω ↦ by simp [hω]; ring
      rw [integral_congr_ae hae, integral_const_mul]
    rw [h1, h2] at hscaled
    simpa [hk_pos.ne'] using hscaled.const_mul k⁻¹
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Λ, hΛ_pos, hΛ_bound⟩ := hando.2 (ε / 8) (by positivity)
  let lam : ℝ := max Λ 1
  have hlam_pos : 0 < lam := by positivity
  have hlam_seq : ∀ n, Integrable (fun ω ↦ Φ (seq (φ n) ω / lam)) P ∧
      lam * ∫ ω, Φ (seq (φ n) ω / lam) ∂P ≤ ε / 8 :=
    fun n ↦ hΛ_bound lam (le_max_left _ _) _ (hseq (φ n))
  have hlam_rep₁ : ∀ n, @Integrable ℝ _ _ Ω (seqSigma rep) (fun ω ↦ Φ (rep (φ n) ω / lam)) P₁ ∧
      lam * ∫ ω, Φ (rep (φ n) ω / lam) ∂P₁ ≤ ε / 8 := by
    intro n
    have hint_r : Integrable (fun ω ↦ Φ (rep (φ n) ω / lam)) P :=
      (hlam_seq n).1.congr ((hrep_ae (φ n)).mono fun ω hω ↦ by simp [hω])
    have heq_ae : ∫ ω, Φ (seq (φ n) ω / lam) ∂P = ∫ ω, Φ (rep (φ n) ω / lam) ∂P :=
      integral_congr_ae ((hrep_ae (φ n)).mono fun ω hω ↦ by simp [hω])
    have hsm_r₁ : @StronglyMeasurable Ω ℝ _ (seqSigma rep) (fun ω ↦ Φ (rep (φ n) ω / lam)) := by
      let _ : MeasurableSpace Ω := seqSigma rep
      exact (hΦ.continuous.comp (continuous_id.div_const lam)).stronglyMeasurable.comp_measurable
        (hrep_meas₁ (φ n))
    have hint_r₁ : @Integrable ℝ _ _ Ω (seqSigma rep) (fun ω ↦ Φ (rep (φ n) ω / lam)) P₁ := by
      let _ : MeasurableSpace Ω := seqSigma rep
      refine (lintegral_ofReal_ne_top_iff_integrable hsm_r₁.aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ hΦ.nonneg _)).mp ?_
      have hfm₁ : Measurable (fun ω ↦ ENNReal.ofReal (Φ (rep (φ n) ω / lam))) :=
        ENNReal.measurable_ofReal.comp hsm_r₁.measurable
      rw [@lintegral_trim Ω (seqSigma rep) mΩ P hm₁ _ hfm₁,
        ← @ofReal_integral_eq_lintegral_ofReal Ω mΩ P _ hint_r
          (Eventually.of_forall fun _ ↦ hΦ.nonneg _)]
      exact ENNReal.ofReal_ne_top
    refine ⟨hint_r₁, ?_⟩
    have heq_trim : ∫ ω, Φ (rep (φ n) ω / lam) ∂P = ∫ ω, Φ (rep (φ n) ω / lam) ∂P₁ :=
      integral_trim hm₁ hsm_r₁
    rw [← heq_trim, ← heq_ae]
    exact (hlam_seq n).2
  have hh₀_mod₁ := hh₀_mod₁ hlam_pos hlam_rep₁
  have hh₀_mod : Integrable (fun ω ↦ Φ (h₀ ω / lam)) P ∧
      lam * ∫ ω, Φ (h₀ ω / lam) ∂P ≤ ε / 8 := by
    have hsm_0₁ : @StronglyMeasurable Ω ℝ _ (seqSigma rep) (fun ω ↦ Φ (h₀ ω / lam)) := by
      let _ : MeasurableSpace Ω := seqSigma rep
      exact (hΦ.continuous.comp (continuous_id.div_const lam)).stronglyMeasurable.comp_measurable
        hh₀_meas₁
    have hsm_0 : StronglyMeasurable (fun ω ↦ Φ (h₀ ω / lam)) :=
      StronglyMeasurable.mono (m' := seqSigma rep) (m := mΩ) hsm_0₁ hm₁
    have hint_0 : Integrable (fun ω ↦ Φ (h₀ ω / lam)) P := by
      refine (lintegral_ofReal_ne_top_iff_integrable hsm_0.aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ hΦ.nonneg _)).mp ?_
      have hfm₁ : @Measurable Ω ℝ≥0∞ (seqSigma rep) _
          (fun ω ↦ ENNReal.ofReal (Φ (h₀ ω / lam))) := by
        let _ : MeasurableSpace Ω := seqSigma rep
        exact ENNReal.measurable_ofReal.comp hsm_0₁.measurable
      rw [← lintegral_trim hm₁ hfm₁,
        ← @ofReal_integral_eq_lintegral_ofReal Ω (seqSigma rep) P₁ _ hh₀_mod₁.1
          (Eventually.of_forall fun _ ↦ hΦ.nonneg _)]
      exact ENNReal.ofReal_ne_top
    refine ⟨hint_0, ?_⟩
    rw [integral_trim hm₁ hsm_0₁]
    exact hh₀_mod₁.2
  let tail : ℕ → Ω → ℝ := fun M ω ↦ nComplement Φ (if |η' ω| ≤ (M : ℝ) then 0 else η' ω)
  have htail_tend : Tendsto (fun M : ℕ ↦ ∫ ω, tail M ω ∂P) atTop (𝓝 0) := by
    have h0 : (∫ _ : Ω, (0 : ℝ) ∂P) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ nComplement Φ (η' ω))
      (fun M ↦ ?_) hpsi_int (fun M ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall fun ω ↦ ?_)
    · have hm : Measurable (fun ω ↦ if |η' ω| ≤ (M : ℝ) then (0 : ℝ) else η' ω) :=
        Measurable.ite (measurableSet_le hη'_meas.norm measurable_const) measurable_const hη'_meas
      exact (hΦ.nComplement.continuous.measurable.comp hm).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hΦ.nComplement.nonneg _)]
      split_ifs
      · rw [hΦ.nComplement.map_zero]
        exact hΦ.nComplement.nonneg _
      · exact le_rfl
    · obtain ⟨M₀, hM₀⟩ := exists_nat_gt |η' ω|
      refine tendsto_atTop_of_eventually_const (i₀ := M₀) fun M hM ↦ ?_
      have hle : |η' ω| ≤ (M : ℝ) := hM₀.le.trans (Nat.cast_le.mpr hM)
      simp [tail, hle, hΦ.nComplement.map_zero]
  obtain ⟨M, hM_lt⟩ := eventually_atTop.mp
    ((htail_tend.const_mul lam).eventually
      (gt_mem_nhds (by simp only [mul_zero]; positivity : lam * 0 < ε / 8)))
  have hM_bound := hM_lt M le_rfl
  let ηM : Ω → ℝ := fun ω ↦ if |η' ω| ≤ (M : ℝ) then η' ω else 0
  have hηM_meas : Measurable ηM :=
    Measurable.ite (measurableSet_le hη'_meas.norm measurable_const) hη'_meas measurable_const
  have hηM_bdd : ∀ ω, ‖ηM ω‖ ≤ (M : ℝ) := by
    intro ω
    dsimp only [ηM]
    split_ifs with hle
    · simpa [Real.norm_eq_abs] using hle
    · simp
  have hηM_mem : MemOrlicz (toYoungFunction (nComplement Φ)) ηM P :=
    memOrlicz_of_bdd_support (hΦ := ⟨hΦ.nComplement⟩) hηM_meas.aestronglyMeasurable
      MeasurableSet.univ (measure_ne_top P univ) (Nat.cast_nonneg M) hηM_bdd
      (fun _ hx ↦ False.elim (hx (mem_univ _)))
  have hηM_int : Integrable ηM P := integrable_of_memOrlicz hΦ.nComplement hηM_mem
  let gM : Ω → ℝ := P[ηM | seqSigma rep]
  have hgM_sm₁ : @StronglyMeasurable Ω ℝ _ (seqSigma rep) gM :=
    @MeasureTheory.stronglyMeasurable_condExp Ω ℝ (seqSigma rep) mΩ P ηM _ _
  have hgM_bdd : ∀ᵐ ω ∂P₁, ‖gM ω‖ ≤ (M : ℝ) := by
    have hP₁_sig : @SigmaFinite Ω (seqSigma rep) P₁ :=
      @IsFiniteMeasure.toSigmaFinite Ω (seqSigma rep) P₁ hP₁_fin
    have hlo : (fun _ ↦ -(M : ℝ)) ≤ᵐ[P] gM := by
      have hle : (fun _ ↦ -(M : ℝ)) ≤ᵐ[P] ηM :=
        Eventually.of_forall fun ω ↦ neg_le_of_abs_le (by simpa [Real.norm_eq_abs] using hηM_bdd ω)
      have h1 := @MeasureTheory.condExp_mono Ω ℝ (seqSigma rep) mΩ P (fun _ ↦ -(M : ℝ)) ηM
        _ _ _ _ _ _ _ (integrable_const _) hηM_int hle
      rwa [@MeasureTheory.condExp_const Ω ℝ (seqSigma rep) mΩ P _ _ hm₁ (-(M : ℝ)) _] at h1
    have hhi : gM ≤ᵐ[P] fun _ ↦ (M : ℝ) := by
      have hle : ηM ≤ᵐ[P] fun _ ↦ (M : ℝ) :=
        Eventually.of_forall fun ω ↦ le_of_abs_le (by simpa [Real.norm_eq_abs] using hηM_bdd ω)
      have h1 := @MeasureTheory.condExp_mono Ω ℝ (seqSigma rep) mΩ P ηM (fun _ ↦ (M : ℝ))
        _ _ _ _ _ _ _ hηM_int (integrable_const _) hle
      rwa [@MeasureTheory.condExp_const Ω ℝ (seqSigma rep) mΩ P _ _ hm₁ (M : ℝ) _] at h1
    have hboth : ∀ᵐ ω ∂P, ‖gM ω‖ ≤ (M : ℝ) := by
      filter_upwards [hlo, hhi] with ω h1 h2
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨h1, h2⟩
    have hset_m₁ : @MeasurableSet Ω (seqSigma rep) {ω | ¬ ‖gM ω‖ ≤ (M : ℝ)} := by
      let _ : MeasurableSpace Ω := seqSigma rep
      exact (measurableSet_le hgM_sm₁.measurable.norm measurable_const).compl
    rw [ae_iff] at hboth ⊢
    change P₁ {ω | ¬ ‖gM ω‖ ≤ (M : ℝ)} = 0
    rw [trim_measurableSet_eq hm₁ hset_m₁]
    exact hboth
  have hgM_mem₁ : @MemOrlicz Ω ℝ (seqSigma rep) _ (toYoungFunction (nComplement Φ)) gM P₁ := by
    let _ : MeasurableSpace Ω := seqSigma rep
    have hlp : MemLp gM ⊤ P₁ :=
      memLp_top_of_bound hgM_sm₁.aestronglyMeasurable (M : ℝ) hgM_bdd
    exact (memSmallOrlicz_of_memLp_top hΦ.nComplement hlp).memOrlicz hΦ.nComplement
  have hgM_tend := hh₀_weak₁ gM hgM_mem₁
  rw [Metric.tendsto_atTop] at hgM_tend
  obtain ⟨N, hN⟩ := hgM_tend (ε / 4) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have htail_fun : (fun ω ↦ η' ω - ηM ω) =
      fun ω ↦ if |η' ω| ≤ (M : ℝ) then 0 else η' ω := by
    ext ω; dsimp only [ηM]; split_ifs <;> ring
  have hint_tail : Integrable (tail M) P := by
    refine hpsi_int.mono'
      ((hΦ.nComplement.continuous.measurable.comp
        (Measurable.ite (measurableSet_le hη'_meas.norm measurable_const) measurable_const
          hη'_meas)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hΦ.nComplement.nonneg _)]
    split_ifs
    · rw [hΦ.nComplement.map_zero]; exact hΦ.nComplement.nonneg _
    · exact le_rfl
  have htail_mem : MemOrlicz (toYoungFunction (nComplement Φ)) (fun ω ↦ η' ω - ηM ω) P := by
    refine memOrlicz_of_integrable_mul hΦ.nComplement
      (hη'_meas.sub hηM_meas).aestronglyMeasurable zero_lt_one ?_
    refine hint_tail.congr (Eventually.of_forall fun ω ↦ ?_)
    change nComplement Φ (if |η' ω| ≤ (M : ℝ) then 0 else η' ω) =
      nComplement Φ (1 * (η' ω - ηM ω))
    rw [one_mul, congr_fun htail_fun ω]
  have htail_err : ∀ g : Ω → ℝ, MemOrlicz (toYoungFunction Φ) g P →
      Integrable (fun ω ↦ Φ (g ω / lam)) P → lam * ∫ ω, Φ (g ω / lam) ∂P ≤ ε / 8 →
      |∫ ω, g ω * η' ω ∂P - ∫ ω, g ω * ηM ω ∂P| ≤ ε / 4 := by
    intro g hg hint_g hmod_g
    have hint_prod1 := (integrable_mul_of_memOrlicz_nComplement hΦ hg
      (hηM_mem.add hΦ.nComplement.isYoungFunction htail_mem)).1
    have hint_prod2 := (integrable_mul_of_memOrlicz_nComplement hΦ hg hηM_mem).1
    have hint_prod3 := (integrable_mul_of_memOrlicz_nComplement hΦ hg htail_mem).1
    have hsub_eq : ∫ ω, g ω * η' ω ∂P - ∫ ω, g ω * ηM ω ∂P =
        ∫ ω, g ω * (η' ω - ηM ω) ∂P := by
      rw [← integral_sub]
      · congr 1 with ω; ring
      · have heq : (fun ω ↦ g ω * η' ω) = fun ω ↦ g ω * (ηM ω + (η' ω - ηM ω)) := by
          ext ω; ring
        rw [heq]; exact hint_prod1
      · exact hint_prod2
    rw [hsub_eq]
    have hpt_young : ∀ ω, |g ω * (η' ω - ηM ω)| ≤ lam * Φ (g ω / lam) + lam * tail M ω := by
      intro ω
      have hy :=
        abs_mul_le_add_nComplement hΦ (g ω / lam) (if |η' ω| ≤ (M : ℝ) then 0 else η' ω)
      have hmul : |g ω * (η' ω - ηM ω)| = lam * |(g ω / lam) * (η' ω - ηM ω)| := by
        rw [abs_mul, abs_mul, abs_div, abs_of_pos hlam_pos]
        field_simp [hlam_pos.ne']
      rw [hmul, congr_fun htail_fun ω]
      change lam * |(g ω / lam) * (if |η' ω| ≤ (M : ℝ) then 0 else η' ω)| ≤
        lam * Φ (g ω / lam) + lam * nComplement Φ (if |η' ω| ≤ (M : ℝ) then 0 else η' ω)
      calc lam * |(g ω / lam) * (if |η' ω| ≤ (M : ℝ) then 0 else η' ω)|
          ≤ lam * (Φ (g ω / lam) + nComplement Φ (if |η' ω| ≤ (M : ℝ) then 0 else η' ω)) :=
            mul_le_mul_of_nonneg_left hy hlam_pos.le
        _ = lam * Φ (g ω / lam) +
              lam * nComplement Φ (if |η' ω| ≤ (M : ℝ) then 0 else η' ω) := by ring
    calc |∫ ω, g ω * (η' ω - ηM ω) ∂P|
        ≤ ∫ ω, |g ω * (η' ω - ηM ω)| ∂P := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := P) (fun ω ↦ g ω * (η' ω - ηM ω))
      _ ≤ ∫ ω, (lam * Φ (g ω / lam) + lam * tail M ω) ∂P :=
          integral_mono hint_prod3.abs ((hint_g.const_mul lam).add (hint_tail.const_mul lam))
            hpt_young
      _ = lam * ∫ ω, Φ (g ω / lam) ∂P + lam * ∫ ω, tail M ω ∂P := by
          rw [integral_add (hint_g.const_mul lam) (hint_tail.const_mul lam),
            integral_const_mul, integral_const_mul]
      _ ≤ ε / 8 + ε / 8 := by linarith
      _ = ε / 4 := by ring
  have hcond_eq : ∀ {g : Ω → ℝ}, @StronglyMeasurable Ω ℝ _ (seqSigma rep) g →
      MemOrlicz (toYoungFunction Φ) g P →
      ∫ ω, g ω * ηM ω ∂P = ∫ ω, g ω * gM ω ∂P₁ := by
    intro g hg_sm₁ hg_mem
    have hg_prod_int : Integrable (g * ηM) P :=
      (integrable_mul_of_memOrlicz_nComplement hΦ hg_mem hηM_mem).1
    have hpull := @MeasureTheory.condExp_mul_of_stronglyMeasurable_left Ω (seqSigma rep) mΩ P g ηM
      hg_sm₁ hg_prod_int hηM_int
    have hP₁_sig : @SigmaFinite Ω (seqSigma rep) P₁ :=
      @IsFiniteMeasure.toSigmaFinite Ω (seqSigma rep) P₁ hP₁_fin
    have hint_ce := @MeasureTheory.integral_condExp Ω ℝ (seqSigma rep) mΩ P (g * ηM) _ _ _
      hm₁ hP₁_sig
    have hmul_sm₁ : @StronglyMeasurable Ω ℝ _ (seqSigma rep) (fun ω ↦ g ω * gM ω) :=
      StronglyMeasurable.mul (mα := seqSigma rep) hg_sm₁ hgM_sm₁
    calc ∫ ω, g ω * ηM ω ∂P
        = ∫ ω, P[g * ηM | seqSigma rep] ω ∂P := hint_ce.symm
      _ = ∫ ω, g ω * gM ω ∂P := integral_congr_ae hpull
      _ = ∫ ω, g ω * gM ω ∂P₁ := integral_trim hm₁ hmul_sm₁
  have hp1_eq : ∫ ω, seq (φ n) ω * ηM ω ∂P = ∫ ω, rep (φ n) ω * gM ω ∂P₁ := by
    have hae : (fun ω ↦ seq (φ n) ω * ηM ω) =ᵐ[P] fun ω ↦ rep (φ n) ω * ηM ω :=
      (hrep_ae (φ n)).mono fun ω hω ↦ by simp [hω]
    rw [integral_congr_ae hae]
    exact hcond_eq (hrep_sm₁ (φ n)) ((hando.1 _ (hseq (φ n))).congr_ae (hrep_ae (φ n)))
  have hp0_eq : ∫ ω, h₀ ω * ηM ω ∂P = ∫ ω, h₀ ω * gM ω ∂P₁ :=
    hcond_eq hh₀_sm₁ hh₀_mem
  have hmid := hN n hn
  rw [Real.dist_eq, ← hp1_eq, ← hp0_eq] at hmid
  have he1 := htail_err (seq (φ n)) (hando.1 _ (hseq (φ n))) (hlam_seq n).1 (hlam_seq n).2
  have he0 := htail_err h₀ hh₀_mem hh₀_mod.1 hh₀_mod.2
  rw [Real.dist_eq]
  have htri1 := abs_sub_le (∫ ω, seq (φ n) ω * η' ω ∂P) (∫ ω, seq (φ n) ω * ηM ω ∂P)
    (∫ ω, h₀ ω * η' ω ∂P)
  have htri2 := abs_sub_le (∫ ω, seq (φ n) ω * ηM ω ∂P) (∫ ω, h₀ ω * ηM ω ∂P)
    (∫ ω, h₀ ω * η' ω ∂P)
  rw [abs_sub_comm (∫ ω, h₀ ω * ηM ω ∂P)] at htri2
  linarith

end AndoWeakStarCompactness

end Papers.arxiv_2109_10612

