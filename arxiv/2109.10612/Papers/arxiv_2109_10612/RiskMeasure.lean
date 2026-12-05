module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Law of Large Numbers for
   Risk Measures", arXiv:2109.10612, https://arxiv.org/abs/2109.10612. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_10612.OrliczYoung

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Scenario Sets, Coherent Risk Measures, and Norm Continuity on Orlicz Spaces

This module formalizes the risk-measure framework of Section 1 (`lines 213–220`) and the initial
results of Section 2 (`lines 232–247`) of Freddy Delbaen's *Law of Large Numbers for Risk Measures*
(`arXiv:2109.10612`):

1. Continuous embeddings $L^\infty \subset M^\Phi \subset L^\Phi \subset L^1$ on finite
   probability spaces (`memSmallOrlicz_of_memLp_top`, `integrable_of_memOrlicz`) and the
   Orlicz–Hölder product bound $|\mathbb{E}[\xi\eta]| \le 2\|\xi\|_\Phi\|\eta\|_\Psi$
   (`integrable_mul_of_memOrlicz_nComplement`).
2. Convex, $L^1$-closed scenario sets $\mathcal{S} \subset L^1(\Omega, \mathbb{P})$ of probability
   densities (`ScenarioSet`) and the coherent risk functional
   $\rho(\xi) = \sup \{ \mathbb{E}[\xi h] \mid h \in \mathcal{S} \}$ (`ScenarioSet.risk`).
3. Boundedness of any scenario set $\mathcal{S} \subset L^\Phi$ in the Luxemburg norm
   `luxemburgNorm Φ` (`ScenarioSet.bddAbove_luxemburgNorm_of_inOrlicz`) and well-definedness of
   $\rho$ on $L^\Psi$ (`ScenarioSet.abs_risk_le`).
4. **Lemma 1 (`lines 240–246`)**: Lipschitz continuity of $\rho$ with respect to the Luxemburg
   norm $\|\cdot\|_\Psi$ on $L^\Psi$:
   $|\rho(\eta) - \rho(\eta')| \le 2 (\sup_{h \in \mathcal{S}} \|h\|_\Phi) \|\eta - \eta'\|_\Psi$,
   plus the $L^1$ bound when $\mathcal{S} \subset L^\infty$ (`ScenarioSet.abs_risk_sub_le_L1`).

## Main declarations

* `Papers.arxiv_2109_10612.memSmallOrlicz_of_memLp_top`
* `Papers.arxiv_2109_10612.integrable_of_memOrlicz`
* `Papers.arxiv_2109_10612.integrable_mul_of_memOrlicz_nComplement`
* `Papers.arxiv_2109_10612.ScenarioSet`
* `Papers.arxiv_2109_10612.ScenarioSet.InOrlicz`
* `Papers.arxiv_2109_10612.ScenarioSet.bddAbove_luxemburgNorm_of_inOrlicz`
* `Papers.arxiv_2109_10612.ScenarioSet.orliczSupNorm`
* `Papers.arxiv_2109_10612.ScenarioSet.risk`
* `Papers.arxiv_2109_10612.ScenarioSet.abs_risk_le`
* `Papers.arxiv_2109_10612.ScenarioSet.abs_risk_sub_le`
* `Papers.arxiv_2109_10612.ScenarioSet.tendsto_risk_of_tendsto_luxemburgNorm`
* `Papers.arxiv_2109_10612.ScenarioSet.abs_risk_sub_le_L1`

## Source correspondence

* `main.tex`, Section 1 (`lines 213–220`) and Section 2
  (`lines 232–247`, including Lemma 1).

## Formalization notes

None.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2109_10612

section OrliczEmbeddings

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Delbaen Section 2 (`line 233`)**: On a finite measure space, every bounded measurable
function (`MemLp ξ ⊤ P`) belongs to the small Orlicz space $M^\Phi$. -/
theorem memSmallOrlicz_of_memLp_top {P : Measure Ω} [IsFiniteMeasure P] {Φ : ℝ → ℝ}
    (hΦ : IsNFunction Φ) {ξ : Ω → ℝ} (hξ : MemLp ξ ⊤ P) : MemSmallOrlicz Φ ξ P := by
  rw [memSmallOrlicz_iff]
  refine ⟨hξ.aestronglyMeasurable, fun k hk ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (fun ω ↦ Φ (k * ξ ω)) P :=
    (hΦ.continuous.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
      hξ.aestronglyMeasurable
  let M : ℝ := (eLpNormEssSup ξ P).toReal
  have hbound : ∀ᵐ ω ∂P, ‖Φ (k * ξ ω)‖ ≤ Φ (k * M) := by
    filter_upwards [ae_le_eLpNormEssSup (f := ξ) (μ := P)] with ω hω
    have hfin : eLpNormEssSup ξ P ≠ ∞ := by
      rw [← eLpNorm_exponent_top hξ.aestronglyMeasurable]
      exact (MemLp.eLpNorm_lt_top hξ).ne
    have hleM : |ξ ω| ≤ M := by
      have h1 : ENNReal.ofReal |ξ ω| ≤ eLpNormEssSup ξ P := by
        simpa [Real.eNorm_eq_ofReal_abs] using hω
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h1
    rw [Real.norm_of_nonneg (hΦ.nonneg _), ← hΦ.abs (k * ξ ω), abs_mul, abs_of_pos hk]
    exact hΦ.strictMonoOn_Ici.monotoneOn (mul_nonneg hk.le (abs_nonneg _))
      (mul_nonneg hk.le ENNReal.toReal_nonneg) (mul_le_mul_of_nonneg_left hleM hk.le)
  exact (integrable_const (Φ (k * M))).mono' hmeas hbound

/-- **Delbaen Section 2 (`line 233`)**: On a finite measure space, every function in $L^\Phi$ is
integrable ($L^\Phi \subset L^1$). -/
theorem integrable_of_memOrlicz {P : Measure Ω} [IsFiniteMeasure P] {Φ : ℝ → ℝ}
    (hΦ : IsNFunction Φ) {ξ : Ω → ℝ} (hξ : MemOrlicz (toYoungFunction Φ) ξ P) :
    Integrable ξ P := by
  have hone_small : MemSmallOrlicz (nComplement Φ) (fun _ : Ω ↦ (1 : ℝ)) P :=
    memSmallOrlicz_of_memLp_top hΦ.nComplement (memLp_const (1 : ℝ))
  have hone_orlicz : MemOrlicz (toYoungFunction (nComplement Φ)) (fun _ : Ω ↦ (1 : ℝ)) P :=
    hone_small.memOrlicz hΦ.nComplement
  have hholder := lintegral_enorm_mul_le_two_mul_eLuxemburgNorm hΦ.isYoungFunction
    hξ.aestronglyMeasurable hone_orlicz.aestronglyMeasurable
  rw [← toYoungFunction_nComplement hΦ] at hholder
  refine ⟨hξ.aestronglyMeasurable, (hasFiniteIntegral_iff_eNorm).mpr ?_⟩
  have h1 : (∫⁻ ω, ‖ξ ω‖ₑ ∂P) = ∫⁻ ω, ‖ξ ω‖ₑ * ‖(1 : ℝ)‖ₑ ∂P := by simp
  rw [h1]
  exact lt_of_le_of_lt hholder
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hξ.eLuxemburgNorm_lt_top)
      hone_orlicz.eLuxemburgNorm_lt_top)

/-- **Delbaen Section 1 (`line 231`)**: Orlicz–Hölder product integrability and expectation bound
$|\mathbb{E}[\xi \eta]| \le 2 \|\xi\|_\Phi \|\eta\|_\Psi$. -/
theorem integrable_mul_of_memOrlicz_nComplement {P : Measure Ω} {Φ : ℝ → ℝ}
    (hΦ : IsNFunction Φ) {ξ η : Ω → ℝ}
    (hξ : MemOrlicz (toYoungFunction Φ) ξ P)
    (hη : MemOrlicz (toYoungFunction (nComplement Φ)) η P) :
    Integrable (fun ω ↦ ξ ω * η ω) P ∧
      |∫ ω, ξ ω * η ω ∂P| ≤ 2 * luxemburgNorm Φ ξ P * luxemburgNorm (nComplement Φ) η P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ξ ω * η ω) P :=
    hξ.aestronglyMeasurable.mul hη.aestronglyMeasurable
  have hholder := lintegral_enorm_mul_le_two_mul_eLuxemburgNorm hΦ.isYoungFunction
    hξ.aestronglyMeasurable hη.aestronglyMeasurable
  rw [← toYoungFunction_nComplement hΦ] at hholder
  have hint : Integrable (fun ω ↦ ξ ω * η ω) P := by
    refine ⟨hmeas, (hasFiniteIntegral_iff_eNorm).mpr ?_⟩
    have hnorm : (fun ω ↦ ‖ξ ω * η ω‖ₑ) = fun ω ↦ ‖ξ ω‖ₑ * ‖η ω‖ₑ := by
      ext ω; simp
    rw [hnorm]
    exact lt_of_le_of_lt hholder
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hξ.eLuxemburgNorm_lt_top)
        hη.eLuxemburgNorm_lt_top)
  refine ⟨hint, ?_⟩
  have habs : |∫ ω, ξ ω * η ω ∂P| ≤ ∫ ω, ‖ξ ω‖ * ‖η ω‖ ∂P := by
    calc |∫ ω, ξ ω * η ω ∂P|
        ≤ ∫ ω, ‖ξ ω * η ω‖ ∂P := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (f := fun ω ↦ ξ ω * η ω)
      _ = ∫ ω, ‖ξ ω‖ * ‖η ω‖ ∂P := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          simp [Real.norm_eq_abs]
  exact habs.trans (integral_norm_mul_le_two_mul_luxemburgNorm hΦ hξ hη)

end OrliczEmbeddings

section ScenarioSetCore

/-- **Delbaen Section 1 (`line 216`)**: A nonempty convex $L^1$-closed set $\mathcal{S}$ of
probability densities on $(\Omega, \mathcal{F}, \mathbb{P})$. -/
structure ScenarioSet (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) where
  /-- The underlying set of probability density functions in `L¹(Ω, P)`. -/
  densities : Set (Ω → ℝ)
  nonempty : densities.Nonempty
  convex : Convex ℝ densities
  mem_L1 : ∀ h ∈ densities, Integrable h P
  nonneg : ∀ h ∈ densities, 0 ≤ᵐ[P] h
  integral_one : ∀ h ∈ densities, ∫ ω, h ω ∂P = 1
  closed_L1 : ∀ h : Ω → ℝ, Integrable h P →
    (∀ ε : ℝ, 0 < ε → ∃ h₀ ∈ densities, ∫ ω, |h ω - h₀ ω| ∂P < ε) →
    h ∈ densities

namespace ScenarioSet

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : ScenarioSet Ω P)

/-- Invariance of `S.densities` under a.e.-equality for `AEStronglyMeasurable` functions. -/
theorem mem_of_ae_eq {h h' : Ω → ℝ} (hh : h ∈ S.densities)
    (hae : h =ᵐ[P] h') : h' ∈ S.densities := by
  refine S.closed_L1 h' ((S.mem_L1 h hh).congr hae) fun ε hε ↦ ⟨h, hh, ?_⟩
  have hzero : ∫ ω, |h' ω - h ω| ∂P = 0 :=
    integral_eq_zero_of_ae (hae.symm.mono fun ω hω ↦ by simp [hω])
  linarith

/-- Every `h ∈ S.densities` has $L^1$ norm equal to `1`. -/
theorem integral_abs_eq_one {h : Ω → ℝ} (hh : h ∈ S.densities) :
    ∫ ω, |h ω| ∂P = 1 := by
  have heq : (fun ω ↦ |h ω|) =ᵐ[P] h :=
    (S.nonneg h hh).mono fun _ hω ↦ abs_of_nonneg hω
  rw [integral_congr_ae heq, S.integral_one h hh]

/-- **Delbaen Section 1 (`line 218`)**: The coherent risk measure (premium principle)
$\rho(\xi) = \sup \{ \mathbb{E}[\xi h] \mid h \in \mathcal{S} \}$ associated with $\mathcal{S}$. -/
def risk (ξ : Ω → ℝ) : ℝ :=
  sSup ((fun h ↦ ∫ ω, ξ ω * h ω ∂P) '' S.densities)

/-- Definitional unfolding of `ScenarioSet.risk`. -/
theorem risk_def (ξ : Ω → ℝ) :
    S.risk ξ = sSup ((fun h ↦ ∫ ω, ξ ω * h ω ∂P) '' S.densities) := by
  rfl

/-- Hypothesis that the scenario set $\mathcal{S}$ is contained in $L^\Phi(\Omega, \mathbb{P})$. -/
def InOrlicz (Φ : ℝ → ℝ) : Prop :=
  ∀ h ∈ S.densities, MemOrlicz (toYoungFunction Φ) h P

/-- Equivalence characterization of `ScenarioSet.InOrlicz`. -/
@[simp, grind =]
theorem inOrlicz_iff {Φ : ℝ → ℝ} :
    S.InOrlicz Φ ↔ ∀ h ∈ S.densities, MemOrlicz (toYoungFunction Φ) h P :=
  Iff.rfl

/-- **Delbaen Section 2 (`line 233`)**: Every convex $L^1$-closed scenario set
$\mathcal{S} \subset L^\Phi$ is bounded in the Luxemburg norm $\|\cdot\|_\Phi$. -/
theorem bddAbove_luxemburgNorm_of_inOrlicz {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hS : S.InOrlicz Φ) :
    BddAbove (Set.range fun h : S.densities ↦ luxemburgNorm Φ h.1 P) := by
  by_contra hnot
  rw [not_bddAbove_iff] at hnot
  have hex : ∀ n : ℕ, ∃ h ∈ S.densities, (4 : ℝ) ^ (n + 1) < luxemburgNorm Φ h P := by
    intro n
    obtain ⟨_, ⟨h, rfl⟩, hlt⟩ := hnot ((4 : ℝ) ^ (n + 1))
    exact ⟨h.1, h.2, hlt⟩
  choose seq hseq_mem hseq_norm using hex
  obtain ⟨h₀, hh₀⟩ := S.nonempty
  let w : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1)
  let term : ℕ → Ω → ℝ := fun n ω ↦ w n * ((seq n ω + |seq n ω|) / 2)
  have hw_nonneg : ∀ n : ℕ, 0 ≤ w n := fun n ↦ pow_nonneg (by positivity) _
  have hpos_part_nn : ∀ (n : ℕ) (ω : Ω), 0 ≤ (seq n ω + |seq n ω|) / 2 := fun n ω ↦ by
    linarith [neg_abs_le (seq n ω)]
  have hterm_nn : ∀ (n : ℕ) (ω : Ω), 0 ≤ term n ω := fun n ω ↦
    mul_nonneg (hw_nonneg n) (hpos_part_nn n ω)
  have hterm_int : ∀ n : ℕ, Integrable (term n) P := fun n ↦
    (((S.mem_L1 (seq n) (hseq_mem n)).add
      (S.mem_L1 (seq n) (hseq_mem n)).abs).div_const 2).const_mul (w n)
  have hterm_ae_eq : ∀ n : ℕ, term n =ᵐ[P] fun ω ↦ w n * seq n ω := fun n ↦
    (S.nonneg (seq n) (hseq_mem n)).mono fun ω hω ↦ by
      dsimp [term]
      rw [abs_of_nonneg hω]
      ring
  have hterm_norm : ∀ n : ℕ, ∫ ω, ‖term n ω‖ ∂P = w n := by
    intro n
    have heq : (fun ω ↦ ‖term n ω‖) =ᵐ[P] fun ω ↦ w n * seq n ω :=
      (hterm_ae_eq n).mono fun ω hω ↦ by
        dsimp only
        rw [Real.norm_of_nonneg (hterm_nn n ω)]
        exact hω
    rw [integral_congr_ae heq, integral_const_mul, S.integral_one (seq n) (hseq_mem n), mul_one]
  have hsummable_norm : Summable (fun n : ℕ ↦ ∫ ω, ‖term n ω‖ ∂P) := by
    simp_rw [hterm_norm]
    have h1 : Summable (fun n : ℕ ↦ ((1 / 2 : ℝ)) ^ (n + 1)) :=
      (summable_geometric_two).comp_injective (add_left_injective 1)
    convert h1 using 1
    ext n; dsimp [w]; rw [one_div]
  have hgeom : HasSum w 1 := by
    have h1 : HasSum (fun n : ℕ ↦ ((1 / 2 : ℝ)) ^ n) 2 := by
      convert hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) using 1
      norm_num
    have h2 := (hasSum_nat_add_iff' 1).mpr h1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero] at h2
    convert h2 using 1
    · ext n; dsimp [w]; rw [one_div]
    · norm_num
  have hlint_sum : (∑' n : ℕ, ∫⁻ ω, ‖term n ω‖ₑ ∂P) ≠ ∞ := by
    have h1 : ∀ n : ℕ, ∫⁻ ω, ‖term n ω‖ₑ ∂P = ENNReal.ofReal (w n) := fun n ↦ by
      have heq : (fun ω ↦ ‖term n ω‖ₑ) = fun ω ↦ ENNReal.ofReal ‖term n ω‖ := by
        ext ω; rw [Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hterm_int n).norm
        (ae_of_all _ fun _ ↦ norm_nonneg _), hterm_norm n]
    simp_rw [h1]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw_nonneg hgeom.summable, hgeom.tsum_eq]
    exact ENNReal.ofReal_ne_top
  have hlint_lt : (∫⁻ ω, ∑' n : ℕ, ‖term n ω‖ₑ ∂P) < ∞ := by
    rw [lintegral_tsum (fun n ↦ (hterm_int n).1.eNorm)]
    exact lt_top_iff_ne_top.mpr hlint_sum
  have hae_summ : ∀ᵐ ω ∂P, Summable (fun n : ℕ ↦ term n ω) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun n ↦ (hterm_int n).1.eNorm) hlint_lt.ne] with
      ω hω
    have hcoe : (∑' n : ℕ, ENNReal.ofNNReal ⟨‖term n ω‖, norm_nonneg _⟩) ≠ ∞ := by
      have heq : (fun n ↦ ENNReal.ofNNReal ⟨‖term n ω‖, norm_nonneg _⟩) =
          fun n ↦ ‖term n ω‖ₑ := by
        ext n; rfl
      rw [heq]; exact hω.ne
    exact (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hcoe)).of_norm
  let h : Ω → ℝ := fun ω ↦ ∑' n : ℕ, term n ω
  have hh_int : Integrable h P := by
    refine ⟨(AEMeasurable.tsum fun n ↦ (hterm_int n).1.aemeasurable).aestronglyMeasurable,
      (hasFiniteIntegral_iff_eNorm).mpr ?_⟩
    have hae_le : ∀ᵐ ω ∂P, ‖h ω‖ₑ ≤ ∑' n : ℕ, ‖term n ω‖ₑ := by
      filter_upwards [hae_summ] with ω hsumm
      have hh_nn : 0 ≤ h ω := tsum_nonneg fun n ↦ hterm_nn n ω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hh_nn]
      have heq_rhs : (∑' n : ℕ, ‖term n ω‖ₑ) = ∑' n : ℕ, ENNReal.ofReal (term n ω) := by
        congr 1 with n
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hterm_nn n ω)]
      rw [heq_rhs, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hterm_nn n ω) hsumm]
    exact lt_of_le_of_lt (lintegral_mono_ae hae_le) hlint_lt
  have hsum_w_all : ∀ N : ℕ, (∑ n ∈ Finset.range (N + 1), w n) + w N = 1 := by
    intro N
    induction N with
    | zero => simp [w]; norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hw_step : w (k + 1) + w (k + 1) = w k := by simp [w]; ring
      linarith
  have hpart_int : ∀ N : ℕ, Integrable (fun ω ↦ ∑ n ∈ Finset.range (N + 1), term n ω) P := by
    intro N
    induction N with
    | zero => simpa using hterm_int 0
    | succ k ih =>
      have hsplit : (fun ω ↦ ∑ n ∈ Finset.range (k + 1 + 1), term n ω) =
          fun ω ↦ (∑ n ∈ Finset.range (k + 1), term n ω) + term (k + 1) ω := by
        ext ω; exact Finset.sum_range_succ _ _
      rw [hsplit]
      exact ih.add (hterm_int (k + 1))
  have hpart_val : ∀ N : ℕ, ∫ ω, (∑ n ∈ Finset.range (N + 1), term n ω) ∂P =
      ∑ n ∈ Finset.range (N + 1), w n := by
    intro N
    induction N with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      rw [integral_congr_ae (hterm_ae_eq 0), integral_const_mul,
        S.integral_one (seq 0) (hseq_mem 0), mul_one]
    | succ k ih =>
      have hsplit : (fun ω ↦ ∑ n ∈ Finset.range (k + 1 + 1), term n ω) =
          fun ω ↦ (∑ n ∈ Finset.range (k + 1), term n ω) + term (k + 1) ω := by
        ext ω; exact Finset.sum_range_succ _ _
      rw [hsplit, integral_add (hpart_int k) (hterm_int (k + 1)), ih,
        integral_congr_ae (hterm_ae_eq (k + 1)), integral_const_mul,
        S.integral_one (seq (k + 1)) (hseq_mem (k + 1)), mul_one]
      exact (Finset.sum_range_succ _ _).symm
  have hh_in : h ∈ S.densities := by
    refine S.closed_L1 h hh_int fun ε hε ↦ ?_
    have htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), w n) atTop (𝓝 1) :=
      (hgeom.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htend (ε / 4) (by linarith))
    have hsum_w := hsum_w_all N
    let sN : Ω → ℝ := fun ω ↦ (∑ n ∈ Finset.range (N + 1), w n * seq n ω) + w N * h₀ ω
    have hsN_mem : sN ∈ S.densities := by
      have hpart : (∑ n ∈ Finset.range (N + 1), w n • seq n) + w N • h₀ ∈ S.densities := by
        let f : Option (Fin (N + 1)) → Ω → ℝ := Option.rec h₀ (fun i ↦ seq i.1)
        let wt : Option (Fin (N + 1)) → ℝ := Option.rec (w N) (fun i ↦ w i.1)
        have hwt_nn : ∀ i ∈ (Finset.univ : Finset (Option (Fin (N + 1)))), 0 ≤ wt i := by
          intro i _; cases i with
          | none => exact hw_nonneg N
          | some j => exact hw_nonneg j.1
        have hwt_sum : ∑ i ∈ (Finset.univ : Finset (Option (Fin (N + 1)))), wt i = 1 := by
          simp only [wt, Fintype.sum_option, Fin.sum_univ_eq_sum_range]
          linarith
        have hf_mem : ∀ i ∈ (Finset.univ : Finset (Option (Fin (N + 1)))), f i ∈ S.densities := by
          intro i _; cases i with
          | none => exact hh₀
          | some j => exact hseq_mem j.1
        have hcomb := S.convex.sum_mem hwt_nn hwt_sum hf_mem
        simp only [f, wt, Fintype.sum_option] at hcomb
        rw [Fin.sum_univ_eq_sum_range (fun n ↦ w n • seq n) (N + 1), add_comm] at hcomb
        exact hcomb
      convert hpart using 1
      ext ω; simp [sN]
    refine ⟨sN, hsN_mem, ?_⟩
    let sN_pos : Ω → ℝ := fun ω ↦ (∑ n ∈ Finset.range (N + 1), term n ω) + w N * h₀ ω
    have hsN_ae : sN =ᵐ[P] sN_pos := by
      have hall : ∀ᵐ ω ∂P, ∀ n ∈ Finset.range (N + 1), term n ω = w n * seq n ω :=
        ae_ball_iff (Finset.countable_toSet _) |>.mpr fun n _ ↦ hterm_ae_eq n
      filter_upwards [hall] with ω hω
      dsimp only [sN, sN_pos]
      rw [Finset.sum_congr rfl fun n hn ↦ (hω n hn).symm]
    have hdiff_ae : (fun ω ↦ |h ω - sN ω|) =ᵐ[P] fun ω ↦ |h ω - sN_pos ω| :=
      hsN_ae.mono fun ω hω ↦ by dsimp only; rw [hω]
    rw [integral_congr_ae hdiff_ae]
    have hae_pt : ∀ᵐ ω ∂P, |h ω - sN_pos ω| ≤ (h ω - ∑ n ∈ Finset.range (N + 1), term n ω) +
        w N * |h₀ ω| := by
      filter_upwards [hae_summ] with ω hsumm
      have hsub : h ω - sN_pos ω = (h ω - ∑ n ∈ Finset.range (N + 1), term n ω) - w N * h₀ ω := by
        simp [sN_pos]; ring
      rw [hsub]
      have htail_nn : 0 ≤ h ω - ∑ n ∈ Finset.range (N + 1), term n ω :=
        sub_nonneg.mpr (hsumm.sum_le_tsum (Finset.range (N + 1)) fun n _ ↦ hterm_nn n ω)
      calc |(h ω - ∑ n ∈ Finset.range (N + 1), term n ω) - w N * h₀ ω|
          ≤ |h ω - ∑ n ∈ Finset.range (N + 1), term n ω| + |w N * h₀ ω| := abs_sub _ _
        _ = (h ω - ∑ n ∈ Finset.range (N + 1), term n ω) + w N * |h₀ ω| := by
            rw [abs_of_nonneg htail_nn, abs_mul, abs_of_nonneg (hw_nonneg N)]
    have hint_part := hpart_int N
    have hint_sN_pos : Integrable sN_pos P :=
      hint_part.add ((S.mem_L1 h₀ hh₀).const_mul (w N))
    have hint_rhs : Integrable (fun ω ↦
        (h ω - ∑ n ∈ Finset.range (N + 1), term n ω) + w N * |h₀ ω|) P :=
      (hh_int.sub hint_part).add ((S.mem_L1 h₀ hh₀).abs.const_mul (w N))
    have h_int_h : ∫ ω, h ω ∂P = 1 := by
      rw [integral_tsum (fun n ↦ (hterm_int n).1) hlint_sum]
      have h1 : (fun n : ℕ ↦ ∫ ω, term n ω ∂P) = w := by
        ext n
        rw [integral_congr_ae (hterm_ae_eq n), integral_const_mul,
          S.integral_one (seq n) (hseq_mem n), mul_one]
      rw [h1, hgeom.tsum_eq]
    have h_int_part := hpart_val N
    have hdistN := hN N le_rfl
    rw [Real.dist_eq, abs_sub_comm] at hdistN
    have hsum_le_one : ∑ n ∈ Finset.range (N + 1), w n ≤ 1 :=
      (hgeom.summable.sum_le_tsum (Finset.range (N + 1)) fun n _ ↦ hw_nonneg n).trans_eq
        hgeom.tsum_eq
    have hwN_lt : w N < ε / 4 := by
      have h1_sub : 1 - ∑ n ∈ Finset.range (N + 1), w n = w N := by linarith [hsum_w]
      rw [abs_of_nonneg (sub_nonneg.mpr hsum_le_one), h1_sub] at hdistN
      exact hdistN
    calc ∫ ω, |h ω - sN_pos ω| ∂P
        ≤ ∫ ω, ((h ω - ∑ n ∈ Finset.range (N + 1), term n ω) + w N * |h₀ ω|) ∂P :=
          integral_mono_ae (hh_int.sub hint_sN_pos).abs hint_rhs hae_pt
      _ = (1 - ∑ n ∈ Finset.range (N + 1), w n) + w N * 1 := by
          rw [integral_add (f := fun ω ↦ h ω - ∑ n ∈ Finset.range (N + 1), term n ω)
                (hh_int.sub hint_part) ((S.mem_L1 h₀ hh₀).abs.const_mul (w N)),
            integral_sub (f := h) hh_int hint_part, h_int_h, h_int_part, integral_const_mul,
            S.integral_abs_eq_one hh₀]
      _ = 2 * w N := by linarith [hsum_w]
      _ < ε := by linarith
  have hh_orlicz : MemOrlicz (toYoungFunction Φ) h P := hS h hh_in
  have hcontra : ∀ n : ℕ, (2 : ℝ) ^ (n + 1) ≤ luxemburgNorm Φ h P := by
    intro n
    have hae_le : ∀ᵐ ω ∂P, ‖(w n • seq n) ω‖₊ ≤ ‖h ω‖₊ := by
      filter_upwards [S.nonneg (seq n) (hseq_mem n), hterm_ae_eq n, hae_summ] with
        ω hω_nn hω_term hsumm
      have hle_h : w n * seq n ω ≤ h ω := by
        rw [← hω_term]
        exact hsumm.le_tsum n (fun m _ ↦ hterm_nn m ω)
      have hnn : 0 ≤ w n * seq n ω := mul_nonneg (hw_nonneg n) hω_nn
      exact NNReal.coe_le_coe.mp (by
        simpa [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg hnn,
          Real.norm_of_nonneg (hnn.trans hle_h), Real.norm_of_nonneg (hw_nonneg n),
          Real.norm_of_nonneg hω_nn] using hle_h)
    have henorm_le : eLuxemburgNorm (toYoungFunction Φ) (w n • seq n) P ≤
        eLuxemburgNorm (toYoungFunction Φ) h P :=
      eLuxemburgNorm_mono_ae hΦ.isYoungFunction.monotone hae_le
    have hnorm_le : luxemburgNorm Φ (w n • seq n) P ≤ luxemburgNorm Φ h P := by
      rw [luxemburgNorm_def, luxemburgNorm_def]
      exact ENNReal.toReal_mono hh_orlicz.eLuxemburgNorm_lt_top.ne henorm_le
    rw [luxemburgNorm_const_smul hΦ, Real.norm_of_nonneg (hw_nonneg n)] at hnorm_le
    have hpow_le : (2 : ℝ) ^ (n + 1) ≤ w n * luxemburgNorm Φ (seq n) P := by
      have h1 : (2 : ℝ) ^ (n + 1) = w n * (4 : ℝ) ^ (n + 1) := by
        simp only [w]
        calc (2 : ℝ) ^ (n + 1) = (2 : ℝ)⁻¹ ^ (n + 1) * ((2 : ℝ) * 2) ^ (n + 1) := by
              rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
          _ = (2 : ℝ)⁻¹ ^ (n + 1) * (4 : ℝ) ^ (n + 1) := by norm_num
      rw [h1]
      exact mul_le_mul_of_nonneg_left (hseq_norm n).le (hw_nonneg n)
    exact hpow_le.trans hnorm_le
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      (luxemburgNorm Φ h P + 1))
  linarith [hN (N + 1) (Nat.le_succ N), hcontra N]

/-- Supremum Orlicz norm $\sup_{h \in \mathcal{S}} \|h\|_\Phi$ of a scenario set. -/
def orliczSupNorm (Φ : ℝ → ℝ) : ℝ :=
  sSup (Set.range fun h : S.densities ↦ luxemburgNorm Φ h.1 P)

/-- Definitional unfolding of `ScenarioSet.orliczSupNorm`. -/
theorem orliczSupNorm_def (Φ : ℝ → ℝ) :
    S.orliczSupNorm Φ = sSup (Set.range fun h : S.densities ↦ luxemburgNorm Φ h.1 P) := by
  rfl

theorem orliczSupNorm_nonneg (Φ : ℝ → ℝ) : 0 ≤ S.orliczSupNorm Φ := by
  obtain ⟨h₀, hh₀⟩ := S.nonempty
  by_cases hbdd : BddAbove (Set.range fun h : S.densities ↦ luxemburgNorm Φ h.1 P)
  · exact (luxemburgNorm_nonneg Φ h₀ P).trans (le_csSup hbdd ⟨⟨h₀, hh₀⟩, rfl⟩)
  · rw [orliczSupNorm, Real.sSup_of_not_bddAbove hbdd]

theorem luxemburgNorm_le_orliczSupNorm {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hS : S.InOrlicz Φ)
    {h : Ω → ℝ} (hh : h ∈ S.densities) :
    luxemburgNorm Φ h P ≤ S.orliczSupNorm Φ :=
  le_csSup (S.bddAbove_luxemburgNorm_of_inOrlicz hΦ hS) ⟨⟨h, hh⟩, rfl⟩

/-- **Delbaen Section 2 (`line 237`)**: Every $\eta \in L^\Psi$ is paired integrably with every
$h \in \mathcal{S} \subset L^\Phi$, and $|\rho(\eta)| \le 2 \|\eta\|_\Psi \sup_{h \in \mathcal{S}}
\|h\|_\Phi$. -/
theorem abs_risk_le {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hS : S.InOrlicz Φ) {η : Ω → ℝ}
    (hη : MemOrlicz (toYoungFunction (nComplement Φ)) η P) :
    |S.risk η| ≤ 2 * luxemburgNorm (nComplement Φ) η P * S.orliczSupNorm Φ := by
  have hbound : ∀ h ∈ S.densities, |∫ ω, η ω * h ω ∂P| ≤
      2 * luxemburgNorm (nComplement Φ) η P * S.orliczSupNorm Φ := by
    intro h hh
    have hprod := (integrable_mul_of_memOrlicz_nComplement hΦ (hS h hh) hη).2
    have hcomm : (∫ ω, η ω * h ω ∂P) = ∫ ω, h ω * η ω ∂P := by congr 1 with ω; ring
    rw [hcomm]
    calc |∫ ω, h ω * η ω ∂P|
        ≤ 2 * luxemburgNorm Φ h P * luxemburgNorm (nComplement Φ) η P := hprod
      _ = 2 * luxemburgNorm (nComplement Φ) η P * luxemburgNorm Φ h P := by ring
      _ ≤ 2 * luxemburgNorm (nComplement Φ) η P * S.orliczSupNorm Φ :=
          mul_le_mul_of_nonneg_left (S.luxemburgNorm_le_orliczSupNorm hΦ hS hh)
            (mul_nonneg zero_le_two (luxemburgNorm_nonneg _ _ _))
  set B := 2 * luxemburgNorm (nComplement Φ) η P * S.orliczSupNorm Φ
  have hne : ((fun h ↦ ∫ ω, η ω * h ω ∂P) '' S.densities).Nonempty :=
    let ⟨h₀, hh₀⟩ := S.nonempty; ⟨_, h₀, hh₀, rfl⟩
  have hbdd : BddAbove ((fun h ↦ ∫ ω, η ω * h ω ∂P) '' S.densities) :=
    ⟨B, fun _ ⟨h, hh, hy⟩ ↦ hy ▸ (le_abs_self _).trans (hbound h hh)⟩
  rw [abs_le]
  refine ⟨?_, csSup_le hne fun _ ⟨h, hh, hy⟩ ↦ hy ▸ (le_abs_self _).trans (hbound h hh)⟩
  obtain ⟨h₀, hh₀⟩ := S.nonempty
  exact (abs_le.mp (hbound h₀ hh₀)).1.trans (le_csSup hbdd ⟨h₀, hh₀, rfl⟩)

/-- **Delbaen Section 2, Lemma 1 (`lines 240–246`)**: Quantitative Lipschitz continuity of $\rho$
on $L^\Psi$: $|\rho(\eta) - \rho(\eta')| \le 2 (\sup_{h \in \mathcal{S}} \|h\|_\Phi)
\|\eta - \eta'\|_\Psi$. -/
theorem abs_risk_sub_le {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hS : S.InOrlicz Φ)
    {η η' : Ω → ℝ}
    (hη : MemOrlicz (toYoungFunction (nComplement Φ)) η P)
    (hη' : MemOrlicz (toYoungFunction (nComplement Φ)) η' P) :
    |S.risk η - S.risk η'| ≤ 2 * S.orliczSupNorm Φ * luxemburgNorm (nComplement Φ) (η - η') P := by
  have hone_sided : ∀ u v : Ω → ℝ,
      MemOrlicz (toYoungFunction (nComplement Φ)) u P →
      MemOrlicz (toYoungFunction (nComplement Φ)) v P →
      S.risk u ≤ S.risk v + 2 * S.orliczSupNorm Φ * luxemburgNorm (nComplement Φ) (u - v) P := by
    intro u v hu hv
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hne : ((fun h ↦ ∫ ω, u ω * h ω ∂P) '' S.densities).Nonempty :=
      let ⟨h₀, hh₀⟩ := S.nonempty; ⟨_, h₀, hh₀, rfl⟩
    obtain ⟨_, ⟨h, hh, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (S.risk u) hε)
    have hbdd_v : BddAbove ((fun h ↦ ∫ ω, v ω * h ω ∂P) '' S.densities) := by
      let Bv := 2 * luxemburgNorm (nComplement Φ) v P * S.orliczSupNorm Φ
      refine ⟨Bv, ?_⟩
      rintro _ ⟨g, hg, rfl⟩
      have hprod := (integrable_mul_of_memOrlicz_nComplement hΦ (hS g hg) hv).2
      have hcomm : (∫ ω, v ω * g ω ∂P) = ∫ ω, g ω * v ω ∂P := by congr 1 with ω; ring
      dsimp only
      rw [hcomm]
      calc ∫ ω, g ω * v ω ∂P
          ≤ |∫ ω, g ω * v ω ∂P| := le_abs_self _
        _ ≤ 2 * luxemburgNorm Φ g P * luxemburgNorm (nComplement Φ) v P := hprod
        _ = 2 * luxemburgNorm (nComplement Φ) v P * luxemburgNorm Φ g P := by ring
        _ ≤ Bv := mul_le_mul_of_nonneg_left (S.luxemburgNorm_le_orliczSupNorm hΦ hS hg)
              (mul_nonneg zero_le_two (luxemburgNorm_nonneg _ _ _))
    have hint_vh : Integrable (fun ω ↦ v ω * h ω) P := by
      have h1 := (integrable_mul_of_memOrlicz_nComplement hΦ (hS h hh) hv).1
      simpa [mul_comm] using h1
    have huv : MemOrlicz (toYoungFunction (nComplement Φ)) (u - v) P :=
      hu.sub (toYoungFunction_nComplement hΦ ▸ hΦ.nComplement.isYoungFunction) hv
    have hint_diff : Integrable (fun ω ↦ (u - v) ω * h ω) P := by
      have h1 := (integrable_mul_of_memOrlicz_nComplement hΦ (hS h hh) huv).1
      simpa [mul_comm] using h1
    have hsplit : ∫ ω, u ω * h ω ∂P = (∫ ω, v ω * h ω ∂P) + ∫ ω, (u - v) ω * h ω ∂P := by
      rw [← integral_add hint_vh hint_diff]
      congr 1 with ω; simp [sub_mul]
    have hdiff_le : ∫ ω, (u - v) ω * h ω ∂P ≤
        2 * S.orliczSupNorm Φ * luxemburgNorm (nComplement Φ) (u - v) P := by
      have hprod := (integrable_mul_of_memOrlicz_nComplement hΦ (hS h hh) huv).2
      have hcomm : (∫ ω, (u - v) ω * h ω ∂P) = ∫ ω, h ω * (u - v) ω ∂P := by
        congr 1 with ω; ring
      rw [hcomm]
      calc ∫ ω, h ω * (u - v) ω ∂P
          ≤ |∫ ω, h ω * (u - v) ω ∂P| := le_abs_self _
        _ ≤ 2 * luxemburgNorm Φ h P * luxemburgNorm (nComplement Φ) (u - v) P := hprod
        _ ≤ 2 * S.orliczSupNorm Φ * luxemburgNorm (nComplement Φ) (u - v) P :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (S.luxemburgNorm_le_orliczSupNorm hΦ hS hh) zero_le_two)
              (luxemburgNorm_nonneg _ _ _)
    have hv_le : ∫ ω, v ω * h ω ∂P ≤ S.risk v := le_csSup hbdd_v ⟨h, hh, rfl⟩
    linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h2 := hone_sided η' η hη' hη
    have hneg : luxemburgNorm (nComplement Φ) (η' - η) P =
        luxemburgNorm (nComplement Φ) (η - η') P := by
      have heq : η' - η = (-1 : ℝ) • (η - η') := by ext ω; simp
      rw [heq, luxemburgNorm_const_smul hΦ.nComplement]
      simp
    rw [hneg] at h2
    linarith
  · linarith [hone_sided η η' hη hη']

/-- **Delbaen Section 2, Lemma 1 (`line 240`)**: Convergence $\eta_n \to \eta$ in $\|\cdot\|_\Psi$
implies $\rho(\eta_n) \to \rho(\eta)$. -/
theorem tendsto_risk_of_tendsto_luxemburgNorm {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hS : S.InOrlicz Φ) {η : Ω → ℝ} {ηs : ℕ → Ω → ℝ}
    (hη : MemOrlicz (toYoungFunction (nComplement Φ)) η P)
    (hηs : ∀ᶠ n in atTop, MemOrlicz (toYoungFunction (nComplement Φ)) (ηs n) P)
    (htend : Tendsto (fun n ↦ luxemburgNorm (nComplement Φ) (ηs n - η) P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ S.risk (ηs n)) atTop (𝓝 (S.risk η)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero'
    (g := fun n ↦ 2 * S.orliczSupNorm Φ * luxemburgNorm (nComplement Φ) (ηs n - η) P)
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ ?_
  · filter_upwards [hηs] with n hn
    rw [Real.dist_eq]
    exact S.abs_risk_sub_le hΦ hS hn hη
  · simpa using htend.const_mul (2 * S.orliczSupNorm Φ)

/-- **Delbaen Section 2, Remark 2 (`lines 272–273`)**: $L^1$ Lipschitz continuity of $\rho$ when
$\mathcal{S} \subset L^\infty(\Omega, \mathbb{P})$ has uniform essential supremum bound `M`. -/
theorem abs_risk_sub_le_L1 {M : ℝ}
    (hS_bdd : ∀ h ∈ S.densities, ∀ᵐ ω ∂P, |h ω| ≤ M)
    {η η' : Ω → ℝ} (hη : Integrable η P) (hη' : Integrable η' P) :
    |S.risk η - S.risk η'| ≤ M * ∫ ω, |η ω - η' ω| ∂P := by
  have hM_nonneg : 0 ≤ M := by
    by_contra! hM_neg
    obtain ⟨h₀, hh₀⟩ := S.nonempty
    have hae_false : ∀ᵐ ω ∂P, False := by
      filter_upwards [hS_bdd h₀ hh₀] with ω hω
      linarith [abs_nonneg (h₀ ω)]
    have hP0 : P = 0 := Measure.measure_univ_eq_zero.mp (by simpa using ae_iff.mp hae_false)
    have h1 := S.integral_one h₀ hh₀
    rw [hP0, integral_zero_measure] at h1
    linarith
  have hone : ∀ u v : Ω → ℝ, Integrable u P → Integrable v P →
      S.risk u ≤ S.risk v + M * ∫ ω, |u ω - v ω| ∂P := by
    intro u v hu hv
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hne : ((fun h ↦ ∫ ω, u ω * h ω ∂P) '' S.densities).Nonempty :=
      let ⟨h₀, hh₀⟩ := S.nonempty; ⟨_, h₀, hh₀, rfl⟩
    obtain ⟨_, ⟨h, hh, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (S.risk u) hε)
    have hint_vh : Integrable (fun ω ↦ v ω * h ω) P := by
      refine (hv.norm.const_mul M).mono' (hv.1.mul (S.mem_L1 h hh).1) ?_
      filter_upwards [hS_bdd h hh] with ω hω
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
      exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)
    have hint_diff : Integrable (fun ω ↦ (u - v) ω * h ω) P := by
      refine ((hu.sub hv).norm.const_mul M).mono' ((hu.sub hv).1.mul (S.mem_L1 h hh).1) ?_
      filter_upwards [hS_bdd h hh] with ω hω
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
      exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)
    have hbdd_v : BddAbove ((fun g ↦ ∫ ω, v ω * g ω ∂P) '' S.densities) := by
      refine ⟨M * ∫ ω, |v ω| ∂P, ?_⟩
      rintro _ ⟨g, hg, rfl⟩
      have hint_vg : Integrable (fun ω ↦ v ω * g ω) P := by
        refine (hv.norm.const_mul M).mono' (hv.1.mul (S.mem_L1 g hg).1) ?_
        filter_upwards [hS_bdd g hg] with ω hω
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
        exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)
      dsimp only
      calc ∫ ω, v ω * g ω ∂P
          ≤ ∫ ω, |v ω * g ω| ∂P := (le_abs_self _).trans abs_integral_le_integral_abs
        _ ≤ ∫ ω, M * |v ω| ∂P := by
            refine integral_mono_ae hint_vg.abs (hv.abs.const_mul M) ?_
            filter_upwards [hS_bdd g hg] with ω hω
            rw [abs_mul, mul_comm M]
            exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)
        _ = M * ∫ ω, |v ω| ∂P := integral_const_mul _ _
    have hsplit : ∫ ω, u ω * h ω ∂P = (∫ ω, v ω * h ω ∂P) + ∫ ω, (u - v) ω * h ω ∂P := by
      rw [← integral_add hint_vh hint_diff]
      congr 1 with ω; simp [sub_mul]
    have hdiff_le : ∫ ω, (u - v) ω * h ω ∂P ≤ M * ∫ ω, |u ω - v ω| ∂P := by
      calc ∫ ω, (u - v) ω * h ω ∂P
          ≤ ∫ ω, |(u - v) ω * h ω| ∂P := (le_abs_self _).trans abs_integral_le_integral_abs
        _ ≤ ∫ ω, M * |u ω - v ω| ∂P := by
            refine integral_mono_ae hint_diff.abs ((hu.sub hv).abs.const_mul M) ?_
            filter_upwards [hS_bdd h hh] with ω hω
            simp only [Pi.sub_apply, abs_mul]
            rw [mul_comm M]
            exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)
        _ = M * ∫ ω, |u ω - v ω| ∂P := integral_const_mul _ _
    have hv_le : ∫ ω, v ω * h ω ∂P ≤ S.risk v := le_csSup hbdd_v ⟨h, hh, rfl⟩
    linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h2 := hone η' η hη' hη
    have habs_symm : ∫ ω, |η' ω - η ω| ∂P = ∫ ω, |η ω - η' ω| ∂P := by
      congr 1 with ω; exact abs_sub_comm _ _
    rw [habs_symm] at h2
    linarith
  · linarith [hone η η' hη hη']

end ScenarioSet

end ScenarioSetCore

end Papers.arxiv_2109_10612
