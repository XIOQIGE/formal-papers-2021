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

public import Papers.arxiv_2106_04969.SequentialModel
public import Papers.arxiv_2106_04969.AdmissibleCapacity

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Measure-Theoretic Capacity Bridge and Asymptotic Stationarity

Measure-theoretic bridge from finite-horizon sequential Gaussian expectations and differential
entropies on `seqProb` to the steady-state variational feedback capacity `tiFeedbackCapacity`,
horizon invariance of finite-dimensional moments, and asymptotic second-order (hence Gaussian)
stationarity of `(X_t, I_t)` for all `a, c ∈ ℝ` and of `(S_t, V_t, X_t, Y_t)` when `|c| < 1`
for `arXiv:2106.04969v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_04969.tendsto_ti_avg_expected_sq`,
  `Papers.arxiv_2106_04969.tendsto_ti_mutualInfo_rate`,
  `Papers.arxiv_2106_04969.problem1_capacity_eq_tiFeedbackCapacity`,
  `Papers.arxiv_2106_04969.problem1_capacity_indep_init_state`:
  measure-theoretic Cesàro limits of average expected input power and normalized differential
  entropy difference, establishing independence of `s : ℝ` and equality with `tiFeedbackCapacity`.
- `Papers.arxiv_2106_04969.errTrans`, `Papers.arxiv_2106_04969.armaStateVar`,
  `Papers.arxiv_2106_04969.inputInnovVec`, `Papers.arxiv_2106_04969.stationaryInputInnovCov`,
  `Papers.arxiv_2106_04969.thmf_part_ii_asymptotic_stationarity`:
  horizon-invariant exact finite-time moments and asymptotic stationarity of `(X_t, I_t)` for
  arbitrary `a, c ∈ ℝ`.
- `Papers.arxiv_2106_04969.jointProcessVec`, `Papers.arxiv_2106_04969.stationaryJointCov`,
  `Papers.arxiv_2106_04969.thmf_part_i_asymptotic_stationarity`:
  horizon-invariant exact finite-time moments, exponential forgetting of the initial state `s`,
  and asymptotic stationarity of `(S_t, V_t, X_t, Y_t)` in the stable pole regime `|c| < 1`.

## Source correspondence

- Problem `\ref{problem_1}` (`\ref{inter}`), Section 2.2 (`\ref{IH_ti}`), and Section 2.3
  Theorem `\ref{thmf}` parts (i) and (ii) of
  `FB_Capacity_AGN_ARMA_Noise_2021-02-02.tex`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Matrix
open scoped Topology

namespace Papers.arxiv_2106_04969

/-! ### 1. Problem 1 measure-theoretic bridge to `tiFeedbackCapacity` -/

section Problem1Bridge

/-- Under any admissible time-invariant strategy `(lam, kZ) ∈ admissibleSet a c kW`, the
time-averaged expected squared channel input under `seqProb n kW (fun _ ↦ kZ)` converges as
`n → ∞` to the steady-state input power `powerObj lam kZ (uniqueStabilizingARE a c kW lam kZ)`. -/
theorem tendsto_ti_avg_expected_sq {a c kW lam kZ : ℝ} (hkW : 0 < kW)
    (hp : (lam, kZ) ∈ admissibleSet a c kW) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t : Fin n,
        ∫ ω, (kfInputFin a c kW (fun _ ↦ lam) (fun _ ↦ kZ) t ω) ^ 2
          ∂seqProb n kW (fun _ ↦ kZ))
      Filter.atTop
      (𝓝 (powerObj lam kZ (uniqueStabilizingARE a c kW lam kZ))) := by
  have hpow := (thmf_cesaro_convergence (K₀ := 0) hkW le_rfl hp).1
  refine hpow.congr fun n ↦ ?_
  have havg := seqPower_eq_avg_integral_sq (n := n) (a := a) (c := c)
    (lamSeq := fun _ ↦ lam) (kZSeq := fun _ ↦ kZ) hkW (fun _ ↦ hp.1)
  rw [one_div] at havg
  rw [havg, seqPower_apply,
    Fin.sum_univ_eq_sum_range
      (fun t ↦ lam ^ 2 * dreSeq a c kW 0 (fun _ ↦ lam) (fun _ ↦ kZ) t + kZ) n]
  simp [powerObj_apply, tiDreSeq_def]

/-- Under any admissible time-invariant strategy `(lam, kZ) ∈ admissibleSet a c kW` and any
initial noise state `s : ℝ`, the normalized differential-entropy rate
`n⁻¹ * (h(Y^n | s) - h(V^n | s))` under `seqProb n kW (fun _ ↦ kZ)` converges as `n → ∞` to
`tiRate a c kW (lam, kZ)`, independent of `s`. -/
theorem tendsto_ti_mutualInfo_rate {a c kW lam kZ : ℝ} (s : ℝ) (hkW : 0 < kW)
    (hp : (lam, kZ) ∈ admissibleSet a c kW) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        (InformationTheory.multivariateDiffEntropy
            ((seqProb n kW (fun _ ↦ kZ)).map
              (WithLp.toLp 2 ∘ fun ω t ↦
                kfOutputFin a c s kW (fun _ ↦ lam) (fun _ ↦ kZ) t ω)) -
          InformationTheory.multivariateDiffEntropy
            ((seqProb n kW (fun _ ↦ kZ)).map
              (WithLp.toLp 2 ∘ fun ω t ↦ armaNoiseFin a c s t ω))).toReal)
      Filter.atTop
      (𝓝 (tiRate a c kW (lam, kZ))) := by
  have hinfo := (thmf_cesaro_convergence (K₀ := 0) hkW le_rfl hp).2
  refine hinfo.congr fun n ↦ ?_
  have hent := diffEntropy_kfOutputFin_sub_armaNoiseFin (n := n) (a := a) (c := c) s
    (lamSeq := fun _ ↦ lam) (kZSeq := fun _ ↦ kZ) hkW (fun _ ↦ hp.1)
  rw [hent, EReal.toReal_coe, seqInfo_apply,
    Fin.sum_univ_eq_sum_range (fun t ↦
      Real.log (innovVar a c kW (dreSeq a c kW 0 (fun _ ↦ lam) (fun _ ↦ kZ) t) lam kZ / kW)) n]
  simp only [infoObj_apply, tiDreSeq_def, ← Finset.mul_sum]

/-- Measure-theoretic answer to Problem 1: for every initial noise state `s : ℝ` and `0 < kW`,
the supremum over admissible time-invariant strategies `(lam, kZ) ∈ admissibleSet a c kW` whose
asymptotic average expected input power is at most `kappa` of the asymptotic differential-entropy
rate equals `tiFeedbackCapacity a c kW kappa` (hence is independent of `s`). -/
theorem problem1_capacity_eq_tiFeedbackCapacity {a c kW kappa : ℝ} (s : ℝ) (hkW : 0 < kW) :
    sSup {r : ℝ | ∃ p ∈ admissibleSet a c kW,
      (∃ Pinf : ℝ,
        Filter.Tendsto
          (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t : Fin n,
            ∫ ω, (kfInputFin a c kW (fun _ ↦ p.1) (fun _ ↦ p.2) t ω) ^ 2
              ∂seqProb n kW (fun _ ↦ p.2))
          Filter.atTop (𝓝 Pinf) ∧ Pinf ≤ kappa) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ *
          (InformationTheory.multivariateDiffEntropy
              ((seqProb n kW (fun _ ↦ p.2)).map
                (WithLp.toLp 2 ∘ fun ω t ↦
                  kfOutputFin a c s kW (fun _ ↦ p.1) (fun _ ↦ p.2) t ω)) -
            InformationTheory.multivariateDiffEntropy
              ((seqProb n kW (fun _ ↦ p.2)).map
                (WithLp.toLp 2 ∘ fun ω t ↦ armaNoiseFin a c s t ω))).toReal)
        Filter.atTop (𝓝 r)} =
      tiFeedbackCapacity a c kW kappa := by
  rw [tiFeedbackCapacity_def]
  congr 1
  ext r
  constructor
  · rintro ⟨p, hp, ⟨Pinf, hpow, hPinf⟩, hrate⟩
    have hpow' := tendsto_ti_avg_expected_sq hkW hp
    have hrate' := tendsto_ti_mutualInfo_rate s hkW hp
    have hPeq : Pinf = powerObj p.1 p.2 (uniqueStabilizingARE a c kW p.1 p.2) :=
      tendsto_nhds_unique hpow hpow'
    have hreq : r = tiRate a c kW p := tendsto_nhds_unique hrate hrate'
    exact ⟨p, ⟨hp, hPeq ▸ hPinf⟩, hreq.symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp.1,
      ⟨powerObj p.1 p.2 (uniqueStabilizingARE a c kW p.1 p.2),
        tendsto_ti_avg_expected_sq hkW hp.1, hp.2⟩,
      tendsto_ti_mutualInfo_rate s hkW hp.1⟩

/-- Direct initial-state invariance of the Problem 1 measure-theoretic feedback capacity across
any two initial states `s₁, s₂ : ℝ`. -/
theorem problem1_capacity_indep_init_state {a c kW kappa : ℝ} (s₁ s₂ : ℝ) (hkW : 0 < kW) :
    sSup {r : ℝ | ∃ p ∈ admissibleSet a c kW,
      (∃ Pinf : ℝ,
        Filter.Tendsto
          (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t : Fin n,
            ∫ ω, (kfInputFin a c kW (fun _ ↦ p.1) (fun _ ↦ p.2) t ω) ^ 2
              ∂seqProb n kW (fun _ ↦ p.2))
          Filter.atTop (𝓝 Pinf) ∧ Pinf ≤ kappa) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ *
          (InformationTheory.multivariateDiffEntropy
              ((seqProb n kW (fun _ ↦ p.2)).map
                (WithLp.toLp 2 ∘ fun ω t ↦
                  kfOutputFin a c s₁ kW (fun _ ↦ p.1) (fun _ ↦ p.2) t ω)) -
            InformationTheory.multivariateDiffEntropy
              ((seqProb n kW (fun _ ↦ p.2)).map
                (WithLp.toLp 2 ∘ fun ω t ↦ armaNoiseFin a c s₁ t ω))).toReal)
        Filter.atTop (𝓝 r)} =
    sSup {r : ℝ | ∃ p ∈ admissibleSet a c kW,
      (∃ Pinf : ℝ,
        Filter.Tendsto
          (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t : Fin n,
            ∫ ω, (kfInputFin a c kW (fun _ ↦ p.1) (fun _ ↦ p.2) t ω) ^ 2
              ∂seqProb n kW (fun _ ↦ p.2))
          Filter.atTop (𝓝 Pinf) ∧ Pinf ≤ kappa) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ *
          (InformationTheory.multivariateDiffEntropy
              ((seqProb n kW (fun _ ↦ p.2)).map
                (WithLp.toLp 2 ∘ fun ω t ↦
                  kfOutputFin a c s₂ kW (fun _ ↦ p.1) (fun _ ↦ p.2) t ω)) -
            InformationTheory.multivariateDiffEntropy
              ((seqProb n kW (fun _ ↦ p.2)).map
                (WithLp.toLp 2 ∘ fun ω t ↦ armaNoiseFin a c s₂ t ω))).toReal)
        Filter.atTop (𝓝 r)} := by
  rw [problem1_capacity_eq_tiFeedbackCapacity s₁ hkW,
    problem1_capacity_eq_tiFeedbackCapacity s₂ hkW]

end Problem1Bridge

/-! ### 2. Exact finite-horizon moments, error propagation, and horizon invariance -/

section FiniteHorizonMoments

private def IsAffineFn {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) : Prop :=
  ∃ (L : E →ₗ[ℝ] ℝ) (c : ℝ), ∀ x, f x = L x + c

private lemma isAffineFn_const {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℝ) :
    IsAffineFn (fun _ : E ↦ c) := ⟨0, c, fun _ ↦ by simp⟩

private lemma isAffineFn_linear {E : Type*} [AddCommGroup E] [Module ℝ E] (L : E →ₗ[ℝ] ℝ) :
    IsAffineFn L := ⟨L, 0, fun _ ↦ by simp⟩

private lemma isAffineFn_add {E : Type*} [AddCommGroup E] [Module ℝ E] {f g : E → ℝ}
    (hf : IsAffineFn f) (hg : IsAffineFn g) : IsAffineFn (fun x ↦ f x + g x) := by
  rcases hf with ⟨Lf, cf, hfeq⟩; rcases hg with ⟨Lg, cg, hgeq⟩
  exact ⟨Lf + Lg, cf + cg, fun x ↦ by simp only [LinearMap.add_apply, hfeq, hgeq]; ring⟩

private lemma isAffineFn_sub {E : Type*} [AddCommGroup E] [Module ℝ E] {f g : E → ℝ}
    (hf : IsAffineFn f) (hg : IsAffineFn g) : IsAffineFn (fun x ↦ f x - g x) := by
  rcases hf with ⟨Lf, cf, hfeq⟩; rcases hg with ⟨Lg, cg, hgeq⟩
  exact ⟨Lf - Lg, cf - cg, fun x ↦ by simp only [LinearMap.sub_apply, hfeq, hgeq]; ring⟩

private lemma isAffineFn_const_mul {E : Type*} [AddCommGroup E] [Module ℝ E] (a : ℝ) {f : E → ℝ}
    (hf : IsAffineFn f) : IsAffineFn (fun x ↦ a * f x) := by
  rcases hf with ⟨Lf, cf, hfeq⟩
  exact ⟨a • Lf, a * cf, fun x ↦ by simp only [LinearMap.smul_apply, smul_eq_mul, hfeq]; ring⟩

private instance isGaussian_seqProb_local (n : ℕ) (kW : ℝ) (kZSeq : ℕ → ℝ) :
    IsGaussian (seqProb n kW kZSeq) := by
  let μ : Fin n → Measure (ℝ × ℝ) := fun t ↦
    (gaussianReal 0 kW.toNNReal).prod (gaussianReal 0 (kZSeq t.val).toNNReal)
  have h_eval : ∀ t, HasGaussianLaw (fun ω : OmegaFin n ↦ ω t) (seqProb n kW kZSeq) := fun t ↦
    ⟨(measurable_pi_apply t).aemeasurable, by
      rw [seqProb_def, (measurePreserving_eval μ t).map_eq]; infer_instance⟩
  have h_indep : iIndepFun (fun t (ω : OmegaFin n) ↦ ω t) (seqProb n kW kZSeq) := by
    rw [seqProb_def]; exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  simpa using (h_indep.hasGaussianLaw h_eval).isGaussian_map

private lemma memLp_two_of_isAffineFn {n : ℕ} {kW : ℝ} {kZSeq : ℕ → ℝ} {f : OmegaFin n → ℝ}
    (hf : IsAffineFn f) : MemLp f 2 (seqProb n kW kZSeq) := by
  rcases hf with ⟨L, c, hfeq⟩
  let Lc : OmegaFin n →L[ℝ] ℝ := ⟨L, L.continuous_of_finiteDimensional⟩
  have hfeq' : f = (fun y ↦ y + c) ∘ Lc := funext hfeq
  have hmap : (seqProb n kW kZSeq).map f =
      ((seqProb n kW kZSeq).map Lc).map (fun y ↦ y + c) := by
    rw [hfeq', ← Measure.map_map (by fun_prop) (by fun_prop)]
  exact (⟨(by rw [hfeq']; fun_prop : Measurable f).aemeasurable,
    by rw [hmap]; infer_instance⟩ : HasGaussianLaw f _).memLp_two

private lemma isAffineFn_wFin {n : ℕ} (t : Fin n) : IsAffineFn (wFin t) :=
  isAffineFn_linear
    { toFun := fun (ω : OmegaFin n) ↦ (ω t).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma isAffineFn_zFin {n : ℕ} (t : Fin n) : IsAffineFn (zFin t) :=
  isAffineFn_linear
    { toFun := fun (ω : OmegaFin n) ↦ (ω t).2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma isAffineFn_armaStateFin {n : ℕ} (s c : ℝ) (t : Fin n) :
    IsAffineFn (armaStateFin s c t) := by
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero =>
      rw [show armaStateFin s c ⟨0, hk⟩ = fun _ ↦ s from funext fun ω ↦ armaStateFin_zero s c hk ω]
      exact isAffineFn_const s
  | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      rw [show armaStateFin s c ⟨k + 1, hk⟩ =
          fun ω ↦ c * armaStateFin s c ⟨k, hk'⟩ ω + wFin ⟨k, hk'⟩ ω from
        funext fun ω ↦ armaStateFin_succ s c hk ω]
      exact isAffineFn_add (isAffineFn_const_mul c (ih hk')) (isAffineFn_wFin ⟨k, hk'⟩)

private lemma isAffineFn_armaNoiseFin {n : ℕ} (a c s : ℝ) (t : Fin n) :
    IsAffineFn (armaNoiseFin a c s t) :=
  isAffineFn_add (isAffineFn_const_mul (c - a) (isAffineFn_armaStateFin s c t))
    (isAffineFn_wFin t)

private lemma isAffineFn_kfErrFin {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) (t : Fin n) :
    IsAffineFn (kfErrFin a c kW lamSeq kZSeq t) := by
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero =>
      rw [show kfErrFin a c kW lamSeq kZSeq ⟨0, hk⟩ = fun _ ↦ 0 from
        funext fun ω ↦ kfErrFin_zero a c kW lamSeq kZSeq hk ω]
      exact isAffineFn_const 0
  | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      rw [show kfErrFin a c kW lamSeq kZSeq ⟨k + 1, hk⟩ = fun ω ↦
          errCoeff a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k) *
              kfErrFin a c kW lamSeq kZSeq ⟨k, hk'⟩ ω -
            kalmanGain a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k) *
              (zFin ⟨k, hk'⟩ ω + wFin ⟨k, hk'⟩ ω) + wFin ⟨k, hk'⟩ ω from
        funext fun ω ↦ kfErrFin_succ a c kW lamSeq kZSeq hk ω]
      exact isAffineFn_add
        (isAffineFn_sub (isAffineFn_const_mul _ (ih hk'))
          (isAffineFn_const_mul _ (isAffineFn_add (isAffineFn_zFin _) (isAffineFn_wFin _))))
        (isAffineFn_wFin _)

private lemma isAffineFn_kfInputFin {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) (t : Fin n) :
    IsAffineFn (kfInputFin a c kW lamSeq kZSeq t) :=
  isAffineFn_add (isAffineFn_const_mul _ (isAffineFn_kfErrFin a c kW lamSeq kZSeq t))
    (isAffineFn_zFin t)

private lemma isAffineFn_kfInnovFin {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) (t : Fin n) :
    IsAffineFn (kfInnovFin a c kW lamSeq kZSeq t) :=
  isAffineFn_add
    (isAffineFn_add (isAffineFn_const_mul _ (isAffineFn_kfErrFin a c kW lamSeq kZSeq t))
      (isAffineFn_zFin t))
    (isAffineFn_wFin t)

private lemma hasLaw_wFin_local {n : ℕ} (kW : ℝ) (kZSeq : ℕ → ℝ) (t : Fin n) :
    HasLaw (wFin t) (gaussianReal 0 kW.toNNReal) (seqProb n kW kZSeq) where
  aemeasurable := (measurable_fst.comp (measurable_pi_apply t)).aemeasurable
  map_eq := by
    let μ : Fin n → Measure (ℝ × ℝ) := fun j ↦
      (gaussianReal 0 kW.toNNReal).prod (gaussianReal 0 (kZSeq j.val).toNNReal)
    rw [wFin_def, seqProb_def, show (fun ω : OmegaFin n ↦ (ω t).1) = Prod.fst ∘ (fun ω ↦ ω t)
      from rfl, ← Measure.map_map measurable_fst (measurable_pi_apply t),
      (measurePreserving_eval μ t).map_eq, measurePreserving_fst.map_eq]

private lemma hasLaw_zFin_local {n : ℕ} (kW : ℝ) (kZSeq : ℕ → ℝ) (t : Fin n) :
    HasLaw (zFin t) (gaussianReal 0 (kZSeq t.val).toNNReal) (seqProb n kW kZSeq) where
  aemeasurable := (measurable_snd.comp (measurable_pi_apply t)).aemeasurable
  map_eq := by
    let μ : Fin n → Measure (ℝ × ℝ) := fun j ↦
      (gaussianReal 0 kW.toNNReal).prod (gaussianReal 0 (kZSeq j.val).toNNReal)
    rw [zFin_def, seqProb_def, show (fun ω : OmegaFin n ↦ (ω t).2) = Prod.snd ∘ (fun ω ↦ ω t)
      from rfl, ← Measure.map_map measurable_snd (measurable_pi_apply t),
      (measurePreserving_eval μ t).map_eq, measurePreserving_snd.map_eq]

private lemma integral_wFin_local {n : ℕ} (kW : ℝ) (kZSeq : ℕ → ℝ) (t : Fin n) :
    ∫ ω, wFin t ω ∂seqProb n kW kZSeq = 0 := by
  rw [(hasLaw_wFin_local kW kZSeq t).integral_eq, integral_id_gaussianReal]

private lemma integral_zFin_local {n : ℕ} (kW : ℝ) (kZSeq : ℕ → ℝ) (t : Fin n) :
    ∫ ω, zFin t ω ∂seqProb n kW kZSeq = 0 := by
  rw [(hasLaw_zFin_local kW kZSeq t).integral_eq, integral_id_gaussianReal]

private lemma variance_wFin_local {n : ℕ} {kW : ℝ} (hkW : 0 ≤ kW) (kZSeq : ℕ → ℝ) (t : Fin n) :
    Var[wFin t; seqProb n kW kZSeq] = kW := by
  rw [(hasLaw_wFin_local kW kZSeq t).variance_eq, variance_id_gaussianReal,
    Real.coe_toNNReal _ hkW]

private lemma variance_zFin_local {n : ℕ} (kW : ℝ) {kZSeq : ℕ → ℝ} (hkZ : ∀ k, 0 ≤ kZSeq k)
    (t : Fin n) : Var[zFin t; seqProb n kW kZSeq] = kZSeq t.val := by
  rw [(hasLaw_zFin_local kW kZSeq t).variance_eq, variance_id_gaussianReal,
    Real.coe_toNNReal _ (hkZ t.val)]

private lemma iIndepFun_coord_local {n : ℕ} (kW : ℝ) (kZSeq : ℕ → ℝ) :
    iIndepFun (fun i (ω : OmegaFin n) ↦ ω i) (seqProb n kW kZSeq) := by
  rw [seqProb_def]; exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

private lemma indepFun_wFin_zFin_local {n : ℕ} (kW : ℝ) (kZSeq : ℕ → ℝ) (t j : Fin n) :
    wFin t ⟂ᵢ[seqProb n kW kZSeq] zFin j := by
  rcases eq_or_ne t j with rfl | htj
  · let μ : Fin n → Measure (ℝ × ℝ) := fun i ↦
      (gaussianReal 0 kW.toNNReal).prod (gaussianReal 0 (kZSeq i.val).toNNReal)
    refine (indepFun_iff_map_prod_eq_prod_map_map
      (hasLaw_wFin_local kW kZSeq t).aemeasurable
      (hasLaw_zFin_local kW kZSeq t).aemeasurable).mpr ?_
    have hmap : (seqProb n kW kZSeq).map (fun ω ↦ (wFin t ω, zFin t ω)) = μ t := by
      rw [show (fun ω : OmegaFin n ↦ (wFin t ω, zFin t ω)) = fun ω ↦ ω t from rfl, seqProb_def]
      exact (measurePreserving_eval μ t).map_eq
    rw [hmap, (hasLaw_wFin_local kW kZSeq t).map_eq, (hasLaw_zFin_local kW kZSeq t).map_eq]
  · exact ((iIndepFun_coord_local kW kZSeq).indepFun htj).comp measurable_fst measurable_snd

private lemma cov_wFin_ne_local {n : ℕ} (kW : ℝ) (kZSeq : ℕ → ℝ) {t j : Fin n} (htj : t ≠ j) :
    cov[wFin t, wFin j; seqProb n kW kZSeq] = 0 :=
  (((iIndepFun_coord_local kW kZSeq).indepFun htj).comp
      measurable_fst measurable_fst).covariance_eq_zero
    (memLp_two_of_isAffineFn (isAffineFn_wFin t)) (memLp_two_of_isAffineFn (isAffineFn_wFin j))

private lemma cov_zFin_ne_local {n : ℕ} (kW : ℝ) (kZSeq : ℕ → ℝ) {t j : Fin n} (htj : t ≠ j) :
    cov[zFin t, zFin j; seqProb n kW kZSeq] = 0 :=
  (((iIndepFun_coord_local kW kZSeq).indepFun htj).comp
      measurable_snd measurable_snd).covariance_eq_zero
    (memLp_two_of_isAffineFn (isAffineFn_zFin t)) (memLp_two_of_isAffineFn (isAffineFn_zFin j))

private lemma cov_wFin_zFin_local {n : ℕ} (kW : ℝ) (kZSeq : ℕ → ℝ) (t j : Fin n) :
    cov[wFin t, zFin j; seqProb n kW kZSeq] = 0 :=
  (indepFun_wFin_zFin_local kW kZSeq t j).covariance_eq_zero
    (memLp_two_of_isAffineFn (isAffineFn_wFin t)) (memLp_two_of_isAffineFn (isAffineFn_zFin j))

private lemma cov_lin2_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (a b : ℝ) {X Y W : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hW : MemLp W 2 P) :
    cov[fun ω ↦ a * X ω + b * Y ω, W; P] = a * cov[X, W; P] + b * cov[Y, W; P] := by
  rw [show (fun ω ↦ a * X ω + b * Y ω) = (a • X) + (b • Y) from rfl,
    covariance_add_left (hX.const_smul a) (hY.const_smul b) hW,
    covariance_smul_left, covariance_smul_left]

private lemma cov_lin2_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (a b : ℝ) {X Y W : Ω → ℝ} (hW : MemLp W 2 P) (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[W, fun ω ↦ a * X ω + b * Y ω; P] = a * cov[W, X; P] + b * cov[W, Y; P] := by
  rw [covariance_comm, cov_lin2_left a b hX hY hW, covariance_comm X W, covariance_comm Y W]

private lemma cov_lin3_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (a b c : ℝ) {X Y Z W : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) (hW : MemLp W 2 P) :
    cov[fun ω ↦ a * X ω + b * Y ω + c * Z ω, W; P] =
      a * cov[X, W; P] + b * cov[Y, W; P] + c * cov[Z, W; P] := by
  have hXY : MemLp (fun ω ↦ a * X ω + b * Y ω) 2 P := (hX.const_smul a).add (hY.const_smul b)
  rw [show (fun ω ↦ a * X ω + b * Y ω + c * Z ω) = (fun ω ↦ a * X ω + b * Y ω) + (c • Z) from rfl,
    covariance_add_left hXY (hZ.const_smul c) hW,
    cov_lin2_left a b hX hY hW, covariance_smul_left]

private lemma cov_lin3_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (a b c : ℝ) {X Y Z W : Ω → ℝ}
    (hW : MemLp W 2 P) (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) :
    cov[W, fun ω ↦ a * X ω + b * Y ω + c * Z ω; P] =
      a * cov[W, X; P] + b * cov[W, Y; P] + c * cov[W, Z; P] := by
  rw [covariance_comm, cov_lin3_left a b c hX hY hZ hW,
    covariance_comm X W, covariance_comm Y W, covariance_comm Z W]

private lemma cov_lin4_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (α β γ δ : ℝ) {S E W Z U : Ω → ℝ}
    (hS : MemLp S 2 P) (hE : MemLp E 2 P) (hW : MemLp W 2 P) (hZ : MemLp Z 2 P)
    (hU : MemLp U 2 P) :
    cov[fun ω ↦ α * S ω + β * E ω + γ * W ω + δ * Z ω, U; P] =
      α * cov[S, U; P] + β * cov[E, U; P] + γ * cov[W, U; P] + δ * cov[Z, U; P] := by
  have h3 : MemLp (fun ω ↦ α * S ω + β * E ω + γ * W ω) 2 P :=
    ((hS.const_smul α).add (hE.const_smul β)).add (hW.const_smul γ)
  rw [show (fun ω ↦ α * S ω + β * E ω + γ * W ω + δ * Z ω) =
        (fun ω ↦ α * S ω + β * E ω + γ * W ω) + (δ • Z) from rfl,
    covariance_add_left h3 (hZ.const_smul δ) hU,
    cov_lin3_left α β γ hS hE hW hU, covariance_smul_left]

private lemma cov_lin4_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (α β γ δ : ℝ) {U S E W Z : Ω → ℝ}
    (hU : MemLp U 2 P) (hS : MemLp S 2 P) (hE : MemLp E 2 P) (hW : MemLp W 2 P)
    (hZ : MemLp Z 2 P) :
    cov[U, fun ω ↦ α * S ω + β * E ω + γ * W ω + δ * Z ω; P] =
      α * cov[U, S; P] + β * cov[U, E; P] + γ * cov[U, W; P] + δ * cov[U, Z; P] := by
  rw [covariance_comm, cov_lin4_left α β γ δ hS hE hW hZ hU,
    covariance_comm S U, covariance_comm E U, covariance_comm W U, covariance_comm Z U]

private lemma var_lin2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (a b : ℝ) {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hXY : cov[X, Y; P] = 0) :
    Var[fun ω ↦ a * X ω + b * Y ω; P] = a ^ 2 * Var[X; P] + b ^ 2 * Var[Y; P] := by
  have hlin : MemLp (fun ω ↦ a * X ω + b * Y ω) 2 P := (hX.const_smul a).add (hY.const_smul b)
  rw [← covariance_self hlin.aemeasurable, cov_lin2_left a b hX hY hlin,
    cov_lin2_right a b hX hX hY, cov_lin2_right a b hY hX hY, hXY,
    show cov[Y, X; P] = 0 by rw [covariance_comm]; exact hXY,
    covariance_self hX.aemeasurable, covariance_self hY.aemeasurable]
  ring

/-- Zero mean of the Kalman estimation error `kfErrFin` at every finite time. -/
theorem integral_kfErrFin {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) (t : Fin n) :
    ∫ ω, kfErrFin a c kW lamSeq kZSeq t ω ∂seqProb n kW kZSeq = 0 := by
  let P := seqProb n kW kZSeq
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero => simp
  | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hE : Integrable (kfErrFin a c kW lamSeq kZSeq ⟨k, hk'⟩) P :=
        (memLp_two_of_isAffineFn (isAffineFn_kfErrFin a c kW lamSeq kZSeq _)).integrable one_le_two
      have hZ : Integrable (zFin ⟨k, hk'⟩) P :=
        (memLp_two_of_isAffineFn (isAffineFn_zFin _)).integrable one_le_two
      have hW : Integrable (wFin ⟨k, hk'⟩) P :=
        (memLp_two_of_isAffineFn (isAffineFn_wFin _)).integrable one_le_two
      set F := errCoeff a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k)
      set M := kalmanGain a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k)
      have h1 : Integrable
          (fun ω ↦ F * kfErrFin a c kW lamSeq kZSeq ⟨k, hk'⟩ ω + (1 - M) * wFin ⟨k, hk'⟩ ω) P :=
        (hE.const_mul F).add (hW.const_mul (1 - M))
      have heq : kfErrFin a c kW lamSeq kZSeq ⟨k + 1, hk⟩ = fun ω ↦
          (F * kfErrFin a c kW lamSeq kZSeq ⟨k, hk'⟩ ω + (1 - M) * wFin ⟨k, hk'⟩ ω) +
            (-M) * zFin ⟨k, hk'⟩ ω := by
        ext ω; rw [kfErrFin_succ a c kW lamSeq kZSeq hk ω]; ring
      rw [heq]
      dsimp only
      rw [integral_add h1 (hZ.const_mul (-M)), integral_add (hE.const_mul F) (hW.const_mul (1 - M)),
        integral_const_mul, integral_const_mul, integral_const_mul,
        ih hk', integral_wFin_local, integral_zFin_local]
      ring

/-- Zero mean of the sequential channel input `kfInputFin` at every finite time. -/
theorem integral_kfInputFin {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) (t : Fin n) :
    ∫ ω, kfInputFin a c kW lamSeq kZSeq t ω ∂seqProb n kW kZSeq = 0 := by
  let P := seqProb n kW kZSeq
  have hE : Integrable (kfErrFin a c kW lamSeq kZSeq t) P :=
    (memLp_two_of_isAffineFn (isAffineFn_kfErrFin a c kW lamSeq kZSeq t)).integrable one_le_two
  have hZ : Integrable (zFin t) P :=
    (memLp_two_of_isAffineFn (isAffineFn_zFin t)).integrable one_le_two
  simp only [kfInputFin_def]
  rw [integral_add (hE.const_mul _) hZ, integral_const_mul, integral_kfErrFin,
    integral_zFin_local, mul_zero, add_zero]

/-- Zero mean of the sequential Kalman innovation `kfInnovFin` at every finite time. -/
theorem integral_kfInnovFin {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) (t : Fin n) :
    ∫ ω, kfInnovFin a c kW lamSeq kZSeq t ω ∂seqProb n kW kZSeq = 0 := by
  let P := seqProb n kW kZSeq
  have hE : Integrable (kfErrFin a c kW lamSeq kZSeq t) P :=
    (memLp_two_of_isAffineFn (isAffineFn_kfErrFin a c kW lamSeq kZSeq t)).integrable one_le_two
  have hZ : Integrable (zFin t) P :=
    (memLp_two_of_isAffineFn (isAffineFn_zFin t)).integrable one_le_two
  have hW : Integrable (wFin t) P :=
    (memLp_two_of_isAffineFn (isAffineFn_wFin t)).integrable one_le_two
  have h1 : Integrable
      (fun ω ↦ (lamSeq t.val + c - a) * kfErrFin a c kW lamSeq kZSeq t ω + zFin t ω) P :=
    (hE.const_mul _).add hZ
  simp only [kfInnovFin_def]
  rw [integral_add h1 hW, integral_add (hE.const_mul _) hZ,
    integral_const_mul, integral_kfErrFin, integral_zFin_local, integral_wFin_local]
  ring

/-- Exact first moment `𝔼[S_t] = c^t * s` of the ARMA state process `armaStateFin`. -/
theorem integral_armaStateFin {n : ℕ} (s c kW : ℝ) (kZSeq : ℕ → ℝ) (t : Fin n) :
    ∫ ω, armaStateFin s c t ω ∂seqProb n kW kZSeq = c ^ t.val * s := by
  let P := seqProb n kW kZSeq
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero => simp
  | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hS : Integrable (armaStateFin s c ⟨k, hk'⟩) P :=
        (memLp_two_of_isAffineFn (isAffineFn_armaStateFin s c ⟨k, hk'⟩)).integrable one_le_two
      have hW : Integrable (wFin ⟨k, hk'⟩) P :=
        (memLp_two_of_isAffineFn (isAffineFn_wFin ⟨k, hk'⟩)).integrable one_le_two
      have heq : armaStateFin s c ⟨k + 1, hk⟩ =
          fun ω ↦ c * armaStateFin s c ⟨k, hk'⟩ ω + wFin ⟨k, hk'⟩ ω :=
        funext fun ω ↦ armaStateFin_succ s c hk ω
      rw [heq]
      dsimp only
      rw [integral_add (hS.const_mul c) hW, integral_const_mul, ih hk', integral_wFin_local]
      ring

/-- Exact first moment `𝔼[V_t] = (c - a) * c^t * s` of the ARMA noise process `armaNoiseFin`. -/
theorem integral_armaNoiseFin {n : ℕ} (a c s kW : ℝ) (kZSeq : ℕ → ℝ) (t : Fin n) :
    ∫ ω, armaNoiseFin a c s t ω ∂seqProb n kW kZSeq = (c - a) * c ^ t.val * s := by
  let P := seqProb n kW kZSeq
  have hS : Integrable (armaStateFin s c t) P :=
    (memLp_two_of_isAffineFn (isAffineFn_armaStateFin s c t)).integrable one_le_two
  have hW : Integrable (wFin t) P :=
    (memLp_two_of_isAffineFn (isAffineFn_wFin t)).integrable one_le_two
  simp only [armaNoiseFin_def]
  rw [integral_add (hS.const_mul (c - a)) hW, integral_const_mul, integral_armaStateFin,
    integral_wFin_local]
  ring

/-- Exact first moment `𝔼[Y_t] = (c - a) * c^t * s` of the sequential channel output
`kfOutputFin`. -/
theorem integral_kfOutputFin {n : ℕ} (a c s kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) (t : Fin n) :
    ∫ ω, kfOutputFin a c s kW lamSeq kZSeq t ω ∂seqProb n kW kZSeq = (c - a) * c ^ t.val * s := by
  let P := seqProb n kW kZSeq
  have hX : Integrable (kfInputFin a c kW lamSeq kZSeq t) P :=
    (memLp_two_of_isAffineFn (isAffineFn_kfInputFin a c kW lamSeq kZSeq t)).integrable one_le_two
  have hV : Integrable (armaNoiseFin a c s t) P :=
    (memLp_two_of_isAffineFn (isAffineFn_armaNoiseFin a c s t)).integrable one_le_two
  simp only [kfOutputFin_def]
  rw [integral_add hX hV, integral_kfInputFin, integral_armaNoiseFin, zero_add]

/-- Finite-time variance sequence `K_W * ∑_{j=0}^{t-1} (c^2)^j` of the ARMA state `S_t`. -/
def armaStateVar (c kW : ℝ) (t : ℕ) : ℝ :=
  kW * ∑ j ∈ Finset.range t, (c ^ 2) ^ j

/-- Definitional unfolding of `armaStateVar`. -/
theorem armaStateVar_def (c kW : ℝ) (t : ℕ) :
    armaStateVar c kW t = kW * ∑ j ∈ Finset.range t, (c ^ 2) ^ j := rfl

/-- Evaluation of `armaStateVar`. -/
@[simp, grind =]
theorem armaStateVar_apply (c kW : ℝ) (t : ℕ) :
    armaStateVar c kW t = kW * ∑ j ∈ Finset.range t, (c ^ 2) ^ j := rfl

/-- Initial value `armaStateVar c kW 0 = 0`. -/
theorem armaStateVar_zero (c kW : ℝ) : armaStateVar c kW 0 = 0 := by
  simp [armaStateVar_apply]

/-- Recurrence `armaStateVar c kW (t + 1) = c^2 * armaStateVar c kW t + kW`. -/
theorem armaStateVar_succ (c kW : ℝ) (t : ℕ) :
    armaStateVar c kW (t + 1) = c ^ 2 * armaStateVar c kW t + kW := by
  rw [armaStateVar_apply, Finset.sum_range_succ', pow_zero, mul_add, mul_one, armaStateVar_apply]
  have hsum : ∑ k ∈ Finset.range t, (c ^ 2) ^ (k + 1) =
      c ^ 2 * ∑ k ∈ Finset.range t, (c ^ 2) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']
  rw [hsum]
  ring

/-- Error-recursion transition product `∏_{j=0}^{h-1} F_{t+j}` over `h` steps starting at `t`. -/
noncomputable def errTrans (a c kW lam kZ : ℝ) (t : ℕ) : ℕ → ℝ
  | 0 => 1
  | h + 1 =>
      errCoeff a c kW (tiDreSeq a c kW 0 lam kZ (t + h)) lam kZ *
        errTrans a c kW lam kZ t h

/-- Base value `errTrans ... t 0 = 1`. -/
@[simp, grind =]
theorem errTrans_zero (a c kW lam kZ : ℝ) (t : ℕ) :
    errTrans a c kW lam kZ t 0 = 1 := rfl

/-- Inductive step of `errTrans`. -/
@[simp, grind =]
theorem errTrans_succ (a c kW lam kZ : ℝ) (t h : ℕ) :
    errTrans a c kW lam kZ t (h + 1) =
      errCoeff a c kW (tiDreSeq a c kW 0 lam kZ (t + h)) lam kZ *
        errTrans a c kW lam kZ t h := rfl

private lemma cov_armaStateFin_wFin_eq_zero {n : ℕ} (s c kW : ℝ) (kZSeq : ℕ → ℝ)
    {t j : Fin n} (htj : t.val ≤ j.val) :
    cov[armaStateFin s c t, wFin j; seqProb n kW kZSeq] = 0 := by
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero =>
      rw [show armaStateFin s c ⟨0, hk⟩ = fun _ ↦ s from funext fun ω ↦ armaStateFin_zero s c hk ω]
      exact covariance_const_left s
  | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hkj : (⟨k, hk'⟩ : Fin n) ≠ j := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp only at hv htj; omega
      have heq : armaStateFin s c ⟨k + 1, hk⟩ =
          fun ω ↦ c * armaStateFin s c ⟨k, hk'⟩ ω + 1 * wFin ⟨k, hk'⟩ ω :=
        funext fun ω ↦ by rw [armaStateFin_succ s c hk ω]; ring
      rw [heq, cov_lin2_left c 1
          (memLp_two_of_isAffineFn (isAffineFn_armaStateFin s c ⟨k, hk'⟩))
          (memLp_two_of_isAffineFn (isAffineFn_wFin ⟨k, hk'⟩))
          (memLp_two_of_isAffineFn (isAffineFn_wFin j)),
        ih hk' (Nat.le_of_succ_le htj), cov_wFin_ne_local kW kZSeq hkj]
      ring

private lemma cov_armaStateFin_zFin_eq_zero {n : ℕ} (s c kW : ℝ) (kZSeq : ℕ → ℝ)
    (t j : Fin n) :
    cov[armaStateFin s c t, zFin j; seqProb n kW kZSeq] = 0 := by
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero =>
      rw [show armaStateFin s c ⟨0, hk⟩ = fun _ ↦ s from funext fun ω ↦ armaStateFin_zero s c hk ω]
      exact covariance_const_left s
  | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have heq : armaStateFin s c ⟨k + 1, hk⟩ =
          fun ω ↦ c * armaStateFin s c ⟨k, hk'⟩ ω + 1 * wFin ⟨k, hk'⟩ ω :=
        funext fun ω ↦ by rw [armaStateFin_succ s c hk ω]; ring
      rw [heq, cov_lin2_left c 1
          (memLp_two_of_isAffineFn (isAffineFn_armaStateFin s c ⟨k, hk'⟩))
          (memLp_two_of_isAffineFn (isAffineFn_wFin ⟨k, hk'⟩))
          (memLp_two_of_isAffineFn (isAffineFn_zFin j)),
        ih hk', cov_wFin_zFin_local kW kZSeq ⟨k, hk'⟩ j]
      ring

private lemma kfErrFin_succ_linear3_local {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    {k : ℕ} (hk : k + 1 < n) :
    kfErrFin a c kW lamSeq kZSeq ⟨k + 1, hk⟩ = fun ω ↦
      errCoeff a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k) *
          kfErrFin a c kW lamSeq kZSeq ⟨k, Nat.lt_of_succ_lt hk⟩ ω +
        (1 - kalmanGain a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k)) *
          wFin ⟨k, Nat.lt_of_succ_lt hk⟩ ω +
        (-kalmanGain a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k)) *
          zFin ⟨k, Nat.lt_of_succ_lt hk⟩ ω := by
  ext ω; rw [kfErrFin_succ a c kW lamSeq kZSeq hk ω]; ring

private lemma cov_kfErrFin_succ_right_local {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    {k : ℕ} (hk : k + 1 < n) {U : OmegaFin n → ℝ} (hU : MemLp U 2 (seqProb n kW kZSeq)) :
    cov[U, kfErrFin a c kW lamSeq kZSeq ⟨k + 1, hk⟩; seqProb n kW kZSeq] =
      errCoeff a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k) *
          cov[U, kfErrFin a c kW lamSeq kZSeq ⟨k, Nat.lt_of_succ_lt hk⟩; seqProb n kW kZSeq] +
        (1 - kalmanGain a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k)) *
          cov[U, wFin ⟨k, Nat.lt_of_succ_lt hk⟩; seqProb n kW kZSeq] +
        (-kalmanGain a c kW (dreSeq a c kW 0 lamSeq kZSeq k) (lamSeq k) (kZSeq k)) *
          cov[U, zFin ⟨k, Nat.lt_of_succ_lt hk⟩; seqProb n kW kZSeq] := by
  have hk' : k < n := Nat.lt_of_succ_lt hk
  rw [kfErrFin_succ_linear3_local a c kW lamSeq kZSeq hk]
  exact cov_lin3_right _ _ _ hU
    (memLp_two_of_isAffineFn (isAffineFn_kfErrFin a c kW lamSeq kZSeq ⟨k, hk'⟩))
    (memLp_two_of_isAffineFn (isAffineFn_wFin ⟨k, hk'⟩))
    (memLp_two_of_isAffineFn (isAffineFn_zFin ⟨k, hk'⟩))

private lemma cov_kfErrFin_wFin_eq_zero_local {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    {t j : Fin n} (htj : t.val ≤ j.val) :
    cov[kfErrFin a c kW lamSeq kZSeq t, wFin j; seqProb n kW kZSeq] = 0 := by
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero =>
      rw [show kfErrFin a c kW lamSeq kZSeq ⟨0, hk⟩ = fun _ ↦ 0 from
        funext fun ω ↦ kfErrFin_zero a c kW lamSeq kZSeq hk ω]
      exact covariance_const_left 0
  | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hkj : (⟨k, hk'⟩ : Fin n) ≠ j := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp only at hv htj; omega
      rw [covariance_comm, cov_kfErrFin_succ_right_local a c kW lamSeq kZSeq hk
          (memLp_two_of_isAffineFn (isAffineFn_wFin j)),
        show cov[wFin j, kfErrFin a c kW lamSeq kZSeq ⟨k, hk'⟩; seqProb n kW kZSeq] = 0 by
          rw [covariance_comm]; exact ih hk' (Nat.le_of_succ_le htj),
        cov_wFin_ne_local kW kZSeq hkj.symm, cov_wFin_zFin_local kW kZSeq j ⟨k, hk'⟩]
      ring

private lemma cov_kfErrFin_zFin_eq_zero_local {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ)
    {t j : Fin n} (htj : t.val ≤ j.val) :
    cov[kfErrFin a c kW lamSeq kZSeq t, zFin j; seqProb n kW kZSeq] = 0 := by
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero =>
      rw [show kfErrFin a c kW lamSeq kZSeq ⟨0, hk⟩ = fun _ ↦ 0 from
        funext fun ω ↦ kfErrFin_zero a c kW lamSeq kZSeq hk ω]
      exact covariance_const_left 0
  | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hkj : (⟨k, hk'⟩ : Fin n) ≠ j := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp only at hv htj; omega
      rw [covariance_comm, cov_kfErrFin_succ_right_local a c kW lamSeq kZSeq hk
          (memLp_two_of_isAffineFn (isAffineFn_zFin j)),
        show cov[zFin j, kfErrFin a c kW lamSeq kZSeq ⟨k, hk'⟩; seqProb n kW kZSeq] = 0 by
          rw [covariance_comm]; exact ih hk' (Nat.le_of_succ_le htj),
        show cov[zFin j, wFin ⟨k, hk'⟩; seqProb n kW kZSeq] = 0 by
          rw [covariance_comm]; exact cov_wFin_zFin_local kW kZSeq ⟨k, hk'⟩ j,
        cov_zFin_ne_local kW kZSeq hkj.symm]
      ring

/-- Exact finite-horizon variance `Var[S_t] = armaStateVar c kW t` (independent of `s` and `n`). -/
theorem variance_armaStateFin {n : ℕ} (s c : ℝ) {kW : ℝ} (hkW : 0 ≤ kW) (kZSeq : ℕ → ℝ)
    (t : Fin n) :
    Var[armaStateFin s c t; seqProb n kW kZSeq] = armaStateVar c kW t.val := by
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero =>
      rw [show armaStateFin s c ⟨0, hk⟩ = fun _ ↦ s from funext fun ω ↦ armaStateFin_zero s c hk ω,
        ← covariance_self aemeasurable_const, covariance_const_left, armaStateVar_zero]
  | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have heq : armaStateFin s c ⟨k + 1, hk⟩ =
          fun ω ↦ c * armaStateFin s c ⟨k, hk'⟩ ω + 1 * wFin ⟨k, hk'⟩ ω :=
        funext fun ω ↦ by rw [armaStateFin_succ s c hk ω]; ring
      rw [heq, var_lin2 c 1
          (memLp_two_of_isAffineFn (isAffineFn_armaStateFin s c ⟨k, hk'⟩))
          (memLp_two_of_isAffineFn (isAffineFn_wFin ⟨k, hk'⟩))
          (cov_armaStateFin_wFin_eq_zero s c kW kZSeq le_rfl),
        ih hk', variance_wFin_local hkW kZSeq, armaStateVar_succ]
      ring

/-- Exact finite-horizon cross-covariance `cov[S_t, E_t] = K_t` for any time-invariant strategy
(independent of initial state `s` and horizon `n`). -/
theorem cov_armaStateFin_kfErrFin_ti {n : ℕ} {a c : ℝ} (s : ℝ) {kW lam kZ : ℝ} (hkW : 0 < kW)
    (hkZ : 0 ≤ kZ) (t : Fin n) :
    cov[armaStateFin s c t, kfErrFin a c kW (fun _ ↦ lam) (fun _ ↦ kZ) t;
      seqProb n kW (fun _ ↦ kZ)] = tiDreSeq a c kW 0 lam kZ t.val := by
  let P := seqProb n kW (fun _ ↦ kZ)
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero =>
      rw [show armaStateFin s c ⟨0, hk⟩ = fun _ ↦ s from funext fun ω ↦ armaStateFin_zero s c hk ω,
        covariance_const_left, tiDreSeq_zero]
  | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      set K := tiDreSeq a c kW 0 lam kZ k
      have hK : 0 ≤ K := tiDreSeq_nonneg hkW le_rfl hkZ k
      have hI : innovVar a c kW K lam kZ ≠ 0 := (innovVar_pos hkW hK hkZ).ne'
      have hSeq : armaStateFin s c ⟨k + 1, hk⟩ =
          fun ω ↦ c * armaStateFin s c ⟨k, hk'⟩ ω + 1 * wFin ⟨k, hk'⟩ ω :=
        funext fun ω ↦ by rw [armaStateFin_succ s c hk ω]; ring
      have hEm1 : MemLp (kfErrFin a c kW (fun _ ↦ lam) (fun _ ↦ kZ) ⟨k + 1, hk⟩) 2 P :=
        memLp_two_of_isAffineFn (isAffineFn_kfErrFin a c kW _ _ _)
      have hSm : MemLp (armaStateFin s c ⟨k, hk'⟩) 2 P :=
        memLp_two_of_isAffineFn (isAffineFn_armaStateFin s c _)
      have hWm : MemLp (wFin ⟨k, hk'⟩) 2 P := memLp_two_of_isAffineFn (isAffineFn_wFin _)
      rw [hSeq, cov_lin2_left c 1 hSm hWm hEm1,
        cov_kfErrFin_succ_right_local a c kW _ _ hk hSm,
        cov_kfErrFin_succ_right_local a c kW _ _ hk hWm,
        ih hk',
        cov_armaStateFin_wFin_eq_zero s c kW _ le_rfl,
        cov_armaStateFin_zFin_eq_zero s c kW _ ⟨k, hk'⟩ ⟨k, hk'⟩,
        show cov[wFin ⟨k, hk'⟩, kfErrFin a c kW (fun _ ↦ lam) (fun _ ↦ kZ) ⟨k, hk'⟩; P] = 0 by
          rw [covariance_comm]; exact cov_kfErrFin_wFin_eq_zero_local a c kW _ _ le_rfl,
        covariance_self hWm.aemeasurable, variance_wFin_local hkW.le _,
        cov_wFin_zFin_local kW _ ⟨k, hk'⟩ ⟨k, hk'⟩,
        tiDreSeq_succ]
      change c * (errCoeff a c kW K lam kZ * K + _ * 0 + _ * 0) +
          1 * (_ * 0 + (1 - kalmanGain a c kW K lam kZ) * kW + _ * 0) =
        dreStep a c kW K lam kZ
      simp only [errCoeff_apply, kalmanGain_apply, dreStep_apply]
      field_simp [hI]
      ring

private lemma cov_armaStateFin_lag_prop {n : ℕ} (s c kW : ℝ) (kZSeq : ℕ → ℝ)
    {U : OmegaFin n → ℝ} (hU : MemLp U 2 (seqProb n kW kZSeq)) (b m : ℕ) (hbm : b + m < n)
    (hUW : ∀ (j : ℕ) (hj : j < n), b ≤ j → cov[U, wFin ⟨j, hj⟩; seqProb n kW kZSeq] = 0) :
    cov[U, armaStateFin s c ⟨b + m, hbm⟩; seqProb n kW kZSeq] =
      c ^ m * cov[U, armaStateFin s c ⟨b, by omega⟩; seqProb n kW kZSeq] := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hbm' : b + m < n := by omega
      have heq : armaStateFin s c ⟨b + (m + 1), hbm⟩ =
          fun ω ↦ c * armaStateFin s c ⟨b + m, hbm'⟩ ω + 1 * wFin ⟨b + m, hbm'⟩ ω :=
        funext fun ω ↦ by
          simpa [Nat.add_assoc] using armaStateFin_succ s c (k := b + m) (by omega) ω
      rw [heq, cov_lin2_right c 1 hU
          (memLp_two_of_isAffineFn (isAffineFn_armaStateFin s c ⟨b + m, hbm'⟩))
          (memLp_two_of_isAffineFn (isAffineFn_wFin ⟨b + m, hbm'⟩)),
        ih hbm', hUW (b + m) hbm' (Nat.le_add_right b m), pow_succ']
      ring

private lemma cov_kfErrFin_lag_prop {n : ℕ} (a c kW lam kZ : ℝ)
    {U : OmegaFin n → ℝ} (hU : MemLp U 2 (seqProb n kW (fun _ ↦ kZ)))
    (b m : ℕ) (hbm : b + m < n)
    (hUW : ∀ (j : ℕ) (hj : j < n), b ≤ j →
      cov[U, wFin ⟨j, hj⟩; seqProb n kW (fun _ ↦ kZ)] = 0)
    (hUZ : ∀ (j : ℕ) (hj : j < n), b ≤ j →
      cov[U, zFin ⟨j, hj⟩; seqProb n kW (fun _ ↦ kZ)] = 0) :
    cov[U, kfErrFin a c kW (fun _ ↦ lam) (fun _ ↦ kZ) ⟨b + m, hbm⟩;
      seqProb n kW (fun _ ↦ kZ)] =
      errTrans a c kW lam kZ b m *
        cov[U, kfErrFin a c kW (fun _ ↦ lam) (fun _ ↦ kZ) ⟨b, by omega⟩;
          seqProb n kW (fun _ ↦ kZ)] := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hbm' : b + m < n := by omega
      have hstep := cov_kfErrFin_succ_right_local (n := n) a c kW (fun _ ↦ lam) (fun _ ↦ kZ)
        (k := b + m) (by omega) hU
      have hcast : (⟨(b + m) + 1, by omega⟩ : Fin n) = ⟨b + (m + 1), hbm⟩ :=
        Fin.ext (Nat.add_assoc b m 1)
      rw [← hcast, hstep, ih hbm',
        hUW (b + m) hbm' (Nat.le_add_right b m),
        hUZ (b + m) hbm' (Nat.le_add_right b m),
        errTrans_succ]
      change errCoeff a c kW (tiDreSeq a c kW 0 lam kZ (b + m)) lam kZ *
          (errTrans a c kW lam kZ b m * _) + _ * 0 + _ * 0 = _
      ring

private noncomputable def linComb4 {n : ℕ} (a c s kW lam kZ α β γ δ : ℝ) (t : Fin n) :
    OmegaFin n → ℝ :=
  fun ω ↦ α * armaStateFin s c t ω + β * kfErrFin a c kW (fun _ ↦ lam) (fun _ ↦ kZ) t ω +
    γ * wFin t ω + δ * zFin t ω

private lemma linComb4_eq {n : ℕ} (a c s kW lam kZ α β γ δ : ℝ) (t : Fin n) :
    linComb4 a c s kW lam kZ α β γ δ t =
      fun ω ↦ α * armaStateFin s c t ω + β * kfErrFin a c kW (fun _ ↦ lam) (fun _ ↦ kZ) t ω +
        γ * wFin t ω + δ * zFin t ω := rfl

private lemma memLp_linComb4 {n : ℕ} (a c s kW lam kZ α β γ δ : ℝ) (t : Fin n) :
    MemLp (linComb4 a c s kW lam kZ α β γ δ t) 2 (seqProb n kW (fun _ ↦ kZ)) :=
  memLp_two_of_isAffineFn <|
    isAffineFn_add
      (isAffineFn_add
        (isAffineFn_add
          (isAffineFn_const_mul α (isAffineFn_armaStateFin s c t))
          (isAffineFn_const_mul β (isAffineFn_kfErrFin a c kW _ _ t)))
        (isAffineFn_const_mul γ (isAffineFn_wFin t)))
      (isAffineFn_const_mul δ (isAffineFn_zFin t))

private lemma cov_linComb4_same {n : ℕ} {a c : ℝ} (s : ℝ) {kW lam kZ : ℝ} (hkW : 0 < kW)
    (hkZ : 0 ≤ kZ) (α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℝ) (t : Fin n) :
    cov[linComb4 a c s kW lam kZ α₁ β₁ γ₁ δ₁ t,
        linComb4 a c s kW lam kZ α₂ β₂ γ₂ δ₂ t;
        seqProb n kW (fun _ ↦ kZ)] =
      α₁ * α₂ * armaStateVar c kW t.val +
        (α₁ * β₂ + β₁ * α₂ + β₁ * β₂) * tiDreSeq a c kW 0 lam kZ t.val +
        γ₁ * γ₂ * kW + δ₁ * δ₂ * kZ := by
  let P := seqProb n kW (fun _ ↦ kZ)
  have hS : MemLp (armaStateFin s c t) 2 P :=
    memLp_two_of_isAffineFn (isAffineFn_armaStateFin _ _ _)
  have hE : MemLp (kfErrFin a c kW (fun _ ↦ lam) (fun _ ↦ kZ) t) 2 P :=
    memLp_two_of_isAffineFn (isAffineFn_kfErrFin _ _ _ _ _ _)
  have hW : MemLp (wFin t) 2 P := memLp_two_of_isAffineFn (isAffineFn_wFin _)
  have hZ : MemLp (zFin t) 2 P := memLp_two_of_isAffineFn (isAffineFn_zFin _)
  have hSE := cov_armaStateFin_kfErrFin_ti (a := a) (c := c) (lam := lam) s hkW hkZ t
  have hES : cov[kfErrFin a c kW (fun _ ↦ lam) (fun _ ↦ kZ) t, armaStateFin s c t; P] =
      tiDreSeq a c kW 0 lam kZ t.val := by rw [covariance_comm]; exact hSE
  have hSW := cov_armaStateFin_wFin_eq_zero s c kW (fun _ ↦ kZ) (t := t) (j := t) le_rfl
  have hWS : cov[wFin t, armaStateFin s c t; P] = 0 := by rw [covariance_comm]; exact hSW
  have hSZ := cov_armaStateFin_zFin_eq_zero s c kW (fun _ ↦ kZ) t t
  have hZS : cov[zFin t, armaStateFin s c t; P] = 0 := by rw [covariance_comm]; exact hSZ
  have hEW := cov_kfErrFin_wFin_eq_zero_local a c kW (fun _ ↦ lam) (fun _ ↦ kZ)
    (t := t) (j := t) le_rfl
  have hWE : cov[wFin t, kfErrFin a c kW (fun _ ↦ lam) (fun _ ↦ kZ) t; P] = 0 := by
    rw [covariance_comm]; exact hEW
  have hEZ := cov_kfErrFin_zFin_eq_zero_local a c kW (fun _ ↦ lam) (fun _ ↦ kZ)
    (t := t) (j := t) le_rfl
  have hZE : cov[zFin t, kfErrFin a c kW (fun _ ↦ lam) (fun _ ↦ kZ) t; P] = 0 := by
    rw [covariance_comm]; exact hEZ
  have hWZ := cov_wFin_zFin_local kW (fun _ ↦ kZ) t t
  have hZW : cov[zFin t, wFin t; P] = 0 := by rw [covariance_comm]; exact hWZ
  have h2m := memLp_linComb4 a c s kW lam kZ α₂ β₂ γ₂ δ₂ t
  rw [linComb4_eq] at h2m
  rw [linComb4_eq, linComb4_eq, cov_lin4_left α₁ β₁ γ₁ δ₁ hS hE hW hZ h2m,
    cov_lin4_right α₂ β₂ γ₂ δ₂ hS hS hE hW hZ,
    cov_lin4_right α₂ β₂ γ₂ δ₂ hE hS hE hW hZ,
    cov_lin4_right α₂ β₂ γ₂ δ₂ hW hS hE hW hZ,
    cov_lin4_right α₂ β₂ γ₂ δ₂ hZ hS hE hW hZ,
    covariance_self hS.aemeasurable, variance_armaStateFin s c hkW.le,
    covariance_self hE.aemeasurable, variance_kfErrFin hkW (fun _ ↦ hkZ) t,
    covariance_self hW.aemeasurable, variance_wFin_local hkW.le,
    covariance_self hZ.aemeasurable, variance_zFin_local kW (fun _ ↦ hkZ),
    hSE, hES, hSW, hWS, hSZ, hZS, hEW, hWE, hEZ, hZE, hWZ, hZW, tiDreSeq_def]
  ring

private lemma cov_linComb4_succ_lag {n : ℕ} {a c : ℝ} (s : ℝ) {kW lam kZ : ℝ} (hkW : 0 < kW)
    (hkZ : 0 ≤ kZ) (α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℝ) (t m : ℕ) (ht : t + (m + 1) < n) :
    cov[linComb4 a c s kW lam kZ α₁ β₁ γ₁ δ₁ ⟨t, by omega⟩,
        linComb4 a c s kW lam kZ α₂ β₂ γ₂ δ₂ ⟨t + (m + 1), ht⟩;
        seqProb n kW (fun _ ↦ kZ)] =
      α₂ * c ^ m * (c * (α₁ * armaStateVar c kW t + β₁ * tiDreSeq a c kW 0 lam kZ t) + γ₁ * kW) +
        β₂ * errTrans a c kW lam kZ (t + 1) m *
          (errCoeff a c kW (tiDreSeq a c kW 0 lam kZ t) lam kZ *
              (α₁ + β₁) * tiDreSeq a c kW 0 lam kZ t +
            (1 - kalmanGain a c kW (tiDreSeq a c kW 0 lam kZ t) lam kZ) * γ₁ * kW -
            kalmanGain a c kW (tiDreSeq a c kW 0 lam kZ t) lam kZ * δ₁ * kZ) := by
  let P := seqProb n kW (fun _ ↦ kZ)
  have ht0 : t < n := by omega
  have ht1 : t + 1 < n := by omega
  have htm : (t + 1) + m < n := by omega
  let U := linComb4 a c s kW lam kZ α₁ β₁ γ₁ δ₁ ⟨t, ht0⟩
  have hU : MemLp U 2 P := memLp_linComb4 a c s kW lam kZ α₁ β₁ γ₁ δ₁ ⟨t, ht0⟩
  have hS0 : MemLp (armaStateFin s c ⟨t, ht0⟩) 2 P :=
    memLp_two_of_isAffineFn (isAffineFn_armaStateFin _ _ _)
  have hE0 : MemLp (kfErrFin a c kW (fun _ ↦ lam) (fun _ ↦ kZ) ⟨t, ht0⟩) 2 P :=
    memLp_two_of_isAffineFn (isAffineFn_kfErrFin _ _ _ _ _ _)
  have hW0 : MemLp (wFin ⟨t, ht0⟩) 2 P := memLp_two_of_isAffineFn (isAffineFn_wFin _)
  have hZ0 : MemLp (zFin ⟨t, ht0⟩) 2 P := memLp_two_of_isAffineFn (isAffineFn_zFin _)
  have hUW : ∀ (j : ℕ) (hj : j < n), t + 1 ≤ j → cov[U, wFin ⟨j, hj⟩; P] = 0 := by
    intro j hj htj
    have hne : (⟨t, ht0⟩ : Fin n) ≠ ⟨j, hj⟩ := Fin.ne_of_val_ne (by dsimp only; omega)
    change cov[linComb4 a c s kW lam kZ α₁ β₁ γ₁ δ₁ ⟨t, ht0⟩, wFin ⟨j, hj⟩; P] = 0
    rw [linComb4_eq, cov_lin4_left α₁ β₁ γ₁ δ₁ hS0 hE0 hW0 hZ0
        (memLp_two_of_isAffineFn (isAffineFn_wFin _)),
      cov_armaStateFin_wFin_eq_zero s c kW _ (by dsimp only; omega),
      cov_kfErrFin_wFin_eq_zero_local a c kW _ _ (by dsimp only; omega),
      cov_wFin_ne_local kW _ hne,
      show cov[zFin ⟨t, ht0⟩, wFin ⟨j, hj⟩; P] = 0 by
        rw [covariance_comm]; exact cov_wFin_zFin_local kW _ _ _]
    ring
  have hUZ : ∀ (j : ℕ) (hj : j < n), t + 1 ≤ j → cov[U, zFin ⟨j, hj⟩; P] = 0 := by
    intro j hj htj
    have hne : (⟨t, ht0⟩ : Fin n) ≠ ⟨j, hj⟩ := Fin.ne_of_val_ne (by dsimp only; omega)
    change cov[linComb4 a c s kW lam kZ α₁ β₁ γ₁ δ₁ ⟨t, ht0⟩, zFin ⟨j, hj⟩; P] = 0
    rw [linComb4_eq, cov_lin4_left α₁ β₁ γ₁ δ₁ hS0 hE0 hW0 hZ0
        (memLp_two_of_isAffineFn (isAffineFn_zFin _)),
      cov_armaStateFin_zFin_eq_zero s c kW _ _ _,
      cov_kfErrFin_zFin_eq_zero_local a c kW _ _ (by dsimp only; omega),
      cov_wFin_zFin_local kW _ _ _, cov_zFin_ne_local kW _ hne]
    ring
  have hfin : (⟨t + (m + 1), ht⟩ : Fin n) = ⟨(t + 1) + m, htm⟩ :=
    Fin.ext (by dsimp only; omega)
  have hUS1 : cov[U, armaStateFin s c ⟨t + 1, ht1⟩; P] =
      c * (α₁ * armaStateVar c kW t + β₁ * tiDreSeq a c kW 0 lam kZ t) + γ₁ * kW := by
    have hstep : armaStateFin s c ⟨t + 1, ht1⟩ =
        fun ω ↦ c * armaStateFin s c ⟨t, ht0⟩ ω + 1 * wFin ⟨t, ht0⟩ ω :=
      funext fun ω ↦ by rw [armaStateFin_succ s c ht1 ω]; ring
    have h1 := cov_linComb4_same (a := a) (c := c) (lam := lam) s hkW hkZ
      α₁ β₁ γ₁ δ₁ 1 0 0 0 ⟨t, ht0⟩
    have h2 := cov_linComb4_same (a := a) (c := c) (lam := lam) s hkW hkZ
      α₁ β₁ γ₁ δ₁ 0 0 1 0 ⟨t, ht0⟩
    have hS_eq : linComb4 a c s kW lam kZ 1 0 0 0 ⟨t, ht0⟩ = armaStateFin s c ⟨t, ht0⟩ := by
      ext ω; rw [linComb4_eq]; ring
    have hW_eq : linComb4 a c s kW lam kZ 0 0 1 0 ⟨t, ht0⟩ = wFin ⟨t, ht0⟩ := by
      ext ω; rw [linComb4_eq]; ring
    rw [hS_eq] at h1; rw [hW_eq] at h2
    rw [hstep, cov_lin2_right c 1 hU hS0 hW0, h1, h2]
    ring
  have hUE1 : cov[U, kfErrFin a c kW (fun _ ↦ lam) (fun _ ↦ kZ) ⟨t + 1, ht1⟩; P] =
      errCoeff a c kW (tiDreSeq a c kW 0 lam kZ t) lam kZ *
          (α₁ + β₁) * tiDreSeq a c kW 0 lam kZ t +
        (1 - kalmanGain a c kW (tiDreSeq a c kW 0 lam kZ t) lam kZ) * γ₁ * kW -
        kalmanGain a c kW (tiDreSeq a c kW 0 lam kZ t) lam kZ * δ₁ * kZ := by
    have h1 := cov_linComb4_same (a := a) (c := c) (lam := lam) s hkW hkZ
      α₁ β₁ γ₁ δ₁ 0 1 0 0 ⟨t, ht0⟩
    have h2 := cov_linComb4_same (a := a) (c := c) (lam := lam) s hkW hkZ
      α₁ β₁ γ₁ δ₁ 0 0 1 0 ⟨t, ht0⟩
    have h3 := cov_linComb4_same (a := a) (c := c) (lam := lam) s hkW hkZ
      α₁ β₁ γ₁ δ₁ 0 0 0 1 ⟨t, ht0⟩
    have hE_eq : linComb4 a c s kW lam kZ 0 1 0 0 ⟨t, ht0⟩ =
        kfErrFin a c kW (fun _ ↦ lam) (fun _ ↦ kZ) ⟨t, ht0⟩ := by ext ω; rw [linComb4_eq]; ring
    have hW_eq : linComb4 a c s kW lam kZ 0 0 1 0 ⟨t, ht0⟩ = wFin ⟨t, ht0⟩ := by
      ext ω; rw [linComb4_eq]; ring
    have hZ_eq : linComb4 a c s kW lam kZ 0 0 0 1 ⟨t, ht0⟩ = zFin ⟨t, ht0⟩ := by
      ext ω; rw [linComb4_eq]; ring
    rw [hE_eq] at h1; rw [hW_eq] at h2; rw [hZ_eq] at h3
    rw [cov_kfErrFin_succ_right_local a c kW _ _ ht1 hU, h1, h2, h3]
    change errCoeff a c kW (dreSeq a c kW 0 (fun _ ↦ lam) (fun _ ↦ kZ) t) lam kZ * _ +
        (1 - kalmanGain a c kW (dreSeq a c kW 0 (fun _ ↦ lam) (fun _ ↦ kZ) t) lam kZ) * _ +
        (-kalmanGain a c kW (dreSeq a c kW 0 (fun _ ↦ lam) (fun _ ↦ kZ) t) lam kZ) * _ = _
    rw [← tiDreSeq_def]
    ring
  change cov[U, linComb4 a c s kW lam kZ α₂ β₂ γ₂ δ₂ ⟨t + (m + 1), ht⟩; P] = _
  rw [hfin, linComb4_eq, cov_lin4_right α₂ β₂ γ₂ δ₂ hU
      (memLp_two_of_isAffineFn (isAffineFn_armaStateFin _ _ _))
      (memLp_two_of_isAffineFn (isAffineFn_kfErrFin _ _ _ _ _ _))
      (memLp_two_of_isAffineFn (isAffineFn_wFin _))
      (memLp_two_of_isAffineFn (isAffineFn_zFin _)),
    cov_armaStateFin_lag_prop s c kW _ hU (t + 1) m htm hUW,
    cov_kfErrFin_lag_prop a c kW lam kZ hU (t + 1) m htm hUW hUZ,
    hUW ((t + 1) + m) htm (Nat.le_add_right _ _),
    hUZ ((t + 1) + m) htm (Nat.le_add_right _ _),
    hUS1, hUE1]
  ring

end FiniteHorizonMoments

/-! ### 3. Asymptotic stationarity of `(X_t, I_t)` and `(S_t, V_t, X_t, Y_t)` -/

section AsymptoticLimits

/-- In the stable pole regime `|c| < 1`, the ARMA state variance `armaStateVar c kW t`
converges as `t → ∞` to `K_W / (1 - c^2)`. -/
theorem tendsto_armaStateVar {c kW : ℝ} (hc : |c| < 1) :
    Filter.Tendsto (armaStateVar c kW) Filter.atTop (𝓝 (kW * (1 - c ^ 2)⁻¹)) := by
  have hcsq : |c ^ 2| < 1 := by
    rw [abs_pow]
    nlinarith [abs_nonneg c]
  exact tendsto_const_nhds.mul (hasSum_geometric_of_abs_lt_one hcsq).tendsto_sum_nat

private lemma continuousAt_kalmanGain {a c kW K lam kZ : ℝ}
    (hI : innovVar a c kW K lam kZ ≠ 0) :
    ContinuousAt (fun x ↦ kalmanGain a c kW x lam kZ) K := by
  have heq : (fun x ↦ kalmanGain a c kW x lam kZ) =
      fun x ↦ (kW + c * x * (lam + c - a)) / ((lam + c - a) ^ 2 * x + kZ + kW) := by
    ext x; rw [kalmanGain_apply, innovVar_apply]
  rw [heq]
  have hden : (lam + c - a) ^ 2 * K + kZ + kW ≠ 0 := by simpa [innovVar_apply] using hI
  have hnum : Continuous (fun x : ℝ ↦ kW + c * x * (lam + c - a)) :=
    continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const)
  have hdenC : Continuous (fun x : ℝ ↦ (lam + c - a) ^ 2 * x + kZ + kW) :=
    ((continuous_const.mul continuous_id).add continuous_const).add continuous_const
  exact hnum.continuousAt.div hdenC.continuousAt hden

private lemma continuousAt_errCoeff {a c kW K lam kZ : ℝ}
    (hI : innovVar a c kW K lam kZ ≠ 0) :
    ContinuousAt (fun x ↦ errCoeff a c kW x lam kZ) K := by
  have heq : (fun x ↦ errCoeff a c kW x lam kZ) =
      fun x ↦ c - kalmanGain a c kW x lam kZ * (lam + c - a) := by
    ext x; rw [errCoeff_apply]
  rw [heq]
  exact continuousAt_const.sub ((continuousAt_kalmanGain hI).mul continuousAt_const)

private lemma tendsto_errTrans_atTop {a c kW lam kZ : ℝ} (hkW : 0 < kW)
    (hp : (lam, kZ) ∈ admissibleSet a c kW) (m : ℕ) :
    Filter.Tendsto (fun t : ℕ ↦ errTrans a c kW lam kZ (t + 1) m) Filter.atTop
      (𝓝 ((errCoeff a c kW (uniqueStabilizingARE a c kW lam kZ) lam kZ) ^ m)) := by
  have hKInf : 0 ≤ uniqueStabilizingARE a c kW lam kZ :=
    uniqueStabilizingARE_nonneg hkW hp.1 hp.2.1 hp.2.2
  have hcont :
      ContinuousAt (fun x ↦ errCoeff a c kW x lam kZ) (uniqueStabilizingARE a c kW lam kZ) :=
    continuousAt_errCoeff (innovVar_pos hkW hKInf hp.1).ne'
  have htend0 : Filter.Tendsto (tiDreSeq a c kW 0 lam kZ) Filter.atTop
      (𝓝 (uniqueStabilizingARE a c kW lam kZ)) :=
    uniqueStabilizingARE_tendsto hkW hp.1 hp.2.1 hp.2.2 le_rfl
  induction m
  · simp
  · rename_i m ih
    have hshift : Filter.Tendsto (fun t : ℕ ↦ tiDreSeq a c kW 0 lam kZ ((t + 1) + m))
        Filter.atTop (𝓝 (uniqueStabilizingARE a c kW lam kZ)) := by
      have h1 := htend0.comp (Filter.tendsto_add_atTop_nat (1 + m))
      refine h1.congr fun t ↦ ?_
      dsimp only [Function.comp_apply]
      congr 1
      omega
    have hfac := hcont.tendsto.comp hshift
    simpa [errTrans_succ, pow_succ'] using hfac.mul ih

/-- Steady-state lag-`h` cross-covariance for arbitrary linear combinations `linComb4` of
`(S_t, E_t, W_t, Z_t)` under an admissible time-invariant strategy `(lam, kZ)`. -/
noncomputable def stationaryLinComb4Cov
    (a c kW lam kZ α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℝ) (h : ℕ) : ℝ :=
  let KInf := uniqueStabilizingARE a c kW lam kZ
  let FInf := errCoeff a c kW KInf lam kZ
  let MInf := kalmanGain a c kW KInf lam kZ
  Nat.casesOn h
    (α₁ * α₂ * (kW * (1 - c ^ 2)⁻¹) +
      (α₁ * β₂ + β₁ * α₂ + β₁ * β₂) * KInf +
      γ₁ * γ₂ * kW + δ₁ * δ₂ * kZ)
    (fun m ↦
      α₂ * c ^ m * (c * (α₁ * (kW * (1 - c ^ 2)⁻¹) + β₁ * KInf) + γ₁ * kW) +
        β₂ * FInf ^ m *
          (FInf * (α₁ + β₁) * KInf + (1 - MInf) * γ₁ * kW - MInf * δ₁ * kZ))

private lemma tendsto_cov_linComb4_of_alpha_zero {a c : ℝ} (s : ℝ) {kW lam kZ : ℝ}
    (hkW : 0 < kW) (hp : (lam, kZ) ∈ admissibleSet a c kW)
    (β₁ γ₁ δ₁ β₂ γ₂ δ₂ : ℝ) (h : ℕ) (N : ℕ → ℕ) (hN : ∀ t, t + h < N t) :
    Filter.Tendsto
      (fun t : ℕ ↦
        cov[linComb4 a c s kW lam kZ 0 β₁ γ₁ δ₁ ⟨t, by have := hN t; omega⟩,
            linComb4 a c s kW lam kZ 0 β₂ γ₂ δ₂ ⟨t + h, hN t⟩;
            seqProb (N t) kW (fun _ ↦ kZ)])
      Filter.atTop
      (𝓝 (stationaryLinComb4Cov a c kW lam kZ 0 β₁ γ₁ δ₁ 0 β₂ γ₂ δ₂ h)) := by
  have hKInf : 0 ≤ uniqueStabilizingARE a c kW lam kZ :=
    uniqueStabilizingARE_nonneg hkW hp.1 hp.2.1 hp.2.2
  have hIInf : innovVar a c kW (uniqueStabilizingARE a c kW lam kZ) lam kZ ≠ 0 :=
    (innovVar_pos hkW hKInf hp.1).ne'
  have htendK := uniqueStabilizingARE_tendsto hkW hp.1 hp.2.1 hp.2.2 le_rfl
  cases h
  · have heq : (fun t : ℕ ↦
        cov[linComb4 a c s kW lam kZ 0 β₁ γ₁ δ₁ ⟨t, by have := hN t; omega⟩,
            linComb4 a c s kW lam kZ 0 β₂ γ₂ δ₂ ⟨t + 0, hN t⟩;
            seqProb (N t) kW (fun _ ↦ kZ)]) =
        fun t : ℕ ↦
          (0 * β₂ + β₁ * 0 + β₁ * β₂) * tiDreSeq a c kW 0 lam kZ t +
            γ₁ * γ₂ * kW + δ₁ * δ₂ * kZ := by
      ext t
      have hfin : (⟨t + 0, hN t⟩ : Fin (N t)) = ⟨t, by have := hN t; omega⟩ := by
        ext; simp
      rw [hfin, cov_linComb4_same s hkW hp.1]
      ring
    rw [heq]
    dsimp only [stationaryLinComb4Cov]
    simpa using ((tendsto_const_nhds.mul htendK).add tendsto_const_nhds).add tendsto_const_nhds
  · rename_i m
    have heq : (fun t : ℕ ↦
        cov[linComb4 a c s kW lam kZ 0 β₁ γ₁ δ₁ ⟨t, by have := hN t; omega⟩,
            linComb4 a c s kW lam kZ 0 β₂ γ₂ δ₂ ⟨t + (m + 1), hN t⟩;
            seqProb (N t) kW (fun _ ↦ kZ)]) =
        fun t : ℕ ↦
          β₂ * errTrans a c kW lam kZ (t + 1) m *
            (errCoeff a c kW (tiDreSeq a c kW 0 lam kZ t) lam kZ * (0 + β₁) *
                tiDreSeq a c kW 0 lam kZ t +
              (1 - kalmanGain a c kW (tiDreSeq a c kW 0 lam kZ t) lam kZ) * γ₁ * kW -
              kalmanGain a c kW (tiDreSeq a c kW 0 lam kZ t) lam kZ * δ₁ * kZ) := by
      ext t
      rw [cov_linComb4_succ_lag s hkW hp.1]
      ring
    rw [heq]
    dsimp only [stationaryLinComb4Cov]
    have hF := (continuousAt_errCoeff hIInf).tendsto.comp htendK
    have hM := (continuousAt_kalmanGain hIInf).tendsto.comp htendK
    have hET := tendsto_errTrans_atTop hkW hp m
    have hinner := (((hF.mul (tendsto_const_nhds (x := 0 + β₁))).mul htendK).add
      ((((tendsto_const_nhds (x := (1 : ℝ))).sub hM).mul
        (tendsto_const_nhds (x := γ₁))).mul (tendsto_const_nhds (x := kW)))).sub
      ((hM.mul (tendsto_const_nhds (x := δ₁))).mul (tendsto_const_nhds (x := kZ)))
    simpa using (((tendsto_const_nhds (x := β₂)).mul hET).mul hinner)

private lemma tendsto_cov_linComb4_of_abs_lt_one {a c : ℝ} (hc : |c| < 1) (s : ℝ)
    {kW lam kZ : ℝ} (hkW : 0 < kW) (hp : (lam, kZ) ∈ admissibleSet a c kW)
    (α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℝ) (h : ℕ) (N : ℕ → ℕ) (hN : ∀ t, t + h < N t) :
    Filter.Tendsto
      (fun t : ℕ ↦
        cov[linComb4 a c s kW lam kZ α₁ β₁ γ₁ δ₁ ⟨t, by have := hN t; omega⟩,
            linComb4 a c s kW lam kZ α₂ β₂ γ₂ δ₂ ⟨t + h, hN t⟩;
            seqProb (N t) kW (fun _ ↦ kZ)])
      Filter.atTop
      (𝓝 (stationaryLinComb4Cov a c kW lam kZ α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ h)) := by
  have hKInf : 0 ≤ uniqueStabilizingARE a c kW lam kZ :=
    uniqueStabilizingARE_nonneg hkW hp.1 hp.2.1 hp.2.2
  have hIInf : innovVar a c kW (uniqueStabilizingARE a c kW lam kZ) lam kZ ≠ 0 :=
    (innovVar_pos hkW hKInf hp.1).ne'
  have htendK := uniqueStabilizingARE_tendsto hkW hp.1 hp.2.1 hp.2.2 le_rfl
  have htendS := tendsto_armaStateVar (kW := kW) hc
  cases h
  · have heq : (fun t : ℕ ↦
        cov[linComb4 a c s kW lam kZ α₁ β₁ γ₁ δ₁ ⟨t, by have := hN t; omega⟩,
            linComb4 a c s kW lam kZ α₂ β₂ γ₂ δ₂ ⟨t + 0, hN t⟩;
            seqProb (N t) kW (fun _ ↦ kZ)]) =
        fun t : ℕ ↦
          α₁ * α₂ * armaStateVar c kW t +
            (α₁ * β₂ + β₁ * α₂ + β₁ * β₂) * tiDreSeq a c kW 0 lam kZ t +
            γ₁ * γ₂ * kW + δ₁ * δ₂ * kZ := by
      ext t
      have hfin : (⟨t + 0, hN t⟩ : Fin (N t)) = ⟨t, by have := hN t; omega⟩ := by
        ext; simp
      rw [hfin, cov_linComb4_same s hkW hp.1]
    rw [heq]
    dsimp only [stationaryLinComb4Cov]
    exact ((((tendsto_const_nhds.mul htendS).add (tendsto_const_nhds.mul htendK)).add
      tendsto_const_nhds).add tendsto_const_nhds)
  · rename_i m
    have heq : (fun t : ℕ ↦
        cov[linComb4 a c s kW lam kZ α₁ β₁ γ₁ δ₁ ⟨t, by have := hN t; omega⟩,
            linComb4 a c s kW lam kZ α₂ β₂ γ₂ δ₂ ⟨t + (m + 1), hN t⟩;
            seqProb (N t) kW (fun _ ↦ kZ)]) =
        fun t : ℕ ↦
          α₂ * c ^ m * (c * (α₁ * armaStateVar c kW t + β₁ * tiDreSeq a c kW 0 lam kZ t) +
            γ₁ * kW) +
          β₂ * errTrans a c kW lam kZ (t + 1) m *
            (errCoeff a c kW (tiDreSeq a c kW 0 lam kZ t) lam kZ * (α₁ + β₁) *
                tiDreSeq a c kW 0 lam kZ t +
              (1 - kalmanGain a c kW (tiDreSeq a c kW 0 lam kZ t) lam kZ) * γ₁ * kW -
              kalmanGain a c kW (tiDreSeq a c kW 0 lam kZ t) lam kZ * δ₁ * kZ) := by
      ext t
      exact cov_linComb4_succ_lag s hkW hp.1 α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ t m (hN t)
    rw [heq]
    dsimp only [stationaryLinComb4Cov]
    have hF := (continuousAt_errCoeff hIInf).tendsto.comp htendK
    have hM := (continuousAt_kalmanGain hIInf).tendsto.comp htendK
    have hET := tendsto_errTrans_atTop hkW hp m
    have hterm1 := (tendsto_const_nhds (x := α₂ * c ^ m)).mul
      (((tendsto_const_nhds (x := c)).mul
        (((tendsto_const_nhds (x := α₁)).mul htendS).add
          ((tendsto_const_nhds (x := β₁)).mul htendK))).add
        (tendsto_const_nhds (x := γ₁ * kW)))
    have hinner := (((hF.mul (tendsto_const_nhds (x := α₁ + β₁))).mul htendK).add
      ((((tendsto_const_nhds (x := (1 : ℝ))).sub hM).mul
        (tendsto_const_nhds (x := γ₁))).mul (tendsto_const_nhds (x := kW)))).sub
      ((hM.mul (tendsto_const_nhds (x := δ₁))).mul (tendsto_const_nhds (x := kZ)))
    exact hterm1.add (((tendsto_const_nhds (x := β₂)).mul hET).mul hinner)

/-- Two-dimensional process `(X_t, I_t)` consisting of sequential channel input and Kalman
innovation at time `t`. -/
noncomputable def inputInnovVec {n : ℕ} (a c kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) (t : Fin n)
    (i : Fin 2) (ω : OmegaFin n) : ℝ :=
  Nat.casesOn i.val
    (kfInputFin a c kW lamSeq kZSeq t ω)
    (fun _ ↦ kfInnovFin a c kW lamSeq kZSeq t ω)

/-- Linear-combination coefficients in `(S_t, E_t, W_t, Z_t)` for `(X_t, I_t)`. -/
def inputInnovCoeff (a c lam : ℝ) (i : Fin 2) : ℝ × ℝ × ℝ × ℝ :=
  Nat.casesOn i.val (0, lam, 0, 1) (fun _ ↦ (0, lam + c - a, 1, 1))

private lemma inputInnovVec_eq_linComb4 {n : ℕ} (a c s kW lam kZ : ℝ) (t : Fin n) (i : Fin 2) :
    inputInnovVec a c kW (fun _ ↦ lam) (fun _ ↦ kZ) t i =
      let q := inputInnovCoeff a c lam i
      linComb4 a c s kW lam kZ q.1 q.2.1 q.2.2.1 q.2.2.2 t := by
  fin_cases i <;> ext ω <;>
    simp only [inputInnovVec, inputInnovCoeff, linComb4, kfInputFin_def, kfInnovFin_def] <;> ring

/-- Steady-state lag-`h` cross-covariance matrix of `(X_t, I_t)`. -/
noncomputable def stationaryInputInnovCov (a c kW lam kZ : ℝ) (h : ℕ) (i j : Fin 2) : ℝ :=
  let q₁ := inputInnovCoeff a c lam i
  let q₂ := inputInnovCoeff a c lam j
  stationaryLinComb4Cov a c kW lam kZ
    q₁.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2 q₂.1 q₂.2.1 q₂.2.2.1 q₂.2.2.2 h

/-- Theorem `\ref{thmf}` part (ii): for **all** `a, c ∈ ℝ`, `0 < kW`, and any admissible
time-invariant strategy `(lam, kZ) ∈ admissibleSet a c kW`, the joint process `(X_t, I_t)` has
exact zero mean at every finite time and its equal-time and lag-`h` cross-covariances converge
as `t → ∞` (along any horizon schedule `N t > t + h`) to the stationary cross-covariance
`stationaryInputInnovCov a c kW lam kZ h i j` independent of `t`, `s`, and `N`. -/
theorem thmf_part_ii_asymptotic_stationarity {a c kW lam kZ : ℝ} (hkW : 0 < kW)
    (hp : (lam, kZ) ∈ admissibleSet a c kW) :
    (∀ (n : ℕ) (t : Fin n) (i : Fin 2),
      ∫ ω, inputInnovVec a c kW (fun _ ↦ lam) (fun _ ↦ kZ) t i ω
        ∂seqProb n kW (fun _ ↦ kZ) = 0) ∧
    (∀ (h : ℕ) (i j : Fin 2) (N : ℕ → ℕ) (hN : ∀ t, t + h < N t),
      Filter.Tendsto
        (fun t : ℕ ↦
          cov[inputInnovVec a c kW (fun _ ↦ lam) (fun _ ↦ kZ) ⟨t, by have := hN t; omega⟩ i,
              inputInnovVec a c kW (fun _ ↦ lam) (fun _ ↦ kZ) ⟨t + h, hN t⟩ j;
              seqProb (N t) kW (fun _ ↦ kZ)])
        Filter.atTop
        (𝓝 (stationaryInputInnovCov a c kW lam kZ h i j))) := by
  refine ⟨fun n t i ↦ ?_, fun h i j N hN ↦ ?_⟩
  · fin_cases i
    · exact integral_kfInputFin a c kW (fun _ ↦ lam) (fun _ ↦ kZ) t
    · exact integral_kfInnovFin a c kW (fun _ ↦ lam) (fun _ ↦ kZ) t
  · have hq₁ : (inputInnovCoeff a c lam i).1 = 0 := by fin_cases i <;> rfl
    have hq₂ : (inputInnovCoeff a c lam j).1 = 0 := by fin_cases j <;> rfl
    have heq : (fun t : ℕ ↦
        cov[inputInnovVec a c kW (fun _ ↦ lam) (fun _ ↦ kZ) ⟨t, by have := hN t; omega⟩ i,
            inputInnovVec a c kW (fun _ ↦ lam) (fun _ ↦ kZ) ⟨t + h, hN t⟩ j;
            seqProb (N t) kW (fun _ ↦ kZ)]) =
        fun t : ℕ ↦
          cov[linComb4 a c 0 kW lam kZ 0
                (inputInnovCoeff a c lam i).2.1
                (inputInnovCoeff a c lam i).2.2.1
                (inputInnovCoeff a c lam i).2.2.2 ⟨t, by have := hN t; omega⟩,
              linComb4 a c 0 kW lam kZ 0
                (inputInnovCoeff a c lam j).2.1
                (inputInnovCoeff a c lam j).2.2.1
                (inputInnovCoeff a c lam j).2.2.2 ⟨t + h, hN t⟩;
              seqProb (N t) kW (fun _ ↦ kZ)] := by
      ext t
      rw [inputInnovVec_eq_linComb4 (s := 0), inputInnovVec_eq_linComb4 (s := 0)]
      dsimp only
      rw [hq₁, hq₂]
    rw [heq, stationaryInputInnovCov]
    rw [hq₁, hq₂]
    exact tendsto_cov_linComb4_of_alpha_zero 0 hkW hp _ _ _ _ _ _ h N hN

/-- Four-dimensional joint process `(S_t, V_t, X_t, Y_t)` consisting of ARMA state, ARMA noise,
channel input, and channel output at time `t`. -/
noncomputable def jointProcessVec {n : ℕ} (a c s kW : ℝ) (lamSeq kZSeq : ℕ → ℝ) (t : Fin n)
    (i : Fin 4) (ω : OmegaFin n) : ℝ :=
  Nat.casesOn i.val
    (armaStateFin s c t ω)
    (fun k ↦ Nat.casesOn k
      (armaNoiseFin a c s t ω)
      (fun k' ↦ Nat.casesOn k'
        (kfInputFin a c kW lamSeq kZSeq t ω)
        (fun _ ↦ kfOutputFin a c s kW lamSeq kZSeq t ω)))

/-- Linear-combination coefficients in `(S_t, E_t, W_t, Z_t)` for `(S_t, V_t, X_t, Y_t)`. -/
def jointProcessCoeff (a c lam : ℝ) (i : Fin 4) : ℝ × ℝ × ℝ × ℝ :=
  Nat.casesOn i.val
    (1, 0, 0, 0)
    (fun k ↦ Nat.casesOn k
      (c - a, 0, 1, 0)
      (fun k' ↦ Nat.casesOn k'
        (0, lam, 0, 1)
        (fun _ ↦ (c - a, lam, 1, 1))))

private lemma jointProcessVec_eq_linComb4 {n : ℕ} (a c s kW lam kZ : ℝ) (t : Fin n) (i : Fin 4) :
    jointProcessVec a c s kW (fun _ ↦ lam) (fun _ ↦ kZ) t i =
      let q := jointProcessCoeff a c lam i
      linComb4 a c s kW lam kZ q.1 q.2.1 q.2.2.1 q.2.2.2 t := by
  fin_cases i <;> ext ω <;>
    simp only [jointProcessVec, jointProcessCoeff, linComb4,
      armaNoiseFin_def, kfInputFin_def, kfOutputFin_def] <;> ring

/-- Steady-state lag-`h` cross-covariance matrix of `(S_t, V_t, X_t, Y_t)` in the stable pole
regime `|c| < 1`. -/
noncomputable def stationaryJointCov (a c kW lam kZ : ℝ) (h : ℕ) (i j : Fin 4) : ℝ :=
  let q₁ := jointProcessCoeff a c lam i
  let q₂ := jointProcessCoeff a c lam j
  stationaryLinComb4Cov a c kW lam kZ
    q₁.1 q₁.2.1 q₁.2.2.1 q₁.2.2.2 q₂.1 q₂.2.1 q₂.2.2.1 q₂.2.2.2 h

/-- Theorem `\ref{thmf}` part (i) and Problem `\ref{problem_1}` part (a)(i): in the stable pole
regime `|c| < 1`, for every initial state `s : ℝ`, `0 < kW`, and any admissible time-invariant
strategy `(lam, kZ) ∈ admissibleSet a c kW`, the joint process `(S_t, V_t, X_t, Y_t)` has means
converging to `0` and equal-time and lag-`h` cross-covariances converging as `t → ∞` (along any
horizon schedule `N t > t + h`) to the stationary cross-covariance
`stationaryJointCov a c kW lam kZ h i j` independent of `t`, `s`, and `N`. -/
theorem thmf_part_i_asymptotic_stationarity {a c : ℝ} (hc : |c| < 1) (s : ℝ) {kW lam kZ : ℝ}
    (hkW : 0 < kW) (hp : (lam, kZ) ∈ admissibleSet a c kW) :
    (∀ (i : Fin 4) (N : ℕ → ℕ) (hN : ∀ t, t < N t),
      Filter.Tendsto
        (fun t : ℕ ↦
          ∫ ω, jointProcessVec a c s kW (fun _ ↦ lam) (fun _ ↦ kZ) ⟨t, hN t⟩ i ω
            ∂seqProb (N t) kW (fun _ ↦ kZ))
        Filter.atTop (𝓝 0)) ∧
    (∀ (h : ℕ) (i j : Fin 4) (N : ℕ → ℕ) (hN : ∀ t, t + h < N t),
      Filter.Tendsto
        (fun t : ℕ ↦
          cov[jointProcessVec a c s kW (fun _ ↦ lam) (fun _ ↦ kZ) ⟨t, by have := hN t; omega⟩ i,
              jointProcessVec a c s kW (fun _ ↦ lam) (fun _ ↦ kZ) ⟨t + h, hN t⟩ j;
              seqProb (N t) kW (fun _ ↦ kZ)])
        Filter.atTop
        (𝓝 (stationaryJointCov a c kW lam kZ h i j))) := by
  have hcpow : Filter.Tendsto (fun t : ℕ ↦ c ^ t) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hc
  refine ⟨fun i N hN ↦ ?_, fun h i j N hN ↦ ?_⟩
  · fin_cases i
    · dsimp only
      have heq : (fun t : ℕ ↦
          ∫ ω, jointProcessVec a c s kW (fun _ ↦ lam) (fun _ ↦ kZ) ⟨t, hN t⟩ ⟨0, by decide⟩ ω
            ∂seqProb (N t) kW (fun _ ↦ kZ)) = fun t : ℕ ↦ c ^ t * s := by
        ext t; exact integral_armaStateFin s c kW (fun _ ↦ kZ) ⟨t, hN t⟩
      rw [heq]
      simpa using hcpow.mul tendsto_const_nhds
    · dsimp only
      have heq : (fun t : ℕ ↦
          ∫ ω, jointProcessVec a c s kW (fun _ ↦ lam) (fun _ ↦ kZ) ⟨t, hN t⟩ ⟨1, by decide⟩ ω
            ∂seqProb (N t) kW (fun _ ↦ kZ)) = fun t : ℕ ↦ (c - a) * c ^ t * s := by
        ext t; exact integral_armaNoiseFin a c s kW (fun _ ↦ kZ) ⟨t, hN t⟩
      rw [heq]
      simpa using (tendsto_const_nhds.mul hcpow).mul tendsto_const_nhds
    · dsimp only
      have heq : (fun t : ℕ ↦
          ∫ ω, jointProcessVec a c s kW (fun _ ↦ lam) (fun _ ↦ kZ) ⟨t, hN t⟩ ⟨2, by decide⟩ ω
            ∂seqProb (N t) kW (fun _ ↦ kZ)) = fun _ : ℕ ↦ 0 := by
        ext t; exact integral_kfInputFin a c kW (fun _ ↦ lam) (fun _ ↦ kZ) ⟨t, hN t⟩
      rw [heq]
      exact tendsto_const_nhds
    · dsimp only
      have heq : (fun t : ℕ ↦
          ∫ ω, jointProcessVec a c s kW (fun _ ↦ lam) (fun _ ↦ kZ) ⟨t, hN t⟩ ⟨3, by decide⟩ ω
            ∂seqProb (N t) kW (fun _ ↦ kZ)) = fun t : ℕ ↦ (c - a) * c ^ t * s := by
        ext t; exact integral_kfOutputFin a c s kW (fun _ ↦ lam) (fun _ ↦ kZ) ⟨t, hN t⟩
      rw [heq]
      simpa using (tendsto_const_nhds.mul hcpow).mul tendsto_const_nhds
  · have heq : (fun t : ℕ ↦
        cov[jointProcessVec a c s kW (fun _ ↦ lam) (fun _ ↦ kZ) ⟨t, by have := hN t; omega⟩ i,
            jointProcessVec a c s kW (fun _ ↦ lam) (fun _ ↦ kZ) ⟨t + h, hN t⟩ j;
            seqProb (N t) kW (fun _ ↦ kZ)]) =
        fun t : ℕ ↦
          cov[linComb4 a c s kW lam kZ
                (jointProcessCoeff a c lam i).1
                (jointProcessCoeff a c lam i).2.1
                (jointProcessCoeff a c lam i).2.2.1
                (jointProcessCoeff a c lam i).2.2.2 ⟨t, by have := hN t; omega⟩,
              linComb4 a c s kW lam kZ
                (jointProcessCoeff a c lam j).1
                (jointProcessCoeff a c lam j).2.1
                (jointProcessCoeff a c lam j).2.2.1
                (jointProcessCoeff a c lam j).2.2.2 ⟨t + h, hN t⟩;
              seqProb (N t) kW (fun _ ↦ kZ)] := by
      ext t
      rw [jointProcessVec_eq_linComb4, jointProcessVec_eq_linComb4]
    rw [heq]
    exact tendsto_cov_linComb4_of_abs_lt_one hc s hkW hp _ _ _ _ _ _ _ _ h N hN

end AsymptoticLimits

end Papers.arxiv_2106_04969
