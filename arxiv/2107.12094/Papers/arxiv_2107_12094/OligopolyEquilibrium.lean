module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Herdegen, Johannes Muhle-Karbe,
   Florian Stebegg, "Liquidity Provision with Adverse Selection and Inventory Costs",
   arXiv:2107.12094 (v1), https://arxiv.org/abs/2107.12094. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2107_12094.ClientHeterogeneous
public import Papers.arxiv_2107_12094.ClientSymmetric
public import Papers.arxiv_2107_12094.ConditionalExamples
public import Papers.arxiv_2107_12094.ConditionalPayoff
public import Papers.arxiv_2107_12094.Defs
public import Papers.arxiv_2107_12094.Monopolist
public import Papers.arxiv_2107_12094.OligopolyEquilibriumFubini
public import Papers.arxiv_2107_12094.OligopolyEquilibriumPointwise
public import Papers.arxiv_2107_12094.OligopolyNecessary
public import Papers.arxiv_2107_12094.OligopolyODEExistence
public import Papers.arxiv_2107_12094.OligopolyODEUniqueness

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Verification Theorem, Monopoly Comparison, and Non-Vacuity (`arXiv:2107.12094`)

Formalizes Verification Theorem 2.19 (`\label{thm:oli:ex}`, `July26.tex:436-439`, proof
`1120-1279`), the Figure 2.3 monopoly-vs-oligopoly comparison at `γd = 0` (`July26.tex:472`),
and explicit joint Gaussian non-vacuity witnesses (`AssType ∧ AssGOli ∧ AssFOli`).

## Main declarations

- `thm_oli_ex_of_barrier`, `thm_oli_ex_of_assODEEx`, `thm_oli_ex_of_assType_of_sol`,
  `thm_oli_ex_of_assType`, `existsUnique_symmetricNashEquilibrium_of_assODEEx`,
  `existsUnique_symmetricNashEquilibrium_of_assType`: Verification Theorem 2.19
  (`\label{thm:oli:ex}`) under barrier, Appendix B, and standing `AssType` hypotheses.
- `monMarginal_eq_odeLowerMinus_zero_gammaD`, `monMarginal_eq_odeUpperPlus_zero_gammaD`,
  `strict_barrier_limits_at_zero`, `monMarginal_vs_oliMarginal_zero_gammaD`,
  `monMarginal_vs_oliMarginal_zero_gammaD_of_assType`: Figure 2.3 comparison at `γd = 0`
  (tighter marginal prices, strictly narrower bid-ask spread, and strictly lower aggregate price
  `K * P_*(n / K) < P_mon(n)` for `n ≠ 0`).
- `exists_symmetricNashEquilibrium_gaussian_joint`,
  `exists_monopolyComparison_gaussian_zero_gammaD`, `exists_assODEEx_gaussian_joint`:
  explicit joint Gaussian non-vacuity witnesses.

## Source correspondence

`July26.tex` (`arXiv:2107.12094v1`):
- Verification Theorem 2.19 (`\label{thm:oli:ex}`, `436-439`, proof `1120-1279`) using repaired
  `AssFOli` (`\label{ass:f:oli}`, see `Papers/arxiv-2107.12094/README.md`).
- Figure 2.3 comparison (`472`): `monMarginal_vs_oliMarginal_zero_gammaD`.
-/

public section

open Filter intervalIntegral MeasureTheory ProbabilityTheory Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2107_12094

section VerificationTheorems

/-- `AssFOli` depends on `p` only through its one-sided limits at `0-` and `0+`, so it is
invariant under agreement on `{0}ᶜ`. -/
theorem assFOli_congr_eqOn {γc γd : ℝ} {f g p₁ p₂ : ℝ → ℝ} (heq : Set.EqOn p₁ p₂ ({0}ᶜ)) :
    AssFOli γc γd f g p₁ ↔ AssFOli γc γd f g p₂ := by
  have hL : limUnder (𝓝[<] 0) p₁ = limUnder (𝓝[<] 0) p₂ := by
    rw [limUnder, limUnder, Filter.map_congr (eventually_nhdsWithin_of_forall fun _ hx ↦
      heq (mem_Iio.mp hx).ne)]
  have hR : limUnder (𝓝[>] 0) p₁ = limUnder (𝓝[>] 0) p₂ := by
    rw [limUnder, limUnder, Filter.map_congr (eventually_nhdsWithin_of_forall fun _ hx ↦
      heq (mem_Ioi.mp hx).ne')]
  rw [assFOli_def, assFOli_def, hL, hR]

private lemma isOligopolyODESol_of_scale_inv {K : ℕ} {γc γd : ℝ} {f g q : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hq : IsOligopolyODESol K γc γd (fun y ↦ c⁻¹ * f y) g q) :
    IsOligopolyODESol K γc γd f g q := by
  have hF (u : ℝ) : effCDF (fun y ↦ c⁻¹ * f y) u / (c⁻¹ * f u) = effCDF f u / f u := by
    rw [effCDF_def, effCDF_def, MeasureTheory.integral_const_mul]
    rcases eq_or_ne (f u) 0 with h0 | h0
    · simp [h0]
    · field_simp [hc.ne', h0]
  have hFb (u : ℝ) : effSurvival (fun y ↦ c⁻¹ * f y) u / (c⁻¹ * f u) = effSurvival f u / f u := by
    rw [effSurvival_def, effSurvival_def, MeasureTheory.integral_const_mul]
    rcases eq_or_ne (f u) 0 with h0 | h0
    · simp [h0]
    · field_simp [hc.ne', h0]
  rcases isOligopolyODESol_iff.mp hq with ⟨hsm, hcd, hM, hP⟩
  refine isOligopolyODESol_iff.mpr ⟨hsm, hcd, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · simpa only [odeDenMinus_def, hF] using hM n hn
  · simpa only [odeDenPlus_def, hFb] using hP n hn

/-- Any ODE solution satisfying `ODEBarrierHypotheses`, `y² f ∈ L¹`, and `AssFOli` induces a
symmetric Nash equilibrium `P_*(n) = ∫_0^n p(x) dx`. -/
theorem isSymmetricNashEquilibrium_integral_of_barrier {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    {δ Cg Cf : ℝ} (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) :
    let Pstar : ℝ → ℝ := fun n ↦ ∫ x in (0 : ℝ)..n, p x
    IsSymmetricNashEquilibrium K γc γd f g Pstar ∧ ∀ n ≠ 0, deriv Pstar n = p n := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨hK, hγc, _⟩
  rcases isOligopolyODESol_iff.mp hp with ⟨hsm, hcd, _⟩
  exact ⟨isSymmetricNashEquilibrium_iff.mpr ⟨isAdmissible_integral_odeSol hK hγc hp,
    fun P1 hcomp ↦ dealerPayoffOli_le_self_of_barrier hB hf2_int hp hFOli hcomp⟩,
    fun _ hn ↦ deriv_integral_odeSol hsm hcd hn⟩

/-- Under `ODEBarrierHypotheses`, `y² f ∈ L¹`, and `AssODEUni`, every symmetric Nash equilibrium
coincides with `P_*(n) = ∫_0^n p(x) dx` for any ODE solution `p`. -/
theorem eq_of_isSymmetricNashEquilibrium_of_barrier {K : ℕ} {γc γd : ℝ} {f g p P : ℝ → ℝ}
    {δ Cg Cf : ℝ} (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hUni : AssODEUni K γc γd f g)
    (hp : IsOligopolyODESol K γc γd f g p) (hNE : IsSymmetricNashEquilibrium K γc γd f g P) :
    P = fun n ↦ ∫ x in (0 : ℝ)..n, p x := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨hK, hγc, _⟩
  obtain ⟨hc, hf1_one, hf1_sq, _, _, _, _, hB1, _, _⟩ := scale_barrier_props (p := p) hB hf2_int
  let f₁ := fun y ↦ (∫ t, f t)⁻¹ * f y
  have hNE1 : IsSymmetricNashEquilibrium K γc γd f₁ g P := by
    rw [isSymmetricNashEquilibrium_iff] at hNE ⊢
    refine ⟨hNE.1, fun P1 hcomp ↦ dealerPayoffOli_smul_pos_le hc ?_⟩
    have hf_eq : (fun y ↦ (∫ t, f t) * f₁ y) = f := funext fun y ↦ by
      dsimp only [f₁]; field_simp [hc.ne']
    rw [hf_eq]
    exact hNE.2 P1 hcomp
  have hsol1 := lem_oli_unique_of_assMon hK hγc (assG_of_barrier hB1)
    (assMon_of_barrier hB1 hf1_one hf1_sq) hNE1
  have hsol : IsOligopolyODESol K γc γd f g (deriv P) :=
    isOligopolyODESol_of_scale_inv hc hsol1
  have heq : Set.EqOn (deriv P) p ({0}ᶜ) := odeSol_unique_of_barrier hB hUni hsol hp
  rcases isOligopolyODESol_iff.mp hp with ⟨hsm, hcd, _⟩
  exact eq_of_isPriceSchedule_eqOn_deriv
    (isSymmetricNashEquilibrium_iff.mp hNE).1.isPriceSchedule
    (isPriceSchedule_integral_odeSol hp) fun n hn ↦
      (heq hn).trans (deriv_integral_odeSol hsm hcd hn).symm

/-- **Verification Theorem (`\label{thm:oli:ex}`, barrier form)**: under `ODEBarrierHypotheses`,
`y² f ∈ L¹`, `AssODEUni`, and `AssFOli` for an ODE solution `p`, `P_*(n) = ∫_0^n p(x) dx` is the
unique symmetric Nash equilibrium. -/
theorem thm_oli_ex_of_barrier {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hUni : AssODEUni K γc γd f g)
    (hp : IsOligopolyODESol K γc γd f g p) (hFOli : AssFOli γc γd f g p) :
    let Pstar : ℝ → ℝ := fun n ↦ ∫ x in (0 : ℝ)..n, p x
    IsSymmetricNashEquilibrium K γc γd f g Pstar ∧
      (∀ Q : ℝ → ℝ, IsSymmetricNashEquilibrium K γc γd f g Q → Q = Pstar) ∧
      ∀ n ≠ 0, deriv Pstar n = p n := by
  obtain ⟨hNE, hd⟩ := isSymmetricNashEquilibrium_integral_of_barrier hB hf2_int hp hFOli
  exact ⟨hNE, fun Q hQ ↦ eq_of_isSymmetricNashEquilibrium_of_barrier hB hf2_int hUni hp hQ, hd⟩

/-- **Verification Theorem 2.19 (`\label{thm:oli:ex}`, Appendix B form)**: under `AssODEEx`,
`AssODEUni`, gap monotonicity on `[y_-, z0]` and `[z0, y_+]`, `f, y²f ∈ L¹`, and `AssFOli`, there
exists a unique symmetric Nash equilibrium `P_*(n) = ∫_0^n p(x) dx` where `p` is the unique
solution to the oligopoly ODE (`July26.tex:1120-1279`). -/
theorem thm_oli_ex_of_assODEEx {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hγd : 0 ≤ γd) (hf_int : Integrable f volume)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hEx : AssODEEx K γc γd f g)
    (hGapM : ∀ y ∈ Set.Icc (sInf {u : ℝ | effCDF f u / f u + u - g u = 0})
        (Function.invFun (fun u : ℝ ↦ u - g u) 0),
      0 < 1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y)
    (hGapP : ∀ y ∈ Set.Icc (Function.invFun (fun u : ℝ ↦ u - g u) 0)
        (sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}),
      0 < 1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y)
    (hUni : AssODEUni K γc γd f g)
    (hFOli : ∀ p : ℝ → ℝ, IsOligopolyODESol K γc γd f g p → AssFOli γc γd f g p) :
    ∃ p : ℝ → ℝ, IsOligopolyODESol K γc γd f g p ∧
      (∀ q : ℝ → ℝ, IsOligopolyODESol K γc γd f g q → Set.EqOn q p ({0}ᶜ)) ∧
      let Pstar : ℝ → ℝ := fun n ↦ ∫ x in (0 : ℝ)..n, p x
      IsSymmetricNashEquilibrium K γc γd f g Pstar ∧
        (∀ Q : ℝ → ℝ, IsSymmetricNashEquilibrium K γc γd f g Q → Q = Pstar) ∧
        ∀ n ≠ 0, deriv Pstar n = p n := by
  obtain ⟨δ, Cg, Cf, _, hB⟩ :=
    assODEEx_satisfies_barrier_hypotheses hK hγc hγd hf_int hEx hGapM hGapP
  obtain ⟨p, hp_sol, _⟩ := exists_oligopolyODESol_of_barrier hB
  obtain ⟨hNE, huniq, hd⟩ := thm_oli_ex_of_barrier hB hf2_int hUni hp_sol (hFOli p hp_sol)
  exact ⟨p, hp_sol, fun q hq ↦ odeSol_unique_of_barrier hB hUni hq hp_sol, hNE, huniq, hd⟩

/-- **Existence and Uniqueness under Appendix B assumptions**: bundled `∃!` symmetric Nash
equilibrium under `AssODEEx`, gap monotonicity, `AssODEUni`, and `AssFOli`. -/
theorem existsUnique_symmetricNashEquilibrium_of_assODEEx {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hγd : 0 ≤ γd) (hf_int : Integrable f volume)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hEx : AssODEEx K γc γd f g)
    (hGapM : ∀ y ∈ Set.Icc (sInf {u : ℝ | effCDF f u / f u + u - g u = 0})
        (Function.invFun (fun u : ℝ ↦ u - g u) 0),
      0 < 1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y)
    (hGapP : ∀ y ∈ Set.Icc (Function.invFun (fun u : ℝ ↦ u - g u) 0)
        (sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}),
      0 < 1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y)
    (hUni : AssODEUni K γc γd f g)
    (hFOli : ∀ p : ℝ → ℝ, IsOligopolyODESol K γc γd f g p → AssFOli γc γd f g p) :
    ∃! Pstar : ℝ → ℝ, IsSymmetricNashEquilibrium K γc γd f g Pstar := by
  obtain ⟨_, _, _, hNE, huniq, _⟩ :=
    thm_oli_ex_of_assODEEx hK hγc hγd hf_int hf2_int hEx hGapM hGapP hUni hFOli
  exact ⟨_, hNE, huniq⟩

/-- **Verification Theorem 2.19 (`\label{thm:oli:ex}`, explicit-solution form)**
(`July26.tex:436-439`): given Assumptions `\ref{ass:type}`, `\ref{ass:g:oli}`, and an ODE
solution `p` satisfying `\ref{ass:f:oli}`, `P_*(n) = ∫_0^n p(x) dx` is the unique symmetric Nash
equilibrium for `K` dealers. -/
theorem thm_oli_ex_of_assType_of_sol {Ω : Type*} [MeasurableSpace Ω]
    {fM fS : ℝ → ℝ} {ε S M : Ω → ℝ} {μ : Measure Ω} {K : ℕ} {γc γd : ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hγd : 0 ≤ γd) (htype : AssType fM fS ε S M μ)
    (hg : AssGOli (condMean fM fS γc)) {p : ℝ → ℝ}
    (hp : IsOligopolyODESol K γc γd (effDensity fM fS γc) (condMean fM fS γc) p)
    (hFOli : AssFOli γc γd (effDensity fM fS γc) (condMean fM fS γc) p) :
    let Pstar : ℝ → ℝ := fun n ↦ ∫ x in (0 : ℝ)..n, p x
    IsSymmetricNashEquilibrium K γc γd (effDensity fM fS γc) (condMean fM fS γc) Pstar ∧
      (∀ Q : ℝ → ℝ,
        IsSymmetricNashEquilibrium K γc γd (effDensity fM fS γc) (condMean fM fS γc) Q →
          Q = Pstar) ∧
      ∀ n ≠ 0, deriv Pstar n = p n := by
  obtain ⟨_, _, hB⟩ :=
    assType_assGOli_satisfies_barrier_hypotheses (γd := γd) hK hγc hγd htype hg
  have hUni := assODEUni_of_assType_assGOli (K := K) (γd := γd) hγc htype hg
  exact thm_oli_ex_of_barrier hB (integrable_pow_mul_effDensity htype hγc 2) hUni hp hFOli

/-- **Verification Theorem 2.19 (`\label{thm:oli:ex}`, full `AssType` form)**
(`July26.tex:436-439`): under Assumptions `\ref{ass:type}`, `\ref{ass:g:oli}`, and
`\ref{ass:f:oli}`, there exists a unique ODE solution `p` on `{0}ᶜ` and `P_*(n) = ∫_0^n p(x) dx`
is the unique symmetric Nash equilibrium for `K ≥ 2` dealers. -/
theorem thm_oli_ex_of_assType {Ω : Type*} [MeasurableSpace Ω]
    {fM fS : ℝ → ℝ} {ε S M : Ω → ℝ} {μ : Measure Ω} {K : ℕ} {γc γd : ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hγd : 0 ≤ γd) (htype : AssType fM fS ε S M μ)
    (hg : AssGOli (condMean fM fS γc))
    (hFOli : ∀ p : ℝ → ℝ,
      IsOligopolyODESol K γc γd (effDensity fM fS γc) (condMean fM fS γc) p →
        AssFOli γc γd (effDensity fM fS γc) (condMean fM fS γc) p) :
    let f := effDensity fM fS γc; let g := condMean fM fS γc
    ∃ p : ℝ → ℝ, IsOligopolyODESol K γc γd f g p ∧
      (∀ q : ℝ → ℝ, IsOligopolyODESol K γc γd f g q → Set.EqOn q p ({0}ᶜ)) ∧
      let Pstar : ℝ → ℝ := fun n ↦ ∫ x in (0 : ℝ)..n, p x
      IsSymmetricNashEquilibrium K γc γd f g Pstar ∧
        (∀ Q : ℝ → ℝ, IsSymmetricNashEquilibrium K γc γd f g Q → Q = Pstar) ∧
        ∀ n ≠ 0, deriv Pstar n = p n := by
  obtain ⟨p, hp_sol, hp_uniq, _⟩ := thm_ODE_of_assType (K := K) (γd := γd) hK hγc hγd htype hg
  obtain ⟨hNE, huniq, hd⟩ :=
    thm_oli_ex_of_assType_of_sol hK hγc hγd htype hg hp_sol (hFOli p hp_sol)
  exact ⟨p, hp_sol, hp_uniq, hNE, huniq, hd⟩

/-- **Existence and Uniqueness of Symmetric Nash Equilibrium (`\label{thm:oli:ex}`)**: under
Assumptions `\ref{ass:type}`, `\ref{ass:g:oli}`, and `\ref{ass:f:oli}`, there exists a unique
symmetric Nash equilibrium `P_*` for `K ≥ 2` dealers (`July26.tex:436-439`). -/
theorem existsUnique_symmetricNashEquilibrium_of_assType {Ω : Type*} [MeasurableSpace Ω]
    {fM fS : ℝ → ℝ} {ε S M : Ω → ℝ} {μ : Measure Ω} {K : ℕ} {γc γd : ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hγd : 0 ≤ γd) (htype : AssType fM fS ε S M μ)
    (hg : AssGOli (condMean fM fS γc))
    (hFOli : ∀ p : ℝ → ℝ,
      IsOligopolyODESol K γc γd (effDensity fM fS γc) (condMean fM fS γc) p →
        AssFOli γc γd (effDensity fM fS γc) (condMean fM fS γc) p) :
    ∃! Pstar : ℝ → ℝ,
      IsSymmetricNashEquilibrium K γc γd (effDensity fM fS γc) (condMean fM fS γc) Pstar := by
  obtain ⟨_, _, _, hNE, huniq, _⟩ := thm_oli_ex_of_assType hK hγc hγd htype hg hFOli
  exact ⟨_, hNE, huniq⟩

end VerificationTheorems

section MonopolyComparison

private lemma eff_derivs_of_cd {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f) (hf_pos : ∀ y, 0 < f y)
    (hf_int : Integrable f volume) :
    (∀ x, 0 < effCDF f x) ∧ (∀ x, 0 < effSurvival f x) ∧
      (∀ y, HasDerivAt (effCDF f) (f y) y) ∧ (∀ y, HasDerivAt (effSurvival f) (-f y) y) ∧
      ContDiff ℝ 1 (effCDF f) ∧ ContDiff ℝ 1 (effSurvival f) := by
  have hf_cont := hf_cd.continuous
  have hsum (x : ℝ) : effCDF f x + effSurvival f x = ∫ y, f y := by
    rw [effCDF_def, effSurvival_def, ← compl_Iic, integral_add_compl measurableSet_Iic hf_int]
  have hpos_set {s : Set ℝ} {a b : ℝ} (hab : a < b) (hs : Ioc a b ⊆ s) : 0 < ∫ y in s, f y := by
    obtain ⟨m, _, hm⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hf_cont.continuousOn
    refine ((mul_pos (sub_pos.mpr hab) (hf_pos m)).trans_le ?_).trans_le
      (setIntegral_mono_set hf_int.integrableOn (ae_of_all _ fun y ↦ (hf_pos y).le)
        (Eventually.of_forall hs))
    rw [← smul_eq_mul, ← Real.volume_real_Ioc_of_le hab.le, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hf_int.integrableOn measurableSet_Ioc fun _ hy ↦ hm (Ioc_subset_Icc_self hy)
  have hFd (y : ℝ) : HasDerivAt (effCDF f) (f y) y := by
    have heq : effCDF f = fun t ↦ effCDF f 0 + ∫ x in (0 : ℝ)..t, f x := funext fun t ↦ by
      rw [effCDF_def, effCDF_def]
      rcases le_total 0 t with ht | ht
      · rw [← Iic_union_Ioc_eq_Iic ht, setIntegral_union (Iic_disjoint_Ioc le_rfl)
          measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn,
          intervalIntegral.integral_of_le ht]
      · have h0 := setIntegral_union (Iic_disjoint_Ioc (a := t) (b := t) (c := 0) le_rfl)
          measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn
        rw [Iic_union_Ioc_eq_Iic ht] at h0
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]; linarith
    exact heq ▸ (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 y)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hf_cont.continuousAt).const_add _
  have hFbd (y : ℝ) : HasDerivAt (effSurvival f) (-f y) y :=
    (show effSurvival f = fun t ↦ (∫ x, f x) - effCDF f t from
      funext fun t ↦ eq_sub_of_add_eq' (hsum t)) ▸ (hFd y).const_sub _
  have hcd_mk {h h' : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (h' x) x) (hc : Continuous h') :
      ContDiff ℝ 1 h := contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt,
    (funext fun x ↦ (hd x).deriv).symm ▸ hc⟩
  exact ⟨fun x ↦ effCDF_def f x ▸ hpos_set (sub_one_lt x) Ioc_subset_Iic_self,
    fun x ↦ effSurvival_def f x ▸ hpos_set (lt_add_one x) Ioc_subset_Ioi_self,
    hFd, hFbd, hcd_mk hFd hf_cont, hcd_mk hFbd hf_cont.neg⟩

private lemma mvt_lower_of_hasDerivAt {φ φ' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn φ (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt φ (φ' x) x)
    (hle : ∀ x ∈ Ioo a b, M ≤ φ' x) : M * (b - a) ≤ φ b - φ a := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hc hd
  have hdiff : φ b - φ a = φ' ξ * (b - a) :=
    (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq.symm
  linarith [mul_le_mul_of_nonneg_right (hle ξ hξ) (sub_nonneg.mpr hab)]

/-- At `γd = 0`, the monopolist's left marginal price `monMarginal γc 0 f g n` equals the
oligopoly lower barrier `odeLowerMinus K γc 0 f g (n / K)` (`July26.tex:472`). -/
theorem monMarginal_eq_odeLowerMinus_zero_gammaD {K : ℕ} {γc : ℝ} {f g : ℝ → ℝ}
    {δ Cg Cf : ℝ} (hB : ODEBarrierHypotheses K γc 0 f g δ Cg Cf) {n : ℝ} (hn : n < 0) :
    monMarginal γc 0 f g n = odeLowerMinus K γc 0 f g (n / (K : ℝ)) := by
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨hK, hγc, _, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, _, _, hfM_bnd, _⟩
  obtain ⟨_, _, hFd, _, hF_cd, _⟩ := eff_derivs_of_cd hf_cd hf_pos hf_int
  have hfd := hf_cd.differentiable one_ne_zero; have hgd := hg_cd.differentiable one_ne_zero
  have hv_s := odeLowerMinus_props hB; have hw_s := odeUpperMinus_props hB
  let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
  let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
  let φM : ℝ → ℝ := fun u ↦ effCDF f u / f u + u - g u
  have hyM_lt : yMinus < z0 := by
    have h := (hv_s.2.2.1 0 le_rfl).1; rw [hv_s.1, hw_s.2.1] at h; exact h
  have hyM_eq : φM yMinus = 0 := by
    have h := (hv_s.2.2.1 0 le_rfl).2.2
    rw [hv_s.1, odeDenMinus_def, odeNumA_apply] at h
    simp only [mul_zero, add_zero, zero_sub] at h
    change effCDF f yMinus / f yMinus + yMinus - g yMinus = 0; linarith
  have hφM_cd : ContDiff ℝ 1 φM :=
    ((hF_cd.div hf_cd fun u ↦ (hf_pos u).ne').add contDiff_id).sub hg_cd
  have hφM_d (y : ℝ) : HasDerivAt φM (1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y) y := by
    have hq := ((hFd y).fun_div (hfd y).hasDerivAt (hf_pos y).ne').differentiableAt.hasDerivAt
    exact ((hq.fun_add (hasDerivAt_id y)).fun_sub (hgd y).hasDerivAt).congr_deriv (by ring)
  have hφM_sm : StrictMonoOn φM (Iic z0) :=
    strictMonoOn_of_deriv_pos (convex_Iic z0) hφM_cd.continuous.continuousOn fun y hy ↦ by
      rw [(hφM_d y).deriv]; exact hδ.trans_le (hfM_bnd y (interior_subset hy)).1
  let a := yMinus + (γc * n) / δ
  have ha_lt : a ≤ yMinus := by
    have h1 : (γc * n) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      hγc.le hn.le) hδ.le
    dsimp [a]; linarith
  have hMVT := mvt_lower_of_hasDerivAt ha_lt hφM_cd.continuous.continuousOn
    (fun y _ ↦ hφM_d y) fun y hy ↦ (hfM_bnd y (hy.2.le.trans hyM_lt.le)).1
  have hδ_mul : δ * (yMinus - a) = -(γc * n) := by
    dsimp [a]; rw [show yMinus - (yMinus + γc * n / δ) = -(γc * n / δ) by ring]
    field_simp [hδ.ne']
  have hex_M : ∃ y ∈ Iic yMinus, φM y = γc * n := by
    have hmem : γc * n ∈ φM '' Icc a yMinus :=
      intermediate_value_Icc ha_lt hφM_cd.continuous.continuousOn
        ⟨by linarith, by rw [hyM_eq]; exact (mul_neg_of_pos_of_neg hγc hn).le⟩
    obtain ⟨y, hy_mem, hy_eq⟩ := hmem
    exact ⟨y, hy_mem.2, hy_eq⟩
  have hinv_eq : monLeftInv f g (γc * n) = Function.invFunOn φM (Iic yMinus) (γc * n) := by
    rw [monLeftInv_def, show monLeftFun f g = φM from funext fun u ↦ monLeftFun_apply f g u]
  let y₁ := Function.invFunOn φM (Iic yMinus) (γc * n)
  have hy₁_mem : y₁ ∈ Iic z0 := (Function.invFunOn_mem hex_M).trans hyM_lt.le
  have hy₁_eq : φM y₁ = γc * n := Function.invFunOn_eq hex_M
  have hex_z0 : ∃ y ∈ Iic z0, φM y = γc * n := ⟨y₁, hy₁_mem, hy₁_eq⟩
  have hy_inj : y₁ = Function.invFunOn φM (Iic z0) (γc * n) :=
    hφM_sm.injOn hy₁_mem (Function.invFunOn_mem hex_z0)
      (hy₁_eq.trans (Function.invFunOn_eq hex_z0).symm)
  have hK_ne : (K : ℝ) ≠ 0 := by positivity
  rw [monMarginal_of_neg hn, zero_add, odeLowerMinus_def]
  have hmul1 : (0 + (K : ℝ) * γc) * (n / (K : ℝ)) = γc * n := by field_simp [hK_ne]; ring
  have hmul2 : (K : ℝ) * γc * (n / (K : ℝ)) = γc * n := by field_simp [hK_ne]
  rw [hmul1, hmul2, hinv_eq]; dsimp only [y₁] at hy_inj; rw [hy_inj]

/-- At `γd = 0`, the monopolist's right marginal price `monMarginal γc 0 f g n` equals the
oligopoly upper barrier `odeUpperPlus K γc 0 f g (n / K)` (`July26.tex:472`). -/
theorem monMarginal_eq_odeUpperPlus_zero_gammaD {K : ℕ} {γc : ℝ} {f g : ℝ → ℝ}
    {δ Cg Cf : ℝ} (hB : ODEBarrierHypotheses K γc 0 f g δ Cg Cf) {n : ℝ} (hn : 0 < n) :
    monMarginal γc 0 f g n = odeUpperPlus K γc 0 f g (n / (K : ℝ)) := by
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨hK, hγc, _, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, _, _, _, hfP_bnd⟩
  obtain ⟨_, _, _, hFbd, _, hFb_cd⟩ := eff_derivs_of_cd hf_cd hf_pos hf_int
  have hfd := hf_cd.differentiable one_ne_zero; have hgd := hg_cd.differentiable one_ne_zero
  have hvP_s := odeUpperPlus_props hB; have hw_s := odeUpperMinus_props hB
  let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
  let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
  let φP : ℝ → ℝ := fun u ↦ -(effSurvival f u / f u) + u - g u
  have hz0_lt : z0 < yPlus := by
    have h := (hvP_s.2.2.1 0 le_rfl).1; rw [hvP_s.1, hw_s.1, hw_s.2.1] at h; exact h
  have hyP_eq : φP yPlus = 0 := by
    have h := (hvP_s.2.2.1 0 le_rfl).2.2
    rw [hvP_s.1, odeDenPlus_def, odeNumA_apply] at h
    simp only [mul_zero, add_zero, zero_sub] at h
    change -(effSurvival f yPlus / f yPlus) + yPlus - g yPlus = 0; linarith
  have hφP_cd : ContDiff ℝ 1 φP :=
    (((hFb_cd.div hf_cd fun u ↦ (hf_pos u).ne').neg).add contDiff_id).sub hg_cd
  have hφP_d (y : ℝ) :
      HasDerivAt φP (1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y) y := by
    have hq := ((hFbd y).fun_div (hfd y).hasDerivAt (hf_pos y).ne').differentiableAt.hasDerivAt
    exact ((hq.fun_neg.fun_add (hasDerivAt_id y)).fun_sub (hgd y).hasDerivAt).congr_deriv (by ring)
  have hφP_sm : StrictMonoOn φP (Ici z0) :=
    strictMonoOn_of_deriv_pos (convex_Ici z0) hφP_cd.continuous.continuousOn fun y hy ↦ by
      rw [(hφP_d y).deriv]; exact hδ.trans_le (hfP_bnd y (interior_subset hy)).1
  let b := yPlus + (γc * n) / δ
  have hb_ge : yPlus ≤ b := by
    have h1 : 0 ≤ (γc * n) / δ := div_nonneg (mul_nonneg hγc.le hn.le) hδ.le
    dsimp [b]; linarith
  have hMVT := mvt_lower_of_hasDerivAt hb_ge hφP_cd.continuous.continuousOn
    (fun y _ ↦ hφP_d y) fun y hy ↦ (hfP_bnd y (hz0_lt.le.trans hy.1.le)).1
  have hδ_mul : δ * (b - yPlus) = γc * n := by
    dsimp [b]; rw [add_sub_cancel_left]; field_simp [hδ.ne']
  have hex_P : ∃ y ∈ Ici yPlus, φP y = γc * n := by
    have hmem : γc * n ∈ φP '' Icc yPlus b :=
      intermediate_value_Icc hb_ge hφP_cd.continuous.continuousOn
        ⟨by rw [hyP_eq]; exact (mul_pos hγc hn).le, by linarith⟩
    obtain ⟨y, hy_mem, hy_eq⟩ := hmem
    exact ⟨y, hy_mem.1, hy_eq⟩
  have hinv_eq : monRightInv f g (γc * n) = Function.invFunOn φP (Ici yPlus) (γc * n) := by
    rw [monRightInv_def, show monRightFun f g = φP from funext fun u ↦ monRightFun_apply f g u]
  let y₁ := Function.invFunOn φP (Ici yPlus) (γc * n)
  have hy₁_mem : y₁ ∈ Ici z0 := hz0_lt.le.trans (Function.invFunOn_mem hex_P)
  have hy₁_eq : φP y₁ = γc * n := Function.invFunOn_eq hex_P
  have hex_z0 : ∃ y ∈ Ici z0, φP y = γc * n := ⟨y₁, hy₁_mem, hy₁_eq⟩
  have hy_inj : y₁ = Function.invFunOn φP (Ici z0) (γc * n) :=
    hφP_sm.injOn hy₁_mem (Function.invFunOn_mem hex_z0)
      (hy₁_eq.trans (Function.invFunOn_eq hex_z0).symm)
  have hK_ne : (K : ℝ) ≠ 0 := by positivity
  rw [monMarginal_of_pos hn, zero_add, odeUpperPlus_def]
  have hmul1 : (0 + (K : ℝ) * γc) * (n / (K : ℝ)) = γc * n := by field_simp [hK_ne]; ring
  have hmul2 : (K : ℝ) * γc * (n / (K : ℝ)) = γc * n := by field_simp [hK_ne]
  rw [hmul1, hmul2, hinv_eq]; dsimp only [y₁] at hy_inj; rw [hy_inj]

private lemma intervalIntegrable_monMarginal_zero_gammaD {K : ℕ} {γc : ℝ} {f g : ℝ → ℝ}
    {δ Cg Cf : ℝ} (hB : ODEBarrierHypotheses K γc 0 f g δ Cg Cf) (a b : ℝ) :
    IntervalIntegrable (monMarginal γc 0 f g) volume a b := by
  have hK : 0 < (K : ℝ) := by
    have := (odeBarrierHypotheses_iff.mp hB).1; positivity
  have hv_c : ContinuousOn (fun x ↦ odeLowerMinus K γc 0 f g (x / (K : ℝ))) (Iic 0) :=
    (odeLowerMinus_props hB).2.1.comp (continuousOn_id.div_const (K : ℝ)) fun _ hx ↦
      div_nonpos_of_nonpos_of_nonneg hx hK.le
  have hvP_c : ContinuousOn (fun x ↦ odeUpperPlus K γc 0 f g (x / (K : ℝ))) (Ici 0) :=
    (odeUpperPlus_props hB).2.1.comp (continuousOn_id.div_const (K : ℝ)) fun _ hx ↦
      div_nonneg hx hK.le
  have hle : ∀ u v : ℝ, u ≤ v → IntervalIntegrable (monMarginal γc 0 f g) volume u v := by
    intro u v huv
    by_cases hv0 : v ≤ 0
    · refine ((hv_c.mono fun x hx ↦
          (mem_Icc.mp (uIcc_of_le huv ▸ hx)).2.trans hv0).intervalIntegrable
        (a := u) (b := v)).congr_uIoo fun x hx ↦ ?_
      rw [uIoo_of_le huv] at hx
      exact (monMarginal_eq_odeLowerMinus_zero_gammaD hB (hx.2.trans_le hv0)).symm
    · push Not at hv0
      by_cases hu0 : 0 ≤ u
      · refine ((hvP_c.mono fun x hx ↦
            hu0.trans (mem_Icc.mp (uIcc_of_le huv ▸ hx)).1).intervalIntegrable
            (a := u) (b := v)).congr_uIoo fun x hx ↦ ?_
        rw [uIoo_of_le huv] at hx
        exact (monMarginal_eq_odeUpperPlus_zero_gammaD hB (hu0.trans_lt hx.1)).symm
      · push Not at hu0
        have hiL : IntervalIntegrable (monMarginal γc 0 f g) volume u 0 :=
          ((hv_c.mono fun x hx ↦ (mem_Icc.mp (uIcc_of_le hu0.le ▸ hx)).2).intervalIntegrable
            (a := u) (b := 0)).congr_uIoo fun x hx ↦
            (monMarginal_eq_odeLowerMinus_zero_gammaD hB ((uIoo_of_le hu0.le).subset hx).2).symm
        have hiR : IntervalIntegrable (monMarginal γc 0 f g) volume 0 v :=
          ((hvP_c.mono fun x hx ↦ (mem_Icc.mp (uIcc_of_le hv0.le ▸ hx)).1).intervalIntegrable
            (a := 0) (b := v)).congr_uIoo fun x hx ↦
            (monMarginal_eq_odeUpperPlus_zero_gammaD hB ((uIoo_of_le hv0.le).subset hx).1).symm
        exact hiL.trans hiR
  rcases le_total a b with h | h
  · exact hle a b h
  · exact (hle b a h).symm

/-- Under `ODEBarrierHypotheses` at `γd = 0`, `monSchedule γc 0 f g` is continuous and has
derivative `monMarginal γc 0 f g n` for every `n ≠ 0`. -/
theorem hasDerivAt_monSchedule_zero_gammaD_of_barrier {K : ℕ} {γc : ℝ} {f g : ℝ → ℝ}
    {δ Cg Cf : ℝ} (hB : ODEBarrierHypotheses K γc 0 f g δ Cg Cf) :
    Continuous (monSchedule γc 0 f g) ∧
      ∀ n ≠ 0, HasDerivAt (monSchedule γc 0 f g) (monMarginal γc 0 f g n) n := by
  have hK : 0 < (K : ℝ) := by
    have := (odeBarrierHypotheses_iff.mp hB).1; positivity
  rw [show monSchedule γc 0 f g = fun t ↦ ∫ x in (0 : ℝ)..t, monMarginal γc 0 f g x from
    funext (monSchedule_def γc 0 f g)]
  refine ⟨intervalIntegral.continuous_primitive
      (intervalIntegrable_monMarginal_zero_gammaD hB) 0, fun n hn ↦ ?_⟩
  have hint := intervalIntegrable_monMarginal_zero_gammaD hB 0 n
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have hm_cont : ContinuousOn (monMarginal γc 0 f g) (Iio 0) :=
      (((odeLowerMinus_props hB).2.1.mono Iio_subset_Iic_self).comp
        (continuousOn_id.div_const (K : ℝ)) fun _ hx ↦
          div_neg_of_neg_of_pos hx hK).congr fun x hx ↦
        monMarginal_eq_odeLowerMinus_zero_gammaD hB hx
    exact intervalIntegral.integral_hasDerivAt_right hint
      (hm_cont.stronglyMeasurableAtFilter isOpen_Iio n hlt)
      (hm_cont.continuousAt (isOpen_Iio.mem_nhds hlt))
  · have hm_cont : ContinuousOn (monMarginal γc 0 f g) (Ioi 0) :=
      (((odeUpperPlus_props hB).2.1.mono Ioi_subset_Ici_self).comp
        (continuousOn_id.div_const (K : ℝ)) fun _ hx ↦
          div_pos hx hK).congr fun x hx ↦
        monMarginal_eq_odeUpperPlus_zero_gammaD hB hx
    exact intervalIntegral.integral_hasDerivAt_right hint
      (hm_cont.stronglyMeasurableAtFilter isOpen_Ioi n hgt)
      (hm_cont.continuousAt (isOpen_Ioi.mem_nhds hgt))

/-- Strict interiority of the `0-` and `0+` marginal price limits `y_- < p_*(0-) ≤ z_0 ≤ p_*(0+) <
y_+` for the unique ODE solution under `ODEBarrierHypotheses` and `AssODEUni`. -/
theorem strict_barrier_limits_at_zero {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hUni : AssODEUni K γc γd f g)
    (hp : IsOligopolyODESol K γc γd f g p) :
    let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
    let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
    let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
    ∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧
      p0M ≤ p0P ∧ yMinus < p0M ∧ p0M ≤ z0 ∧ z0 ≤ p0P ∧ p0P < yPlus := by
  obtain ⟨p₀, hp₀_sol, _, _, _, p0M, p0P, h0M, h0P, h0le, h1, h2, h3, h4⟩ :=
    exists_oligopolyODESol_of_barrier hB
  have heq : Set.EqOn p₀ p ({0}ᶜ) := odeSol_unique_of_barrier hB hUni hp₀_sol hp
  exact ⟨p0M, p0P,
    h0M.congr' (eventually_nhdsWithin_of_forall fun _ hx ↦ heq (mem_Iio.mp hx).ne),
    h0P.congr' (eventually_nhdsWithin_of_forall fun _ hx ↦ heq (mem_Ioi.mp hx).ne'),
    h0le, h1, h2, h3, h4⟩

/-- **Figure 2.3 monopoly-vs-oligopoly comparison (`July26.tex:472`)**: when `γd = 0`, competition
strictly tightens marginal prices (`monMarginal < p(n/K)` for `n < 0` and `p(n/K) < monMarginal`
for `n > 0`), narrows the bid-ask spread (`p_*(0+) - p_*(0-) < y_+ - y_-`), and lowers the
aggregate price schedule (`K * P_*(n / K) < P_mon(n)` for all `n ≠ 0`). -/
theorem monMarginal_vs_oliMarginal_zero_gammaD {K : ℕ} {γc : ℝ} {f g p : ℝ → ℝ}
    {δ Cg Cf : ℝ} (hB : ODEBarrierHypotheses K γc 0 f g δ Cg Cf)
    (hUni : AssODEUni K γc 0 f g) (hp : IsOligopolyODESol K γc 0 f g p) :
    let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
    let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
    (∀ n < 0, monMarginal γc 0 f g n < p (n / (K : ℝ))) ∧
      (∀ n > 0, p (n / (K : ℝ)) < monMarginal γc 0 f g n) ∧
      Tendsto (monMarginal γc 0 f g) (𝓝[<] 0) (𝓝 yMinus) ∧
      Tendsto (monMarginal γc 0 f g) (𝓝[>] 0) (𝓝 yPlus) ∧
      (∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧
        p0M ≤ p0P ∧ yMinus < p0M ∧ p0P < yPlus ∧ p0P - p0M < yPlus - yMinus) ∧
      (∀ n ≠ 0, (K : ℝ) * (∫ x in (0 : ℝ)..(n / (K : ℝ)), p x) < monSchedule γc 0 f g n) := by
  have hK : 0 < (K : ℝ) := by
    have := (odeBarrierHypotheses_iff.mp hB).1; positivity
  have hK_ne : (K : ℝ) ≠ 0 := hK.ne'
  have henc := odeSol_barrier_enclosure hB hp
  have hm_lt : ∀ n < 0, monMarginal γc 0 f g n < p (n / (K : ℝ)) := fun n hn ↦ by
    rw [monMarginal_eq_odeLowerMinus_zero_gammaD hB hn]
    exact (henc.1 (n / (K : ℝ)) (div_neg_of_neg_of_pos hn hK)).1
  have hm_gt : ∀ n > 0, p (n / (K : ℝ)) < monMarginal γc 0 f g n := fun n hn ↦ by
    rw [monMarginal_eq_odeUpperPlus_zero_gammaD hB hn]
    exact (henc.2.1 (n / (K : ℝ)) (div_pos hn hK)).2
  have hv_s := odeLowerMinus_props hB; have hvP_s := odeUpperPlus_props hB
  have hdiv0 : Tendsto (fun n : ℝ ↦ n / (K : ℝ)) (𝓝 0) (𝓝 (0 / (K : ℝ))) :=
    (continuous_id.div_const (K : ℝ)).continuousAt.tendsto
  rw [zero_div] at hdiv0
  have hdiv_L : Tendsto (fun n : ℝ ↦ n / (K : ℝ)) (𝓝[<] 0) (𝓝[<] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hdiv0.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun n hn ↦ div_neg_of_neg_of_pos hn hK⟩
  have hdiv_R : Tendsto (fun n : ℝ ↦ n / (K : ℝ)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hdiv0.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun n hn ↦ div_pos hn hK⟩
  have hlim_L : Tendsto (monMarginal γc 0 f g) (𝓝[<] 0)
      (𝓝 (sInf {u : ℝ | effCDF f u / f u + u - g u = 0})) :=
    ((hv_s.1 ▸ (hv_s.2.1 0 le_rfl).mono_left (nhdsWithin_mono 0 Iio_subset_Iic_self)).comp
      hdiv_L).congr' (eventually_nhdsWithin_of_forall fun n hn ↦
        (monMarginal_eq_odeLowerMinus_zero_gammaD hB hn).symm)
  have hlim_R : Tendsto (monMarginal γc 0 f g) (𝓝[>] 0)
      (𝓝 (sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0})) :=
    ((hvP_s.1 ▸ (hvP_s.2.1 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)).comp
      hdiv_R).congr' (eventually_nhdsWithin_of_forall fun n hn ↦
        (monMarginal_eq_odeUpperPlus_zero_gammaD hB hn).symm)
  obtain ⟨p0M, p0P, h0M, h0P, h0le, hyM_lt, _, _, hp0P_lt⟩ :=
    strict_barrier_limits_at_zero hB hUni hp
  obtain ⟨hPmon_c, hPmon_d⟩ := hasDerivAt_monSchedule_zero_gammaD_of_barrier hB
  rcases isOligopolyODESol_iff.mp hp with ⟨hsm, hcd, _⟩
  let D : ℝ → ℝ := fun n ↦ monSchedule γc 0 f g n - (K : ℝ) * ∫ x in (0 : ℝ)..(n / (K : ℝ)), p x
  have hD_c : Continuous D := hPmon_c.sub (continuous_const.mul
    ((isPriceSchedule_integral_odeSol hp).continuous.comp (continuous_id.div_const (K : ℝ))))
  have hD0 : D 0 = 0 := by simp [D]
  have hD_d (x : ℝ) (hx : x ≠ 0) : HasDerivAt D (monMarginal γc 0 f g x - p (x / (K : ℝ))) x := by
    have h1 := ((hasDerivAt_integral_odeSol hsm hcd (div_ne_zero hx hK_ne)).comp x
      ((hasDerivAt_id x).div_const (K : ℝ))).const_mul (K : ℝ)
    have h2 : (K : ℝ) * (p (x / (K : ℝ)) * (1 / (K : ℝ))) = p (x / (K : ℝ)) := by
      field_simp [hK_ne]
    exact (hPmon_d x hx).sub (h1.congr_deriv h2)
  have hagg : ∀ n ≠ 0,
      (K : ℝ) * (∫ x in (0 : ℝ)..(n / (K : ℝ)), p x) < monSchedule γc 0 f g n := fun n hn ↦ by
    rcases lt_or_gt_of_ne hn with h | h
    · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope D
        (fun x ↦ monMarginal γc 0 f g x - p (x / (K : ℝ))) h hD_c.continuousOn
        fun x hx ↦ hD_d x hx.2.ne
      rw [hD0, zero_sub] at hce
      have hneg := sub_neg.mpr (hm_lt c hc.2)
      rw [hce, div_lt_iff₀ (sub_pos.mpr h)] at hneg
      dsimp only [D] at hneg; linarith
    · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope D
        (fun x ↦ monMarginal γc 0 f g x - p (x / (K : ℝ))) h hD_c.continuousOn
        fun x hx ↦ hD_d x hx.1.ne'
      rw [hD0, sub_zero] at hce
      have hpos := sub_pos.mpr (hm_gt c hc.1)
      rw [hce, lt_div_iff₀ (sub_pos.mpr h)] at hpos
      dsimp only [D] at hpos; linarith
  exact ⟨hm_lt, hm_gt, hlim_L, hlim_R,
    ⟨p0M, p0P, h0M, h0P, h0le, hyM_lt, hp0P_lt, by linarith⟩, hagg⟩

/-- **Figure 2.3 monopoly-vs-oligopoly comparison under `AssType ∧ AssGOli`**
(`July26.tex:472`): for `K ≥ 2`, `0 < γc`, `γd = 0`, the unique oligopoly ODE solution `p`
satisfies strict marginal-price comparison, tighter bid-ask spread, and strictly lower aggregate
price schedule compared to the monopolist `monSchedule γc 0 f g`. -/
theorem monMarginal_vs_oliMarginal_zero_gammaD_of_assType {Ω : Type*} [MeasurableSpace Ω]
    {fM fS : ℝ → ℝ} {ε S M : Ω → ℝ} {μ : Measure Ω} {K : ℕ} {γc : ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (htype : AssType fM fS ε S M μ)
    (hg : AssGOli (condMean fM fS γc)) :
    let f := effDensity fM fS γc; let g := condMean fM fS γc
    let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
    let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
    ∃ p : ℝ → ℝ, IsOligopolyODESol K γc 0 f g p ∧
      (∀ n < 0, monMarginal γc 0 f g n < p (n / (K : ℝ))) ∧
      (∀ n > 0, p (n / (K : ℝ)) < monMarginal γc 0 f g n) ∧
      Tendsto (monMarginal γc 0 f g) (𝓝[<] 0) (𝓝 yMinus) ∧
      Tendsto (monMarginal γc 0 f g) (𝓝[>] 0) (𝓝 yPlus) ∧
      (∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧
        p0M ≤ p0P ∧ yMinus < p0M ∧ p0P < yPlus ∧ p0P - p0M < yPlus - yMinus) ∧
      (∀ n ≠ 0, (K : ℝ) * (∫ x in (0 : ℝ)..(n / (K : ℝ)), p x) < monSchedule γc 0 f g n) := by
  obtain ⟨_, _, hB⟩ :=
    assType_assGOli_satisfies_barrier_hypotheses (γd := 0) hK hγc le_rfl htype hg
  have hUni := assODEUni_of_assType_assGOli (K := K) (γd := 0) hγc htype hg
  obtain ⟨p, hp_sol, _⟩ := thm_ODE_of_assType (K := K) (γd := 0) hK hγc le_rfl htype hg
  exact ⟨p, hp_sol, monMarginal_vs_oliMarginal_zero_gammaD hB hUni hp_sol⟩

end MonopolyComparison

section JointGaussianWitness

private lemma isOligopolyODESol_congr_eqOn {K : ℕ} {γc γd : ℝ} {f g p₁ p₂ : ℝ → ℝ}
    (heq : Set.EqOn p₁ p₂ ({0}ᶜ)) (hp : IsOligopolyODESol K γc γd f g p₁) :
    IsOligopolyODESol K γc γd f g p₂ := by
  rcases isOligopolyODESol_iff.mp hp with ⟨hsm, hcd, hM, hP⟩
  refine isOligopolyODESol_iff.mpr ⟨hsm.congr heq, hcd.congr heq.symm, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · have hdeq : deriv p₁ n = deriv p₂ n :=
      Filter.EventuallyEq.deriv_eq (eventually_of_mem (Iio_mem_nhds hn) fun _ hx ↦ heq hx.ne)
    simpa only [hdeq, heq hn.ne] using hM n hn
  · have hdeq : deriv p₁ n = deriv p₂ n :=
      Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds hn) fun _ hx ↦ heq hx.ne')
    simpa only [hdeq, heq hn.ne'] using hP n hn

private lemma gaussian_zero_two_eff_ratios {ε S M : ℝ × ℝ × ℝ → ℝ} {μ : Measure (ℝ × ℝ × ℝ)}
    (hAss : AssType (gaussianPDFReal 0 (1 : ℝ≥0)) (gaussianPDFReal 0 (1 : ℝ≥0)) ε S M μ) :
    let f₀ := gaussianPDFReal 0 (1 : ℝ≥0)
    let f := effDensity f₀ f₀ 1
    let g := condMean f₀ f₀ 1
    f = gaussianPDFReal 0 (2 : ℝ≥0) ∧
      g = (fun y : ℝ ↦ (1 / 2 : ℝ) * y) ∧
      (∀ y : ℝ, deriv g y = 1 / 2) ∧
      Function.invFun (fun u : ℝ ↦ u - g u) 0 = 0 ∧
      (∀ y : ℝ, deriv (fun u ↦ effCDF f u / f u) y =
        1 + (y / Real.sqrt 2) * millsRatio (-(y / Real.sqrt 2))) ∧
      (∀ y : ℝ, deriv (fun u ↦ -(effSurvival f u / f u)) y =
        1 - (y / Real.sqrt 2) * millsRatio (y / Real.sqrt 2)) ∧
      (∀ y ≤ 0, deriv (fun u ↦ effCDF f u / f u) y ≤ 1) ∧
      (∀ y ≥ 0, deriv (fun u ↦ -(effSurvival f u / f u)) y ≤ 1) := by
  intro f₀ f g
  have hv2 : (2 : ℝ≥0) ≠ 0 := by norm_num
  have hf_eq : f = gaussianPDFReal 0 (2 : ℝ≥0) := funext fun y ↦ by
    dsimp only [f, f₀]
    rw [effDensity_gaussian 0 0 one_ne_zero one_ne_zero 1 y, mul_zero, sub_zero]
    exact congrArg (fun v : ℝ≥0 ↦ gaussianPDFReal 0 v y)
      (by ext; exact show (1 : ℝ) + 1 ^ 2 * 1 = 2 by norm_num)
  have hg_eq : g = fun y : ℝ ↦ (1 / 2 : ℝ) * y := funext fun y ↦ by
    dsimp only [g, f₀]
    rw [condMean_gaussian 0 0 one_ne_zero one_ne_zero 1 y]
    norm_num
  have hgd (y : ℝ) : deriv g y = 1 / 2 := by
    rw [hg_eq]
    simp
  have hz0 : Function.invFun (fun u : ℝ ↦ u - g u) 0 = 0 := by
    have hinj : Function.Injective (fun u : ℝ ↦ u - g u) := fun u₁ u₂ h ↦ by
      simp only [hg_eq] at h; linarith
    have heq := Function.invFun_eq (⟨0, by simp [hg_eq]⟩ : ∃ u : ℝ, u - g u = 0)
    exact hinj (heq.trans (by simp [hg_eq]))
  have hsurv (y : ℝ) : effSurvival f y = gaussianQ (y / Real.sqrt 2) := by
    rw [effSurvival_def, hf_eq,
      TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 hv2 y, gaussianQ_eq_cdf_neg]
    simp only [zero_sub, NNReal.coe_ofNat, neg_div]
  have hcdf (y : ℝ) : effCDF f y = gaussianQ (-(y / Real.sqrt 2)) := by
    have hsum := effCDF_add_effSurvival_eq_one hAss one_pos y
    change effCDF f y + effSurvival f y = 1 at hsum
    rw [hsurv y] at hsum
    rw [gaussianQ_neg (y / Real.sqrt 2)]; linarith
  have hpdf_pos (y : ℝ) : f y = gaussianPDFReal 0 1 (y / Real.sqrt 2) / Real.sqrt 2 := by
    rw [hf_eq, TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one 0 2 y]
    simp only [sub_zero, NNReal.coe_ofNat]
  have hpdf_neg (y : ℝ) : f y = gaussianPDFReal 0 1 (-(y / Real.sqrt 2)) / Real.sqrt 2 := by
    rw [hpdf_pos, TauCeti.Probability.gaussianPDFReal_zero_neg 1 (y / Real.sqrt 2)]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hrat_cdf : (fun u ↦ effCDF f u / f u) =
      fun u ↦ Real.sqrt 2 * millsRatio (-(u / Real.sqrt 2)) := funext fun u ↦ by
    rw [hcdf u, hpdf_neg u, millsRatio_def, div_div_eq_mul_div]; ring
  have hrat_surv : (fun u ↦ -(effSurvival f u / f u)) =
      fun u ↦ -(Real.sqrt 2 * millsRatio (u / Real.sqrt 2)) := funext fun u ↦ by
    rw [hsurv u, hpdf_pos u, millsRatio_def, div_div_eq_mul_div]; ring
  have hd_cdf (y : ℝ) : deriv (fun u ↦ effCDF f u / f u) y =
      1 + (y / Real.sqrt 2) * millsRatio (-(y / Real.sqrt 2)) := by
    rw [hrat_cdf]
    have hlin : HasDerivAt (fun u : ℝ ↦ -(u / Real.sqrt 2)) (-(Real.sqrt 2)⁻¹) y := by
      have h1 := ((hasDerivAt_id y).div_const (Real.sqrt 2)).neg
      exact h1.congr_deriv (by simp)
    have hmr := ((hasDerivAt_millsRatio (-(y / Real.sqrt 2))).comp y hlin).const_mul (Real.sqrt 2)
    refine hmr.deriv.trans ?_
    field_simp [hs2]; ring
  have hd_surv (y : ℝ) : deriv (fun u ↦ -(effSurvival f u / f u)) y =
      1 - (y / Real.sqrt 2) * millsRatio (y / Real.sqrt 2) := by
    rw [hrat_surv]
    have hlin : HasDerivAt (fun u : ℝ ↦ u / Real.sqrt 2) (Real.sqrt 2)⁻¹ y := by
      have h1 := (hasDerivAt_id y).div_const (Real.sqrt 2)
      exact h1.congr_deriv (by simp)
    have hmr := (((hasDerivAt_millsRatio (y / Real.sqrt 2)).comp y hlin).const_mul
      (Real.sqrt 2)).neg
    refine hmr.deriv.trans ?_
    field_simp [hs2]; ring
  refine ⟨hf_eq, hg_eq, hgd, hz0, hd_cdf, hd_surv, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have h1 := mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg hy (Real.sqrt_nonneg 2))
      (millsRatio_nonneg (-(y / Real.sqrt 2)))
    have h_lt := mul_millsRatio_lt_one (-(y / Real.sqrt 2))
    rw [hd_cdf y]; linarith
  · have h1 := mul_nonneg (div_nonneg hy (Real.sqrt_nonneg 2)) (millsRatio_nonneg (y / Real.sqrt 2))
    have h_lt := mul_millsRatio_lt_one (y / Real.sqrt 2)
    rw [hd_surv y]; linarith

/-- **Joint Gaussian Non-Vacuity Witness**: for centered standard Gaussian `S, M, ε ~ N(0, 1)` on
`ℝ × ℝ × ℝ` with `K = 2`, `γc = 1`, `γd = 1`, Assumptions `\ref{ass:type}`, `\ref{ass:g:oli}`,
and `\ref{ass:f:oli}` hold simultaneously, yielding a unique symmetric Nash equilibrium `P_*`
(`July26.tex:436-439`). -/
theorem exists_symmetricNashEquilibrium_gaussian_joint :
    let f₀ := gaussianPDFReal 0 (1 : ℝ≥0)
    let f := effDensity f₀ f₀ 1
    let g := condMean f₀ f₀ 1
    ∃ (ε S M : ℝ × ℝ × ℝ → ℝ) (μ : Measure (ℝ × ℝ × ℝ)) (Pstar : ℝ → ℝ),
      AssType f₀ f₀ ε S M μ ∧ AssGOli g ∧
      IsOligopolyODESol 2 1 1 f g (deriv Pstar) ∧
      AssFOli 1 1 f g (deriv Pstar) ∧
      IsSymmetricNashEquilibrium 2 1 1 f g Pstar ∧
      ∀ Q : ℝ → ℝ, IsSymmetricNashEquilibrium 2 1 1 f g Q → Q = Pstar := by
  intro f₀ f g
  obtain ⟨ε, S, M, μ, _, _, _, _, _, _, _, _, _, hAss⟩ :=
    exists_assType_gaussian_witness 0 0 one_ne_zero one_ne_zero
  have hGOli : AssGOli g := assGOli_condMean_gaussian 0 0 one_ne_zero one_ne_zero one_ne_zero
  obtain ⟨_, _, hgd, hz0, _, _, hd_cdf_le, hd_surv_le⟩ := gaussian_zero_two_eff_ratios hAss
  obtain ⟨p, hp_sol, _, _, _, _, p0M, p0P, h0M, h0P, _, _, hp0M_le, hz0_le, _⟩ :=
    thm_ODE_of_assType (K := 2) (γd := 1) le_rfl one_pos zero_le_one hAss hGOli
  rw [hz0] at hp0M_le hz0_le
  have hp0M_eq : limUnder (𝓝[<] 0) p = p0M := h0M.limUnder_eq
  have hp0P_eq : limUnder (𝓝[>] 0) p = p0P := h0P.limUnder_eq
  have hFOli : AssFOli 1 1 f g p := by
    rw [assFOli_def, hp0M_eq, hp0P_eq]
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · rw [hgd y]; linarith [hd_cdf_le y (hy.trans hp0M_le)]
    · rw [hgd y]; linarith [hd_surv_le y (hz0_le.trans hy)]
  obtain ⟨hNE, huniq, hdp⟩ :=
    thm_oli_ex_of_assType_of_sol le_rfl one_pos zero_le_one hAss hGOli hp_sol hFOli
  let Pstar : ℝ → ℝ := fun n ↦ ∫ x in (0 : ℝ)..n, p x
  have heq : Set.EqOn (deriv Pstar) p ({0}ᶜ) := fun n hn ↦ hdp n hn
  have hFOli_d : AssFOli 1 1 f g (deriv Pstar) := (assFOli_congr_eqOn heq).mpr hFOli
  exact ⟨ε, S, M, μ, Pstar, hAss, hGOli, isOligopolyODESol_congr_eqOn heq.symm hp_sol,
    hFOli_d, hNE, huniq⟩

/-- **Joint Gaussian Witness for Figure 2.3 (`γd = 0`)**: centered standard Gaussian
`S, M, ε ~ N(0, 1)` with `K = 2`, `γc = 1`, `γd = 0` witnesses all strict monopoly-vs-oligopoly
comparisons (`July26.tex:472`). -/
theorem exists_monopolyComparison_gaussian_zero_gammaD :
    let f₀ := gaussianPDFReal 0 (1 : ℝ≥0)
    let f := effDensity f₀ f₀ 1
    let g := condMean f₀ f₀ 1
    let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
    let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
    ∃ (ε S M : ℝ × ℝ × ℝ → ℝ) (μ : Measure (ℝ × ℝ × ℝ)) (p : ℝ → ℝ),
      AssType f₀ f₀ ε S M μ ∧ AssGOli g ∧
      IsOligopolyODESol 2 1 0 f g p ∧
      (∀ n < 0, monMarginal 1 0 f g n < p (n / 2)) ∧
      (∀ n > 0, p (n / 2) < monMarginal 1 0 f g n) ∧
      (∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧
        yMinus < p0M ∧ p0P < yPlus ∧ p0P - p0M < yPlus - yMinus) ∧
      (∀ n ≠ 0, (2 : ℝ) * (∫ x in (0 : ℝ)..(n / 2), p x) < monSchedule 1 0 f g n) := by
  intro f₀ f g yMinus yPlus
  obtain ⟨ε, S, M, μ, _, _, _, _, _, _, _, _, _, hAss⟩ :=
    exists_assType_gaussian_witness 0 0 one_ne_zero one_ne_zero
  have hGOli : AssGOli g := assGOli_condMean_gaussian 0 0 one_ne_zero one_ne_zero one_ne_zero
  obtain ⟨p, hp, hm_lt, hm_gt, _, _, ⟨p0M, p0P, h0M, h0P, _, hyM, hyP, hspread⟩, hagg⟩ :=
    monMarginal_vs_oliMarginal_zero_gammaD_of_assType (K := 2) (γc := 1) le_rfl one_pos hAss hGOli
  exact ⟨ε, S, M, μ, p, hAss, hGOli, hp, by simpa only [Nat.cast_ofNat] using hm_lt,
    by simpa only [Nat.cast_ofNat] using hm_gt, ⟨p0M, p0P, h0M, h0P, hyM, hyP, hspread⟩,
    by simpa only [Nat.cast_ofNat] using hagg⟩

/-- **Joint Gaussian Non-Vacuity Witness for Appendix B (`AssODEEx`, `AssODEUni`, `AssFOli`)**:
for centered standard Gaussian `f = effDensity φ φ 1` (`N(0, 2)`) and `g(y) = y / 2` with
`K = 2`, `γc = 1`, `γd = 1`, `AssODEEx`, `AssODEUni`, the compact-gap positivity bounds
(`hGapM`, `hGapP`), `AssFOli`, and the resulting unique symmetric Nash equilibrium hold jointly
(`July26.tex:919–943, 948, 1120`). -/
theorem exists_assODEEx_gaussian_joint :
    let f₀ := gaussianPDFReal 0 (1 : ℝ≥0)
    let f := effDensity f₀ f₀ 1
    let g := condMean f₀ f₀ 1
    let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
    let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
    let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
    ∃ Pstar : ℝ → ℝ,
      (∀ y : ℝ, 0 < f y) ∧ Integrable f volume ∧ (∫ y : ℝ, f y = 1) ∧
      Integrable (fun y : ℝ ↦ y ^ 2 * f y) volume ∧
      AssG g ∧ AssODEEx 2 1 1 f g ∧ AssODEUni 2 1 1 f g ∧
      (∀ y ∈ Set.Icc yMinus z0, 0 < 1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y) ∧
      (∀ y ∈ Set.Icc z0 yPlus, 0 < 1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y) ∧
      IsOligopolyODESol 2 1 1 f g (deriv Pstar) ∧
      AssFOli 1 1 f g (deriv Pstar) ∧
      IsSymmetricNashEquilibrium 2 1 1 f g Pstar ∧
      ∀ Q : ℝ → ℝ, IsSymmetricNashEquilibrium 2 1 1 f g Q → Q = Pstar := by
  intro f₀ f g yMinus yPlus z0
  obtain ⟨ε, S, M, μ, Pstar, hAss, hGOli, hp_sol, hFOli, hNE, huniq⟩ :=
    exists_symmetricNashEquilibrium_gaussian_joint
  have hG : AssG g := assG_of_assType hAss one_pos
  have hMon := assMon_of_assType_assGOli hAss one_pos hGOli
  rw [assMon_def, assMonLiteral_def] at hMon
  obtain ⟨⟨hf_pos, _, hf_int, hf_mass, hf_m2, _, _⟩, _, _, _, _⟩ := hMon
  have hUni : AssODEUni 2 1 1 f g := assODEUni_of_assType_assGOli one_pos hAss hGOli
  have hUni' := hUni
  rw [assODEUni_def] at hUni'
  obtain ⟨hf_cd, hg_cd, _⟩ := hUni'
  obtain ⟨_, _, hgd, hz0, hd_cdf, hd_surv, hd_cdf_le, hd_surv_le⟩ :=
    gaussian_zero_two_eff_ratios hAss
  obtain ⟨_, _, _, _, _, _, p0M, p0P, _, _, _, hyM_lt, hp0M_le, hz0_le, hp0P_lt⟩ :=
    thm_ODE_of_assType (K := 2) (γd := 1) le_rfl one_pos zero_le_one hAss hGOli
  have hyM_le : yMinus ≤ 0 := by linarith [hyM_lt, hp0M_le, hz0]
  have hyP_ge : 0 ≤ yPlus := by linarith [hz0_le, hp0P_lt, hz0]
  have hd_cdf_pos (y : ℝ) : 0 < deriv (fun u ↦ effCDF f u / f u) y := by
    have hlt := mul_millsRatio_lt_one (-(y / Real.sqrt 2))
    rw [hd_cdf y]
    linarith
  have hd_surv_pos (y : ℝ) : 0 < -deriv (fun u ↦ effSurvival f u / f u) y := by
    have hlt := mul_millsRatio_lt_one (y / Real.sqrt 2)
    have hneg : deriv (fun u ↦ -(effSurvival f u / f u)) y =
        -deriv (fun u ↦ effSurvival f u / f u) y := deriv.fun_neg
    linarith [hd_surv y]
  have hEx : AssODEEx 2 1 1 f g := by
    rw [assODEEx_def]
    refine ⟨hf_cd, hg_cd, hf_pos, 1 / 2, 1 / 2, 3 / 2, by norm_num, by norm_num, by norm_num,
      by norm_num, fun y ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · rw [hgd y]; constructor <;> linarith
    · have hle := hd_cdf_le y (hy.trans hyM_le)
      have hpos := hd_cdf_pos y
      rw [hgd y]; constructor <;> linarith
    · have hle := hd_surv_le y (hyP_ge.trans hy)
      have hneg : deriv (fun u ↦ -(effSurvival f u / f u)) y =
          -deriv (fun u ↦ effSurvival f u / f u) y := deriv.fun_neg
      have hpos := hd_surv_pos y
      rw [hgd y]; constructor <;> linarith
  refine ⟨Pstar, hf_pos, hf_int, hf_mass, hf_m2, hG, hEx, hUni, fun y _ ↦ ?_, fun y _ ↦ ?_,
    hp_sol, hFOli, hNE, huniq⟩
  · rw [hgd y]; linarith [hd_cdf_pos y]
  · rw [hgd y]; linarith [hd_surv_pos y]

end JointGaussianWitness

end Papers.arxiv_2107_12094
