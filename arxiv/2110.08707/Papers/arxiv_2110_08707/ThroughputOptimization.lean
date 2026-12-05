module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Marzban, Ahmed El Shafie, Naofal
   Al-Dhahir, "Novel Secret-Key-Assisted Schemes for Secure MISOME-OFDM Systems",
   arXiv:2110.08707 (v1), https://arxiv.org/abs/2110.08707. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Basic
public import Papers.arxiv_2110_08707.MarkovQueue
public import Papers.arxiv_2110_08707.SecrecyOutage
public import Papers.arxiv_2110_08707.SystemModel

import Mathlib.Data.Finset.Max

/-!
# Secure Throughput, Offline Grid Optimization, and Dynamic Allocation Scheme

This module formalizes Section IV (Eqs. (25)--(28)), Section V.B (Eq. (33), Algorithm 1
`euclid`), and Section V.C (Fig. `fig:flowChart2`) of `arXiv:2110.08707v1` (*Novel
Secret-Key-Assisted Schemes for Secure MISOME-OFDM Systems* by M. Marzban, A. El Shafie,
and N. Al-Dhahir). Verified counterexamples for source-text discrepancies are separated into
`Papers/arxiv_2110_08707/ErrataCounterexamples.lean`.

## Main declarations

* `conditionalSecureThroughput`, `keyArrivalRate`, `secureThroughput`: the general conditional
  secure throughput Eq. (25), steady-state key arrival rate Eq. (27), and closed-form secure
  throughput Eq. (28) evaluated using `approxQueueStationary` (Eq. (26)).
* `outage_le_secrecyOutage`: $P_{\mathrm{AB}}^{\mathrm{OP}}(\beta) \le
  P_{\mathrm{AB}}^{\mathrm{SOP}}(\beta)$ on the underlying channel probability measure, proved via
  `MeasureTheory.measureReal_mono` and `instantaneousSecrecyRate_lt_iff`.
* `secureThroughput_bounds`, `conditionalSecureThroughput_mono_pOtp`, `otp_dominates_wiretap`,
  `conditionalSecureThroughput_mono_pOtp_measure`, `otp_dominates_wiretap_measure`,
  `secureThroughput_measure_bounds`: upper bound $0 \le \mathcal{T}_{\mathrm{s}} \le
  \mathcal{R}_{\mathrm{data}}$, monotonicity in $p_{\mathrm{OTP}}$, and OTP-vs-wiretap dominance
  both algebraically and directly on any probability measure space `(Ω, μ)` (Section IV).
* `keyPacket_success_mono_keyRatio`, `keyProbRatio_antitone_keyRatio`: the $K$-scaling trade-off
  analysis of $1 - P_{\mathrm{BA}}^{\mathrm{SOP}}(\mathcal{R}_{\mathrm{data}}/K)$ and
  $(1 - P_{\mathrm{BA}}^{\mathrm{SOP}}) / K$ (Section IV, `main.tex:894–896`).
* `offlineFeasibleGrid`, `offlineOptimalParams`, `exists_max_offlineGrid`, `algo1LoopGrid`:
  finite-grid optimality on $\{1, \dots, N\} \times \{1, \dots, Q_{\max}\}$ vs. Algorithm 1's
  interior `while`-loop grid (Section V.B, Eq. (33), Algorithm 1 `euclid`).
* `dynamicMinSubchannels`, `dynamicMinKeySubchannels`, `DynamicSlotOutcome`, `dynamicSchemeStep`,
  `dynamicSchemeStep_conservation`, `dynamicSchemeStep_otp_minimal`,
  `dynamicSchemeStep_wiretap_minimal`: dynamic minimum-subchannel allocation protocol from
  Fig. `fig:flowChart2` (Section V.C), together with `fixedSchemeStep_matches_queueTransitionMatrix`
  bridging single-slot protocol transitions to `queueTransitionMatrix`.

## Source correspondence

* `main.tex`: Section IV (Eqs. (25)--(28), `main.tex:862--906`),
  Section V.B (Eq. (33), Algorithm 1 `euclid`, `main.tex:975--999`), and Section V.C
  (Fig. `fig:flowChart2`, `main.tex:1001--1013`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal

namespace Papers.arxiv_2110_08707

/-! ### Section IV: Secure throughput, outage ordering, and $K$-scaling (Eqs. (25)--(28)) -/

/-- Conditional secure throughput $\mathcal{T}_{\mathrm{s}}$ given the OTP availability
probability $p_{\mathrm{OTP}} = \Pr\{Q_{\mathrm{key}}(t) \ge K\}$ (Eq. (25), `main.tex:862--869`):
$$\mathcal{T}_{\mathrm{s}} = \Big[ p_{\mathrm{OTP}} \big((1 - P_{\mathrm{AB}}^{\mathrm{OP}}
(N_{\mathrm{data}}))(1 - P_{\mathrm{BA}}^{\mathrm{SOP}}(N_{\mathrm{key}})) +
(1 - P_{\mathrm{AB}}^{\mathrm{OP}}(N)) P_{\mathrm{BA}}^{\mathrm{SOP}}(N_{\mathrm{key}})\big) +
(1 - p_{\mathrm{OTP}}) \big((1 - P_{\mathrm{AB}}^{\mathrm{SOP}}(N_{\mathrm{data}}))
(1 - P_{\mathrm{BA}}^{\mathrm{SOP}}(N_{\mathrm{key}})) +
(1 - P_{\mathrm{AB}}^{\mathrm{SOP}}(N)) P_{\mathrm{BA}}^{\mathrm{SOP}}(N_{\mathrm{key}})\big)
\Big] \mathcal{R}_{\mathrm{data}}.$$ -/
def conditionalSecureThroughput (pOtp pOpData pOpAll pSopData pSopAll pSopBA rData : ℝ) : ℝ :=
  (pOtp * ((1 - pOpData) * (1 - pSopBA) + (1 - pOpAll) * pSopBA) +
    (1 - pOtp) * ((1 - pSopData) * (1 - pSopBA) + (1 - pSopAll) * pSopBA)) * rData

/-- Definitional unfolding for `conditionalSecureThroughput`. -/
theorem conditionalSecureThroughput_def
    (pOtp pOpData pOpAll pSopData pSopAll pSopBA rData : ℝ) :
    conditionalSecureThroughput pOtp pOpData pOpAll pSopData pSopAll pSopBA rData =
      (pOtp * ((1 - pOpData) * (1 - pSopBA) + (1 - pOpAll) * pSopBA) +
        (1 - pOtp) * ((1 - pSopData) * (1 - pSopBA) + (1 - pSopAll) * pSopBA)) * rData :=
  rfl

/-- Mean secret-key packet arrival rate $\lambda$ at Alice's queue (Eq. (27), `main.tex:889`):
$$\lambda = (1 - P_{\mathrm{BA}}^{\mathrm{SOP}}(N_{\mathrm{key}}))
(1 - P_{\mathrm{AB}}^{\mathrm{OP}}(N_{\mathrm{data}})) +
(1 - P_{\mathrm{BA}}^{\mathrm{SOP}}(N)) P_{\mathrm{AB}}^{\mathrm{OP}}(N_{\mathrm{data}}).$$ -/
def keyArrivalRate (pOpData pSopBAKey pSopBAAll : ℝ) : ℝ :=
  (1 - pSopBAKey) * (1 - pOpData) + (1 - pSopBAAll) * pOpData

/-- Definitional unfolding for `keyArrivalRate`. -/
theorem keyArrivalRate_def (pOpData pSopBAKey pSopBAAll : ℝ) :
    keyArrivalRate pOpData pSopBAKey pSopBAAll =
      (1 - pSopBAKey) * (1 - pOpData) + (1 - pSopBAAll) * pOpData :=
  rfl

/-- The key arrival rate $\lambda$ lies in $[0, 1]$ whenever the component outage probabilities
lie in $[0, 1]$. -/
theorem keyArrivalRate_mem_Icc {pOpData pSopBAKey pSopBAAll : ℝ}
    (hp0 : 0 ≤ pOpData) (hp1 : pOpData ≤ 1)
    (hk0 : 0 ≤ pSopBAKey) (hk1 : pSopBAKey ≤ 1)
    (ha0 : 0 ≤ pSopBAAll) (ha1 : pSopBAAll ≤ 1) :
    keyArrivalRate pOpData pSopBAKey pSopBAAll ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Set.mem_Icc, keyArrivalRate_def]
  constructor
  · nlinarith
  · nlinarith

/-- Closed-form secure throughput $\mathcal{T}_{\mathrm{s}}$ (repaired Eq. (28),
`main.tex:900--906`, using $\lambda/K$ from Eq. (26) `approxQueueStationary K lam ⟨K, _⟩`
in both branches rather than the misprinted $\lambda/k$). -/
def secureThroughput (K : ℕ) (pOpData pOpAll pSopData pSopAll pSopBAKey pSopBAAll rData : ℝ) :
    ℝ :=
  let lam := keyArrivalRate pOpData pSopBAKey pSopBAAll
  conditionalSecureThroughput (lam / (K : ℝ)) pOpData pOpAll pSopData pSopAll pSopBAKey rData

/-- Definitional unfolding for `secureThroughput`. -/
theorem secureThroughput_def (K : ℕ)
    (pOpData pOpAll pSopData pSopAll pSopBAKey pSopBAAll rData : ℝ) :
    secureThroughput K pOpData pOpAll pSopData pSopAll pSopBAKey pSopBAAll rData =
      conditionalSecureThroughput
        (keyArrivalRate pOpData pSopBAKey pSopBAAll / (K : ℝ))
        pOpData pOpAll pSopData pSopAll pSopBAKey rData :=
  rfl

/-- Substituting the steady-state OTP probability `approxQueueStationary K lam ⟨K, _⟩ = λ / K`
(Eq. (26)) into `conditionalSecureThroughput` (Eq. (25)) yields `secureThroughput` (Eq. (28)). -/
theorem conditionalSecureThroughput_eq_secureThroughput {K : ℕ} (hK : 1 ≤ K)
    (pOpData pOpAll pSopData pSopAll pSopBAKey pSopBAAll rData : ℝ) :
    conditionalSecureThroughput
        (approxQueueStationary K (keyArrivalRate pOpData pSopBAKey pSopBAAll)
          ⟨K, Nat.lt_succ_self K⟩)
        pOpData pOpAll pSopData pSopAll pSopBAKey rData =
      secureThroughput K pOpData pOpAll pSopData pSopAll pSopBAKey pSopBAAll rData := by
  have hK0 : K ≠ 0 := Nat.ne_of_gt hK
  rw [approxQueueStationary_apply, ite_eq_right hK0, ite_eq_left rfl, secureThroughput]

/-- When all outage probabilities lie in $[0, 1]$ and $K \ge 1$, the stationary OTP probability
$p_{\mathrm{OTP}} = \lambda / K$ lies in $[0, 1]$. -/
theorem keyArrivalRate_div_mem_Icc {K : ℕ} (hK : 1 ≤ K) {pOpData pSopBAKey pSopBAAll : ℝ}
    (hp0 : 0 ≤ pOpData) (hp1 : pOpData ≤ 1)
    (hk0 : 0 ≤ pSopBAKey) (hk1 : pSopBAKey ≤ 1)
    (ha0 : 0 ≤ pSopBAAll) (ha1 : pSopBAAll ≤ 1) :
    keyArrivalRate pOpData pSopBAKey pSopBAAll / (K : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := keyArrivalRate_mem_Icc hp0 hp1 hk0 hk1 ha0 ha1
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  exact ⟨div_nonneg h0 hKpos.le, (div_le_one hKpos).mpr (le_trans h1 hK1)⟩

/-- Connection outage probability $P_{\mathrm{AB}}^{\mathrm{OP}}(U)$ never exceeds secrecy
outage probability $P_{\mathrm{AB}}^{\mathrm{SOP}}(U)$ on any finite measure space $\Omega$
whenever $M > 0$, $\mathcal{R}_{\mathrm{data}} > 0$, and eavesdropper rates are nonnegative
(Section IV, `main.tex:875`):
$$P_{\mathrm{AB}}^{\mathrm{OP}} = \Pr\!\left\{\sum_{d \in U} R_{\mathrm{AB}}^d <
\mathcal{R}_{\mathrm{data}}\right\} \le
\Pr\!\left\{\min_{m} \left[\sum_{d \in U} (R_{\mathrm{AB}}^d - R_{\mathrm{AE}_m}^d)\right]^+
< \mathcal{R}_{\mathrm{data}}\right\} = P_{\mathrm{AB}}^{\mathrm{SOP}}.$$ -/
theorem outage_le_secrecyOutage {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {N M : ℕ} (hM : 0 < M) (U : Finset (Fin N))
    (mainRate : Ω → Fin N → ℝ) (eveRate : Ω → Fin M → Fin N → ℝ)
    (hEveNonneg : ∀ ω m d, d ∈ U → 0 ≤ eveRate ω m d) {rData : ℝ} (hr : 0 < rData) :
    μ.real {ω : Ω | (∑ d ∈ U, mainRate ω d) < rData} ≤
      μ.real {ω : Ω | instantaneousSecrecyRate U (mainRate ω) (eveRate ω) < rData} := by
  refine measureReal_mono (fun ω hω ↦ ?_)
  rw [Set.mem_ofPred_eq, instantaneousSecrecyRate_lt_iff hM U (mainRate ω) (eveRate ω) hr]
  have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩
  have hsup_nonneg : 0 ≤ Finset.univ.sup' hne (fun m : Fin M ↦ ∑ d ∈ U, eveRate ω m d) := by
    refine le_trans ?_ (Finset.le_sup' (fun m : Fin M ↦ ∑ d ∈ U, eveRate ω m d)
      (Finset.mem_univ ⟨0, hM⟩))
    exact Finset.sum_nonneg fun d hd ↦ hEveNonneg ω ⟨0, hM⟩ d hd
  linarith [Set.mem_ofPred_eq.mp hω]

/-- `conditionalSecureThroughput` is monotone non-decreasing in $p_{\mathrm{OTP}}$ whenever
connection outage is dominated by secrecy outage ($P_{\mathrm{AB}}^{\mathrm{OP}} \le
P_{\mathrm{AB}}^{\mathrm{SOP}}$) (Section IV, `main.tex:875`). -/
theorem conditionalSecureThroughput_mono_pOtp
    {pOtp₁ pOtp₂ pOpData pOpAll pSopData pSopAll pSopBA rData : ℝ}
    (hpOtp : pOtp₁ ≤ pOtp₂)
    (hdomData : pOpData ≤ pSopData) (hdomAll : pOpAll ≤ pSopAll)
    (hba0 : 0 ≤ pSopBA) (hba1 : pSopBA ≤ 1) (hr : 0 ≤ rData) :
    conditionalSecureThroughput pOtp₁ pOpData pOpAll pSopData pSopAll pSopBA rData ≤
      conditionalSecureThroughput pOtp₂ pOpData pOpAll pSopData pSopAll pSopBA rData := by
  rw [conditionalSecureThroughput_def, conditionalSecureThroughput_def]
  have hdiff_factor :
      ((1 - pOpData) * (1 - pSopBA) + (1 - pOpAll) * pSopBA) -
        ((1 - pSopData) * (1 - pSopBA) + (1 - pSopAll) * pSopBA) =
      (pSopData - pOpData) * (1 - pSopBA) + (pSopAll - pOpAll) * pSopBA := by ring
  have hnonneg :
      0 ≤ ((1 - pOpData) * (1 - pSopBA) + (1 - pOpAll) * pSopBA) -
        ((1 - pSopData) * (1 - pSopBA) + (1 - pSopAll) * pSopBA) := by
    rw [hdiff_factor]
    have h1 : 0 ≤ (pSopData - pOpData) * (1 - pSopBA) :=
      mul_nonneg (sub_nonneg.mpr hdomData) (sub_nonneg.mpr hba1)
    have h2 : 0 ≤ (pSopAll - pOpAll) * pSopBA :=
      mul_nonneg (sub_nonneg.mpr hdomAll) hba0
    linarith
  have hcomb :
      pOtp₁ * ((1 - pOpData) * (1 - pSopBA) + (1 - pOpAll) * pSopBA) +
        (1 - pOtp₁) * ((1 - pSopData) * (1 - pSopBA) + (1 - pSopAll) * pSopBA) ≤
      pOtp₂ * ((1 - pOpData) * (1 - pSopBA) + (1 - pOpAll) * pSopBA) +
        (1 - pOtp₂) * ((1 - pSopData) * (1 - pSopBA) + (1 - pSopAll) * pSopBA) := by
    nlinarith [hnonneg]
  exact mul_le_mul_of_nonneg_right hcomb hr

/-- Nonnegativity of `conditionalSecureThroughput` when all probabilities lie in $[0, 1]$ and
$\mathcal{R}_{\mathrm{data}} \ge 0$. -/
theorem conditionalSecureThroughput_nonneg
    {pOtp pOpData pOpAll pSopData pSopAll pSopBA rData : ℝ}
    (hp0 : 0 ≤ pOtp) (hp1 : pOtp ≤ 1)
    (ho0 : pOpData ≤ 1) (hoAll : pOpAll ≤ 1)
    (hs0 : pSopData ≤ 1) (hsAll : pSopAll ≤ 1)
    (hba0 : 0 ≤ pSopBA) (hba1 : pSopBA ≤ 1) (hr : 0 ≤ rData) :
    0 ≤ conditionalSecureThroughput pOtp pOpData pOpAll pSopData pSopAll pSopBA rData := by
  rw [conditionalSecureThroughput_def]
  have h1 : 0 ≤ (1 - pOpData) * (1 - pSopBA) + (1 - pOpAll) * pSopBA := by
    nlinarith [sub_nonneg.mpr ho0, sub_nonneg.mpr hoAll, sub_nonneg.mpr hba1]
  have h2 : 0 ≤ (1 - pSopData) * (1 - pSopBA) + (1 - pSopAll) * pSopBA := by
    nlinarith [sub_nonneg.mpr hs0, sub_nonneg.mpr hsAll, sub_nonneg.mpr hba1]
  exact mul_nonneg (by nlinarith [sub_nonneg.mpr hp1]) hr

/-- Upper bound $\mathcal{T}_{\mathrm{s}} \le \mathcal{R}_{\mathrm{data}}$ when all probabilities
lie in $[0, 1]$ and $\mathcal{R}_{\mathrm{data}} \ge 0$. -/
theorem conditionalSecureThroughput_le_targetDataRate
    {pOtp pOpData pOpAll pSopData pSopAll pSopBA rData : ℝ}
    (hp0 : 0 ≤ pOtp) (hp1 : pOtp ≤ 1)
    (ho0 : 0 ≤ pOpData) (hoAll : 0 ≤ pOpAll)
    (hs0 : 0 ≤ pSopData) (hsAll : 0 ≤ pSopAll)
    (hba0 : 0 ≤ pSopBA) (hba1 : pSopBA ≤ 1) (hr : 0 ≤ rData) :
    conditionalSecureThroughput pOtp pOpData pOpAll pSopData pSopAll pSopBA rData ≤ rData := by
  rw [conditionalSecureThroughput_def]
  have h1 : (1 - pOpData) * (1 - pSopBA) + (1 - pOpAll) * pSopBA ≤ 1 := by
    have ha : (1 - pOpData) * (1 - pSopBA) ≤ 1 - pSopBA :=
      mul_le_of_le_one_left (sub_nonneg.mpr hba1) (by linarith)
    have hb : (1 - pOpAll) * pSopBA ≤ pSopBA := mul_le_of_le_one_left hba0 (by linarith)
    linarith
  have h2 : (1 - pSopData) * (1 - pSopBA) + (1 - pSopAll) * pSopBA ≤ 1 := by
    have ha : (1 - pSopData) * (1 - pSopBA) ≤ 1 - pSopBA :=
      mul_le_of_le_one_left (sub_nonneg.mpr hba1) (by linarith)
    have hb : (1 - pSopAll) * pSopBA ≤ pSopBA := mul_le_of_le_one_left hba0 (by linarith)
    linarith
  have hconv :
      pOtp * ((1 - pOpData) * (1 - pSopBA) + (1 - pOpAll) * pSopBA) +
        (1 - pOtp) * ((1 - pSopData) * (1 - pSopBA) + (1 - pSopAll) * pSopBA) ≤ 1 := by
    nlinarith [sub_nonneg.mpr hp1]
  simpa using mul_le_mul_of_nonneg_right hconv hr

/-- Exact throughput interval bound $0 \le \mathcal{T}_{\mathrm{s}} \le \mathcal{R}_{\mathrm{data}}$
for `secureThroughput` (Eq. (28)) when $K \ge 1$ and component outage probabilities lie in
$[0, 1]$. -/
theorem secureThroughput_bounds {K : ℕ} (hK : 1 ≤ K)
    {pOpData pOpAll pSopData pSopAll pSopBAKey pSopBAAll rData : ℝ}
    (ho0 : 0 ≤ pOpData) (ho1 : pOpData ≤ 1)
    (hoAll0 : 0 ≤ pOpAll) (hoAll1 : pOpAll ≤ 1)
    (hs0 : 0 ≤ pSopData) (hs1 : pSopData ≤ 1)
    (hsAll0 : 0 ≤ pSopAll) (hsAll1 : pSopAll ≤ 1)
    (hk0 : 0 ≤ pSopBAKey) (hk1 : pSopBAKey ≤ 1)
    (ha0 : 0 ≤ pSopBAAll) (ha1 : pSopBAAll ≤ 1)
    (hr : 0 ≤ rData) :
    0 ≤ secureThroughput K pOpData pOpAll pSopData pSopAll pSopBAKey pSopBAAll rData ∧
      secureThroughput K pOpData pOpAll pSopData pSopAll pSopBAKey pSopBAAll rData ≤ rData := by
  obtain ⟨hpOtp0, hpOtp1⟩ := keyArrivalRate_div_mem_Icc hK ho0 ho1 hk0 hk1 ha0 ha1
  exact ⟨conditionalSecureThroughput_nonneg hpOtp0 hpOtp1 ho1 hoAll1 hs1 hsAll1 hk0 hk1 hr,
    conditionalSecureThroughput_le_targetDataRate hpOtp0 hpOtp1 ho0 hoAll0 hs0 hsAll0 hk0 hk1 hr⟩

/-- Wiretap-vs-OTP dominance: setting $p_{\mathrm{OTP}} = 1$ (pure OTP encryption) always attains
at least as much secure throughput as $p_{\mathrm{OTP}} = 0$ (wiretap coding only), whenever
$P_{\mathrm{AB}}^{\mathrm{OP}} \le P_{\mathrm{AB}}^{\mathrm{SOP}}$ (`main.tex:875`). -/
theorem otp_dominates_wiretap {pOpData pOpAll pSopData pSopAll pSopBA rData : ℝ}
    (hdomData : pOpData ≤ pSopData) (hdomAll : pOpAll ≤ pSopAll)
    (hba0 : 0 ≤ pSopBA) (hba1 : pSopBA ≤ 1) (hr : 0 ≤ rData) :
    conditionalSecureThroughput 0 pOpData pOpAll pSopData pSopAll pSopBA rData ≤
      conditionalSecureThroughput 1 pOpData pOpAll pSopData pSopAll pSopBA rData :=
  conditionalSecureThroughput_mono_pOtp zero_le_one hdomData hdomAll hba0 hba1 hr

/-- Alice--Bob connection outage probability on `(Ω, μ)` for sub-channel set `U`. -/
abbrev aliceBobOpProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N M : ℕ}
    (U : Finset (Fin N)) (rates : Ω → SlotRates N M) (rData : ℝ) : ℝ :=
  μ.real {ω | ∑ d ∈ U, (rates ω).rateAB d < rData}

/-- Alice--Bob secrecy outage probability on `(Ω, μ)` for sub-channel set `U`. -/
abbrev aliceBobSopProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N M : ℕ}
    (U : Finset (Fin N)) (rates : Ω → SlotRates N M) (rData : ℝ) : ℝ :=
  μ.real {ω | instantaneousSecrecyRate U (rates ω).rateAB (rates ω).rateAE < rData}

/-- Bob--Alice secrecy outage probability on `(Ω, μ)` for sub-channel set `U`. -/
abbrev bobAliceSopProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N M : ℕ}
    (U : Finset (Fin N)) (rates : Ω → SlotRates N M) (rKey : ℝ) : ℝ :=
  μ.real {ω | instantaneousSecrecyRate U (rates ω).rateBA (rates ω).rateBE < rKey}

/-- Integrated measure-space monotonicity of `conditionalSecureThroughput` (Eq. (25)) in
$p_{\mathrm{OTP}}$ over any probability space `(Ω, μ)` with random `SlotRates` whenever
eavesdropper rates are nonnegative (`main.tex:875`). -/
theorem conditionalSecureThroughput_mono_pOtp_measure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (sys : MisomeOfdmSystem)
    (sp : SubchannelSplit sys.numSubchannels)
    (rates : Ω → SlotRates sys.numSubchannels sys.numEves)
    (hEveNonneg : ∀ ω m d, 0 ≤ (rates ω).rateAE m d) {pOtp₁ pOtp₂ : ℝ} (hpOtp : pOtp₁ ≤ pOtp₂) :
    conditionalSecureThroughput pOtp₁
        (aliceBobOpProb μ sp.dataSet rates sys.targetDataRate)
        (aliceBobOpProb μ Finset.univ rates sys.targetDataRate)
        (aliceBobSopProb μ sp.dataSet rates sys.targetDataRate)
        (aliceBobSopProb μ Finset.univ rates sys.targetDataRate)
        (bobAliceSopProb μ sp.keySet rates sys.targetKeyRate)
        sys.targetDataRate ≤
      conditionalSecureThroughput pOtp₂
        (aliceBobOpProb μ sp.dataSet rates sys.targetDataRate)
        (aliceBobOpProb μ Finset.univ rates sys.targetDataRate)
        (aliceBobSopProb μ sp.dataSet rates sys.targetDataRate)
        (aliceBobSopProb μ Finset.univ rates sys.targetDataRate)
        (bobAliceSopProb μ sp.keySet rates sys.targetKeyRate)
        sys.targetDataRate := by
  have hdomData := outage_le_secrecyOutage μ sys.numEves_pos sp.dataSet
    (fun ω ↦ (rates ω).rateAB) (fun ω ↦ (rates ω).rateAE)
    (fun ω m d _ ↦ hEveNonneg ω m d) sys.targetDataRate_pos
  have hdomAll := outage_le_secrecyOutage μ sys.numEves_pos Finset.univ
    (fun ω ↦ (rates ω).rateAB) (fun ω ↦ (rates ω).rateAE)
    (fun ω m d _ ↦ hEveNonneg ω m d) sys.targetDataRate_pos
  exact conditionalSecureThroughput_mono_pOtp hpOtp hdomData hdomAll
    measureReal_nonneg measureReal_le_one sys.targetDataRate_pos.le

/-- Integrated measure-space OTP-vs-wiretap dominance on any probability space `(Ω, μ)`:
pure OTP encryption ($p_{\mathrm{OTP}} = 1$) dominates pure wiretap coding
($p_{\mathrm{OTP}} = 0$) (`main.tex:875`). -/
theorem otp_dominates_wiretap_measure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (sys : MisomeOfdmSystem)
    (sp : SubchannelSplit sys.numSubchannels)
    (rates : Ω → SlotRates sys.numSubchannels sys.numEves)
    (hEveNonneg : ∀ ω m d, 0 ≤ (rates ω).rateAE m d) :
    conditionalSecureThroughput 0
        (aliceBobOpProb μ sp.dataSet rates sys.targetDataRate)
        (aliceBobOpProb μ Finset.univ rates sys.targetDataRate)
        (aliceBobSopProb μ sp.dataSet rates sys.targetDataRate)
        (aliceBobSopProb μ Finset.univ rates sys.targetDataRate)
        (bobAliceSopProb μ sp.keySet rates sys.targetKeyRate)
        sys.targetDataRate ≤
      conditionalSecureThroughput 1
        (aliceBobOpProb μ sp.dataSet rates sys.targetDataRate)
        (aliceBobOpProb μ Finset.univ rates sys.targetDataRate)
        (aliceBobSopProb μ sp.dataSet rates sys.targetDataRate)
        (aliceBobSopProb μ Finset.univ rates sys.targetDataRate)
        (bobAliceSopProb μ sp.keySet rates sys.targetKeyRate)
        sys.targetDataRate :=
  conditionalSecureThroughput_mono_pOtp_measure μ sys sp rates hEveNonneg zero_le_one

/-- Integrated measure-space throughput bounds $0 \le \mathcal{T}_{\mathrm{s}} \le
\mathcal{R}_{\mathrm{data}}$ for `secureThroughput` (Eqs. (26)--(28)) evaluated directly from
outage event probabilities on `(Ω, μ)`. -/
theorem secureThroughput_measure_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (sys : MisomeOfdmSystem)
    (sp : SubchannelSplit sys.numSubchannels)
    (rates : Ω → SlotRates sys.numSubchannels sys.numEves) :
    let t := secureThroughput sys.keyRatio
      (aliceBobOpProb μ sp.dataSet rates sys.targetDataRate)
      (aliceBobOpProb μ Finset.univ rates sys.targetDataRate)
      (aliceBobSopProb μ sp.dataSet rates sys.targetDataRate)
      (aliceBobSopProb μ Finset.univ rates sys.targetDataRate)
      (bobAliceSopProb μ sp.keySet rates sys.targetKeyRate)
      (bobAliceSopProb μ Finset.univ rates sys.targetKeyRate)
      sys.targetDataRate
    0 ≤ t ∧ t ≤ sys.targetDataRate :=
  secureThroughput_bounds sys.keyRatio_pos
    measureReal_nonneg measureReal_le_one measureReal_nonneg measureReal_le_one
    measureReal_nonneg measureReal_le_one measureReal_nonneg measureReal_le_one
    measureReal_nonneg measureReal_le_one measureReal_nonneg measureReal_le_one
    sys.targetDataRate_pos.le

/-- Key-rate scaling monotonicity (Section IV, `main.tex:894–896`): increasing $K$ lowers the target
secret-key rate $\mathcal{R}_{\mathrm{key}} = \mathcal{R}_{\mathrm{data}} / K$, so the SISO
key-success probability $1 - P_{\mathrm{BA}}^{\mathrm{SOP}}(\mathcal{R}_{\mathrm{data}} / K)$ is
monotone non-decreasing in $K$ for fixed sub-channel allocation, SNR, and SNR gap
`0 < gapBA`. -/
theorem keyPacket_success_mono_keyRatio {K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) (hK : K₁ ≤ K₂)
    {rData snrB gapBA : ℝ} {blockLen : ℕ}
    (hr : 0 < rData) (hsnr : 0 < snrB) (hgap : 0 < gapBA) :
    1 - singleSubchannelSisoSop (rData / K₁) blockLen snrB gapBA ≤
      1 - singleSubchannelSisoSop (rData / K₂) blockLen snrB gapBA := by
  have hK1pos : (0 : ℝ) < (K₁ : ℝ) := Nat.cast_pos.mpr hK₁
  have hrle : rData / K₂ ≤ rData / K₁ := div_le_div_of_nonneg_left hr.le hK1pos (Nat.cast_le.mpr hK)
  have hexple :
      rData / K₂ * (blockLen : ℝ) ≤ rData / K₁ * (blockLen : ℝ) :=
    mul_le_mul_of_nonneg_right hrle (Nat.cast_nonneg _)
  have hC : (2 : ℝ) ^ (rData / K₂ * (blockLen : ℝ)) ≤
      (2 : ℝ) ^ (rData / K₁ * (blockLen : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexple
  have hC2_ge1 : 1 ≤ (2 : ℝ) ^ (rData / K₂ * (blockLen : ℝ)) :=
    one_le_rpow (by norm_num) (by positivity)
  have hgapC :
      gapBA * (2 : ℝ) ^ (rData / K₂ * (blockLen : ℝ)) ≤
        gapBA * (2 : ℝ) ^ (rData / K₁ * (blockLen : ℝ)) :=
    mul_le_mul_of_nonneg_left hC hgap.le
  have hden1 :
      1 / (1 + gapBA * (2 : ℝ) ^ (rData / K₁ * (blockLen : ℝ))) ≤
        1 / (1 + gapBA * (2 : ℝ) ^ (rData / K₂ * (blockLen : ℝ))) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hexp1 :
      Real.exp (-(((2 : ℝ) ^ (rData / K₁ * (blockLen : ℝ)) - 1) / (snrB / gapBA))) ≤
        Real.exp (-(((2 : ℝ) ^ (rData / K₂ * (blockLen : ℝ)) - 1) / (snrB / gapBA))) := by
    rw [Real.exp_le_exp]
    have hnum : ((2 : ℝ) ^ (rData / K₂ * (blockLen : ℝ)) - 1) / (snrB / gapBA) ≤
        ((2 : ℝ) ^ (rData / K₁ * (blockLen : ℝ)) - 1) / (snrB / gapBA) :=
      div_le_div_of_nonneg_right (by linarith) (div_pos hsnr hgap).le
    linarith
  have hprod :
      (1 / (1 + gapBA * (2 : ℝ) ^ (rData / K₁ * (blockLen : ℝ)))) *
          Real.exp (-(((2 : ℝ) ^ (rData / K₁ * (blockLen : ℝ)) - 1) / (snrB / gapBA))) ≤
        (1 / (1 + gapBA * (2 : ℝ) ^ (rData / K₂ * (blockLen : ℝ)))) *
          Real.exp (-(((2 : ℝ) ^ (rData / K₂ * (blockLen : ℝ)) - 1) / (snrB / gapBA))) :=
    mul_le_mul hden1 hexp1 (Real.exp_pos _).le (by positivity)
  rw [singleSubchannelSisoSop_def, singleSubchannelSisoSop_def]
  linarith

/-- For fixed probability numerator `q ≥ 0`, the ratio `q / K` is antitone in `K ≥ 1`
(capturing the denominator growth in $(1 - P_{\mathrm{BA}}^{\mathrm{SOP}}) / K$, Section IV,
`main.tex:894–896`). -/
theorem keyProbRatio_antitone_keyRatio {K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) (hK : K₁ ≤ K₂)
    {q : ℝ} (hq : 0 ≤ q) :
    q / (K₂ : ℝ) ≤ q / (K₁ : ℝ) :=
  div_le_div_of_nonneg_left hq (Nat.cast_pos.mpr hK₁) (Nat.cast_le.mpr hK)

/-! ### Section V.B: Finite-grid offline parameter optimization (Eq. (33), Algorithm 1 `euclid`) -/

/-- The finite offline optimization domain $\{1, \dots, N\} \times \{1, \dots, Q_{\max}\}$ from
Eq. (33) of Section V.B (`main.tex:975`). -/
def offlineFeasibleGrid (N Qmax : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc 1 N ×ˢ Finset.Icc 1 Qmax

/-- Definitional unfolding for `offlineFeasibleGrid`. -/
theorem offlineFeasibleGrid_def (N Qmax : ℕ) :
    offlineFeasibleGrid N Qmax = Finset.Icc 1 N ×ˢ Finset.Icc 1 Qmax :=
  rfl

/-- Nonemptiness of `offlineFeasibleGrid N Qmax` whenever $N \ge 1$ and $Q_{\max} \ge 1$. -/
theorem nonempty_offlineFeasibleGrid {N Qmax : ℕ} (hN : 1 ≤ N) (hQ : 1 ≤ Qmax) :
    (offlineFeasibleGrid N Qmax).Nonempty := by
  refine ⟨(1, 1), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN⟩,
    Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩⟩⟩

/-- Cardinality of `offlineFeasibleGrid N Qmax` equals $N \times Q_{\max}$ (`main.tex:977`). -/
theorem card_offlineFeasibleGrid (N Qmax : ℕ) :
    (offlineFeasibleGrid N Qmax).card = N * Qmax := by
  simp [offlineFeasibleGrid, Finset.card_product]

/-- Existence of a maximizer `(N_data^*, K^*)` attaining the global maximum of any throughput
objective `obj : ℕ × ℕ → ℝ` over `offlineFeasibleGrid N Qmax` (Section V.B, Eq. (33)). -/
theorem exists_max_offlineGrid {N Qmax : ℕ} (hN : 1 ≤ N) (hQ : 1 ≤ Qmax)
    (obj : ℕ × ℕ → ℝ) :
    ∃ p ∈ offlineFeasibleGrid N Qmax, ∀ q ∈ offlineFeasibleGrid N Qmax, obj q ≤ obj p :=
  (offlineFeasibleGrid N Qmax).exists_max_image obj (nonempty_offlineFeasibleGrid hN hQ)

/-- Optimal offline design parameters `(N_data^*, K^*)` maximizing `obj` over
`offlineFeasibleGrid N Qmax` when `1 ≤ N` and `1 ≤ Qmax`. -/
def offlineOptimalParams {N Qmax : ℕ} (hN : 1 ≤ N) (hQ : 1 ≤ Qmax)
    (obj : ℕ × ℕ → ℝ) : ℕ × ℕ :=
  (exists_max_offlineGrid hN hQ obj).choose

/-- `offlineOptimalParams` belongs to `offlineFeasibleGrid N Qmax` and attains the global
maximum over the grid (Eq. (33)). -/
theorem offlineOptimalParams_spec {N Qmax : ℕ} (hN : 1 ≤ N) (hQ : 1 ≤ Qmax)
    (obj : ℕ × ℕ → ℝ) :
    offlineOptimalParams hN hQ obj ∈ offlineFeasibleGrid N Qmax ∧
      ∀ q ∈ offlineFeasibleGrid N Qmax, obj q ≤ obj (offlineOptimalParams hN hQ obj) :=
  (exists_max_offlineGrid hN hQ obj).choose_spec

/-- The interior loop grid $\{1, \dots, N - 1\} \times \{1, \dots, Q_{\max} - 1\}$ visited by
Algorithm 1 (`euclid`, `while N_data ≠ N` and `while K ≠ Q_max`, `main.tex:985, 988`) is strictly
contained in `offlineFeasibleGrid N Qmax`. -/
def algo1LoopGrid (N Qmax : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Ico 1 N ×ˢ Finset.Ico 1 Qmax

/-- Definitional unfolding for `algo1LoopGrid`. -/
theorem algo1LoopGrid_def (N Qmax : ℕ) :
    algo1LoopGrid N Qmax = Finset.Ico 1 N ×ˢ Finset.Ico 1 Qmax :=
  rfl

/-- Every pair visited by Algorithm 1's `while` loops lies in `offlineFeasibleGrid N Qmax`, and
its cardinality is `(N - 1) * (Qmax - 1)`. -/
theorem algo1LoopGrid_subset_and_card (N Qmax : ℕ) :
    algo1LoopGrid N Qmax ⊆ offlineFeasibleGrid N Qmax ∧
      (algo1LoopGrid N Qmax).card = (N - 1) * (Qmax - 1) := by
  refine ⟨Finset.product_subset_product Finset.Ico_subset_Icc_self Finset.Ico_subset_Icc_self, ?_⟩
  simp [algo1LoopGrid, Finset.card_product]

/-! ### Section V.C: Dynamic sub-channel allocation scheme (Fig. `fig:flowChart2`) -/

/-- Minimum number of top-ranked sub-channels $m \le N$ required for the cumulative score of
the best $m$ sub-channels to strictly exceed `target` (`>` as in Fig. `fig:flowChart2`), returning
$N + 1$ if not even all $N$ sub-channels strictly exceed `target`. -/
def dynamicMinSubchannels {N : ℕ} (score : Fin N → ℝ) (target : ℝ) : ℕ :=
  Nat.find (p := fun m ↦ m = N + 1 ∨
      (m ≤ N ∧ target < ∑ d ∈ selectTopSubchannels m score, score d))
    ⟨N + 1, Or.inl rfl⟩

/-- When all $N$ sub-channels achieve cumulative score $> \mathrm{target}$,
`dynamicMinSubchannels score target ≤ N`, the selected $m$ sub-channels achieve cumulative score
$> \mathrm{target}$, and no strictly smaller $m' < m$ achieves $> \mathrm{target}$. -/
theorem dynamicMinSubchannels_spec {N : ℕ} (score : Fin N → ℝ) {target : ℝ}
    (hall : target < ∑ d : Fin N, score d) :
    let m := dynamicMinSubchannels score target
    m ≤ N ∧
      target < ∑ d ∈ selectTopSubchannels m score, score d ∧
      (∀ m' < m, ∑ d ∈ selectTopSubchannels m' score, score d ≤ target) := by
  have hex : ∃ m, m = N + 1 ∨ (m ≤ N ∧ target < ∑ d ∈ selectTopSubchannels m score, score d) :=
    ⟨N + 1, Or.inl rfl⟩
  have hspec := Nat.find_spec hex
  have hN_good : N ≤ N ∧ target < ∑ d ∈ selectTopSubchannels N score, score d := by
    refine ⟨le_rfl, ?_⟩
    have hcard : (selectTopSubchannels N score).card = N := by
      rw [card_selectTopSubchannels, min_self]
    have hfull : selectTopSubchannels N score = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
    simpa [hfull] using hall
  have hleN : dynamicMinSubchannels score target ≤ N :=
    Nat.find_min' hex (Or.inr hN_good)
  have hne : dynamicMinSubchannels score target ≠ N + 1 := by omega
  rcases hspec with htop | ⟨hle, hgt⟩
  · exact (hne htop).elim
  · refine ⟨hle, hgt, fun m' hm' ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    have hm'_le : m' ≤ N := le_trans hm'.le hle
    have hmin : dynamicMinSubchannels score target ≤ m' :=
      Nat.find_min' hex (Or.inr ⟨hm'_le, hnot⟩)
    omega

/-- Minimum number of top-ranked secret-key sub-channels $m \le N$ required for Bob's true
instantaneous secrecy rate `instantaneousSecrecyRate (selectTopSubchannels m baScore) rates.rateBA
rates.rateBE` to strictly exceed `targetKeyRate` (Fig. `fig:flowChart2`, `main.tex:1001--1013`),
returning $N + 1$ if not even all $N$ sub-channels exceed `targetKeyRate`. -/
def dynamicMinKeySubchannels {N M : ℕ} (hM : 0 < M) (rates : SlotRates N M)
    (targetKeyRate : ℝ) : ℕ :=
  let baScore : Fin N → ℝ := fun k ↦
    rates.rateBA k -
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) (fun m ↦ rates.rateBE m k)
  Nat.find (p := fun m ↦ m = N + 1 ∨
      (m ≤ N ∧ targetKeyRate < instantaneousSecrecyRate (selectTopSubchannels m baScore)
        rates.rateBA rates.rateBE))
    ⟨N + 1, Or.inl rfl⟩

/-- When all $N$ sub-channels achieve Bob--Alice instantaneous secrecy rate $>
\mathcal{R}_{\mathrm{key}}$, `dynamicMinKeySubchannels hM rates targetKeyRate ≤ N` selects the
minimum number $m$ of top `baScore`-ranked sub-channels whose true instantaneous secrecy rate
strictly exceeds `targetKeyRate` (Fig. `fig:flowChart2`). -/
theorem dynamicMinKeySubchannels_spec {N M : ℕ} (hM : 0 < M) (rates : SlotRates N M)
    {targetKeyRate : ℝ}
    (hall : targetKeyRate < instantaneousSecrecyRate Finset.univ rates.rateBA rates.rateBE) :
    let baScore : Fin N → ℝ := fun k ↦
      rates.rateBA k -
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) (fun m ↦ rates.rateBE m k)
    let m := dynamicMinKeySubchannels hM rates targetKeyRate
    m ≤ N ∧
      targetKeyRate <
        instantaneousSecrecyRate (selectTopSubchannels m baScore) rates.rateBA rates.rateBE ∧
      ∀ m' < m,
        instantaneousSecrecyRate (selectTopSubchannels m' baScore) rates.rateBA rates.rateBE ≤
          targetKeyRate := by
  let baScore : Fin N → ℝ := fun k ↦
    rates.rateBA k -
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) (fun m ↦ rates.rateBE m k)
  have hex : ∃ m, m = N + 1 ∨
      (m ≤ N ∧ targetKeyRate < instantaneousSecrecyRate (selectTopSubchannels m baScore)
        rates.rateBA rates.rateBE) :=
    ⟨N + 1, Or.inl rfl⟩
  have hspec := Nat.find_spec hex
  have hN_good : N ≤ N ∧
      targetKeyRate < instantaneousSecrecyRate (selectTopSubchannels N baScore)
        rates.rateBA rates.rateBE := by
    refine ⟨le_rfl, ?_⟩
    have hcard : (selectTopSubchannels N baScore).card = N := by
      rw [card_selectTopSubchannels, min_self]
    have hfull : selectTopSubchannels N baScore = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
    simpa [hfull] using hall
  have hleN : dynamicMinKeySubchannels hM rates targetKeyRate ≤ N :=
    Nat.find_min' hex (Or.inr hN_good)
  have hne : dynamicMinKeySubchannels hM rates targetKeyRate ≠ N + 1 := by omega
  rcases hspec with htop | ⟨hle, hgt⟩
  · exact (hne htop).elim
  · refine ⟨hle, hgt, fun m' hm' ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    have hm'_le : m' ≤ N := le_trans hm'.le hle
    have hmin : dynamicMinKeySubchannels hM rates targetKeyRate ≤ m' :=
      Nat.find_min' hex (Or.inr ⟨hm'_le, hnot⟩)
    omega

/-- Single-slot outcome of the dynamic minimum-subchannel scheme (Section V.C,
Fig. `fig:flowChart2`). -/
@[ext]
structure DynamicSlotOutcome where
  /-- Next secret-key queue occupancy $Q_{\mathrm{key}}(t+1)$. -/
  nextQueue : ℕ
  /-- Allocated data sub-channels count $N_{\mathrm{data}}$. -/
  numDataAssigned : ℕ
  /-- Allocated key sub-channels count $N_{\mathrm{key}}$. -/
  numKeyAssigned : ℕ
  /-- Whether Alice transmits data in this slot. -/
  aliceTransmits : Bool
  /-- Whether Alice uses OTP encryption. -/
  usedOtp : Bool
  /-- Whether Bob transmits a secret-key packet in this slot. -/
  bobTransmitsKey : Bool
  /-- Achieved Alice--Bob secrecy rate in this slot. -/
  achievedSecrecyRateAB : ℝ

/-- Deterministic single-slot transition of the dynamic scheme in Section V.C
(Fig. `fig:flowChart2`, `main.tex:1001--1013`):
- If $Q_{\mathrm{key}}(t) \ge K$ and full-block $R_{\mathrm{AB}}(N) > \mathcal{R}_{\mathrm{data}}$:
  Alice selects the minimum $N_{\mathrm{data}} \le N$ top sub-channels satisfying
  $R_{\mathrm{AB}} > \mathcal{R}_{\mathrm{data}}$, consumes $K$ keys via OTP, and Bob uses the
  remaining $N_{\mathrm{key}} = N - N_{\mathrm{data}}$ sub-channels whenever
  $R_{\mathrm{s,BA}}(N_{\mathrm{key}}) > \mathcal{R}_{\mathrm{key}}$ (if
  $R_{\mathrm{AB}}(N) \le \mathcal{R}_{\mathrm{data}}$, Alice remains silent with
  $N_{\mathrm{key}} = N$).
- If $Q_{\mathrm{key}}(t) < K$: Bob checks $R_{\mathrm{s,BA}}(N) > \mathcal{R}_{\mathrm{key}}$,
  takes the minimum $N_{\mathrm{key}} \le N$ top secrecy sub-channels exceeding
  $\mathcal{R}_{\mathrm{key}}$ via `dynamicMinKeySubchannels` (adding 1 key packet), and Alice
  transmits via wiretap coding on the remaining $N_{\mathrm{data}} = N - N_{\mathrm{key}}$
  sub-channels iff $R_{\mathrm{s,AB}}(N_{\mathrm{data}}) > \mathcal{R}_{\mathrm{data}}$ (if Bob
  cannot meet $\mathcal{R}_{\mathrm{key}}$ on $N$ sub-channels, Bob stays silent and Alice uses
  all $N$). -/
def dynamicSchemeStep (sys : MisomeOfdmSystem) (qKey : ℕ)
    (rates : SlotRates sys.numSubchannels sys.numEves) : DynamicSlotOutcome :=
  if sys.keyRatio ≤ qKey then
    let rFullAB : ℝ := ∑ d : Fin sys.numSubchannels, rates.rateAB d
    if sys.targetDataRate < rFullAB then
      let nData : ℕ := dynamicMinSubchannels rates.rateAB sys.targetDataRate
      let uData : Finset (Fin sys.numSubchannels) := selectTopSubchannels nData rates.rateAB
      let uKey : Finset (Fin sys.numSubchannels) := uDataᶜ
      let rsBA : ℝ := instantaneousSecrecyRate uKey rates.rateBA rates.rateBE
      let bobTx : Bool := decide (sys.targetKeyRate < rsBA)
      let qAfterOtp : ℕ := qKey - sys.keyRatio
      let qNext : ℕ := if bobTx then min sys.queueCapacity (qAfterOtp + 1) else qAfterOtp
      { nextQueue := qNext
        numDataAssigned := uData.card
        numKeyAssigned := uKey.card
        aliceTransmits := true
        usedOtp := true
        bobTransmitsKey := bobTx
        achievedSecrecyRateAB := ∑ d ∈ uData, rates.rateAB d }
    else
      let rsFullBA : ℝ := instantaneousSecrecyRate Finset.univ rates.rateBA rates.rateBE
      let bobTx : Bool := decide (sys.targetKeyRate < rsFullBA)
      let qNext : ℕ := if bobTx then min sys.queueCapacity (qKey + 1) else qKey
      { nextQueue := qNext
        numDataAssigned := 0
        numKeyAssigned := sys.numSubchannels
        aliceTransmits := false
        usedOtp := false
        bobTransmitsKey := bobTx
        achievedSecrecyRateAB := 0 }
  else
    let baScore : Fin sys.numSubchannels → ℝ := fun k ↦
      rates.rateBA k -
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.numEves_pos⟩⟩)
          (fun m ↦ rates.rateBE m k)
    let rsFullBA : ℝ := instantaneousSecrecyRate Finset.univ rates.rateBA rates.rateBE
    if sys.targetKeyRate < rsFullBA then
      let nKey : ℕ := dynamicMinKeySubchannels sys.numEves_pos rates sys.targetKeyRate
      let uKey : Finset (Fin sys.numSubchannels) := selectTopSubchannels nKey baScore
      let uData : Finset (Fin sys.numSubchannels) := uKeyᶜ
      let bobRealSec : ℝ := instantaneousSecrecyRate uKey rates.rateBA rates.rateBE
      let bobTx : Bool := decide (sys.targetKeyRate < bobRealSec)
      let rsAB : ℝ := instantaneousSecrecyRate uData rates.rateAB rates.rateAE
      let aliceTx : Bool := decide (sys.targetDataRate < rsAB)
      let qNext : ℕ := if bobTx then min sys.queueCapacity (qKey + 1) else qKey
      { nextQueue := qNext
        numDataAssigned := uData.card
        numKeyAssigned := uKey.card
        aliceTransmits := aliceTx
        usedOtp := false
        bobTransmitsKey := bobTx
        achievedSecrecyRateAB := if aliceTx then rsAB else 0 }
    else
      let rsAB : ℝ := instantaneousSecrecyRate Finset.univ rates.rateAB rates.rateAE
      let aliceTx : Bool := decide (sys.targetDataRate < rsAB)
      { nextQueue := qKey
        numDataAssigned := sys.numSubchannels
        numKeyAssigned := 0
        aliceTransmits := aliceTx
        usedOtp := false
        bobTransmitsKey := false
        achievedSecrecyRateAB := if aliceTx then rsAB else 0 }

/-- Sub-channel conservation holds in every branch of `dynamicSchemeStep`:
`numDataAssigned + numKeyAssigned = sys.numSubchannels`. -/
theorem dynamicSchemeStep_conservation (sys : MisomeOfdmSystem) (qKey : ℕ)
    (rates : SlotRates sys.numSubchannels sys.numEves) :
    (dynamicSchemeStep sys qKey rates).numDataAssigned +
      (dynamicSchemeStep sys qKey rates).numKeyAssigned = sys.numSubchannels := by
  dsimp only [dynamicSchemeStep]
  by_cases hq : sys.keyRatio ≤ qKey
  · rw [ite_eq_left hq]
    by_cases hfullAB : sys.targetDataRate < ∑ d : Fin sys.numSubchannels, rates.rateAB d
    · rw [ite_eq_left hfullAB]
      dsimp only
      rw [Finset.card_compl, Fintype.card_fin]
      exact Nat.add_sub_of_le (le_trans (Finset.card_le_univ _) (by simp))
    · rw [ite_eq_right hfullAB]
      exact Nat.zero_add _
  · rw [ite_eq_right hq]
    by_cases hfullBA : sys.targetKeyRate <
        instantaneousSecrecyRate Finset.univ rates.rateBA rates.rateBE
    · rw [ite_eq_left hfullBA]
      dsimp only
      rw [Finset.card_compl, Fintype.card_fin, add_comm]
      exact Nat.add_sub_of_le (le_trans (Finset.card_le_univ _) (by simp))
    · rw [ite_eq_right hfullBA]
      exact Nat.add_zero _

/-- In the OTP branch ($Q_{\mathrm{key}}(t) \ge K$ and $R_{\mathrm{AB}}(N) >
\mathcal{R}_{\mathrm{data}}$), `dynamicSchemeStep` achieves `achievedSecrecyRateAB > targetDataRate`
using the minimal possible sub-channel count `nData` (Fig. `fig:flowChart2`). -/
theorem dynamicSchemeStep_otp_minimal (sys : MisomeOfdmSystem) (qKey : ℕ)
    (rates : SlotRates sys.numSubchannels sys.numEves)
    (hq : sys.keyRatio ≤ qKey) (hfull : sys.targetDataRate < ∑ d, rates.rateAB d) :
    let out := dynamicSchemeStep sys qKey rates
    out.aliceTransmits = true ∧ out.usedOtp = true ∧
      sys.targetDataRate < out.achievedSecrecyRateAB ∧
      out.numDataAssigned ≤ sys.numSubchannels ∧
      ∀ m' < out.numDataAssigned,
        ∑ d ∈ selectTopSubchannels m' rates.rateAB, rates.rateAB d ≤ sys.targetDataRate := by
  have hspec := dynamicMinSubchannels_spec rates.rateAB hfull
  rcases hspec with ⟨hle, hgt, hmin⟩
  have hcard :
      (selectTopSubchannels (dynamicMinSubchannels rates.rateAB sys.targetDataRate)
        rates.rateAB).card = dynamicMinSubchannels rates.rateAB sys.targetDataRate := by
    rw [card_selectTopSubchannels, min_eq_left hle]
  have hfull' : sys.targetDataRate < ∑ d : Fin sys.numSubchannels, rates.rateAB d := hfull
  intro out
  have hout : out =
      { nextQueue :=
          if decide (sys.targetKeyRate < instantaneousSecrecyRate
              (selectTopSubchannels (dynamicMinSubchannels rates.rateAB sys.targetDataRate)
                rates.rateAB)ᶜ rates.rateBA rates.rateBE) then
            min sys.queueCapacity (qKey - sys.keyRatio + 1)
          else qKey - sys.keyRatio
        numDataAssigned :=
          (selectTopSubchannels (dynamicMinSubchannels rates.rateAB sys.targetDataRate)
            rates.rateAB).card
        numKeyAssigned :=
          (selectTopSubchannels (dynamicMinSubchannels rates.rateAB sys.targetDataRate)
            rates.rateAB)ᶜ.card
        aliceTransmits := true
        usedOtp := true
        bobTransmitsKey := decide (sys.targetKeyRate < instantaneousSecrecyRate
          (selectTopSubchannels (dynamicMinSubchannels rates.rateAB sys.targetDataRate)
            rates.rateAB)ᶜ rates.rateBA rates.rateBE)
        achievedSecrecyRateAB := ∑ d ∈ selectTopSubchannels
          (dynamicMinSubchannels rates.rateAB sys.targetDataRate) rates.rateAB,
          rates.rateAB d } := by
    dsimp [out, dynamicSchemeStep]
    rw [ite_eq_left hq, ite_eq_left hfull']
  rw [hout]
  refine ⟨rfl, rfl, hgt, ?_, fun m' hm' ↦ hmin m' (hcard ▸ hm')⟩
  rw [hcard]
  exact hle

/-- In the wiretap branch ($Q_{\mathrm{key}}(t) < K$ and $R_{\mathrm{s,BA}}(N) >
\mathcal{R}_{\mathrm{key}}$), `dynamicSchemeStep` guarantees Bob transmits a secret-key packet
(`bobTransmitsKey = true`, advancing the queue to `min sys.queueCapacity (qKey + 1)`), assigns
`numDataAssigned + numKeyAssigned = N` without OTP (`usedOtp = false`), and selects the minimal
number of top `baScore`-ranked sub-channels whose Bob--Alice instantaneous secrecy rate exceeds
`sys.targetKeyRate` (Fig. `fig:flowChart2`). -/
theorem dynamicSchemeStep_wiretap_minimal (sys : MisomeOfdmSystem) (qKey : ℕ)
    (rates : SlotRates sys.numSubchannels sys.numEves)
    (hq : qKey < sys.keyRatio)
    (hfullBA : sys.targetKeyRate <
      instantaneousSecrecyRate Finset.univ rates.rateBA rates.rateBE) :
    let baScore : Fin sys.numSubchannels → ℝ := fun k ↦
      rates.rateBA k -
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.numEves_pos⟩⟩)
          (fun m ↦ rates.rateBE m k)
    let out := dynamicSchemeStep sys qKey rates
    out.usedOtp = false ∧
      out.bobTransmitsKey = true ∧
      out.numDataAssigned + out.numKeyAssigned = sys.numSubchannels ∧
      out.numKeyAssigned ≤ sys.numSubchannels ∧
      out.nextQueue = min sys.queueCapacity (qKey + 1) ∧
      sys.targetKeyRate <
        instantaneousSecrecyRate (selectTopSubchannels out.numKeyAssigned baScore)
          rates.rateBA rates.rateBE ∧
      ∀ m' < out.numKeyAssigned,
        instantaneousSecrecyRate (selectTopSubchannels m' baScore)
          rates.rateBA rates.rateBE ≤ sys.targetKeyRate := by
  have hcon := dynamicSchemeStep_conservation sys qKey rates
  have hq' : ¬ sys.keyRatio ≤ qKey := not_le.mpr hq
  have hspec := dynamicMinKeySubchannels_spec sys.numEves_pos rates hfullBA
  intro baScore out
  rcases hspec with ⟨hle, hgt, hmin⟩
  let nKey : ℕ := dynamicMinKeySubchannels sys.numEves_pos rates sys.targetKeyRate
  have hcard : (selectTopSubchannels nKey baScore).card = nKey := by
    rw [card_selectTopSubchannels, min_eq_left hle]
  have hbob : decide (sys.targetKeyRate <
      instantaneousSecrecyRate (selectTopSubchannels nKey baScore) rates.rateBA rates.rateBE) =
      true := decide_eq_true hgt
  have hout : out =
      { nextQueue :=
          if decide (sys.targetKeyRate <
              instantaneousSecrecyRate (selectTopSubchannels nKey baScore)
                rates.rateBA rates.rateBE) then
            min sys.queueCapacity (qKey + 1)
          else qKey
        numDataAssigned := (selectTopSubchannels nKey baScore)ᶜ.card
        numKeyAssigned := (selectTopSubchannels nKey baScore).card
        aliceTransmits :=
          decide (sys.targetDataRate <
            instantaneousSecrecyRate (selectTopSubchannels nKey baScore)ᶜ
              rates.rateAB rates.rateAE)
        usedOtp := false
        bobTransmitsKey :=
          decide (sys.targetKeyRate <
            instantaneousSecrecyRate (selectTopSubchannels nKey baScore)
              rates.rateBA rates.rateBE)
        achievedSecrecyRateAB :=
          if decide (sys.targetDataRate <
              instantaneousSecrecyRate (selectTopSubchannels nKey baScore)ᶜ
                rates.rateAB rates.rateAE) then
            instantaneousSecrecyRate (selectTopSubchannels nKey baScore)ᶜ
              rates.rateAB rates.rateAE
          else 0 } := by
    dsimp [out, dynamicSchemeStep]
    rw [ite_eq_right hq', ite_eq_left hfullBA]
  have hnumKey : out.numKeyAssigned = nKey := by
    rw [hout]
    exact hcard
  have hbobOut : out.bobTransmitsKey = true := by
    rw [hout]
    exact hbob
  have hnextOut : out.nextQueue = min sys.queueCapacity (qKey + 1) := by
    rw [hout]
    dsimp only
    rw [hbob, ite_eq_left rfl]
  have husedOut : out.usedOtp = false := by
    rw [hout]
  refine ⟨husedOut, hbobOut, hcon, ?_, hnextOut, ?_, ?_⟩
  · rw [hnumKey]
    exact hle
  · rw [hnumKey]
    exact hgt
  · intro m' hm'
    rw [hnumKey] at hm'
    exact hmin m' hm'

private lemma queueTransitionMatrix_step_pos {Qmax K qKey qNext : ℕ} (hK : 1 ≤ K) (hKQ : K ≤ Qmax)
    (hqQ : qKey ≤ Qmax) (hqNext : qNext ≤ Qmax)
    (hstep :
      (K ≤ qKey ∧ (qNext = qKey - K + 1 ∨ qNext = qKey - K ∨
        qNext = min Qmax (qKey + 1) ∨ qNext = qKey)) ∨
      (qKey < K ∧ (qNext = min Qmax (qKey + 1) ∨ qNext = qKey)))
    {lam f : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hf0 : 0 < f) (hf1 : f < 1) :
    0 < queueTransitionMatrix Qmax K lam f
      ⟨qKey, Nat.lt_succ_of_le hqQ⟩ ⟨qNext, Nat.lt_succ_of_le hqNext⟩ := by
  rw [queueTransitionMatrix_apply]
  dsimp only
  rcases hstep with ⟨hqK, hbr⟩ | ⟨hqlt, hbr⟩
  · have hnotlt : ¬ qKey < K := not_lt.mpr hqK
    rw [ite_eq_right hnotlt]
    by_cases hqTop : qKey < Qmax
    · rw [ite_eq_left hqTop]
      rcases hbr with rfl | rfl | rfl | rfl
      · split_ifs <;> first | (exfalso; omega) | nlinarith
      · split_ifs <;> first | (exfalso; omega) | nlinarith
      · have hmin : min Qmax (qKey + 1) = qKey + 1 := min_eq_right (by omega)
        simp only [hmin]
        split_ifs <;> first | (exfalso; omega) | nlinarith
      · split_ifs <;> first | (exfalso; omega) | nlinarith
    · have hqEq : qKey = Qmax := by omega
      rw [ite_eq_right hqTop]
      rcases hbr with rfl | rfl | rfl | rfl
      · simp only [hqEq]
        split_ifs <;> first | (exfalso; omega) | nlinarith
      · simp only [hqEq]
        split_ifs <;> first | (exfalso; omega) | nlinarith
      · have hmin : min Qmax (qKey + 1) = Qmax := min_eq_left (by omega)
        simp only [hmin]
        split_ifs <;> first | (exfalso; omega) | nlinarith
      · simp only [hqEq]
        split_ifs <;> first | (exfalso; omega) | nlinarith
  · have hq1 : qKey + 1 ≤ Qmax := by omega
    rw [ite_eq_left hqlt, ite_eq_left hq1]
    rcases hbr with rfl | rfl
    · have hmin : min Qmax (qKey + 1) = qKey + 1 := min_eq_right hq1
      simp only [hmin]
      split_ifs <;> first | (exfalso; omega) | nlinarith
    · split_ifs <;> first | (exfalso; omega) | nlinarith

/-- Bridge theorem connecting single-slot transitions of `fixedSchemeStep` (`SystemModel`) to
positive-probability edges of the Markov transition matrix `queueTransitionMatrix` (`MarkovQueue`):
for any valid queue occupancy `qKey ≤ sys.queueCapacity` and non-degenerate arrival/service
probabilities `0 < lam < 1` and `0 < f < 1`, `out := fixedSchemeStep sys N_data qKey rates` lands
in a valid queue state `hqNext : out.nextQueue ≤ sys.queueCapacity` whose transition entry
`queueTransitionMatrix sys.queueCapacity sys.keyRatio lam f ⟨qKey, _⟩ ⟨out.nextQueue, _⟩` is
strictly positive. -/
theorem fixedSchemeStep_matches_queueTransitionMatrix (sys : MisomeOfdmSystem) (N_data qKey : ℕ)
    (rates : SlotRates sys.numSubchannels sys.numEves) (hqQ : qKey ≤ sys.queueCapacity)
    {lam f : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hf0 : 0 < f) (hf1 : f < 1) :
    let out := fixedSchemeStep sys N_data qKey rates
    ∃ hqNext : out.nextQueue ≤ sys.queueCapacity,
      0 < queueTransitionMatrix sys.queueCapacity sys.keyRatio lam f
        ⟨qKey, Nat.lt_succ_of_le hqQ⟩ ⟨out.nextQueue, Nat.lt_succ_of_le hqNext⟩ := by
  have hcases := fixedSchemeStep_queue_cases sys N_data qKey rates hqQ
  dsimp only at hcases ⊢
  obtain ⟨qNext, hqNext_eq⟩ : ∃ qNext, (fixedSchemeStep sys N_data qKey rates).nextQueue = qNext :=
    ⟨_, rfl⟩
  obtain ⟨al, hal_eq⟩ : ∃ al, (fixedSchemeStep sys N_data qKey rates).aliceTransmits = al :=
    ⟨_, rfl⟩
  obtain ⟨bob, hbob_eq⟩ : ∃ bob, (fixedSchemeStep sys N_data qKey rates).bobTransmitsKey = bob :=
    ⟨_, rfl⟩
  rw [hqNext_eq, hal_eq, hbob_eq] at hcases
  rw [hqNext_eq]
  have hqNext : qNext ≤ sys.queueCapacity := by
    have hKpos := sys.keyRatio_pos
    rw [hcases]
    by_cases hqK : sys.keyRatio ≤ qKey
    · rw [ite_eq_left hqK]; cases al <;> cases bob <;> simp <;> omega
    · rw [ite_eq_right hqK]; cases bob <;> simp; omega
  refine ⟨hqNext, queueTransitionMatrix_step_pos sys.keyRatio_pos sys.keyRatio_le_queueCapacity
    hqQ hqNext ?_ hlam0 hlam1 hf0 hf1⟩
  by_cases hqK : sys.keyRatio ≤ qKey
  · left
    refine ⟨hqK, ?_⟩
    rw [hcases, ite_eq_left hqK]
    cases al <;> cases bob <;> simp
  · right
    refine ⟨not_le.mp hqK, ?_⟩
    rw [hcases, ite_eq_right hqK]
    cases bob <;> simp

end Papers.arxiv_2110_08707
