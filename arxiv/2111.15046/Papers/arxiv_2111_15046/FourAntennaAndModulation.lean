module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shayan Mohajer Hamidi, Amir Keyvan
   Khandani, Ehsan Bateni, "A Secure Key Sharing Algorithm Exploiting Phase Reciprocity in
   Wireless Channels", arXiv:2111.15046 (v1), https://arxiv.org/abs/2111.15046. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2111_15046.ModuloTwoPi

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Four-Antenna Traversing-Loop Protocol, $2^m$-PSK Phase-Rotation Modulation, and LOS Removal

This module formalizes the four-antenna traversing-loop key sharing protocol, the $2^m$-PSK
phase-rotation modulation and Forward Error Correction (FEC) stream secrecy analysis, and the
empirical complex mean subtraction for Line-of-Sight (LOS) bias removal from Sections II, III,
IV-B, V, and VI of Hamidi, Khandani, and Bateni, *A Secure Key Sharing Algorithm Exploiting Phase
Reciprocity in Wireless Channels* (`arXiv:2111.15046v1`).

## Main declarations

- `Papers.arxiv_2111_15046.FourAntennaLoop`,
  `Papers.arxiv_2111_15046.FourAntennaLoop.aliceReceivedRaw`,
  `Papers.arxiv_2111_15046.FourAntennaLoop.aliceRecordedPhase`,
  `Papers.arxiv_2111_15046.FourAntennaLoop.bobReceivedRaw`,
  `Papers.arxiv_2111_15046.FourAntennaLoop.bobRecordedPhase`,
  `Papers.arxiv_2111_15046.FourAntennaLoop.aliceRecordedPhase_eq`,
  `Papers.arxiv_2111_15046.FourAntennaLoop.bobRecordedPhase_eq`,
  `Papers.arxiv_2111_15046.FourAntennaLoop.aliceRecordedPhase_eq_bobRecordedPhase`:
  four-antenna phase parameters, pilot cancellation along the two traversing loops, and shared
  phase agreement under front-end calibration $\alpha\mathsf{a} = \mathsf{b}\beta$ and reciprocity.
- `Papers.arxiv_2111_15046.FourAntennaLoop.obs1`–`obs4`, `m1`–`m4`, `y1`, `y2`,
  `Papers.arxiv_2111_15046.FourAntennaLoop.y1_eq_addModTwoPi`,
  `Papers.arxiv_2111_15046.FourAntennaLoop.y2_eq_addModTwoPi`,
  `Papers.arxiv_2111_15046.fourAntenna_system_iff`,
  `Papers.arxiv_2111_15046.fourAntenna_system_existsUnique_for_every_ab`,
  `Papers.arxiv_2111_15046.fourAntenna_system_elimination`,
  `Papers.arxiv_2111_15046.hasLaw_m1_m2_m3_m4_uniform`,
  `Papers.arxiv_2111_15046.hasLaw_y1_y2_prod_uniform`,
  `Papers.arxiv_2111_15046.indepFun_ab_y1_y2`,
  `Papers.arxiv_2111_15046.mutualInfoRV_ab_y1_y2_eq_zero`:
  Eve's four loop observations, pilot-masked channel phases, reduced two-equation system,
  algebraic under-determinacy, and zero mutual information $I(\alpha\mathsf{b}^i; (y_1^i, y_2^i))$.
- `Papers.arxiv_2111_15046.pskAngle`, `pskMask`, `pskUnmask`, `pskUnmask_pskMask`,
  `hasLaw_pskMask_uniform`, `indepFun_pskMask`, `mutualInfoRV_pskMask_eq_zero`,
  `diffEntropy_uniformPhaseMeasure`, `diffEntropy_map_pskMask_eq_diffEntropy_map`,
  `shannonEntropyRVReal_uniform_pskSymbol`: $2^m$-PSK phase constellation, phase-rotation masking
  and de-rotation recovery, $I(X; Y) = 0$, $H(Y) - H(\Phi) = 0$, and $m \log 2$ symbol entropy.
- `Papers.arxiv_2111_15046.BinaryKey`, `uniformKeyPMF`, `pmfShannonEntropyReal_uniformKeyPMF`,
  `pmfShannonEntropyReal_fec_encode`, `fecKeyRate`, `pskMaskStream`,
  `hasLaw_pskMaskStream_pi_uniform`, `iIndepFun_pskMaskStream`, `indepFun_pskMaskStream`,
  `mutualInfoRV_pskMaskStream_eq_zero`, `qpskAngle`, `fecKeyRate_qpsk_half`:
  key entropy, zero added entropy of $r$ deterministic FEC redundancy bits, stream mutual
  independence and zero information leakage, and the rate-$1/2$ QPSK ($m = 2$) specialization.
- `Papers.arxiv_2111_15046.empiricalComplexMean`, `removeLOSBias`, `sum_removeLOSBias_eq_zero`,
  `empiricalComplexMean_removeLOSBias`, `removeLOSBias_add_const`:
  empirical complex mean subtraction eliminating any constant Line-of-Sight bias $c_{\mathrm{LOS}}$.

## Source correspondence

- `main.tex`, Section IV-B, lines 385–434,
  Figures 5–6, and Equation `\eqref{sys_simple}` (lines 429–432): `FourAntennaLoop`,
  `aliceRecordedPhase_eq`, `bobRecordedPhase_eq`, `aliceRecordedPhase_eq_bobRecordedPhase`,
  `obs1`–`obs4`, `m1`–`m4`, `y1`, `y2`, `y1_eq_addModTwoPi`, `y2_eq_addModTwoPi`,
  `fourAntenna_system_iff`, `fourAntenna_system_existsUnique_for_every_ab`,
  `fourAntenna_system_elimination`, `hasLaw_m1_m2_m3_m4_uniform`, `hasLaw_y1_y2_prod_uniform`,
  `indepFun_ab_y1_y2`, and `mutualInfoRV_ab_y1_y2_eq_zero`.
- `main.tex`, Section II (line 129) and Section V
  (lines 435–443): `pskAngle`, `pskMask`, `pskUnmask`, `pskUnmask_pskMask`,
  `hasLaw_pskMask_uniform`, `indepFun_pskMask`, `mutualInfoRV_pskMask_eq_zero`,
  `diffEntropy_uniformPhaseMeasure`, `diffEntropy_map_pskMask_eq_diffEntropy_map`,
  `toReal_diffEntropy_map_pskMask_sub_eq_zero`, `shannonEntropyRVReal_uniform_pskSymbol`,
  `BinaryKey`, `uniformKeyPMF`, `pmfShannonEntropyReal_uniformKeyPMF`,
  `pmfShannonEntropyReal_fec_encode`, `fecKeyRate`, `fecKeyRate_eq_of_block`, `pskMaskStream`,
  `hasLaw_pskMaskStream_pi_uniform`, `iIndepFun_pskMaskStream`, `indepFun_pskMaskStream`,
  `mutualInfoRV_pskMaskStream_eq_zero`, `qpskAngle`, and `fecKeyRate_qpsk_half`.
- `main.tex`, Section III (line 191, Figure 2a)
  and Section VI (line 453, Figure 7b): `empiricalComplexMean`, `removeLOSBias`,
  `sum_removeLOSBias_eq_zero`, `empiricalComplexMean_removeLOSBias`, and `removeLOSBias_add_const`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2111_15046

/-! ### 1. Fiberwise Measure-Preserving Shearing Infrastructure -/

/-- If a probability measure `μ` on `α` is preserved by a measurable transformation `T b : α → α`
for every `b : β` and `(a, b) ↦ T b a` is jointly measurable, then `(a, b) ↦ (T b a, b)` preserves
`μ.prod ν` for any sigma-finite measure `ν` on `β`. -/
private theorem map_prod_fiberwise_invariant {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [SigmaFinite ν] {T : β → α → α}
    (hT : Measurable (fun p : α × β ↦ T p.2 p.1)) (hinv : ∀ b : β, μ.map (T b) = μ) :
    (μ.prod ν).map (fun p : α × β ↦ (T p.2 p.1, p.2)) = μ.prod ν := by
  let S : α × β → α × β := fun p ↦ (T p.2 p.1, p.2)
  have hS : Measurable S := hT.prodMk measurable_snd
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hS (MeasurableSet.prod hs ht),
    ← lintegral_indicator_one (hS (MeasurableSet.prod hs ht))]
  change ∫⁻ p : α × β, (S ⁻¹' (s ×ˢ t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂(μ.prod ν) = μ s * ν t
  rw [lintegral_prod_symm _
    (measurable_const.indicator (hS (MeasurableSet.prod hs ht))).aemeasurable]
  have h_inner : ∀ b : β,
      (∫⁻ a : α, (S ⁻¹' (s ×ˢ t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, b) ∂μ) =
        t.indicator (fun _ ↦ μ s) b := by
    intro b; by_cases hbt : b ∈ t
    · have h_ind : (fun a : α ↦ (S ⁻¹' (s ×ˢ t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, b)) =
          fun a ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (T b a) := by
        ext a; by_cases has : T b a ∈ s <;> simp [S, has, hbt]
      rw [h_ind, indicator_of_mem hbt]
      have hTb : Measurable (T b) := hT.comp (measurable_id.prodMk measurable_const)
      have hmap := lintegral_map (f := s.indicator (fun _ ↦ (1 : ℝ≥0∞)))
        (measurable_const.indicator hs) hTb (μ := μ)
      rw [← hmap, hinv b]; exact lintegral_indicator_one hs
    · have h_ind : (fun a : α ↦ (S ⁻¹' (s ×ˢ t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, b)) = 0 := by
        ext a; simp [S, hbt]
      rw [h_ind, indicator_of_notMem hbt]; exact lintegral_zero
  simp_rw [h_inner]; rw [lintegral_indicator ht, setLIntegral_const, mul_comm]
/-- If `Φ : Ω → α` has law `μ` and is independent of an a.e.-measurable random variable `Z : Ω → β`,
and `T : β → α → α` is jointly measurable and preserves `μ` fiberwise (`∀ b, μ.map (T b) = μ`),
then `ω ↦ T (Z ω) (Φ ω)` has law `μ` and is statistically independent of `Z`. -/
private theorem hasLaw_and_indepFun_of_fiberwise_invariant {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω}
    {μ : Measure α} [IsProbabilityMeasure μ] {Φ : Ω → α} {Z : Ω → β} {T : β → α → α}
    (hZ : AEMeasurable Z P) (hΦ : HasLaw Φ μ P) (hZΦ : IndepFun Z Φ P)
    (hT : Measurable (fun p : α × β ↦ T p.2 p.1)) (hinv : ∀ b : β, μ.map (T b) = μ) :
    HasLaw (fun ω ↦ T (Z ω) (Φ ω)) μ P ∧ IndepFun Z (fun ω ↦ T (Z ω) (Φ ω)) P := by
  have : IsProbabilityMeasure P := hΦ.isProbabilityMeasure
  let ν : Measure β := P.map Z
  have : IsProbabilityMeasure ν := ⟨by
    rw [Measure.map_apply_of_aemeasurable hZ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hZ_law : HasLaw Z ν P := ⟨hZ, rfl⟩
  let S : α × β → α × β := fun p ↦ (T p.2 p.1, p.2)
  have hS : Measurable S := hT.prodMk measurable_snd
  have hm : AEMeasurable (fun ω ↦ (Φ ω, Z ω)) P := hΦ.aemeasurable.prodMk hZ
  have hjoint : HasLaw (fun ω ↦ (T (Z ω) (Φ ω), Z ω)) (μ.prod ν) P := by
    refine ⟨hS.comp_aemeasurable hm, ?_⟩
    rw [show (fun ω ↦ (T (Z ω) (Φ ω), Z ω)) = S ∘ (fun ω ↦ (Φ ω, Z ω)) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hS.aemeasurable hm,
      (hZΦ.symm.hasLaw_prod hΦ hZ_law).map_eq]
    exact map_prod_fiberwise_invariant μ ν hT hinv
  have h_law : HasLaw (fun ω ↦ T (Z ω) (Φ ω)) μ P := by
    simpa [Function.comp_def, measurePreserving_fst.map_eq] using
      (measurePreserving_fst (μ := μ) (ν := ν)).comp_hasLaw hjoint
  exact ⟨h_law, ((indepFun_iff_hasLaw_prodMk_prod h_law hZ_law).mpr hjoint).symm⟩

/-! ### 2. Four-Antenna Traversing-Loop System and Under-Determined System -/

/-- Phase parameters for one cycle of the four-antenna key sharing system at mirror state $i$,
where Alice has antennas $\{\mathsf{a}, \alpha\}$, Bob has antennas $\{\mathsf{b}, \beta\}$, and
Eve has $n$ eavesdropping antennas $\{\mathsf{e}_1, \dots, \mathsf{e}_n\}$. -/
structure FourAntennaLoop (n : ℕ) where
  /-- Channel phase $\alpha\mathsf{b}^i$ from Alice's antenna $\alpha$ to Bob's antenna. -/
  αb : ℝ
  /-- Channel phase $\mathsf{b}\alpha^i$ from Bob's antenna $\mathsf{b}$ to Alice's antenna. -/
  bα : ℝ
  /-- Channel phase $\beta\mathsf{a}^i$ from Bob's antenna $\beta$ to Alice's antenna. -/
  βa : ℝ
  /-- Channel phase $\mathsf{a}\beta^i$ from Alice's antenna $\mathsf{a}$ to Bob's antenna. -/
  aβ : ℝ
  /-- Internal wired RF front-end phase shift $\alpha\mathsf{a}$ on Alice's unit. -/
  αa : ℝ
  /-- Internal wired RF front-end phase shift $\mathsf{b}\beta$ on Bob's unit. -/
  bβ : ℝ
  /-- Alice's initial random pilot phase $\theta^i \in [0, 2\pi)$ for the first traversing loop. -/
  θ : ℝ
  /-- Bob's initial random pilot phase $\phi^i \in [0, 2\pi)$ for the second traversing loop. -/
  ϕ : ℝ
  /-- Channel phases $\alpha\mathsf{e}_k^i$ from Alice's antenna $\alpha$ to Eve's antenna $k$. -/
  αe : Fin n → ℝ
  /-- Channel phases $\beta\mathsf{e}_k$ from Bob's antenna $\beta$ to Eve's antenna $k$. -/
  βe : Fin n → ℝ
  /-- Channel phases $\mathsf{be}_k$ from Bob's antenna $\mathsf{b}$ to Eve's antenna $k$. -/
  be : Fin n → ℝ
  /-- Channel phases $\mathsf{ae}_k^i$ from Alice's antenna $\mathsf{a}$ to Eve's antenna $k$. -/
  ae : Fin n → ℝ

namespace FourAntennaLoop

/-- Raw phase $(\alpha\mathsf{b}^i \oplus \mathsf{b}\beta \oplus \beta\mathsf{a}^i) \oplus \theta^i$
received at Alice's antenna $\mathsf{a}$ after the first loop
$\alpha \to \mathsf{b} \to \beta \to \mathsf{a}$. -/
noncomputable def aliceReceivedRaw {n : ℕ} (L : FourAntennaLoop n) : ℝ :=
  addModTwoPi (addModTwoPi (addModTwoPi L.αb L.bβ) L.βa) L.θ
/-- Definitional unfolding of `FourAntennaLoop.aliceReceivedRaw`. -/
theorem aliceReceivedRaw_def {n : ℕ} (L : FourAntennaLoop n) :
    L.aliceReceivedRaw = addModTwoPi (addModTwoPi (addModTwoPi L.αb L.bβ) L.βa) L.θ := rfl
/-- Phase shift recorded by Alice after subtracting her initial pilot phase $\theta^i$ modulo $2\pi$
from `L.aliceReceivedRaw`. -/
noncomputable def aliceRecordedPhase {n : ℕ} (L : FourAntennaLoop n) : ℝ :=
  subModTwoPi L.aliceReceivedRaw L.θ
/-- Definitional unfolding of `FourAntennaLoop.aliceRecordedPhase`. -/
theorem aliceRecordedPhase_def {n : ℕ} (L : FourAntennaLoop n) :
    L.aliceRecordedPhase = subModTwoPi L.aliceReceivedRaw L.θ := rfl
/-- Alice's recorded phase shift lies in `phaseIco = [0, 2π)`. -/
theorem aliceRecordedPhase_mem_phaseIco {n : ℕ} (L : FourAntennaLoop n) :
    L.aliceRecordedPhase ∈ phaseIco := subModTwoPi_mem_phaseIco _ _
/-- Pilot-phase cancellation in the first traversing loop: subtracting Alice's initial random pilot
phase $\theta^i$ yields $\alpha\mathsf{b}^i \oplus \mathsf{b}\beta \oplus \beta\mathsf{a}^i$. -/
@[simp, grind =] theorem aliceRecordedPhase_eq {n : ℕ} (L : FourAntennaLoop n) :
    L.aliceRecordedPhase = addModTwoPi (addModTwoPi L.αb L.bβ) L.βa :=
  subModTwoPi_addModTwoPi_cancel_right (addModTwoPi_mem_phaseIco _ _) L.θ
/-- Raw phase $(\mathsf{b}\alpha^i \oplus \alpha\mathsf{a} \oplus \mathsf{a}\beta^i) \oplus \phi^i$
received at Bob's antenna $\beta$ after the second loop
$\mathsf{b} \to \alpha \to \mathsf{a} \to \beta$. -/
noncomputable def bobReceivedRaw {n : ℕ} (L : FourAntennaLoop n) : ℝ :=
  addModTwoPi (addModTwoPi (addModTwoPi L.bα L.αa) L.aβ) L.ϕ
/-- Definitional unfolding of `FourAntennaLoop.bobReceivedRaw`. -/
theorem bobReceivedRaw_def {n : ℕ} (L : FourAntennaLoop n) :
    L.bobReceivedRaw = addModTwoPi (addModTwoPi (addModTwoPi L.bα L.αa) L.aβ) L.ϕ := rfl
/-- Phase shift recorded by Bob after subtracting his initial pilot phase $\phi^i$ modulo $2\pi$
from `L.bobReceivedRaw`. -/
noncomputable def bobRecordedPhase {n : ℕ} (L : FourAntennaLoop n) : ℝ :=
  subModTwoPi L.bobReceivedRaw L.ϕ
/-- Definitional unfolding of `FourAntennaLoop.bobRecordedPhase`. -/
theorem bobRecordedPhase_def {n : ℕ} (L : FourAntennaLoop n) :
    L.bobRecordedPhase = subModTwoPi L.bobReceivedRaw L.ϕ := rfl
/-- Bob's recorded phase shift lies in `phaseIco = [0, 2π)`. -/
theorem bobRecordedPhase_mem_phaseIco {n : ℕ} (L : FourAntennaLoop n) :
    L.bobRecordedPhase ∈ phaseIco := subModTwoPi_mem_phaseIco _ _
/-- Pilot-phase cancellation in the second traversing loop: subtracting Bob's initial random pilot
phase $\phi^i$ yields $\mathsf{b}\alpha^i \oplus \alpha\mathsf{a} \oplus \mathsf{a}\beta^i$. -/
@[simp, grind =] theorem bobRecordedPhase_eq {n : ℕ} (L : FourAntennaLoop n) :
    L.bobRecordedPhase = addModTwoPi (addModTwoPi L.bα L.αa) L.aβ :=
  subModTwoPi_addModTwoPi_cancel_right (addModTwoPi_mem_phaseIco _ _) L.ϕ
/-- Shared phase agreement in the four-antenna traversing-loop protocol: under calibrated internal
RF front-end phase equality $\alpha\mathsf{a} = \mathsf{b}\beta$ and wireless channel reciprocity
$\alpha\mathsf{b}^i = \mathsf{b}\alpha^i$ and $\beta\mathsf{a}^i = \mathsf{a}\beta^i$, Alice and Bob
record the exact same shared phase value. -/
theorem aliceRecordedPhase_eq_bobRecordedPhase {n : ℕ} (L : FourAntennaLoop n)
    (h_cal : L.αa = L.bβ) (h_rec1 : L.αb = L.bα) (h_rec2 : L.βa = L.aβ) :
    L.aliceRecordedPhase = L.bobRecordedPhase := by
  rw [L.aliceRecordedPhase_eq, L.bobRecordedPhase_eq, h_cal, h_rec1, h_rec2]
/-- Eve's first measurement $\alpha\mathsf{e}_k^i \oplus \theta^i$ on antenna $k$. -/
noncomputable def obs1 {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) : ℝ := addModTwoPi (L.αe k) L.θ
/-- Definitional unfolding of `FourAntennaLoop.obs1`. -/
theorem obs1_def {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) :
    L.obs1 k = addModTwoPi (L.αe k) L.θ := rfl
/-- Eve's second measurement
$\alpha\mathsf{b}^i \oplus \mathsf{b}\beta \oplus \beta\mathsf{e}_k \oplus \theta^i$ on antenna $k$.
-/
noncomputable def obs2 {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) : ℝ :=
  addModTwoPi (addModTwoPi (addModTwoPi L.αb L.bβ) (L.βe k)) L.θ
/-- Definitional unfolding of `FourAntennaLoop.obs2`. -/
theorem obs2_def {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) :
    L.obs2 k = addModTwoPi (addModTwoPi (addModTwoPi L.αb L.bβ) (L.βe k)) L.θ := rfl
/-- Eve's third measurement $\mathsf{be}_k \oplus \phi^i$ on antenna $k$. -/
noncomputable def obs3 {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) : ℝ := addModTwoPi (L.be k) L.ϕ
/-- Definitional unfolding of `FourAntennaLoop.obs3`. -/
theorem obs3_def {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) :
    L.obs3 k = addModTwoPi (L.be k) L.ϕ := rfl
/-- Eve's fourth measurement
$\mathsf{b}\alpha^i \oplus \alpha\mathsf{a} \oplus \mathsf{ae}_k^i \oplus \phi^i$ on antenna $k$. -/
noncomputable def obs4 {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) : ℝ :=
  addModTwoPi (addModTwoPi (addModTwoPi L.bα L.αa) (L.ae k)) L.ϕ
/-- Definitional unfolding of `FourAntennaLoop.obs4`. -/
theorem obs4_def {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) :
    L.obs4 k = addModTwoPi (addModTwoPi (addModTwoPi L.bα L.αa) (L.ae k)) L.ϕ := rfl
/-- First pilot-masked Eve channel phase $\mathsf{m}_1^i = \alpha\mathsf{e}_k^i \oplus \theta^i$. -/
noncomputable def m1 {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) : ℝ := addModTwoPi (L.αe k) L.θ
/-- Definitional unfolding of `FourAntennaLoop.m1`. -/
theorem m1_def {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) :
    L.m1 k = addModTwoPi (L.αe k) L.θ := rfl
/-- Second pilot-masked Eve channel phase $\mathsf{m}_2^i = \beta\mathsf{e}_k \oplus \theta^i$. -/
noncomputable def m2 {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) : ℝ := addModTwoPi (L.βe k) L.θ
/-- Definitional unfolding of `FourAntennaLoop.m2`. -/
theorem m2_def {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) :
    L.m2 k = addModTwoPi (L.βe k) L.θ := rfl
/-- Third pilot-masked Eve channel phase $\mathsf{m}_3^i = \mathsf{be}_k \oplus \phi^i$. -/
noncomputable def m3 {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) : ℝ := addModTwoPi (L.be k) L.ϕ
/-- Definitional unfolding of `FourAntennaLoop.m3`. -/
theorem m3_def {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) :
    L.m3 k = addModTwoPi (L.be k) L.ϕ := rfl
/-- Fourth pilot-masked Eve channel phase $\mathsf{m}_4^i = \mathsf{ae}_k^i \oplus \phi^i$. -/
noncomputable def m4 {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) : ℝ := addModTwoPi (L.ae k) L.ϕ
/-- Definitional unfolding of `FourAntennaLoop.m4`. -/
theorem m4_def {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) :
    L.m4 k = addModTwoPi (L.ae k) L.ϕ := rfl
/-- `L.m1 k` lies in `phaseIco = [0, 2π)`. -/
theorem m1_mem_phaseIco {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) : L.m1 k ∈ phaseIco :=
  addModTwoPi_mem_phaseIco _ _
/-- `L.m2 k` lies in `phaseIco = [0, 2π)`. -/
theorem m2_mem_phaseIco {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) : L.m2 k ∈ phaseIco :=
  addModTwoPi_mem_phaseIco _ _
/-- `L.m3 k` lies in `phaseIco = [0, 2π)`. -/
theorem m3_mem_phaseIco {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) : L.m3 k ∈ phaseIco :=
  addModTwoPi_mem_phaseIco _ _
/-- `L.m4 k` lies in `phaseIco = [0, 2π)`. -/
theorem m4_mem_phaseIco {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) : L.m4 k ∈ phaseIco :=
  addModTwoPi_mem_phaseIco _ _
/-- Eve's first reduced observation $y_1^i = \mathrm{obs}_2 \ominus \mathsf{b}\beta$. -/
noncomputable def y1 {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) : ℝ := subModTwoPi (L.obs2 k) L.bβ
/-- Definitional unfolding of `FourAntennaLoop.y1`. -/
theorem y1_def {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) :
    L.y1 k = subModTwoPi (L.obs2 k) L.bβ := rfl
/-- Eve's second reduced observation $y_2^i = \mathrm{obs}_4 \ominus \alpha\mathsf{a}$. -/
noncomputable def y2 {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) : ℝ := subModTwoPi (L.obs4 k) L.αa
/-- Definitional unfolding of `FourAntennaLoop.y2`. -/
theorem y2_def {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) :
    L.y2 k = subModTwoPi (L.obs4 k) L.αa := rfl
/-- `L.y1 k` lies in `phaseIco = [0, 2π)`. -/
theorem y1_mem_phaseIco {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) : L.y1 k ∈ phaseIco :=
  subModTwoPi_mem_phaseIco _ _
/-- `L.y2 k` lies in `phaseIco = [0, 2π)`. -/
theorem y2_mem_phaseIco {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) : L.y2 k ∈ phaseIco :=
  subModTwoPi_mem_phaseIco _ _
/-- First reduced observation equation $y_1^i = \alpha\mathsf{b}^i \oplus \mathsf{m}_2^i$. -/
theorem y1_eq_addModTwoPi {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) :
    L.y1 k = addModTwoPi L.αb (L.m2 k) := by
  apply eq_of_coe_addCircle_eq_of_mem_phaseIco
    (subModTwoPi_mem_phaseIco _ _) (addModTwoPi_mem_phaseIco _ _)
  simp [obs2, m2]; abel
/-- Second reduced observation equation $y_2^i = \mathsf{b}\alpha^i \oplus \mathsf{m}_4^i$. -/
theorem y2_eq_addModTwoPi {n : ℕ} (L : FourAntennaLoop n) (k : Fin n) :
    L.y2 k = addModTwoPi L.bα (L.m4 k) := by
  apply eq_of_coe_addCircle_eq_of_mem_phaseIco
    (subModTwoPi_mem_phaseIco _ _) (addModTwoPi_mem_phaseIco _ _)
  simp [obs4, m4]; abel
/-- Under channel reciprocity $\alpha\mathsf{b}^i = \mathsf{b}\alpha^i$, Eve's reduced observations
$(y_1^i, y_2^i)$ satisfy $\alpha\mathsf{b}^i \oplus \mathsf{m}_2^i = y_1^i$ and
$\alpha\mathsf{b}^i \oplus \mathsf{m}_4^i = y_2^i$. -/
theorem y1_and_y2_eq_of_reciprocity {n : ℕ} (L : FourAntennaLoop n) (k : Fin n)
    (h_rec : L.αb = L.bα) :
    addModTwoPi L.αb (L.m2 k) = L.y1 k ∧ addModTwoPi L.αb (L.m4 k) = L.y2 k :=
  ⟨(L.y1_eq_addModTwoPi k).symm, h_rec ▸ (L.y2_eq_addModTwoPi k).symm⟩

end FourAntennaLoop

export FourAntennaLoop (obs1 obs2 obs3 obs4 m1 m2 m3 m4 y1 y2
  y1_eq_addModTwoPi y2_eq_addModTwoPi)

/-- Explicit solution equivalence for Eve's two-equation modulo-$2\pi$ system
$ab \oplus m_2 = y_1 \land ab \oplus m_4 = y_2$ when $m_2, m_4 \in [0, 2\pi)$: the system holds if
and only if $m_2 = y_1 \ominus ab$, $m_4 = y_2 \ominus ab$, and $y_1, y_2 \in [0, 2\pi)$. -/
theorem fourAntenna_system_iff {ab m2 m4 y1 y2 : ℝ} (hm2 : m2 ∈ phaseIco) (hm4 : m4 ∈ phaseIco) :
    (addModTwoPi ab m2 = y1 ∧ addModTwoPi ab m4 = y2) ↔
      (m2 = subModTwoPi y1 ab ∧ m4 = subModTwoPi y2 ab ∧ y1 ∈ phaseIco ∧ y2 ∈ phaseIco) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hm2_eq, hm4_eq, hy1, hy2⟩ ↦ ?_⟩
  · refine ⟨?_, ?_, h1 ▸ addModTwoPi_mem_phaseIco ab m2, h2 ▸ addModTwoPi_mem_phaseIco ab m4⟩
    · rw [← h1, subModTwoPi_addModTwoPi_cancel_left hm2 ab]
    · rw [← h2, subModTwoPi_addModTwoPi_cancel_left hm4 ab]
  · refine ⟨?_, ?_⟩
    · rw [hm2_eq, addModTwoPi_comm, addModTwoPi_subModTwoPi_cancel hy1 ab]
    · rw [hm4_eq, addModTwoPi_comm, addModTwoPi_subModTwoPi_cancel hy2 ab]
/-- Algebraic under-determinacy of the four-antenna observation system: for any observed pair
$y_1, y_2 \in [0, 2\pi)$ and *every* candidate channel phase $ab \in \mathbb{R}$, there exists a
unique pair of masked Eve phases $(m_2, m_4) \in [0, 2\pi)^2$ satisfying
$ab \oplus m_2 = y_1$ and $ab \oplus m_4 = y_2$. -/
theorem fourAntenna_system_existsUnique_for_every_ab {y1 y2 : ℝ}
    (hy1 : y1 ∈ phaseIco) (hy2 : y2 ∈ phaseIco) (ab : ℝ) :
    ∃! p : ℝ × ℝ, p.1 ∈ phaseIco ∧ p.2 ∈ phaseIco ∧
      addModTwoPi ab p.1 = y1 ∧ addModTwoPi ab p.2 = y2 := by
  refine ⟨(subModTwoPi y1 ab, subModTwoPi y2 ab),
    ⟨subModTwoPi_mem_phaseIco y1 ab, subModTwoPi_mem_phaseIco y2 ab,
      (fourAntenna_system_iff (subModTwoPi_mem_phaseIco y1 ab)
        (subModTwoPi_mem_phaseIco y2 ab)).mpr ⟨rfl, rfl, hy1, hy2⟩⟩, ?_⟩
  rintro ⟨q1, q2⟩ ⟨hq1, hq2, hsys⟩
  obtain ⟨rfl, rfl, -, -⟩ := (fourAntenna_system_iff hq1 hq2).mp hsys; rfl
/-- Elimination identity for the four-antenna observation system: eliminating the reciprocal channel
phase $ab$ between $ab \oplus m_2 = y_1$ and $ab \oplus m_4 = y_2$ leaves
$m_2 \ominus m_4 = y_1 \ominus y_2$. -/
theorem fourAntenna_system_elimination {ab m2 m4 y1 y2 : ℝ}
    (h1 : addModTwoPi ab m2 = y1) (h2 : addModTwoPi ab m4 = y2) :
    subModTwoPi m2 m4 = subModTwoPi y1 y2 := by
  rw [← h1, ← h2, subModTwoPi_addModTwoPi_addModTwoPi_left]
/-- When Alice's pilot $\theta^i$ and Bob's pilot $\phi^i$ are uniformly distributed in $[0, 2\pi)$
and independent of the respective Eve channel phases $(\alpha\mathsf{e}_k^i, \beta\mathsf{e}_k)$ and
$(\mathsf{be}_k, \mathsf{ae}_k^i)$, all four pilot-masked Eve phases
$\mathsf{m}_1^i, \mathsf{m}_2^i, \mathsf{m}_3^i, \mathsf{m}_4^i$ have law `uniformPhaseMeasure`. -/
theorem hasLaw_m1_m2_m3_m4_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {αe βe be ae θ ϕ : Ω → ℝ} (hαe : AEMeasurable αe P) (hβe : AEMeasurable βe P)
    (hbe : AEMeasurable be P) (hae : AEMeasurable ae P)
    (hθ : HasLaw θ uniformPhaseMeasure P) (hϕ : HasLaw ϕ uniformPhaseMeasure P)
    (hαeθ : IndepFun αe θ P) (hβeθ : IndepFun βe θ P)
    (hbeϕ : IndepFun be ϕ P) (haeϕ : IndepFun ae ϕ P) :
    HasLaw (fun ω ↦ addModTwoPi (αe ω) (θ ω)) uniformPhaseMeasure P ∧
      HasLaw (fun ω ↦ addModTwoPi (βe ω) (θ ω)) uniformPhaseMeasure P ∧
      HasLaw (fun ω ↦ addModTwoPi (be ω) (ϕ ω)) uniformPhaseMeasure P ∧
      HasLaw (fun ω ↦ addModTwoPi (ae ω) (ϕ ω)) uniformPhaseMeasure P :=
  ⟨hasLaw_addModTwoPi_of_indepFun_right hαe hθ hαeθ,
    hasLaw_addModTwoPi_of_indepFun_right hβe hθ hβeθ,
    hasLaw_addModTwoPi_of_indepFun_right hbe hϕ hbeϕ,
    hasLaw_addModTwoPi_of_indepFun_right hae hϕ haeϕ⟩
/-- `FourAntennaLoop` formulation of `hasLaw_m1_m2_m3_m4_uniform` on Eve's $k$-th antenna. -/
theorem FourAntennaLoop.hasLaw_m1_m2_m3_m4_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (L : Ω → FourAntennaLoop n) (k : Fin n)
    (hαe : AEMeasurable (fun ω ↦ (L ω).αe k) P) (hβe : AEMeasurable (fun ω ↦ (L ω).βe k) P)
    (hbe : AEMeasurable (fun ω ↦ (L ω).be k) P) (hae : AEMeasurable (fun ω ↦ (L ω).ae k) P)
    (hθ : HasLaw (fun ω ↦ (L ω).θ) uniformPhaseMeasure P)
    (hϕ : HasLaw (fun ω ↦ (L ω).ϕ) uniformPhaseMeasure P)
    (hαeθ : IndepFun (fun ω ↦ (L ω).αe k) (fun ω ↦ (L ω).θ) P)
    (hβeθ : IndepFun (fun ω ↦ (L ω).βe k) (fun ω ↦ (L ω).θ) P)
    (hbeϕ : IndepFun (fun ω ↦ (L ω).be k) (fun ω ↦ (L ω).ϕ) P)
    (haeϕ : IndepFun (fun ω ↦ (L ω).ae k) (fun ω ↦ (L ω).ϕ) P) :
    HasLaw (fun ω ↦ (L ω).m1 k) uniformPhaseMeasure P ∧
      HasLaw (fun ω ↦ (L ω).m2 k) uniformPhaseMeasure P ∧
      HasLaw (fun ω ↦ (L ω).m3 k) uniformPhaseMeasure P ∧
      HasLaw (fun ω ↦ (L ω).m4 k) uniformPhaseMeasure P :=
  Papers.arxiv_2111_15046.hasLaw_m1_m2_m3_m4_uniform hαe hβe hbe hae hθ hϕ hαeθ hβeθ hbeϕ haeϕ
/-- Joint law and independence of Eve's reduced observation pair
$(y_1^i, y_2^i) = (\alpha\mathsf{b}^i \oplus (\beta\mathsf{e}_k \oplus \theta^i),
\alpha\mathsf{b}^i \oplus (\mathsf{ae}_k^i \oplus \phi^i))$: when the pilots $(\theta^i, \phi^i)$
are independent with law `uniformPhaseMeasure` and independent of
$(\alpha\mathsf{b}^i, \beta\mathsf{e}_k, \mathsf{ae}_k^i)$, $(y_1^i, y_2^i)$ has joint law
`uniformPhaseMeasure.prod uniformPhaseMeasure` and is independent of
$(\alpha\mathsf{b}^i, \beta\mathsf{e}_k, \mathsf{ae}_k^i)$. -/
theorem hasLaw_and_indepFun_y1_y2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ab βe ae θ ϕ : Ω → ℝ} (hab : AEMeasurable ab P) (hβe : AEMeasurable βe P)
    (hae : AEMeasurable ae P) (hθ : HasLaw θ uniformPhaseMeasure P)
    (hϕ : HasLaw ϕ uniformPhaseMeasure P) (hθϕ : IndepFun θ ϕ P)
    (hind : IndepFun (fun ω ↦ (ab ω, βe ω, ae ω)) (fun ω ↦ (θ ω, ϕ ω)) P) :
    HasLaw (fun ω ↦ (addModTwoPi (ab ω) (addModTwoPi (βe ω) (θ ω)),
        addModTwoPi (ab ω) (addModTwoPi (ae ω) (ϕ ω))))
      (uniformPhaseMeasure.prod uniformPhaseMeasure) P ∧
    IndepFun (fun ω ↦ (ab ω, βe ω, ae ω))
      (fun ω ↦ (addModTwoPi (ab ω) (addModTwoPi (βe ω) (θ ω)),
        addModTwoPi (ab ω) (addModTwoPi (ae ω) (ϕ ω)))) P := by
  have : IsProbabilityMeasure P := hθ.isProbabilityMeasure
  let Z : Ω → ℝ × ℝ × ℝ := fun ω ↦ (ab ω, βe ω, ae ω)
  let Φ : Ω → ℝ × ℝ := fun ω ↦ (θ ω, ϕ ω)
  have hZ : AEMeasurable Z P := hab.prodMk (hβe.prodMk hae)
  have hΦ : HasLaw Φ (uniformPhaseMeasure.prod uniformPhaseMeasure) P := hθϕ.hasLaw_prod hθ hϕ
  let T : (ℝ × ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) := fun z p ↦
    (addModTwoPi z.1 (addModTwoPi z.2.1 p.1), addModTwoPi z.1 (addModTwoPi z.2.2 p.2))
  have hT : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ T q.2 q.1) :=
    (measurable_comp_addModTwoPi measurable_snd.fst
      (measurable_comp_addModTwoPi measurable_snd.snd.fst measurable_fst.fst)).prodMk
      (measurable_comp_addModTwoPi measurable_snd.fst
        (measurable_comp_addModTwoPi measurable_snd.snd.snd measurable_fst.snd))
  have hinv : ∀ z : ℝ × ℝ × ℝ,
      (uniformPhaseMeasure.prod uniformPhaseMeasure).map (T z) =
        uniformPhaseMeasure.prod uniformPhaseMeasure := fun z ↦ by
    have hTz : T z = Prod.map (fun x ↦ addModTwoPi (addModTwoPi z.1 z.2.1) x)
        (fun y ↦ addModTwoPi (addModTwoPi z.1 z.2.2) y) := by
      ext p <;> simp [T, addModTwoPi_assoc]
    rw [hTz, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      map_addModTwoPi_const_left, map_addModTwoPi_const_left]
  exact hasLaw_and_indepFun_of_fiberwise_invariant hZ hΦ hind hT hinv
/-- Eve's reduced observation pair $(y_1^i, y_2^i)$ in the four-antenna system has joint law
`uniformPhaseMeasure.prod uniformPhaseMeasure`. -/
theorem hasLaw_y1_y2_prod_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ab βe ae θ ϕ : Ω → ℝ} (hab : AEMeasurable ab P) (hβe : AEMeasurable βe P)
    (hae : AEMeasurable ae P) (hθ : HasLaw θ uniformPhaseMeasure P)
    (hϕ : HasLaw ϕ uniformPhaseMeasure P) (hθϕ : IndepFun θ ϕ P)
    (hind : IndepFun (fun ω ↦ (ab ω, βe ω, ae ω)) (fun ω ↦ (θ ω, ϕ ω)) P) :
    HasLaw (fun ω ↦ (addModTwoPi (ab ω) (addModTwoPi (βe ω) (θ ω)),
        addModTwoPi (ab ω) (addModTwoPi (ae ω) (ϕ ω))))
      (uniformPhaseMeasure.prod uniformPhaseMeasure) P :=
  (hasLaw_and_indepFun_y1_y2 hab hβe hae hθ hϕ hθϕ hind).1
/-- In the four-antenna system, the reciprocal channel phase $\alpha\mathsf{b}^i$ is statistically
independent of Eve's reduced observation pair $(y_1^i, y_2^i)$. -/
theorem indepFun_ab_y1_y2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ab βe ae θ ϕ : Ω → ℝ} (hab : AEMeasurable ab P) (hβe : AEMeasurable βe P)
    (hae : AEMeasurable ae P) (hθ : HasLaw θ uniformPhaseMeasure P)
    (hϕ : HasLaw ϕ uniformPhaseMeasure P) (hθϕ : IndepFun θ ϕ P)
    (hind : IndepFun (fun ω ↦ (ab ω, βe ω, ae ω)) (fun ω ↦ (θ ω, ϕ ω)) P) :
    IndepFun ab (fun ω ↦ (addModTwoPi (ab ω) (addModTwoPi (βe ω) (θ ω)),
        addModTwoPi (ab ω) (addModTwoPi (ae ω) (ϕ ω)))) P :=
  (hasLaw_and_indepFun_y1_y2 hab hβe hae hθ hϕ hθϕ hind).2.comp measurable_fst measurable_id
/-- Perfect secrecy of the four-antenna observation system: the mutual information between the
reciprocal channel phase $\alpha\mathsf{b}^i$ and Eve's reduced observation pair $(y_1^i, y_2^i)$
vanishes ($I(\alpha\mathsf{b}^i; (y_1^i, y_2^i)) = 0$). -/
theorem mutualInfoRV_ab_y1_y2_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ab βe ae θ ϕ : Ω → ℝ} (hab : AEMeasurable ab P) (hβe : AEMeasurable βe P)
    (hae : AEMeasurable ae P) (hθ : HasLaw θ uniformPhaseMeasure P)
    (hϕ : HasLaw ϕ uniformPhaseMeasure P) (hθϕ : IndepFun θ ϕ P)
    (hind : IndepFun (fun ω ↦ (ab ω, βe ω, ae ω)) (fun ω ↦ (θ ω, ϕ ω)) P) :
    InformationTheory.mutualInfoRV ab
      (fun ω ↦ (addModTwoPi (ab ω) (addModTwoPi (βe ω) (θ ω)),
        addModTwoPi (ab ω) (addModTwoPi (ae ω) (ϕ ω)))) P = 0 := by
  have : IsProbabilityMeasure P := hθ.isProbabilityMeasure
  have hY := (hasLaw_y1_y2_prod_uniform hab hβe hae hθ hϕ hθϕ hind).aemeasurable
  exact (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hab hY).mpr
    (indepFun_ab_y1_y2 hab hβe hae hθ hϕ hθϕ hind)
/-- `FourAntennaLoop` formulation of `mutualInfoRV_ab_y1_y2_eq_zero`: under channel reciprocity
$\alpha\mathsf{b}^i = \mathsf{b}\alpha^i$, Eve's reduced observation pair
$((L\,\omega).y_1\,k, (L\,\omega).y_2\,k)$ on antenna $k$ has zero mutual information with
$(L\,\omega).\alpha\mathsf{b}$. -/
theorem FourAntennaLoop.mutualInfoRV_αb_y1_y2_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (L : Ω → FourAntennaLoop n) (k : Fin n)
    (h_rec : ∀ ω, (L ω).αb = (L ω).bα) (hαb : AEMeasurable (fun ω ↦ (L ω).αb) P)
    (hβe : AEMeasurable (fun ω ↦ (L ω).βe k) P) (hae : AEMeasurable (fun ω ↦ (L ω).ae k) P)
    (hθ : HasLaw (fun ω ↦ (L ω).θ) uniformPhaseMeasure P)
    (hϕ : HasLaw (fun ω ↦ (L ω).ϕ) uniformPhaseMeasure P)
    (hθϕ : IndepFun (fun ω ↦ (L ω).θ) (fun ω ↦ (L ω).ϕ) P)
    (hind : IndepFun (fun ω ↦ ((L ω).αb, (L ω).βe k, (L ω).ae k))
      (fun ω ↦ ((L ω).θ, (L ω).ϕ)) P) :
    InformationTheory.mutualInfoRV (fun ω ↦ (L ω).αb)
      (fun ω ↦ ((L ω).y1 k, (L ω).y2 k)) P = 0 := by
  have heq : (fun ω ↦ ((L ω).y1 k, (L ω).y2 k)) =
      fun ω ↦ (addModTwoPi (L ω).αb (addModTwoPi ((L ω).βe k) (L ω).θ),
        addModTwoPi (L ω).αb (addModTwoPi ((L ω).ae k) (L ω).ϕ)) := by
    ext ω <;> simp [FourAntennaLoop.y1_eq_addModTwoPi, FourAntennaLoop.y2_eq_addModTwoPi,
      FourAntennaLoop.m2, FourAntennaLoop.m4, ← h_rec ω]
  rw [heq]; exact mutualInfoRV_ab_y1_y2_eq_zero hαb hβe hae hθ hϕ hθϕ hind

/-! ### 3. $2^m$-PSK Phase-Rotation Modulation and Differential/Discrete Entropy -/

/-- Phase angle $2\pi k / 2^m \in [0, 2\pi)$ of the $k$-th constellation point in $2^m$-PSK. -/
noncomputable def pskAngle (m : ℕ) (k : Fin (2 ^ m)) : ℝ := 2 * Real.pi * (k : ℝ) / (2 ^ m : ℝ)
/-- Definitional unfolding of `pskAngle`. -/
theorem pskAngle_def (m : ℕ) (k : Fin (2 ^ m)) :
    pskAngle m k = 2 * Real.pi * (k : ℝ) / (2 ^ m : ℝ) := rfl
/-- The $0$-th $2^m$-PSK constellation angle is $0$. -/
@[simp, grind =] theorem pskAngle_zero (m : ℕ) : pskAngle m 0 = 0 := by simp [pskAngle]
/-- Every $2^m$-PSK constellation angle lies in `phaseIco = [0, 2π)`. -/
theorem pskAngle_mem_phaseIco (m : ℕ) (k : Fin (2 ^ m)) : pskAngle m k ∈ phaseIco := by
  rw [mem_phaseIco, pskAngle]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hk_lt : (k : ℝ) < (2 : ℝ) ^ m := by
    simpa using (Nat.cast_lt.mpr k.isLt : ((k : ℕ) : ℝ) < ((2 ^ m : ℕ) : ℝ))
  exact ⟨by positivity, (div_lt_iff₀ hpow).mpr (mul_lt_mul_of_pos_left hk_lt Real.two_pi_pos)⟩
/-- `pskAngle m` is injective on `Fin (2 ^ m)`. -/
theorem pskAngle_injective (m : ℕ) : Function.Injective (pskAngle m) := by
  intro j k hjk; dsimp only [pskAngle] at hjk
  have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hmul : 2 * Real.pi * (j : ℝ) = 2 * Real.pi * (k : ℝ) := (div_left_inj₀ hpow).mp hjk
  exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ Real.two_pi_pos.ne' hmul))
/-- `pskAngle m` is Borel measurable. -/
@[fun_prop] theorem measurable_pskAngle (m : ℕ) : Measurable (pskAngle m) := Measurable.of_discrete
/-- Phase-rotation masking $Y = X \oplus \Phi \in [0, 2\pi)$ of a PSK phase $x$ by $\varphi$. -/
noncomputable def pskMask (x φ : ℝ) : ℝ := addModTwoPi x φ
/-- Definitional unfolding of `pskMask`. -/
theorem pskMask_def (x φ : ℝ) : pskMask x φ = addModTwoPi x φ := rfl
/-- `pskMask x φ` always lies in `phaseIco = [0, 2π)`. -/
theorem pskMask_mem_phaseIco (x φ : ℝ) : pskMask x φ ∈ phaseIco := addModTwoPi_mem_phaseIco x φ
/-- `pskMask` is Borel measurable on `ℝ × ℝ`. -/
@[fun_prop] theorem measurable_pskMask : Measurable (fun p : ℝ × ℝ ↦ pskMask p.1 p.2) :=
  measurable_addModTwoPi
/-- De-rotation unmasking $X = Y \ominus \Phi \in [0, 2\pi)$ of a received phase $y$ by $\varphi$.
-/
noncomputable def pskUnmask (y φ : ℝ) : ℝ := subModTwoPi y φ
/-- Definitional unfolding of `pskUnmask`. -/
theorem pskUnmask_def (y φ : ℝ) : pskUnmask y φ = subModTwoPi y φ := rfl
/-- `pskUnmask y φ` always lies in `phaseIco = [0, 2π)`. -/
theorem pskUnmask_mem_phaseIco (y φ : ℝ) : pskUnmask y φ ∈ phaseIco := subModTwoPi_mem_phaseIco y φ
/-- `pskUnmask` is Borel measurable on `ℝ × ℝ`. -/
@[fun_prop] theorem measurable_pskUnmask : Measurable (fun p : ℝ × ℝ ↦ pskUnmask p.1 p.2) :=
  measurable_subModTwoPi
/-- Exact de-rotation recovery: for $x \in [0, 2\pi)$, de-rotating $x \oplus \varphi$ by $\varphi$
recovers $x$. -/
theorem pskUnmask_pskMask {x : ℝ} (hx : x ∈ phaseIco) (φ : ℝ) :
    pskUnmask (pskMask x φ) φ = x := subModTwoPi_addModTwoPi_cancel_right hx φ
/-- Re-masking a de-rotated phase $y \in [0, 2\pi)$ by $\varphi$ recovers $y$. -/
theorem pskMask_pskUnmask {y : ℝ} (hy : y ∈ phaseIco) (φ : ℝ) :
    pskMask (pskUnmask y φ) φ = y := addModTwoPi_subModTwoPi_cancel hy φ
/-- De-rotating `pskMask (pskAngle m k) φ` by `φ` recovers `pskAngle m k`. -/
@[simp, grind =] theorem pskUnmask_pskMask_pskAngle (m : ℕ) (k : Fin (2 ^ m)) (φ : ℝ) :
    pskUnmask (pskMask (pskAngle m k) φ) φ = pskAngle m k :=
  pskUnmask_pskMask (pskAngle_mem_phaseIco m k) φ
/-- If $\Phi$ has law `uniformPhaseMeasure` and is independent of an a.e.-measurable phase $X$,
then $Y = X \oplus \Phi$ has law `uniformPhaseMeasure`. -/
theorem hasLaw_pskMask_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Φ : Ω → ℝ} (hX : AEMeasurable X P) (hΦ : HasLaw Φ uniformPhaseMeasure P)
    (hXΦ : IndepFun X Φ P) : HasLaw (fun ω ↦ pskMask (X ω) (Φ ω)) uniformPhaseMeasure P :=
  hasLaw_addModTwoPi_of_indepFun_right hX hΦ hXΦ
/-- If $\Phi$ has law `uniformPhaseMeasure` and is independent of an a.e.-measurable phase $X$,
then $X$ and $Y = X \oplus \Phi$ are statistically independent. -/
theorem indepFun_pskMask {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Φ : Ω → ℝ} (hX : AEMeasurable X P) (hΦ : HasLaw Φ uniformPhaseMeasure P)
    (hXΦ : IndepFun X Φ P) : IndepFun X (fun ω ↦ pskMask (X ω) (Φ ω)) P :=
  indepFun_self_addModTwoPi_right hX hΦ hXΦ
/-- Perfect secrecy of phase-rotation modulation: when $\Phi$ has law `uniformPhaseMeasure` and is
independent of $X$, $I(X; X \oplus \Phi) = 0$. -/
theorem mutualInfoRV_pskMask_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Φ : Ω → ℝ} (hX : AEMeasurable X P) (hΦ : HasLaw Φ uniformPhaseMeasure P)
    (hXΦ : IndepFun X Φ P) :
    InformationTheory.mutualInfoRV X (fun ω ↦ pskMask (X ω) (Φ ω)) P = 0 := by
  have : IsProbabilityMeasure P := hΦ.isProbabilityMeasure
  have hY := (hasLaw_pskMask_uniform hX hΦ hXΦ).aemeasurable
  exact (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hX hY).mpr
    (indepFun_pskMask hX hΦ hXΦ)
/-- The Lebesgue differential entropy of `uniformPhaseMeasure` on $[0, 2\pi)$ is $\log(2\pi)$. -/
theorem diffEntropy_uniformPhaseMeasure :
    InformationTheory.diffEntropy uniformPhaseMeasure =
      ENNReal.ofReal (Real.log (2 * Real.pi)) := by
  have hac : uniformPhaseMeasure ≪ (volume : Measure ℝ) := by
    rw [uniformPhaseMeasure_def, TauCeti.Probability.uniformMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hrn : (fun x : ℝ ↦ (uniformPhaseMeasure.rnDeriv volume x).toReal) =ᵐ[volume]
      TauCeti.Probability.uniformPDFReal 0 (2 * Real.pi) := by
    filter_upwards [TauCeti.Probability.rnDeriv_uniformMeasure
      (a := 0) (b := 2 * Real.pi)] with x hx
    rw [uniformPhaseMeasure_def, hx, TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal,
      ENNReal.toReal_ofReal]
    by_cases hmem : x ∈ Set.Ioc 0 (2 * Real.pi)
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hmem, sub_zero]
      exact inv_nonneg.mpr Real.two_pi_pos.le
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hmem]
  have hae : (fun x : ℝ ↦ (uniformPhaseMeasure.rnDeriv volume x).toReal *
      Real.log (uniformPhaseMeasure.rnDeriv volume x).toReal) =ᵐ[volume]
      (Set.Ioc 0 (2 * Real.pi)).indicator
        (fun _ ↦ (2 * Real.pi)⁻¹ * Real.log (2 * Real.pi)⁻¹) := by
    filter_upwards [hrn] with x hx; rw [hx]
    by_cases hmem : x ∈ Set.Ioc 0 (2 * Real.pi)
    · rw [indicator_of_mem hmem, TauCeti.Probability.uniformPDFReal_of_mem hmem, sub_zero]
    · rw [indicator_of_notMem hmem, TauCeti.Probability.uniformPDFReal_of_notMem hmem, zero_mul]
  have hint_ind : Integrable ((Set.Ioc 0 (2 * Real.pi)).indicator
      (fun _ ↦ (2 * Real.pi)⁻¹ * Real.log (2 * Real.pi)⁻¹)) volume :=
    (integrableOn_const (by simp [Real.volume_Ioc, ENNReal.mul_eq_top])).integrable_indicator
      measurableSet_Ioc
  have hint : Integrable (fun x : ℝ ↦ (uniformPhaseMeasure.rnDeriv volume x).toReal *
      Real.log (uniformPhaseMeasure.rnDeriv volume x).toReal) volume := hint_ind.congr hae.symm
  rw [InformationTheory.diffEntropy_def, InformationTheory.relDiffEntropy_of_integrable hac hint,
    integral_congr_ae hae, integral_indicator measurableSet_Ioc, setIntegral_const,
    Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal Real.two_pi_pos.le,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul, Real.log_inv, neg_neg]
  have hlog_nn : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  rw [EReal.coe_ennreal_ofReal, max_eq_left hlog_nn]
/-- Real-coercion form of `diffEntropy_uniformPhaseMeasure`:
`InformationTheory.diffEntropy uniformPhaseMeasure = (Real.log (2 * Real.pi) : EReal)`. -/
theorem diffEntropy_uniformPhaseMeasure_eq_coe :
    InformationTheory.diffEntropy uniformPhaseMeasure = (Real.log (2 * Real.pi) : EReal) := by
  have hlog_nn : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  rw [diffEntropy_uniformPhaseMeasure, EReal.coe_ennreal_ofReal, max_eq_left hlog_nn]
/-- Real-valued differential entropy of `uniformPhaseMeasure`:
`(InformationTheory.diffEntropy uniformPhaseMeasure).toReal = Real.log (2 * Real.pi)`. -/
@[simp, grind =] theorem toReal_diffEntropy_uniformPhaseMeasure :
    (InformationTheory.diffEntropy uniformPhaseMeasure).toReal = Real.log (2 * Real.pi) := by
  rw [diffEntropy_uniformPhaseMeasure_eq_coe, EReal.toReal_coe]
/-- Differential entropy invariance under phase-rotation masking: when $\Phi$ has law
`uniformPhaseMeasure` and is independent of $X$, $H(X \oplus \Phi) = H(\Phi)$. -/
theorem diffEntropy_map_pskMask_eq_diffEntropy_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Φ : Ω → ℝ} (hX : AEMeasurable X P) (hΦ : HasLaw Φ uniformPhaseMeasure P)
    (hXΦ : IndepFun X Φ P) :
    InformationTheory.diffEntropy (P.map fun ω ↦ pskMask (X ω) (Φ ω)) =
      InformationTheory.diffEntropy (P.map Φ) := by
  rw [(hasLaw_pskMask_uniform hX hΦ hXΦ).map_eq, hΦ.map_eq]
/-- Differential entropy difference identity $H(Y) - H(\Phi) = 0$ for phase-rotation modulation
$Y = X \oplus \Phi$ when $\Phi$ is uniformly distributed in $[0, 2\pi)$ and independent of $X$. -/
theorem toReal_diffEntropy_map_pskMask_sub_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Φ : Ω → ℝ} (hX : AEMeasurable X P) (hΦ : HasLaw Φ uniformPhaseMeasure P)
    (hXΦ : IndepFun X Φ P) :
    (InformationTheory.diffEntropy (P.map fun ω ↦ pskMask (X ω) (Φ ω))).toReal -
      (InformationTheory.diffEntropy (P.map Φ)).toReal = 0 := by
  rw [diffEntropy_map_pskMask_eq_diffEntropy_map hX hΦ hXΦ, sub_self]
/-- The discrete Shannon entropy of the uniform distribution over $2^m$-PSK symbol indices
$\mathrm{Fin}\,(2^m)$ is $m \log 2$ ($m$ bits of information per symbol). -/
theorem pmfShannonEntropyReal_uniform_pskSymbol (m : ℕ) :
    InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype (Fin (2 ^ m))) =
      (m : ℝ) * Real.log 2 := by
  rw [(InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
/-- If a $2^m$-PSK symbol index $K : \Omega \to \mathrm{Fin}\,(2^m)$ is uniformly distributed, its
real-valued discrete Shannon entropy is $m \log 2$ ($m$ secure bits per shared phase value). -/
theorem shannonEntropyRVReal_uniform_pskSymbol {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {K : Ω → Fin (2 ^ m)} (hK : HasLaw K (PMF.uniformFintype (Fin (2 ^ m))).toMeasure P) :
    InformationTheory.shannonEntropyRVReal K P = (m : ℝ) * Real.log 2 := by
  rw [InformationTheory.shannonEntropyRVReal_def, hK.map_eq,
    InformationTheory.shannonEntropyReal_toMeasure, pmfShannonEntropyReal_uniform_pskSymbol]

/-! ### 4. FEC Redundancy, Key Entropy, Stream Independence, and QPSK Specialization -/

/-- The space $\mathrm{Fin}\,L \to \mathrm{Bool}$ of $L$-bit binary keys. -/
abbrev BinaryKey (L : ℕ) : Type := Fin L → Bool
/-- The cardinality of `BinaryKey L` is $2^L$. -/
theorem card_binaryKey (L : ℕ) : Fintype.card (BinaryKey L) = 2 ^ L := by simp [BinaryKey]
/-- The uniform probability mass function over $L$-bit binary keys ($L$ i.i.d. fair bits). -/
noncomputable def uniformKeyPMF (L : ℕ) : PMF (BinaryKey L) := PMF.uniformFintype (BinaryKey L)
/-- Definitional unfolding of `uniformKeyPMF`. -/
theorem uniformKeyPMF_def (L : ℕ) : uniformKeyPMF L = PMF.uniformFintype (BinaryKey L) := rfl
/-- Under `uniformKeyPMF L`, every $L$-bit binary key has probability $2^{-L}$. -/
@[simp, grind =] theorem uniformKeyPMF_apply (L : ℕ) (k : BinaryKey L) :
    uniformKeyPMF L k = ((2 : ℝ≥0∞) ^ L)⁻¹ := by simp [uniformKeyPMF, PMF.uniformFintype_apply]
/-- An $L$-bit uniform i.i.d. binary key has Shannon entropy $L \log 2$ ($L$ bits of information).
-/
@[simp, grind =] theorem pmfShannonEntropyReal_uniformKeyPMF (L : ℕ) :
    InformationTheory.pmfShannonEntropyReal (uniformKeyPMF L) = (L : ℝ) * Real.log 2 := by
  rw [uniformKeyPMF, (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl,
    card_binaryKey, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
/-- Every distribution $p$ over $L$-bit binary keys has Shannon entropy at most $L \log 2$. -/
theorem pmfShannonEntropyReal_le_of_binaryKey (L : ℕ) (p : PMF (BinaryKey L)) :
    InformationTheory.pmfShannonEntropyReal p ≤ (L : ℝ) * Real.log 2 := by
  simpa [card_binaryKey, Real.log_pow] using InformationTheory.pmfShannonEntropyReal_le_log_card p
/-- A distribution $p$ over $L$-bit binary keys attains the maximum Shannon entropy $L \log 2$ if
and only if $p = \mathrm{uniformKeyPMF}\,L$ (i.i.d. fair bits). -/
theorem pmfShannonEntropyReal_eq_of_binaryKey_iff (L : ℕ) (p : PMF (BinaryKey L)) :
    InformationTheory.pmfShannonEntropyReal p = (L : ℝ) * Real.log 2 ↔ p = uniformKeyPMF L := by
  simpa [card_binaryKey, Real.log_pow, uniformKeyPMF] using
    InformationTheory.pmfShannonEntropyReal_eq_log_card_iff p
/-- Adding $r$ deterministic Forward Error Correction (FEC) redundancy bits via any injective
encoder `enc : BinaryKey L → BinaryKey (L + r)` preserves the exact Shannon entropy of $p$. -/
theorem pmfShannonEntropyReal_fec_encode {L r : ℕ} (p : PMF (BinaryKey L))
    {enc : BinaryKey L → BinaryKey (L + r)} (henc : Function.Injective enc) :
    InformationTheory.pmfShannonEntropyReal (p.map enc) =
      InformationTheory.pmfShannonEntropyReal p :=
  InformationTheory.pmfShannonEntropyReal_map_of_injective p henc
/-- For a uniform $L$-bit key, the $(L + r)$-bit FEC-encoded key stream under any injective encoder
`enc : BinaryKey L → BinaryKey (L + r)` has Shannon entropy $L \log 2$ ($L$ bits of information). -/
theorem pmfShannonEntropyReal_fec_encode_uniformKeyPMF {L r : ℕ}
    {enc : BinaryKey L → BinaryKey (L + r)} (henc : Function.Injective enc) :
    InformationTheory.pmfShannonEntropyReal ((uniformKeyPMF L).map enc) = (L : ℝ) * Real.log 2 := by
  rw [pmfShannonEntropyReal_fec_encode (uniformKeyPMF L) henc, pmfShannonEntropyReal_uniformKeyPMF]
/-- Systematic FEC encoder appending $r$ deterministic parity bits `parity k` to `k : BinaryKey L`.
-/
def systematicFECEncode {L r : ℕ} (parity : BinaryKey L → BinaryKey r) (k : BinaryKey L) :
    BinaryKey (L + r) := Fin.append k (parity k)
/-- Definitional unfolding of `systematicFECEncode`. -/
theorem systematicFECEncode_def {L r : ℕ} (parity : BinaryKey L → BinaryKey r) (k : BinaryKey L) :
    systematicFECEncode parity k = Fin.append k (parity k) := rfl
/-- Every systematic FEC encoder `systematicFECEncode parity` is injective. -/
theorem systematicFECEncode_injective {L r : ℕ} (parity : BinaryKey L → BinaryKey r) :
    Function.Injective (systematicFECEncode parity) := by
  intro k₁ k₂ h; ext i
  simpa [systematicFECEncode, Fin.append_left] using congrFun h (Fin.castAdd r i)
/-- Appending $r$ deterministic parity bits via `systematicFECEncode parity` preserves the Shannon
entropy of any key distribution $p$. -/
@[simp, grind =] theorem pmfShannonEntropyReal_systematicFECEncode {L r : ℕ} (p : PMF (BinaryKey L))
    (parity : BinaryKey L → BinaryKey r) :
    InformationTheory.pmfShannonEntropyReal (p.map (systematicFECEncode parity)) =
      InformationTheory.pmfShannonEntropyReal p :=
  pmfShannonEntropyReal_fec_encode p (systematicFECEncode_injective parity)
/-- Effective key coding rate $L / (L + r)$ when $L$ information bits are encoded with $r$ bits of
FEC redundancy. -/
noncomputable def fecKeyRate (L r : ℕ) : ℝ := (L : ℝ) / ((L : ℝ) + (r : ℝ))
/-- Definitional unfolding of `fecKeyRate`. -/
theorem fecKeyRate_def (L r : ℕ) : fecKeyRate L r = (L : ℝ) / ((L : ℝ) + (r : ℝ)) := rfl
/-- When the $(L + r)$-bit FEC codeword is mapped to $N_p$ symbols of a $2^m$-PSK constellation
($L + r = m N_p$), the effective key coding rate equals $L / (m N_p)$. -/
theorem fecKeyRate_eq_of_block (L r m Np : ℕ) (h : L + r = m * Np) :
    fecKeyRate L r = (L : ℝ) / ((m : ℝ) * (Np : ℝ)) := by
  have hcast : (L : ℝ) + (r : ℝ) = (m : ℝ) * (Np : ℝ) := by exact_mod_cast h
  rw [fecKeyRate, hcast]
/-- The FEC key rate `fecKeyRate L r` lies in $[0, 1]$. -/
theorem fecKeyRate_mem_Icc (L r : ℕ) : fecKeyRate L r ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Set.mem_Icc, fecKeyRate]; refine ⟨by positivity, ?_⟩
  rcases eq_or_ne (L + r) 0 with h0 | hne
  · simp [Nat.eq_zero_of_add_eq_zero_right h0]
  · have hpos : (0 : ℝ) < (L : ℝ) + (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
    rw [div_le_one hpos]; linarith [Nat.cast_nonneg (α := ℝ) r]
/-- Componentwise phase-rotation masking of a stream of $N_p$ PSK symbol phases
$x : \mathrm{Fin}\,N_p \to \mathbb{R}$ by $\varphi : \mathrm{Fin}\,N_p \to \mathbb{R}$. -/
noncomputable def pskMaskStream {Np : ℕ} (x φ : Fin Np → ℝ) : Fin Np → ℝ :=
  fun j ↦ pskMask (x j) (φ j)
/-- Definitional unfolding of `pskMaskStream`. -/
theorem pskMaskStream_def {Np : ℕ} (x φ : Fin Np → ℝ) :
    pskMaskStream x φ = fun j ↦ pskMask (x j) (φ j) := rfl
/-- Pointwise evaluation of `pskMaskStream`. -/
@[simp, grind =] theorem pskMaskStream_apply {Np : ℕ} (x φ : Fin Np → ℝ) (j : Fin Np) :
    pskMaskStream x φ j = pskMask (x j) (φ j) := rfl
/-- `pskMaskStream` is Borel measurable on `(Fin Np → ℝ) × (Fin Np → ℝ)`. -/
@[fun_prop] theorem measurable_pskMaskStream {Np : ℕ} :
    Measurable (fun p : (Fin Np → ℝ) × (Fin Np → ℝ) ↦ pskMaskStream p.1 p.2) :=
  Measurable.of_eval fun j ↦
    measurable_comp_addModTwoPi ((measurable_pi_apply j).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd)
/-- Componentwise de-rotation unmasking of a stream of $N_p$ received phases
$y : \mathrm{Fin}\,N_p \to \mathbb{R}$ by $\varphi : \mathrm{Fin}\,N_p \to \mathbb{R}$. -/
noncomputable def pskUnmaskStream {Np : ℕ} (y φ : Fin Np → ℝ) : Fin Np → ℝ :=
  fun j ↦ pskUnmask (y j) (φ j)
/-- Definitional unfolding of `pskUnmaskStream`. -/
theorem pskUnmaskStream_def {Np : ℕ} (y φ : Fin Np → ℝ) :
    pskUnmaskStream y φ = fun j ↦ pskUnmask (y j) (φ j) := rfl
/-- Pointwise evaluation of `pskUnmaskStream`. -/
@[simp, grind =] theorem pskUnmaskStream_apply {Np : ℕ} (y φ : Fin Np → ℝ) (j : Fin Np) :
    pskUnmaskStream y φ j = pskUnmask (y j) (φ j) := rfl
/-- `pskUnmaskStream` is Borel measurable on `(Fin Np → ℝ) × (Fin Np → ℝ)`. -/
@[fun_prop] theorem measurable_pskUnmaskStream {Np : ℕ} :
    Measurable (fun p : (Fin Np → ℝ) × (Fin Np → ℝ) ↦ pskUnmaskStream p.1 p.2) :=
  Measurable.of_eval fun j ↦
    measurable_comp_subModTwoPi ((measurable_pi_apply j).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd)
/-- Exact stream recovery: de-rotating a masked symbol stream `pskMaskStream x φ` by `φ` recovers
`x` whenever every symbol phase $x_j$ lies in $[0, 2\pi)$. -/
theorem pskUnmaskStream_pskMaskStream {Np : ℕ} {x : Fin Np → ℝ} (hx : ∀ j, x j ∈ phaseIco)
    (φ : Fin Np → ℝ) : pskUnmaskStream (pskMaskStream x φ) φ = x := by
  ext j; exact pskUnmask_pskMask (hx j) (φ j)
/-- Exact stream recovery for a block of $N_p$ $2^m$-PSK constellation symbols. -/
@[simp] theorem pskUnmaskStream_pskMaskStream_pskAngle {Np : ℕ} (m : ℕ)
    (k : Fin Np → Fin (2 ^ m)) (φ : Fin Np → ℝ) :
    pskUnmaskStream (pskMaskStream (fun j ↦ pskAngle m (k j)) φ) φ =
      fun j ↦ pskAngle m (k j) :=
  pskUnmaskStream_pskMaskStream (fun j ↦ pskAngle_mem_phaseIco m (k j)) φ
/-- Translating `(Measure.pi fun _ : Fin Np ↦ uniformPhaseMeasure)` componentwise by any constant
phase vector `x : Fin Np → ℝ` via `pskMaskStream x` preserves the product uniform phase measure. -/
@[simp] theorem map_pskMaskStream_const_left {Np : ℕ} (x : Fin Np → ℝ) :
    (Measure.pi fun _ : Fin Np ↦ uniformPhaseMeasure).map (pskMaskStream x) =
      Measure.pi fun _ : Fin Np ↦ uniformPhaseMeasure := by
  change (Measure.pi fun _ : Fin Np ↦ uniformPhaseMeasure).map
      (fun (y : Fin Np → ℝ) (j : Fin Np) ↦ addModTwoPi (x j) (y j)) =
    Measure.pi fun _ : Fin Np ↦ uniformPhaseMeasure
  rw [Measure.pi_map_pi (fun j ↦ by fun_prop)]; simp [map_addModTwoPi_const_left]
/-- Shearing `((Measure.pi fun _ : Fin Np ↦ uniformPhaseMeasure).prod ν)` along
`(φ, b) ↦ (pskMaskStream (g b) φ, b)` preserves the product measure. -/
theorem map_prod_pi_uniformPhaseMeasure_pskMaskStream {Np : ℕ} {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [SigmaFinite ν] {g : β → (Fin Np → ℝ)} (hg : Measurable g) :
    ((Measure.pi fun _ : Fin Np ↦ uniformPhaseMeasure).prod ν).map
        (fun p : (Fin Np → ℝ) × β ↦ (pskMaskStream (g p.2) p.1, p.2)) =
      (Measure.pi fun _ : Fin Np ↦ uniformPhaseMeasure).prod ν := by
  have hT : Measurable (fun p : (Fin Np → ℝ) × β ↦ pskMaskStream (g p.2) p.1) :=
    measurable_pskMaskStream.comp ((hg.comp measurable_snd).prodMk measurable_fst)
  exact map_prod_fiberwise_invariant (Measure.pi fun _ : Fin Np ↦ uniformPhaseMeasure) ν hT
    fun b ↦ map_pskMaskStream_const_left (g b)
/-- Multi-symbol stream masking theorem: if $X : \Omega \to (\mathrm{Fin}\,N_p \to \mathbb{R})$ is
an arbitrary a.e.-measurable stream of $N_p$ FEC-encoded PSK symbols and
$\Phi : \Omega \to (\mathrm{Fin}\,N_p \to \mathbb{R})$ is an independent stream of $N_p$ i.i.d.
uniform shared phases, then `ω ↦ pskMaskStream (X ω) (Φ ω)` has i.i.d. uniform law
`Measure.pi fun _ : Fin Np ↦ uniformPhaseMeasure` and is statistically independent of $X$. -/
theorem hasLaw_and_indepFun_pskMaskStream {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Np : ℕ} {X Φ : Ω → (Fin Np → ℝ)} (hX : AEMeasurable X P)
    (hΦ : HasLaw Φ (Measure.pi fun _ : Fin Np ↦ uniformPhaseMeasure) P) (hXΦ : IndepFun X Φ P) :
    HasLaw (fun ω ↦ pskMaskStream (X ω) (Φ ω))
        (Measure.pi fun _ : Fin Np ↦ uniformPhaseMeasure) P ∧
      IndepFun X (fun ω ↦ pskMaskStream (X ω) (Φ ω)) P :=
  hasLaw_and_indepFun_of_fiberwise_invariant hX hΦ hXΦ
    (measurable_pskMaskStream.comp measurable_swap) map_pskMaskStream_const_left
/-- Rotating an arbitrarily correlated $N_p$-symbol FEC codeword stream $X$ by an independent
i.i.d. uniform shared phase stream $\Phi$ produces a stream with law
`Measure.pi fun _ : Fin Np ↦ uniformPhaseMeasure`. -/
theorem hasLaw_pskMaskStream_pi_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Np : ℕ} {X Φ : Ω → (Fin Np → ℝ)} (hX : AEMeasurable X P)
    (hΦ : HasLaw Φ (Measure.pi fun _ : Fin Np ↦ uniformPhaseMeasure) P) (hXΦ : IndepFun X Φ P) :
    HasLaw (fun ω ↦ pskMaskStream (X ω) (Φ ω))
      (Measure.pi fun _ : Fin Np ↦ uniformPhaseMeasure) P :=
  (hasLaw_and_indepFun_pskMaskStream hX hΦ hXΦ).1
/-- Rotating an arbitrarily correlated $N_p$-symbol FEC codeword stream $X$ by an independent
i.i.d. uniform shared phase stream $\Phi$ makes the $N_p$ received symbols mutually independent. -/
theorem iIndepFun_pskMaskStream {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Np : ℕ} {X Φ : Ω → (Fin Np → ℝ)} (hX : AEMeasurable X P)
    (hΦ : HasLaw Φ (Measure.pi fun _ : Fin Np ↦ uniformPhaseMeasure) P) (hXΦ : IndepFun X Φ P) :
    ProbabilityTheory.iIndepFun (fun j ω ↦ pskMask (X ω j) (Φ ω j)) P := by
  have : IsProbabilityMeasure P := hΦ.isProbabilityMeasure
  have hlaw := hasLaw_pskMaskStream_pi_uniform hX hΦ hXΦ
  have hY : ∀ j : Fin Np, AEMeasurable (fun ω ↦ pskMask (X ω j) (Φ ω j)) P := fun j ↦
    (measurable_pi_apply j).comp_aemeasurable hlaw.aemeasurable
  have hmarg : ∀ j : Fin Np,
      P.map (fun ω ↦ pskMask (X ω j) (Φ ω j)) = uniformPhaseMeasure := fun j ↦ by
    have hcomp : (fun ω ↦ pskMask (X ω j) (Φ ω j)) =
        Function.eval j ∘ (fun ω ↦ pskMaskStream (X ω) (Φ ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply j).aemeasurable
      hlaw.aemeasurable, hlaw.map_eq,
      (measurePreserving_eval (fun _ : Fin Np ↦ uniformPhaseMeasure) j).map_eq]
  rw [iIndepFun_iff_map_fun_eq_pi_map hY]; simp_rw [hmarg]; exact hlaw.map_eq
/-- Rotating an arbitrarily correlated $N_p$-symbol FEC codeword stream $X$ by an independent
i.i.d. uniform shared phase stream $\Phi$ yields a stream independent of $X$. -/
theorem indepFun_pskMaskStream {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Np : ℕ} {X Φ : Ω → (Fin Np → ℝ)} (hX : AEMeasurable X P)
    (hΦ : HasLaw Φ (Measure.pi fun _ : Fin Np ↦ uniformPhaseMeasure) P) (hXΦ : IndepFun X Φ P) :
    IndepFun X (fun ω ↦ pskMaskStream (X ω) (Φ ω)) P :=
  (hasLaw_and_indepFun_pskMaskStream hX hΦ hXΦ).2
/-- Zero information leakage of FEC redundancy under phase-rotation masking: the mutual information
between an arbitrary $N_p$-symbol FEC-encoded PSK stream $X$ and `ω ↦ pskMaskStream (X ω) (Φ ω)`
vanishes ($I(X; Y) = 0$). -/
theorem mutualInfoRV_pskMaskStream_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Np : ℕ} {X Φ : Ω → (Fin Np → ℝ)} (hX : AEMeasurable X P)
    (hΦ : HasLaw Φ (Measure.pi fun _ : Fin Np ↦ uniformPhaseMeasure) P) (hXΦ : IndepFun X Φ P) :
    InformationTheory.mutualInfoRV X (fun ω ↦ pskMaskStream (X ω) (Φ ω)) P = 0 := by
  have : IsProbabilityMeasure P := hΦ.isProbabilityMeasure
  have hY := (hasLaw_pskMaskStream_pi_uniform hX hΦ hXΦ).aemeasurable
  exact (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hX hY).mpr
    (indepFun_pskMaskStream hX hΦ hXΦ)
/-- Quadrature Phase Shift Keying (QPSK) constellation angle `qpskAngle k = pskAngle 2 k` ($m = 2$,
$2^2 = 4$ constellation points $\{0, \pi/2, \pi, 3\pi/2\}$). -/
noncomputable abbrev qpskAngle (k : Fin 4) : ℝ := pskAngle 2 k
/-- The $0$-th QPSK constellation angle is $0$. -/
theorem qpskAngle_zero : qpskAngle 0 = 0 := pskAngle_zero 2
/-- The $1$-st QPSK constellation angle is $\pi / 2$. -/
theorem qpskAngle_one : qpskAngle 1 = Real.pi / 2 := by
  dsimp only [qpskAngle, pskAngle]; norm_num; ring
/-- The $2$-nd QPSK constellation angle is $\pi$. -/
theorem qpskAngle_two : qpskAngle 2 = Real.pi := by
  dsimp only [qpskAngle, pskAngle]; norm_num; ring
/-- The $3$-rd QPSK constellation angle is $3\pi / 2$. -/
theorem qpskAngle_three : qpskAngle 3 = 3 * Real.pi / 2 := by
  dsimp only [qpskAngle, pskAngle]; norm_num; ring
/-- In the QPSK key exchange protocol with $\Theta > 0$ shared phases, $L = \Theta$ random key bits,
and $r = \Theta$ FEC redundancy bits, the effective FEC coding rate is $1 / 2$. -/
theorem fecKeyRate_qpsk_half {Θ : ℕ} (hΘ : 0 < Θ) : fecKeyRate Θ Θ = 1 / 2 := by
  have hne : (Θ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΘ.ne'
  rw [fecKeyRate]; field_simp [hne]; ring
/-- Complete secrecy and recovery summary for the QPSK ($m = 2$) rate-$1/2$ FEC key exchange
protocol over $\Theta$ shared phases: exact de-rotation recovery, mutual independence of the
$\Theta$ transmitted symbols, and zero mutual information leakage. -/
theorem qpsk_fec_stream_secrecy_and_recovery {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Θ : ℕ} {K : Ω → (Fin Θ → Fin 4)} {Φ : Ω → (Fin Θ → ℝ)} (hK : AEMeasurable K P)
    (hΦ : HasLaw Φ (Measure.pi fun _ : Fin Θ ↦ uniformPhaseMeasure) P) (hKΦ : IndepFun K Φ P) :
    (∀ ω, pskUnmaskStream (pskMaskStream (fun j ↦ qpskAngle (K ω j)) (Φ ω)) (Φ ω) =
        fun j ↦ qpskAngle (K ω j)) ∧
      ProbabilityTheory.iIndepFun (fun j ω ↦ pskMask (qpskAngle (K ω j)) (Φ ω j)) P ∧
      InformationTheory.mutualInfoRV (fun ω j ↦ qpskAngle (K ω j))
        (fun ω ↦ pskMaskStream (fun j ↦ qpskAngle (K ω j)) (Φ ω)) P = 0 := by
  let encodeQPSK : (Fin Θ → Fin 4) → (Fin Θ → ℝ) := fun k j ↦ qpskAngle (k j)
  have henc_meas : Measurable encodeQPSK :=
    Measurable.of_eval fun j ↦ (measurable_pskAngle 2).comp (measurable_pi_apply j)
  have hX : AEMeasurable (encodeQPSK ∘ K) P := henc_meas.comp_aemeasurable hK
  have hXΦ : IndepFun (encodeQPSK ∘ K) Φ P := hKΦ.comp henc_meas measurable_id
  exact ⟨fun ω ↦ pskUnmaskStream_pskMaskStream_pskAngle 2 (K ω) (Φ ω),
    iIndepFun_pskMaskStream hX hΦ hXΦ, mutualInfoRV_pskMaskStream_eq_zero hX hΦ hXΦ⟩

/-! ### 5. Empirical Complex Mean Subtraction and Line-of-Sight (LOS) Bias Removal -/

/-- The empirical complex mean $|\iota|^{-1} \sum_{i \in \iota} z_i \in \mathbb{C}$ of a finite
sample of complex channel constellation measurements $z : \iota \to \mathbb{C}$. -/
noncomputable def empiricalComplexMean {ι : Type*} [Fintype ι] (z : ι → ℂ) : ℂ :=
  (Fintype.card ι : ℂ)⁻¹ * ∑ i : ι, z i
/-- Definitional unfolding of `empiricalComplexMean`. -/
theorem empiricalComplexMean_def {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    empiricalComplexMean z = (Fintype.card ι : ℂ)⁻¹ * ∑ i : ι, z i := rfl
/-- The Line-of-Sight (LOS) bias-removed complex constellation obtained by subtracting the empirical
complex mean from each measurement $z_i$. -/
noncomputable def removeLOSBias {ι : Type*} [Fintype ι] (z : ι → ℂ) (i : ι) : ℂ :=
  z i - empiricalComplexMean z
/-- Definitional unfolding of `removeLOSBias`. -/
theorem removeLOSBias_def {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    removeLOSBias z = fun i ↦ z i - empiricalComplexMean z := rfl
/-- Pointwise evaluation of `removeLOSBias`. -/
@[simp, grind =] theorem removeLOSBias_apply {ι : Type*} [Fintype ι] (z : ι → ℂ) (i : ι) :
    removeLOSBias z i = z i - empiricalComplexMean z := rfl
/-- Subtracting the empirical complex mean centers the constellation at the origin: the sum of the
LOS-removed measurements vanishes. -/
theorem sum_removeLOSBias_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℂ) : ∑ i : ι, removeLOSBias z i = 0 := by
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [removeLOSBias_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    empiricalComplexMean, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul, sub_self]
/-- The empirical complex mean of the LOS-removed constellation vanishes. -/
@[simp, grind =] theorem empiricalComplexMean_removeLOSBias {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℂ) : empiricalComplexMean (removeLOSBias z) = 0 := by
  rw [empiricalComplexMean, sum_removeLOSBias_eq_zero, mul_zero]
/-- Adding a constant Line-of-Sight (LOS) complex bias $c_{\mathrm{LOS}} \in \mathbb{C}$ to every
sample shifts the empirical complex mean by $c_{\mathrm{LOS}}$. -/
theorem empiricalComplexMean_add_const {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℂ) (c_los : ℂ) :
    empiricalComplexMean (fun i ↦ z i + c_los) = empiricalComplexMean z + c_los := by
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [empiricalComplexMean, empiricalComplexMean, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
/-- Subtracting the empirical complex mean completely eliminates any constant additive Line-of-Sight
(LOS) component $c_{\mathrm{LOS}} \in \mathbb{C}$ from the measured complex constellation. -/
@[simp] theorem removeLOSBias_add_const {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℂ) (c_los : ℂ) :
    removeLOSBias (fun i ↦ z i + c_los) = removeLOSBias z := by
  ext i; rw [removeLOSBias_apply, removeLOSBias_apply, empiricalComplexMean_add_const]; ring
/-- Empirical complex mean subtraction is idempotent. -/
@[simp, grind =] theorem removeLOSBias_idempotent {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℂ) : removeLOSBias (removeLOSBias z) = removeLOSBias z := by
  ext i; simp [removeLOSBias_apply, empiricalComplexMean_removeLOSBias]

/-! ### 6. Joint Non-Vacuity Witnesses -/

/-- Canonical joint non-vacuity witness for the multi-symbol phase-rotation stream masking theorem
on `((Fin Np → ℝ) × (Fin Np → ℝ), (Measure.pi fun _ ↦ uniformPhaseMeasure).prod
(Measure.pi fun _ ↦ uniformPhaseMeasure))`. -/
theorem nonvacuity_pskMaskStream (Np : ℕ) :
    let μ : Measure (Fin Np → ℝ) := Measure.pi fun _ : Fin Np ↦ uniformPhaseMeasure
    let P := μ.prod μ
    let X : (Fin Np → ℝ) × (Fin Np → ℝ) → (Fin Np → ℝ) := Prod.fst
    let Φ : (Fin Np → ℝ) × (Fin Np → ℝ) → (Fin Np → ℝ) := Prod.snd
    HasLaw Φ μ P ∧ IndepFun X Φ P ∧
      HasLaw (fun ω ↦ pskMaskStream (X ω) (Φ ω)) μ P ∧
      ProbabilityTheory.iIndepFun (fun j ω ↦ pskMask (X ω j) (Φ ω j)) P ∧
      InformationTheory.mutualInfoRV X (fun ω ↦ pskMaskStream (X ω) (Φ ω)) P = 0 := by
  intro μ P X Φ
  have hX : HasLaw X μ P := ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
  have hΦ : HasLaw Φ μ P := ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩
  have hXΦ : IndepFun X Φ P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hΦ).mpr ⟨measurable_id.aemeasurable, Measure.map_id⟩
  exact ⟨hΦ, hXΦ, hasLaw_pskMaskStream_pi_uniform hX.aemeasurable hΦ hXΦ,
    iIndepFun_pskMaskStream hX.aemeasurable hΦ hXΦ,
    mutualInfoRV_pskMaskStream_eq_zero hX.aemeasurable hΦ hXΦ⟩

end Papers.arxiv_2111_15046
