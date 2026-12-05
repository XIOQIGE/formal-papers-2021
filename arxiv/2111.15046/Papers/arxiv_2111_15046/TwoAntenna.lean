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

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2111_15046.ModuloTwoPi

import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# RF-Mirror State Space and Two-Antenna Key-Sharing Protocol Secrecy

This module formalizes Section III and Section IV-A
() of Hamidi, Khandani, and Bateni, *A Secure Key
Sharing Algorithm Exploiting Phase Reciprocity in Wireless Channels* (`arXiv:2111.15046v1`).

## Main declarations

- `Papers.arxiv_2111_15046.MirrorState`, `Papers.arxiv_2111_15046.allMirrorsOff`,
  `Papers.arxiv_2111_15046.allMirrorsOn`, `Papers.arxiv_2111_15046.card_mirrorState`,
  `Papers.arxiv_2111_15046.card_mirrorState_succ`,
  `Papers.arxiv_2111_15046.exists_ne_mirrorState`:
  the configuration space `{false, true}^K` of $K$ switchable parasitic RF mirrors surrounding
  Alice's antenna, its cardinality $2^K$, the multiplicative step $2^{K+1} = 2 \cdot 2^K$, and the
  existence of a distinct mirror state $i \ne i_0$ whenever $K \ge 1$.
- `Papers.arxiv_2111_15046.TwoAntennaCycle`,
  `Papers.arxiv_2111_15046.TwoAntennaCycle.bobPhaseDiff`,
  `Papers.arxiv_2111_15046.TwoAntennaCycle.alicePhaseDiff`,
  `Papers.arxiv_2111_15046.TwoAntennaCycle.bobPhaseDiff_eq_alicePhaseDiff`,
  `Papers.arxiv_2111_15046.TwoAntennaCycle.ofHardwareChains`,
  `Papers.arxiv_2111_15046.TwoAntennaCycle.bobPhaseDiff_ofHardwareChains`,
  `Papers.arxiv_2111_15046.TwoAntennaCycle.alicePhaseDiff_ofHardwareChains`,
  `Papers.arxiv_2111_15046.TwoAntennaCycle.bobPhaseDiff_eq_alicePhaseDiff_ofHardwareChains`:
  the 4-transmission key-sharing cycle across $S$ OFDM tones in the two-antenna system, channel
  reciprocity agreement of Alice's and Bob's differential phases, and explicit cancellation of
  non-identical forward ($\epsilon_{\mathrm{tx}, A} \oplus \epsilon_{\mathrm{rx}, B}$) and reverse
  ($\epsilon_{\mathrm{tx}, B} \oplus \epsilon_{\mathrm{rx}, A}$) hardware chain phase offsets.
- `Papers.arxiv_2111_15046.IsBipolarPilot`,
  `Papers.arxiv_2111_15046.coherentPilotAverage`,
  `Papers.arxiv_2111_15046.coherentPilotAverage_noiseless`,
  `Papers.arxiv_2111_15046.coherentPilotAverage_add_noise`,
  `Papers.arxiv_2111_15046.ofdmEfficiency`,
  `Papers.arxiv_2111_15046.ofdmEfficiency_mem_Ioo`,
  `Papers.arxiv_2111_15046.ofdmEfficiency_strictMono_right`,
  `Papers.arxiv_2111_15046.two_transmission_duration_lt_coherence_iff`:
  coherent sign de-spreading and averaging of $\pm 1$ pilots across $S$ OFDM sub-bands, OFDM
  cyclic-prefix efficiency $\Delta T / (\Delta t + \Delta T)$, and the coherence-time upper bound on
  the number of sub-bands $S$.
- `Papers.arxiv_2111_15046.condMutualInfo`, `Papers.arxiv_2111_15046.condMutualInfoRV`,
  `Papers.arxiv_2111_15046.ae_condKernel_eq_prod_of_indepFun`,
  `Papers.arxiv_2111_15046.ae_condKernel_eq_prod_map_of_indepFun`,
  `Papers.arxiv_2111_15046.condMutualInfoRV_eq_zero_of_indepFun`,
  `Papers.arxiv_2111_15046.condMutualInfoRV_comp_eq_zero_of_indepFun`:
  measure-theoretic conditional mutual information $I(X; Y \mid Z) = \int I(P_{X, Y \mid Z = z})
  \,dP_Z(z)$ via standard-Borel disintegration kernels (`Measure.condKernel`), almost-everywhere
  conditional kernel factorization into product measures under independence, and vanishing of
  conditional mutual information.
- `Papers.arxiv_2111_15046.TwoAntennaSecrecyModel`,
  `Papers.arxiv_2111_15046.TwoAntennaSecrecyModel.lemma1_condMutualInfo_sharedPhase`,
  `Papers.arxiv_2111_15046.TwoAntennaSecrecyModel.lemma1_condMutualInfo_revSharedPhase`,
  `Papers.arxiv_2111_15046.TwoAntennaSecrecyModel.condMutualInfo_ae_cross_antenna`,
  `Papers.arxiv_2111_15046.TwoAntennaSecrecyModel.condMutualInfo_ae_tuple`,
  `Papers.arxiv_2111_15046.TwoAntennaSecrecyModel.condMutualInfo_be_single`,
  `Papers.arxiv_2111_15046.TwoAntennaSecrecyModel.condMutualInfo_be_tuple`,
  `Papers.arxiv_2111_15046.TwoAntennaSecrecyModel.condMutualInfo_ae_given_be`,
  `Papers.arxiv_2111_15046.TwoAntennaSecrecyModel.condMutualInfo_be_given_ae`,
  `Papers.arxiv_2111_15046.TwoAntennaSecrecyModel.condMutualInfo_full_cycle_revSharedPhase`,
  `Papers.arxiv_2111_15046.TwoAntennaSecrecyModel.condMutualInfo_full_cycle_sharedPhase`,
  `Papers.arxiv_2111_15046.TwoAntennaSecrecyModel.mutualInfoRV_all_eve_sharedPhase`:
  the two-antenna eavesdropping model with an $n$-antenna eavesdropper and the full chain of single-
  and multi-antenna conditional mutual information vanishing theorems.
- `Papers.arxiv_2111_15046.canonicalTwoAntennaSecrecyModel`,
  `Papers.arxiv_2111_15046.exists_twoAntennaSecrecyModel_uniform`:
  concrete non-vacuity witness instantiating `TwoAntennaSecrecyModel` on an explicit product of
  uniform phase probability spaces for arbitrary $n \in \mathbb{N}$.

## Source correspondence

- `main.tex`, Section III (lines 188–191) and
  Section IV-A.1 (line 230):
  `MirrorState`, `allMirrorsOff`, `allMirrorsOn`, `card_mirrorState`, `card_mirrorState_succ`, and
  `exists_ne_mirrorState`.
- `main.tex`, Section IV-A.2 (lines 240–275),
  Claim 1 and its proof:
  `TwoAntennaCycle`, `TwoAntennaCycle.bobPhaseDiff`, `TwoAntennaCycle.alicePhaseDiff`,
  `TwoAntennaCycle.bobPhaseDiff_eq_alicePhaseDiff`, `TwoAntennaCycle.ofHardwareChains`,
  `TwoAntennaCycle.bobPhaseDiff_ofHardwareChains`,
  `TwoAntennaCycle.alicePhaseDiff_ofHardwareChains`, and
  `TwoAntennaCycle.bobPhaseDiff_eq_alicePhaseDiff_ofHardwareChains`.
- `main.tex`, Section IV-A.2, coherent pilot averaging and Remarks
  1–2 (lines 255, 276–284):
  `IsBipolarPilot`, `coherentPilotAverage`, `coherentPilotAverage_noiseless`,
  `coherentPilotAverage_add_noise`, `ofdmEfficiency`, `ofdmEfficiency_mem_Ioo`,
  `ofdmEfficiency_strictMono_right`, and `two_transmission_duration_lt_coherence_iff`.
- `main.tex`, Section IV-A.3, Lemma 1 (lines 299–348) and Equations `\eqref{I1}`–`\eqref{i=0}`:
  `condMutualInfo`, `condMutualInfoRV`, `ae_condKernel_eq_prod_of_indepFun`,
  `ae_condKernel_eq_prod_map_of_indepFun`, `condMutualInfoRV_eq_zero_of_indepFun`,
  `TwoAntennaSecrecyModel.indep_ae_k_i_ae_k_i0`,
  `TwoAntennaSecrecyModel.indep_ae_k_i_revSharedPhase`,
  `TwoAntennaSecrecyModel.indep_ae_k_i0_revSharedPhase`,
  `TwoAntennaSecrecyModel.ae_condKernel_ae_k_revSharedPhase`,
  `TwoAntennaSecrecyModel.lemma1_condMutualInfo_sharedPhase`, and
  `TwoAntennaSecrecyModel.lemma1_condMutualInfo_revSharedPhase`.
- `main.tex`, Section IV-A.3, Equations `\eqref{ineqj}` (line 351),
  `\eqref{i_tuple}` (line 355), `\eqref{i_tuple2}` (lines 360–362), `\eqref{i_tuple3}` (line 368),
  `\eqref{i_tuple4}` (line 372), and `\eqref{final_I}` (lines 377–380):
  `TwoAntennaSecrecyModel.condMutualInfo_ae_cross_antenna`,
  `TwoAntennaSecrecyModel.condMutualInfo_ae_tuple`,
  `TwoAntennaSecrecyModel.condMutualInfo_be_single`,
  `TwoAntennaSecrecyModel.condMutualInfo_be_tuple`,
  `TwoAntennaSecrecyModel.condMutualInfo_ae_given_be`,
  `TwoAntennaSecrecyModel.condMutualInfo_be_given_ae`,
  `TwoAntennaSecrecyModel.condMutualInfo_full_cycle_revSharedPhase`,
  `TwoAntennaSecrecyModel.condMutualInfo_full_cycle_sharedPhase`, and
  `TwoAntennaSecrecyModel.mutualInfoRV_all_eve_sharedPhase`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2111_15046

/-! ### 1. RF-Mirror Switchable States and Exponential Pattern Growth -/

/-- The ON/OFF configuration space `{false, true}^K` of $K$ switchable parasitic RF mirrors
surrounding a transmit antenna (`false` = OFF / pass-through, `true` = ON / reflective). -/
abbrev MirrorState (K : ℕ) : Type := Fin K → Bool
/-- The reference RF-mirror configuration in which all $K$ mirrors are switched OFF (`false`),
corresponding to the unperturbed center constellation zone. -/
def allMirrorsOff (K : ℕ) : MirrorState K := fun _ ↦ false
/-- The RF-mirror configuration in which all $K$ mirrors are switched ON (`true`). -/
def allMirrorsOn (K : ℕ) : MirrorState K := fun _ ↦ true
/-- Evaluation of `allMirrorsOff` at any mirror index `k` yields `false`. -/
@[simp, grind =] theorem allMirrorsOff_apply (K : ℕ) (k : Fin K) : allMirrorsOff K k = false := rfl
/-- Evaluation of `allMirrorsOn` at any mirror index `k` yields `true`. -/
@[simp, grind =] theorem allMirrorsOn_apply (K : ℕ) (k : Fin K) : allMirrorsOn K k = true := rfl
/-- An array of $K$ binary ON/OFF RF mirrors realizes $2^K$ distinct transmitter mirror states. -/
theorem card_mirrorState (K : ℕ) : Fintype.card (MirrorState K) = 2 ^ K := by
  simp [MirrorState]
/-- Adding one switchable RF mirror doubles the number of realizable mirror states, formalizing the
multiplicative effect of each mirror on the total number of generated patterns. -/
theorem card_mirrorState_succ (K : ℕ) :
    Fintype.card (MirrorState (K + 1)) = 2 * Fintype.card (MirrorState K) := by
  rw [card_mirrorState, card_mirrorState, pow_succ']
/-- When $K > 0$, the all-ON mirror state is distinct from the all-OFF reference state. -/
theorem allMirrorsOn_ne_allMirrorsOff {K : ℕ} (hK : 0 < K) :
    allMirrorsOn K ≠ allMirrorsOff K := by
  intro h; have h0 := congrFun h ⟨0, hK⟩; simp at h0
/-- When $K > 0$, for any reference mirror state $s_0 \in \mathrm{MirrorState}\,K$, there exists a
distinct mirror state $s \ne s_0$ to which the transmitter can switch for the second transmission.
-/
theorem exists_ne_mirrorState {K : ℕ} (hK : 0 < K) (s₀ : MirrorState K) :
    ∃ s : MirrorState K, s ≠ s₀ := by
  refine ⟨fun k ↦ !s₀ k, fun h ↦ ?_⟩; have h0 := congrFun h ⟨0, hK⟩; simp at h0

/-! ### 2. Two-Antenna Four-Transmission Cycle, Hardware Chain Cancellation, Pilots, and OFDM -/

/-- The phases recorded across $S$ OFDM frequency tones during one four-transmission key-sharing
cycle in the two-antenna configuration:
- `ab_i0 l`: phase $\mathsf{ab}^{i_0}(f_l)$ recorded by Bob in the 1st transmission ($\mathsf{a} \to
  \mathsf{b}$, reference mirror state $i_0$);
- `ab_i l`: phase $\mathsf{ab}^i(f_l)$ recorded by Bob in the 2nd transmission ($\mathsf{a} \to
  \mathsf{b}$, switched mirror state $i$);
- `ba_i0 l`: phase $\mathsf{ba}^{i_0}(f_l)$ recorded by Alice in the 3rd transmission ($\mathsf{b}
  \to \mathsf{a}$, reference mirror state $i_0$);
- `ba_i l`: phase $\mathsf{ba}^i(f_l)$ recorded by Alice in the 4th transmission ($\mathsf{b} \to
  \mathsf{a}$, switched mirror state $i$). -/
structure TwoAntennaCycle (S : ℕ) where
  /-- Phase $\mathsf{ab}^{i_0}(f_l)$ recorded by Bob on tone $l$ in the 1st transmission. -/
  ab_i0 : Fin S → ℝ
  /-- Phase $\mathsf{ab}^i(f_l)$ recorded by Bob on tone $l$ in the 2nd transmission. -/
  ab_i : Fin S → ℝ
  /-- Phase $\mathsf{ba}^{i_0}(f_l)$ recorded by Alice on tone $l$ in the 3rd transmission. -/
  ba_i0 : Fin S → ℝ
  /-- Phase $\mathsf{ba}^i(f_l)$ recorded by Alice on tone $l$ in the 4th transmission. -/
  ba_i : Fin S → ℝ

/-- The modulo-$2\pi$ phase change $\mathsf{ab}^i(f_l) \ominus \mathsf{ab}^{i_0}(f_l)$ computed by
Bob on OFDM tone $l$ after the 2nd transmission. -/
noncomputable def TwoAntennaCycle.bobPhaseDiff {S : ℕ} (C : TwoAntennaCycle S) (l : Fin S) : ℝ :=
  subModTwoPi (C.ab_i l) (C.ab_i0 l)
/-- Unfolding lemma for `TwoAntennaCycle.bobPhaseDiff`. -/
theorem TwoAntennaCycle.bobPhaseDiff_def {S : ℕ} (C : TwoAntennaCycle S) (l : Fin S) :
    C.bobPhaseDiff l = subModTwoPi (C.ab_i l) (C.ab_i0 l) := rfl
/-- The modulo-$2\pi$ phase change $\mathsf{ba}^i(f_l) \ominus \mathsf{ba}^{i_0}(f_l)$ computed by
Alice on OFDM tone $l$ after the 4th transmission. -/
noncomputable def TwoAntennaCycle.alicePhaseDiff {S : ℕ} (C : TwoAntennaCycle S) (l : Fin S) : ℝ :=
  subModTwoPi (C.ba_i l) (C.ba_i0 l)
/-- Unfolding lemma for `TwoAntennaCycle.alicePhaseDiff`. -/
theorem TwoAntennaCycle.alicePhaseDiff_def {S : ℕ} (C : TwoAntennaCycle S) (l : Fin S) :
    C.alicePhaseDiff l = subModTwoPi (C.ba_i l) (C.ba_i0 l) := rfl
/-- Bob's differential phase always lies in `phaseIco = [0, 2π)`. -/
theorem TwoAntennaCycle.bobPhaseDiff_mem_phaseIco {S : ℕ} (C : TwoAntennaCycle S) (l : Fin S) :
    C.bobPhaseDiff l ∈ phaseIco := subModTwoPi_mem_phaseIco _ _
/-- Alice's differential phase always lies in `phaseIco = [0, 2π)`. -/
theorem TwoAntennaCycle.alicePhaseDiff_mem_phaseIco {S : ℕ} (C : TwoAntennaCycle S) (l : Fin S) :
    C.alicePhaseDiff l ∈ phaseIco := subModTwoPi_mem_phaseIco _ _
/-- Direct channel-reciprocity agreement in the two-antenna cycle: if the forward and reverse
recorded phases agree on tone $l$ in states $i$ and $i_0$ ($\mathsf{ab}^i(f_l) = \mathsf{ba}^i(f_l)$
and $\mathsf{ab}^{i_0}(f_l) = \mathsf{ba}^{i_0}(f_l)$), then Bob and Alice obtain the exact same
differential phase $\mathsf{ab}^i(f_l) \ominus \mathsf{ab}^{i_0}(f_l) =
\mathsf{ba}^i(f_l) \ominus \mathsf{ba}^{i_0}(f_l)$. -/
theorem TwoAntennaCycle.bobPhaseDiff_eq_alicePhaseDiff {S : ℕ} (C : TwoAntennaCycle S) (l : Fin S)
    (hi : C.ab_i l = C.ba_i l) (hi0 : C.ab_i0 l = C.ba_i0 l) :
    C.bobPhaseDiff l = C.alicePhaseDiff l := by rw [bobPhaseDiff, alicePhaseDiff, hi, hi0]
/-- Modulo-$2\pi$ channel-reciprocity agreement: if the forward and reverse phases agree modulo
$2\pi$ on tone $l$ in states $i$ and $i_0$, then Bob and Alice obtain the same differential phase.
-/
theorem TwoAntennaCycle.bobPhaseDiff_eq_alicePhaseDiff_of_modTwoPi_eq {S : ℕ}
    (C : TwoAntennaCycle S) (l : Fin S) (hi : modTwoPi (C.ab_i l) = modTwoPi (C.ba_i l))
    (hi0 : modTwoPi (C.ab_i0 l) = modTwoPi (C.ba_i0 l)) :
    C.bobPhaseDiff l = C.alicePhaseDiff l := by
  rw [bobPhaseDiff, alicePhaseDiff, ← subModTwoPi_modTwoPi_left (C.ab_i l),
    ← subModTwoPi_modTwoPi_right _ (C.ab_i0 l), hi, hi0,
    subModTwoPi_modTwoPi_left, subModTwoPi_modTwoPi_right]

/-- Construction of a two-antenna four-transmission cycle accounting explicitly for:
1. the reciprocal over-the-air propagation channel phases $c_{i_0}(f_l)$ and $c_i(f_l)$ in mirror
   states $i_0$ and $i$; and
2. the non-reciprocal transmit and receive hardware chain phase shifts (`txA`, `rxB` on the
   $\mathsf{a} \to \mathsf{b}$ link, and `txB`, `rxA` on the $\mathsf{b} \to \mathsf{a}$ link). -/
noncomputable def TwoAntennaCycle.ofHardwareChains {S : ℕ}
    (c_i0 c_i txA rxB txB rxA : Fin S → ℝ) : TwoAntennaCycle S where
  ab_i0 l := addModTwoPi (c_i0 l) (addModTwoPi (txA l) (rxB l))
  ab_i l := addModTwoPi (c_i l) (addModTwoPi (txA l) (rxB l))
  ba_i0 l := addModTwoPi (c_i0 l) (addModTwoPi (txB l) (rxA l))
  ba_i l := addModTwoPi (c_i l) (addModTwoPi (txB l) (rxA l))
/-- In the 2nd transmission ($\mathsf{a} \to \mathsf{b}$), subtracting the 1st-transmission
reference phase modulo $2\pi$ completely cancels the phase shifts induced by Alice's transmit chain
(`txA`) and Bob's receive chain (`rxB`), leaving the pure propagation phase difference
$c_i(f_l) \ominus c_{i_0}(f_l)$. -/
@[simp, grind =] theorem TwoAntennaCycle.bobPhaseDiff_ofHardwareChains {S : ℕ}
    (c_i0 c_i txA rxB txB rxA : Fin S → ℝ) (l : Fin S) :
    (TwoAntennaCycle.ofHardwareChains c_i0 c_i txA rxB txB rxA).bobPhaseDiff l =
      subModTwoPi (c_i l) (c_i0 l) := by
  simp [TwoAntennaCycle.bobPhaseDiff, TwoAntennaCycle.ofHardwareChains,
    subModTwoPi_addModTwoPi_addModTwoPi_right]
/-- In the 4th transmission ($\mathsf{b} \to \mathsf{a}$), subtracting the 3rd-transmission
reference phase modulo $2\pi$ completely cancels the phase shifts induced by Bob's transmit chain
(`txB`) and Alice's receive chain (`rxA`), leaving the pure propagation phase difference
$c_i(f_l) \ominus c_{i_0}(f_l)$. -/
@[simp, grind =] theorem TwoAntennaCycle.alicePhaseDiff_ofHardwareChains {S : ℕ}
    (c_i0 c_i txA rxB txB rxA : Fin S → ℝ) (l : Fin S) :
    (TwoAntennaCycle.ofHardwareChains c_i0 c_i txA rxB txB rxA).alicePhaseDiff l =
      subModTwoPi (c_i l) (c_i0 l) := by
  simp [TwoAntennaCycle.alicePhaseDiff, TwoAntennaCycle.ofHardwareChains,
    subModTwoPi_addModTwoPi_addModTwoPi_right]
/-- Full transmit/receive chain offset cancellation theorem: even when the forward hardware phase
offset $\mathrm{tx}_A(f_l) \oplus \mathrm{rx}_B(f_l)$ and the reverse hardware phase offset
$\mathrm{tx}_B(f_l) \oplus \mathrm{rx}_A(f_l)$ differ arbitrarily, Bob's differential phase in the
2nd transmission equals Alice's differential phase in the 4th transmission. -/
theorem TwoAntennaCycle.bobPhaseDiff_eq_alicePhaseDiff_ofHardwareChains {S : ℕ}
    (c_i0 c_i txA rxB txB rxA : Fin S → ℝ) (l : Fin S) :
    (TwoAntennaCycle.ofHardwareChains c_i0 c_i txA rxB txB rxA).bobPhaseDiff l =
      (TwoAntennaCycle.ofHardwareChains c_i0 c_i txA rxB txB rxA).alicePhaseDiff l := by
  rw [bobPhaseDiff_ofHardwareChains, alicePhaseDiff_ofHardwareChains]

/-- A pilot sequence $p : \mathrm{Fin}\,S \to \mathbb{R}$ across $S$ OFDM frequency bands is
bipolar if every tone carries amplitude $+1$ or $-1$. -/
def IsBipolarPilot {S : ℕ} (p : Fin S → ℝ) : Prop := ∀ l : Fin S, p l = 1 ∨ p l = -1
/-- Unfolding lemma for `IsBipolarPilot`. -/
theorem isBipolarPilot_def {S : ℕ} (p : Fin S → ℝ) :
    IsBipolarPilot p ↔ ∀ l : Fin S, p l = 1 ∨ p l = -1 := Iff.rfl
/-- Every tone of a bipolar pilot sequence satisfies $p_l \cdot p_l = 1$. -/
theorem IsBipolarPilot.mul_self_eq_one {S : ℕ} {p : Fin S → ℝ} (hp : IsBipolarPilot p)
    (l : Fin S) : p l * p l = 1 := by rcases hp l with h | h <;> simp [h]
/-- Every tone of a bipolar pilot sequence satisfies $p_l^2 = 1$. -/
theorem IsBipolarPilot.sq_eq_one {S : ℕ} {p : Fin S → ℝ} (hp : IsBipolarPilot p) (l : Fin S) :
    p l ^ 2 = 1 := by rw [sq, hp.mul_self_eq_one]

/-- Coherent pilot de-spreading and frequency-domain averaging across $S$ OFDM sub-bands:
given known pilot signs $p_l \in \{\pm 1\}$ and received sub-band observations $y_l$, the receiver
applies sign changes $p_l y_l$ and averages over the $S$ tones. -/
noncomputable def coherentPilotAverage {S : ℕ} (p y : Fin S → ℝ) : ℝ :=
  (S : ℝ)⁻¹ * ∑ l : Fin S, p l * y l
/-- Unfolding lemma for `coherentPilotAverage`. -/
theorem coherentPilotAverage_def {S : ℕ} (p y : Fin S → ℝ) :
    coherentPilotAverage p y = (S : ℝ)⁻¹ * ∑ l : Fin S, p l * y l := rfl
/-- Noiseless coherent pilot recovery: when $S > 0$ and $p$ is a bipolar $\pm 1$ pilot sequence,
de-spreading and averaging the noiseless sub-band responses $y_l = p_l h$ recovers $h$ exactly. -/
theorem coherentPilotAverage_noiseless {S : ℕ} (hS : 0 < S) {p : Fin S → ℝ}
    (hp : IsBipolarPilot p) (h : ℝ) :
    coherentPilotAverage p (fun l ↦ p l * h) = h := by
  rw [coherentPilotAverage]
  have hterm : ∀ l : Fin S, p l * (p l * h) = h := fun l ↦ by
    rw [← mul_assoc, hp.mul_self_eq_one l, one_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hS.ne'), one_mul]
/-- Signal-plus-noise decomposition of coherent pilot averaging: when $S > 0$ and $p$ is a bipolar
$\pm 1$ pilot sequence, de-spreading and averaging $y_l = p_l h + w_l$ yields the true response $h$
plus the averaged sign-weighted sub-band noise $S^{-1} \sum_{l=1}^S p_l w_l$. -/
theorem coherentPilotAverage_add_noise {S : ℕ} (hS : 0 < S) {p : Fin S → ℝ}
    (hp : IsBipolarPilot p) (h : ℝ) (w : Fin S → ℝ) :
    coherentPilotAverage p (fun l ↦ p l * h + w l) =
      h + (S : ℝ)⁻¹ * ∑ l : Fin S, p l * w l := by
  simp_rw [coherentPilotAverage, mul_add, Finset.sum_add_distrib, mul_add]
  congr 1; exact coherentPilotAverage_noiseless hS hp h

/-- OFDM transmission efficiency $\Delta T / (\Delta t + \Delta T)$ for useful symbol duration
$\Delta T$ and cyclic-prefix duration $\Delta t$. -/
noncomputable def ofdmEfficiency (Δt ΔT : ℝ) : ℝ := ΔT / (Δt + ΔT)
/-- Unfolding lemma for `ofdmEfficiency`. -/
theorem ofdmEfficiency_def (Δt ΔT : ℝ) : ofdmEfficiency Δt ΔT = ΔT / (Δt + ΔT) := rfl
/-- For $\Delta t > 0$ and $\Delta T > 0$, the OFDM efficiency $\Delta T / (\Delta t + \Delta T)$ is
strictly positive. -/
theorem ofdmEfficiency_pos {Δt ΔT : ℝ} (hΔt : 0 < Δt) (hΔT : 0 < ΔT) :
    0 < ofdmEfficiency Δt ΔT := div_pos hΔT (add_pos hΔt hΔT)
/-- For $\Delta t > 0$ and $\Delta T > 0$, the OFDM efficiency $\Delta T / (\Delta t + \Delta T)$ is
strictly less than $1$. -/
theorem ofdmEfficiency_lt_one {Δt ΔT : ℝ} (hΔt : 0 < Δt) (hΔT : 0 < ΔT) :
    ofdmEfficiency Δt ΔT < 1 := by
  rw [ofdmEfficiency, div_lt_one (add_pos hΔt hΔT)]; linarith
/-- For $\Delta t > 0$ and $\Delta T > 0$, the OFDM efficiency lies strictly in $(0, 1)$. -/
theorem ofdmEfficiency_mem_Ioo {Δt ΔT : ℝ} (hΔt : 0 < Δt) (hΔT : 0 < ΔT) :
    ofdmEfficiency Δt ΔT ∈ Set.Ioo 0 1 :=
  ⟨ofdmEfficiency_pos hΔt hΔT, ofdmEfficiency_lt_one hΔt hΔT⟩
/-- For a fixed positive cyclic-prefix duration $\Delta t > 0$, OFDM efficiency is strictly
increasing in the symbol duration $\Delta T > 0$: decreasing $\Delta T$ (by decreasing the number of
sub-bands $S$) decreases efficiency, whereas increasing $\Delta T$ (by increasing $S$) increases
efficiency. -/
theorem ofdmEfficiency_strictMono_right {Δt ΔT₁ ΔT₂ : ℝ} (hΔt : 0 < Δt) (hΔT₁ : 0 < ΔT₁)
    (h : ΔT₁ < ΔT₂) : ofdmEfficiency Δt ΔT₁ < ofdmEfficiency Δt ΔT₂ := by
  have hΔT₂ : 0 < ΔT₂ := hΔT₁.trans h
  rw [ofdmEfficiency, ofdmEfficiency, div_lt_div_iff₀ (add_pos hΔt hΔT₁) (add_pos hΔt hΔT₂)]
  nlinarith
/-- For a fixed positive symbol duration $\Delta T > 0$, increasing the cyclic-prefix overhead
$\Delta t > 0$ strictly decreases OFDM efficiency. -/
theorem ofdmEfficiency_strictAnti_left {Δt₁ Δt₂ ΔT : ℝ} (hΔt₁ : 0 < Δt₁) (hΔT : 0 < ΔT)
    (h : Δt₁ < Δt₂) : ofdmEfficiency Δt₂ ΔT < ofdmEfficiency Δt₁ ΔT := by
  have hΔt₂ : 0 < Δt₂ := hΔt₁.trans h
  rw [ofdmEfficiency, ofdmEfficiency, div_lt_div_iff₀ (add_pos hΔt₂ hΔT) (add_pos hΔt₁ hΔT)]
  nlinarith
/-- Coherence-time tradeoff for the number of OFDM frequency sub-bands $S$: under fixed available
bandwidth $W > 0$ where the symbol duration is $\Delta T = S / W$, the duration of two consecutive
transmissions $2(\Delta t + S / W)$ falls strictly below the channel coherence time
$T_{\mathrm{coh}}$ if and only if $S < W (T_{\mathrm{coh}} / 2 - \Delta t)$. -/
theorem two_transmission_duration_lt_coherence_iff {S : ℕ} {W Δt Tcoh : ℝ} (hW : 0 < W) :
    2 * (Δt + (S : ℝ) / W) < Tcoh ↔ (S : ℝ) < W * (Tcoh / 2 - Δt) := by
  constructor <;> intro h
  · have h1 : (S : ℝ) / W < Tcoh / 2 - Δt := by linarith
    have h2 := (div_lt_iff₀ hW).mp h1; linarith
  · have h1 : (S : ℝ) / W < Tcoh / 2 - Δt := (div_lt_iff₀ hW).mpr (by linarith); linarith

/-! ### 3. Measure-Theoretic Conditional Mutual Information and Independence Vanishing -/

section CondMutualInfo

variable {α β γ δ ε Ω : Type*}
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ] [MeasurableSpace δ] [MeasurableSpace ε] [MeasurableSpace Ω]

/-- The **conditional mutual information** of a finite joint measure $\rho$ on
$\gamma \times (\alpha \times \beta)$ (with first coordinate $Z \in \gamma$ as conditioning
variable and second coordinate $(X, Y) \in \alpha \times \beta$ in a standard Borel product space),
defined as the integral of the mutual information of the conditional disintegration kernel
`ρ.condKernel z` with respect to the conditioning marginal `ρ.fst`:
$$I(\rho) = \int_\gamma I(\rho_{X, Y \mid Z = z})\,d\rho_Z(z).$$ -/
noncomputable def condMutualInfo (ρ : Measure (γ × (α × β))) [IsFiniteMeasure ρ] : ℝ≥0∞ :=
  ∫⁻ z, InformationTheory.mutualInfo (ρ.condKernel z) ∂ρ.fst
/-- Definitional unfolding of `condMutualInfo`. -/
theorem condMutualInfo_def (ρ : Measure (γ × (α × β))) [IsFiniteMeasure ρ] :
    condMutualInfo ρ = ∫⁻ z, InformationTheory.mutualInfo (ρ.condKernel z) ∂ρ.fst := rfl
/-- The **conditional mutual information of random variables** $X : \Omega \to \alpha$ and
$Y : \Omega \to \beta$ given $Z : \Omega \to \gamma$ under a finite measure $P$ on $\Omega$, defined
as `condMutualInfo` of their joint pushforward law `P.map (fun ω ↦ (Z ω, (X ω, Y ω)))`. -/
noncomputable def condMutualInfoRV (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] : ℝ≥0∞ :=
  condMutualInfo (P.map fun ω ↦ (Z ω, (X ω, Y ω)))
/-- Definitional unfolding of `condMutualInfoRV`. -/
theorem condMutualInfoRV_def (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    condMutualInfoRV X Y Z P = condMutualInfo (P.map fun ω ↦ (Z ω, (X ω, Y ω))) := rfl

omit [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β] in
private lemma isProbabilityMeasure_map_of_aemeasurable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → Y} (hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf .univ, Set.preimage_univ, measure_univ]⟩

omit [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β] in
private lemma compProd_const_eq_prod_const (κ : Kernel γ α) [IsSFiniteKernel κ]
    (μ : Measure β) [SFinite μ] :
    κ ⊗ₖ Kernel.const (γ × α) μ = κ ×ₖ Kernel.const γ μ := by
  ext z s hs; rw [Kernel.compProd_apply hs, Kernel.prod_apply' _ _ _ hs]; rfl

omit [StandardBorelSpace β] [Nonempty β] in
/-- If the pair $(Z, X)$ is independent of $Y$ under a probability measure $P$, then the joint law
$\rho = P_{\#}(Z, (X, Y))$ disintegrates as the composition-product of $\rho_{Z, X}.\mathrm{fst}$
with the product kernel $\rho_{Z, X}.\mathrm{condKernel} \times_k \mathrm{const}(\gamma, P_{\#}Y)$,
where $\rho_{Z, X} = P_{\#}(Z, X)$. -/
theorem map_triple_eq_compProd_of_indepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hind : IndepFun (fun ω ↦ (Z ω, X ω)) Y P) :
    P.map (fun ω ↦ (Z ω, (X ω, Y ω))) =
      (P.map fun ω ↦ (Z ω, X ω)).fst ⊗ₘ
        ((P.map fun ω ↦ (Z ω, X ω)).condKernel ×ₖ Kernel.const γ (P.map Y)) := by
  let ρZX : Measure (γ × α) := P.map fun ω ↦ (Z ω, X ω)
  let μY : Measure β := P.map Y
  have hρZX_prob : IsProbabilityMeasure ρZX :=
    isProbabilityMeasure_map_of_aemeasurable (hZ.prodMk hX)
  have hμY_prob : IsProbabilityMeasure μY := isProbabilityMeasure_map_of_aemeasurable hY
  have hmap_assoc : P.map (fun ω ↦ (Z ω, (X ω, Y ω))) =
      (P.map fun ω ↦ ((Z ω, X ω), Y ω)).map MeasurableEquiv.prodAssoc := by
    rw [AEMeasurable.map_map_of_aemeasurable (MeasurableEquiv.prodAssoc.measurable).aemeasurable
      ((hZ.prodMk hX).prodMk hY)]; rfl
  have hprod : P.map (fun ω ↦ ((Z ω, X ω), Y ω)) = ρZX.prod μY :=
    (indepFun_iff_map_prod_eq_prod_map_map (hZ.prodMk hX) hY).mp hind
  have hdis_ZX : ρZX.fst ⊗ₘ ρZX.condKernel = ρZX := ρZX.disintegrate ρZX.condKernel
  calc P.map (fun ω ↦ (Z ω, (X ω, Y ω)))
      = (ρZX.prod μY).map MeasurableEquiv.prodAssoc := by rw [hmap_assoc, hprod]
    _ = (ρZX ⊗ₘ Kernel.const (γ × α) μY).map MeasurableEquiv.prodAssoc := by
        rw [Measure.compProd_const]
    _ = ((ρZX.fst ⊗ₘ ρZX.condKernel) ⊗ₘ Kernel.const (γ × α) μY).map
          MeasurableEquiv.prodAssoc := by rw [hdis_ZX]
    _ = ρZX.fst ⊗ₘ (ρZX.condKernel ⊗ₖ Kernel.const (γ × α) μY) := Measure.compProd_assoc'
    _ = ρZX.fst ⊗ₘ (ρZX.condKernel ×ₖ Kernel.const γ μY) := by rw [compProd_const_eq_prod_const]

/-- Measure-theoretic conditional distribution factorization under independence of $(Z, X)$ and $Y$:
for $\rho.\mathrm{fst}$-almost every $z$, the conditional law of $(X, Y)$ given $Z = z$ factors as
the product of the conditional law of $X$ given $Z = z$ and the marginal law $P_{\#}Y$:
$$P_{X, Y \mid Z = z} = P_{X \mid Z = z} \otimes P_Y.$$ -/
theorem ae_condKernel_eq_prod_of_indepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hind : IndepFun (fun ω ↦ (Z ω, X ω)) Y P) :
    ∀ᵐ z ∂(P.map fun ω ↦ (Z ω, (X ω, Y ω))).fst,
      (P.map fun ω ↦ (Z ω, (X ω, Y ω))).condKernel z =
        ((P.map fun ω ↦ (Z ω, X ω)).condKernel z).prod (P.map Y) := by
  let ρ : Measure (γ × (α × β)) := P.map fun ω ↦ (Z ω, (X ω, Y ω))
  let ρZX : Measure (γ × α) := P.map fun ω ↦ (Z ω, X ω)
  let μY : Measure β := P.map Y
  have hρZX_prob : IsProbabilityMeasure ρZX :=
    isProbabilityMeasure_map_of_aemeasurable (hZ.prodMk hX)
  have hμY_prob : IsProbabilityMeasure μY := isProbabilityMeasure_map_of_aemeasurable hY
  have hdis : ρ = ρZX.fst ⊗ₘ (ρZX.condKernel ×ₖ Kernel.const γ μY) :=
    map_triple_eq_compProd_of_indepFun hX hY hZ hind
  have hfst : ρ.fst = ρZX.fst := by
    calc ρ.fst = (ρZX.fst ⊗ₘ (ρZX.condKernel ×ₖ Kernel.const γ μY)).fst :=
          congrArg Measure.fst hdis
      _ = ρZX.fst := Measure.fst_compProd _ _
  have hdis' : ρ = ρ.fst ⊗ₘ (ρZX.condKernel ×ₖ Kernel.const γ μY) := by rw [hfst]; exact hdis
  have hcond := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
    (ρZX.condKernel ×ₖ Kernel.const γ μY) hdis'
  filter_upwards [hcond] with z hz; rw [← hz, Kernel.prod_apply, Kernel.const_apply]

/-- Full conditional distribution factorization when $Z \perp X$ and $(Z, X) \perp Y$:
for $\rho.\mathrm{fst}$-almost every $z$, the conditional law of $(X, Y)$ given $Z = z$ equals the
product of the unconditional marginal laws $P_{\#}X \otimes P_{\#}Y$:
$$P_{X, Y \mid Z = z} = P_X \otimes P_Y.$$ -/
theorem ae_condKernel_eq_prod_map_of_indepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hZX : IndepFun Z X P) (hind : IndepFun (fun ω ↦ (Z ω, X ω)) Y P) :
    ∀ᵐ z ∂(P.map fun ω ↦ (Z ω, (X ω, Y ω))).fst,
      (P.map fun ω ↦ (Z ω, (X ω, Y ω))).condKernel z = (P.map X).prod (P.map Y) := by
  let ρ : Measure (γ × (α × β)) := P.map fun ω ↦ (Z ω, (X ω, Y ω))
  let ρZX : Measure (γ × α) := P.map fun ω ↦ (Z ω, X ω)
  have hX_prob : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_of_aemeasurable hX
  have hZ_prob : IsProbabilityMeasure (P.map Z) := isProbabilityMeasure_map_of_aemeasurable hZ
  have hY_prob : IsProbabilityMeasure (P.map Y) := isProbabilityMeasure_map_of_aemeasurable hY
  have hρZX_eq : ρZX = (P.map Z) ⊗ₘ Kernel.const γ (P.map X) := by
    rw [Measure.compProd_const]; exact (indepFun_iff_map_prod_eq_prod_map_map hZ hX).mp hZX
  have hfst_ZX : ρZX.fst = P.map Z := by
    calc ρZX.fst = ((P.map Z) ⊗ₘ Kernel.const γ (P.map X)).fst := congrArg Measure.fst hρZX_eq
      _ = P.map Z := Measure.fst_compProd _ _
  have hfst : ρ.fst = P.map Z := by
    have hdis : ρ = ρZX.fst ⊗ₘ (ρZX.condKernel ×ₖ Kernel.const γ (P.map Y)) :=
      map_triple_eq_compProd_of_indepFun hX hY hZ hind
    calc ρ.fst = (ρZX.fst ⊗ₘ (ρZX.condKernel ×ₖ Kernel.const γ (P.map Y))).fst :=
          congrArg Measure.fst hdis
      _ = ρZX.fst := Measure.fst_compProd _ _
      _ = P.map Z := hfst_ZX
  have hρZX_eq' : ρZX = ρZX.fst ⊗ₘ Kernel.const γ (P.map X) := by rw [hfst_ZX]; exact hρZX_eq
  have hcond_ZX := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
    (Kernel.const γ (P.map X)) hρZX_eq'
  rw [hfst_ZX] at hcond_ZX
  have hcond1 := ae_condKernel_eq_prod_of_indepFun hX hY hZ hind
  rw [hfst] at hcond1 ⊢
  filter_upwards [hcond1, hcond_ZX] with z hz1 hz2; rw [hz1, ← hz2, Kernel.const_apply]

/-- If the pair $(Z, X)$ is independent of $Y$ under a probability measure $P$, then the conditional
mutual information $I(X; Y \mid Z)$ vanishes: `condMutualInfoRV X Y Z P = 0`. -/
theorem condMutualInfoRV_eq_zero_of_indepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hind : IndepFun (fun ω ↦ (Z ω, X ω)) Y P) :
    condMutualInfoRV X Y Z P = 0 := by
  let ρ : Measure (γ × (α × β)) := P.map fun ω ↦ (Z ω, (X ω, Y ω))
  let ρZX : Measure (γ × α) := P.map fun ω ↦ (Z ω, X ω)
  have hρZX_prob : IsProbabilityMeasure ρZX :=
    isProbabilityMeasure_map_of_aemeasurable (hZ.prodMk hX)
  have hY_prob : IsProbabilityMeasure (P.map Y) := isProbabilityMeasure_map_of_aemeasurable hY
  rw [condMutualInfoRV_def, condMutualInfo_def]
  have hae : ∀ᵐ z ∂ρ.fst, InformationTheory.mutualInfo (ρ.condKernel z) = 0 := by
    filter_upwards [ae_condKernel_eq_prod_of_indepFun hX hY hZ hind] with z hz
    have hprob_cond : IsProbabilityMeasure (ρZX.condKernel z) :=
      IsMarkovKernel.isProbabilityMeasure z
    rw [hz, InformationTheory.mutualInfo_prod]
  rw [lintegral_congr_ae hae, lintegral_zero]
/-- Three-variable conditional mutual information vanishing when $X \perp Z$ and $(Z, X) \perp Y$.
-/
theorem condMutualInfoRV_eq_zero_of_indepFun_pair {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (_hXZ : IndepFun X Z P) (hind : IndepFun (fun ω ↦ (Z ω, X ω)) Y P) :
    condMutualInfoRV X Y Z P = 0 :=
  condMutualInfoRV_eq_zero_of_indepFun hX hY hZ hind
/-- Projection principle for conditional mutual information vanishing: if a random variable
$W : \Omega \to \delta$ is independent of $V : \Omega \to \varepsilon$, then for any measurable
projections $f : \delta \to \alpha$, $g : \delta \to \gamma$ of $W$ and any measurable function
$h : \varepsilon \to \beta$ of $V$, the conditional mutual information
$I(f(W); h(V) \mid g(W))$ vanishes. -/
theorem condMutualInfoRV_comp_eq_zero_of_indepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → δ} {V : Ω → ε}
    (hW : AEMeasurable W P) (hV : AEMeasurable V P)
    (f : δ → α) (g : δ → γ) (h : ε → β)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hind : IndepFun W V P) :
    condMutualInfoRV (fun ω ↦ f (W ω)) (fun ω ↦ h (V ω)) (fun ω ↦ g (W ω)) P = 0 := by
  have hind_comp : IndepFun (fun ω ↦ (g (W ω), f (W ω))) (fun ω ↦ h (V ω)) P :=
    hind.comp (hg.prodMk hf) hh
  exact condMutualInfoRV_eq_zero_of_indepFun (hf.comp_aemeasurable hW)
    (hh.comp_aemeasurable hV) (hg.comp_aemeasurable hW) hind_comp

end CondMutualInfo

/-! ### 4. Two-Antenna Secrecy Model and Full-Cycle Eavesdropper Secrecy -/

/-- Probabilistic model of a two-antenna key-sharing cycle in the presence of an eavesdropper Eve
equipped with $n$ receive antennas:
- `ab_i0`, `ab_i : Ω → ℝ`: frequency-averaged phases on the Alice–Bob link in mirror states $i_0$
  and $i$;
- `ae_i0`, `ae_i : Ω → (Fin n → ℝ)`: Eve's $n$-antenna phase observation vectors
  $[\mathbf{ae}^{i_0}]$ and $[\mathbf{ae}^i]$ from Alice's antenna in mirror states $i_0$ and $i$;
- `be : Ω → (Fin n → ℝ)`: Eve's $n$-antenna phase observation vector $[\mathbf{be}]$ from Bob's
  antenna (independent of Alice's mirror state since the mirror structure is on Alice's side);
- `indep_ae_i_ae_i0`: switching Alice's RF mirrors from $i_0$ to $i$ produces independent
  Alice-to-Eve phase observations ($[\mathbf{ae}^i] \perp [\mathbf{ae}^{i_0}]$);
- `indep_ae_i_be`: Alice-to-Eve phases in state $i$ are independent of Bob-to-Eve phases
  ($[\mathbf{ae}^i] \perp [\mathbf{be}]$);
- `indep_eve_ab`: spatial separation of Eve and Bob ensures that Eve's joint observation triple
  $([\mathbf{ae}^i], [\mathbf{ae}^{i_0}], [\mathbf{be}])$ is statistically independent of the
  legitimate Alice–Bob link phase pair $(\mathsf{ab}^i, \mathsf{ab}^{i_0})$. -/
structure TwoAntennaSecrecyModel (Ω : Type*) [MeasurableSpace Ω] (n : ℕ) (P : Measure Ω) where
  /-- Alice–Bob averaged phase $\mathsf{ab}^{i_0}$ in reference mirror state $i_0$. -/
  ab_i0 : Ω → ℝ
  /-- Alice–Bob averaged phase $\mathsf{ab}^i$ in switched mirror state $i$. -/
  ab_i : Ω → ℝ
  /-- Eve's $n$-antenna phase vector $[\mathbf{ae}^{i_0}]$ from Alice in reference state $i_0$. -/
  ae_i0 : Ω → Fin n → ℝ
  /-- Eve's $n$-antenna phase vector $[\mathbf{ae}^i]$ from Alice in switched state $i$. -/
  ae_i : Ω → Fin n → ℝ
  /-- Eve's $n$-antenna phase vector $[\mathbf{be}]$ from Bob. -/
  be : Ω → Fin n → ℝ
  /-- Measurability of `ab_i0`. -/
  measurable_ab_i0 : Measurable ab_i0
  /-- Measurability of `ab_i`. -/
  measurable_ab_i : Measurable ab_i
  /-- Measurability of `ae_i0`. -/
  measurable_ae_i0 : Measurable ae_i0
  /-- Measurability of `ae_i`. -/
  measurable_ae_i : Measurable ae_i
  /-- Measurability of `be`. -/
  measurable_be : Measurable be
  /-- Switching Alice's RF mirrors from $i_0$ to $i$ renders $[\mathbf{ae}^i]$ independent of
  $[\mathbf{ae}^{i_0}]$. -/
  indep_ae_i_ae_i0 : IndepFun ae_i ae_i0 P
  /-- Alice-to-Eve observations $[\mathbf{ae}^i]$ are independent of Bob-to-Eve observations
  $[\mathbf{be}]$. -/
  indep_ae_i_be : IndepFun ae_i be P
  /-- Spatial separation of Eve and Bob: Eve's full observation triple is independent of the
  Alice–Bob phase pair $(\mathsf{ab}^i, \mathsf{ab}^{i_0})$. -/
  indep_eve_ab :
    IndepFun (fun ω ↦ (ae_i ω, ae_i0 ω, be ω)) (fun ω ↦ (ab_i ω, ab_i0 ω)) P

namespace TwoAntennaSecrecyModel

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}

/-- The common shared key phase $\mathsf{ab}^i \ominus \mathsf{ab}^{i_0} \in [0, 2\pi)$ established
by Alice and Bob over one cycle of the two-antenna protocol. -/
noncomputable def sharedPhase (M : TwoAntennaSecrecyModel Ω n P) (ω : Ω) : ℝ :=
  subModTwoPi (M.ab_i ω) (M.ab_i0 ω)
/-- Unfolding lemma for `TwoAntennaSecrecyModel.sharedPhase`. -/
theorem sharedPhase_def (M : TwoAntennaSecrecyModel Ω n P) (ω : Ω) :
    M.sharedPhase ω = subModTwoPi (M.ab_i ω) (M.ab_i0 ω) := rfl
/-- The reversed differential phase $\mathsf{ab}^{i_0} \ominus \mathsf{ab}^i \in [0, 2\pi)$, equal
to $\ominus(\mathsf{ab}^i \ominus \mathsf{ab}^{i_0})$. -/
noncomputable def revSharedPhase (M : TwoAntennaSecrecyModel Ω n P) (ω : Ω) : ℝ :=
  subModTwoPi (M.ab_i0 ω) (M.ab_i ω)
/-- Unfolding lemma for `TwoAntennaSecrecyModel.revSharedPhase`. -/
theorem revSharedPhase_def (M : TwoAntennaSecrecyModel Ω n P) (ω : Ω) :
    M.revSharedPhase ω = subModTwoPi (M.ab_i0 ω) (M.ab_i ω) := rfl
/-- `revSharedPhase` is the modulo-$2\pi$ negation of `sharedPhase`. -/
theorem revSharedPhase_eq_negModTwoPi_sharedPhase (M : TwoAntennaSecrecyModel Ω n P) (ω : Ω) :
    M.revSharedPhase ω = negModTwoPi (M.sharedPhase ω) :=
  (negModTwoPi_subModTwoPi (M.ab_i ω) (M.ab_i0 ω)).symm
/-- Eve's complete observation triple $([\mathbf{ae}^i], [\mathbf{ae}^{i_0}], [\mathbf{be}])$ across
all four transmissions of a key-sharing cycle. -/
def eveAll (M : TwoAntennaSecrecyModel Ω n P) (ω : Ω) :
    (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) := (M.ae_i ω, M.ae_i0 ω, M.be ω)

/-- `M.sharedPhase` is Borel measurable. -/
@[fun_prop] theorem measurable_sharedPhase (M : TwoAntennaSecrecyModel Ω n P) :
    Measurable M.sharedPhase := measurable_comp_subModTwoPi M.measurable_ab_i M.measurable_ab_i0
/-- `M.revSharedPhase` is Borel measurable. -/
@[fun_prop] theorem measurable_revSharedPhase (M : TwoAntennaSecrecyModel Ω n P) :
    Measurable M.revSharedPhase := measurable_comp_subModTwoPi M.measurable_ab_i0 M.measurable_ab_i
/-- `M.eveAll` is Borel measurable. -/
@[fun_prop] theorem measurable_eveAll (M : TwoAntennaSecrecyModel Ω n P) :
    Measurable M.eveAll := M.measurable_ae_i.prodMk (M.measurable_ae_i0.prodMk M.measurable_be)
/-- For each Eve antenna $k$, `ω ↦ M.ae_i ω k` is measurable. -/
@[fun_prop] theorem measurable_ae_i_apply (M : TwoAntennaSecrecyModel Ω n P) (k : Fin n) :
    Measurable (fun ω ↦ M.ae_i ω k) := (measurable_pi_apply k).comp M.measurable_ae_i
/-- For each Eve antenna $k$, `ω ↦ M.ae_i0 ω k` is measurable. -/
@[fun_prop] theorem measurable_ae_i0_apply (M : TwoAntennaSecrecyModel Ω n P) (k : Fin n) :
    Measurable (fun ω ↦ M.ae_i0 ω k) := (measurable_pi_apply k).comp M.measurable_ae_i0
/-- For each Eve antenna $k$, `ω ↦ M.be ω k` is measurable. -/
@[fun_prop] theorem measurable_be_apply (M : TwoAntennaSecrecyModel Ω n P) (k : Fin n) :
    Measurable (fun ω ↦ M.be ω k) := (measurable_pi_apply k).comp M.measurable_be

/-- Eve's complete observation triple `M.eveAll` is statistically independent of the shared key
phase $\mathsf{ab}^i \ominus \mathsf{ab}^{i_0}$. -/
theorem indep_eve_sharedPhase (M : TwoAntennaSecrecyModel Ω n P) :
    IndepFun M.eveAll M.sharedPhase P :=
  M.indep_eve_ab.comp measurable_id measurable_subModTwoPi
/-- Eve's complete observation triple `M.eveAll` is statistically independent of the reversed
differential phase $\mathsf{ab}^{i_0} \ominus \mathsf{ab}^i$. -/
theorem indep_eve_revSharedPhase (M : TwoAntennaSecrecyModel Ω n P) :
    IndepFun M.eveAll M.revSharedPhase P :=
  M.indep_eve_ab.comp measurable_id (measurable_comp_subModTwoPi measurable_snd measurable_fst)
/-- For any Eve antenna $k$, the Alice-to-Eve phase in mirror state $i$ is independent of the
Alice-to-Eve phase in reference mirror state $i_0$: $\mathsf{ae}_k^i \perp \mathsf{ae}_k^{i_0}$. -/
theorem indep_ae_k_i_ae_k_i0 (M : TwoAntennaSecrecyModel Ω n P) (k : Fin n) :
    IndepFun (fun ω ↦ M.ae_i ω k) (fun ω ↦ M.ae_i0 ω k) P :=
  M.indep_ae_i_ae_i0.comp (measurable_pi_apply k) (measurable_pi_apply k)
/-- Cross-antenna independence between Alice-to-Eve phases in states $i$ and $i_0$:
$\mathsf{ae}_k^i \perp \mathsf{ae}_l^{i_0}$ for all $k, l \in \mathrm{Fin}\,n$. -/
theorem indep_ae_k_i_ae_l_i0 (M : TwoAntennaSecrecyModel Ω n P) (k l : Fin n) :
    IndepFun (fun ω ↦ M.ae_i ω k) (fun ω ↦ M.ae_i0 ω l) P :=
  M.indep_ae_i_ae_i0.comp (measurable_pi_apply k) (measurable_pi_apply l)
/-- For any Eve antenna $k$, $\mathsf{ae}_k^i$ is independent of the reversed differential phase
$\mathsf{ab}^{i_0} \ominus \mathsf{ab}^i$:
$\mathsf{ae}_k^i \perp (\mathsf{ab}^{i_0} \ominus \mathsf{ab}^i)$. -/
theorem indep_ae_k_i_revSharedPhase (M : TwoAntennaSecrecyModel Ω n P) (k : Fin n) :
    IndepFun (fun ω ↦ M.ae_i ω k) M.revSharedPhase P :=
  M.indep_eve_revSharedPhase.comp ((measurable_pi_apply k).comp measurable_fst) measurable_id
/-- For any Eve antenna $k$, $\mathsf{ae}_k^i$ is independent of the shared phase
$\mathsf{ab}^i \ominus \mathsf{ab}^{i_0}$:
$\mathsf{ae}_k^i \perp (\mathsf{ab}^i \ominus \mathsf{ab}^{i_0})$. -/
theorem indep_ae_k_i_sharedPhase (M : TwoAntennaSecrecyModel Ω n P) (k : Fin n) :
    IndepFun (fun ω ↦ M.ae_i ω k) M.sharedPhase P :=
  M.indep_eve_sharedPhase.comp ((measurable_pi_apply k).comp measurable_fst) measurable_id
/-- For any Eve antenna $k$, $\mathsf{ae}_k^{i_0}$ is independent of the reversed differential phase
$\mathsf{ab}^{i_0} \ominus \mathsf{ab}^i$:
$\mathsf{ae}_k^{i_0} \perp (\mathsf{ab}^{i_0} \ominus \mathsf{ab}^i)$. -/
theorem indep_ae_k_i0_revSharedPhase (M : TwoAntennaSecrecyModel Ω n P) (k : Fin n) :
    IndepFun (fun ω ↦ M.ae_i0 ω k) M.revSharedPhase P :=
  M.indep_eve_revSharedPhase.comp
    ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)) measurable_id
/-- For any Eve antenna $k$, $\mathsf{ae}_k^{i_0}$ is independent of the shared phase
$\mathsf{ab}^i \ominus \mathsf{ab}^{i_0}$:
$\mathsf{ae}_k^{i_0} \perp (\mathsf{ab}^i \ominus \mathsf{ab}^{i_0})$. -/
theorem indep_ae_k_i0_sharedPhase (M : TwoAntennaSecrecyModel Ω n P) (k : Fin n) :
    IndepFun (fun ω ↦ M.ae_i0 ω k) M.sharedPhase P :=
  M.indep_eve_sharedPhase.comp
    ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)) measurable_id
/-- For any Eve antenna $k$, the Alice-to-Eve phase $\mathsf{ae}_k^i$ is independent of the
Bob-to-Eve phase $\mathsf{be}_k$: $\mathsf{ae}_k^i \perp \mathsf{be}_k$. -/
theorem indep_ae_k_i_be_k (M : TwoAntennaSecrecyModel Ω n P) (k : Fin n) :
    IndepFun (fun ω ↦ M.ae_i ω k) (fun ω ↦ M.be ω k) P :=
  M.indep_ae_i_be.comp (measurable_pi_apply k) (measurable_pi_apply k)

/-- Almost-everywhere conditional distribution factorization for antenna $k$ (with
$\mathsf{ab}^{i_0} \ominus \mathsf{ab}^i$): for almost every observed value of
$\mathsf{ae}_k^{i_0}$, the conditional joint distribution of
$(\mathsf{ae}_k^i, \mathsf{ab}^{i_0} \ominus \mathsf{ab}^i)$ given $\mathsf{ae}_k^{i_0}$ equals the
product of the unconditional marginals
$P_{\#}(\mathsf{ae}_k^i) \otimes P_{\#}(\mathsf{ab}^{i_0} \ominus \mathsf{ab}^i)$. -/
theorem ae_condKernel_ae_k_revSharedPhase [IsProbabilityMeasure P]
    (M : TwoAntennaSecrecyModel Ω n P) (k : Fin n) :
    ∀ᵐ z ∂(P.map fun ω ↦ (M.ae_i0 ω k, (M.ae_i ω k, M.revSharedPhase ω))).fst,
      (P.map fun ω ↦ (M.ae_i0 ω k, (M.ae_i ω k, M.revSharedPhase ω))).condKernel z =
        (P.map fun ω ↦ M.ae_i ω k).prod (P.map M.revSharedPhase) := by
  have hind_pair : IndepFun (fun ω ↦ (M.ae_i0 ω k, M.ae_i ω k)) M.revSharedPhase P :=
    M.indep_eve_revSharedPhase.comp
      (((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_pi_apply k).comp measurable_fst)) measurable_id
  exact ae_condKernel_eq_prod_map_of_indepFun (M.measurable_ae_i_apply k).aemeasurable
    M.measurable_revSharedPhase.aemeasurable (M.measurable_ae_i0_apply k).aemeasurable
    (M.indep_ae_k_i_ae_k_i0 k).symm hind_pair
/-- Almost-everywhere conditional distribution factorization for antenna $k$ (with
$\mathsf{ab}^i \ominus \mathsf{ab}^{i_0}$): for almost every observed value of
$\mathsf{ae}_k^{i_0}$, the conditional joint distribution of
$(\mathsf{ae}_k^i, \mathsf{ab}^i \ominus \mathsf{ab}^{i_0})$ given $\mathsf{ae}_k^{i_0}$ equals the
product of the unconditional marginals
$P_{\#}(\mathsf{ae}_k^i) \otimes P_{\#}(\mathsf{ab}^i \ominus \mathsf{ab}^{i_0})$. -/
theorem ae_condKernel_ae_k_sharedPhase [IsProbabilityMeasure P]
    (M : TwoAntennaSecrecyModel Ω n P) (k : Fin n) :
    ∀ᵐ z ∂(P.map fun ω ↦ (M.ae_i0 ω k, (M.ae_i ω k, M.sharedPhase ω))).fst,
      (P.map fun ω ↦ (M.ae_i0 ω k, (M.ae_i ω k, M.sharedPhase ω))).condKernel z =
        (P.map fun ω ↦ M.ae_i ω k).prod (P.map M.sharedPhase) := by
  have hind_pair : IndepFun (fun ω ↦ (M.ae_i0 ω k, M.ae_i ω k)) M.sharedPhase P :=
    M.indep_eve_sharedPhase.comp
      (((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_pi_apply k).comp measurable_fst)) measurable_id
  exact ae_condKernel_eq_prod_map_of_indepFun (M.measurable_ae_i_apply k).aemeasurable
    M.measurable_sharedPhase.aemeasurable (M.measurable_ae_i0_apply k).aemeasurable
    (M.indep_ae_k_i_ae_k_i0 k).symm hind_pair

/-- Single-antenna Alice-to-Eve conditional mutual information vanishing for the shared phase
$\mathsf{ab}^i \ominus \mathsf{ab}^{i_0}$:
$I\left(\mathsf{ae}_k^i; (\mathsf{ab}^i \ominus \mathsf{ab}^{i_0}) \mid \mathsf{ae}_k^{i_0}\right)
  = 0$. -/
theorem lemma1_condMutualInfo_sharedPhase [IsProbabilityMeasure P]
    (M : TwoAntennaSecrecyModel Ω n P) (k : Fin n) :
    condMutualInfoRV (fun ω ↦ M.ae_i ω k) M.sharedPhase (fun ω ↦ M.ae_i0 ω k) P = 0 :=
  condMutualInfoRV_comp_eq_zero_of_indepFun
    M.measurable_eveAll.aemeasurable M.measurable_sharedPhase.aemeasurable
    (fun e ↦ e.1 k) (fun e ↦ e.2.1 k) id ((measurable_pi_apply k).comp measurable_fst)
    ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
    measurable_id M.indep_eve_sharedPhase
/-- Single-antenna Alice-to-Eve conditional mutual information vanishing for the reversed
differential phase $\mathsf{ab}^{i_0} \ominus \mathsf{ab}^i$:
$I\left(\mathsf{ae}_k^i; (\mathsf{ab}^{i_0} \ominus \mathsf{ab}^i) \mid \mathsf{ae}_k^{i_0}\right)
  = 0$. -/
theorem lemma1_condMutualInfo_revSharedPhase [IsProbabilityMeasure P]
    (M : TwoAntennaSecrecyModel Ω n P) (k : Fin n) :
    condMutualInfoRV (fun ω ↦ M.ae_i ω k) M.revSharedPhase (fun ω ↦ M.ae_i0 ω k) P = 0 :=
  condMutualInfoRV_comp_eq_zero_of_indepFun
    M.measurable_eveAll.aemeasurable M.measurable_revSharedPhase.aemeasurable
    (fun e ↦ e.1 k) (fun e ↦ e.2.1 k) id ((measurable_pi_apply k).comp measurable_fst)
    ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
    measurable_id M.indep_eve_revSharedPhase
/-- Cross-antenna Alice-to-Eve conditional mutual information vanishing (for arbitrary Eve antennas
$k, l \in \mathrm{Fin}\,n$):
$I\left(\mathsf{ae}_k^i; (\mathsf{ab}^{i_0} \ominus \mathsf{ab}^i) \mid \mathsf{ae}_l^{i_0}\right)
  = 0$. -/
theorem condMutualInfo_ae_cross_antenna [IsProbabilityMeasure P]
    (M : TwoAntennaSecrecyModel Ω n P) (k l : Fin n) :
    condMutualInfoRV (fun ω ↦ M.ae_i ω k) M.revSharedPhase (fun ω ↦ M.ae_i0 ω l) P = 0 :=
  condMutualInfoRV_comp_eq_zero_of_indepFun
    M.measurable_eveAll.aemeasurable M.measurable_revSharedPhase.aemeasurable
    (fun e ↦ e.1 k) (fun e ↦ e.2.1 l) id ((measurable_pi_apply k).comp measurable_fst)
    ((measurable_pi_apply l).comp (measurable_fst.comp measurable_snd))
    measurable_id M.indep_eve_revSharedPhase
/-- Cross-antenna Alice-to-Eve conditional mutual information vanishing for the shared phase
$\mathsf{ab}^i \ominus \mathsf{ab}^{i_0}$:
$I\left(\mathsf{ae}_k^i; (\mathsf{ab}^i \ominus \mathsf{ab}^{i_0}) \mid \mathsf{ae}_l^{i_0}\right)
  = 0$. -/
theorem condMutualInfo_ae_cross_antenna_sharedPhase [IsProbabilityMeasure P]
    (M : TwoAntennaSecrecyModel Ω n P) (k l : Fin n) :
    condMutualInfoRV (fun ω ↦ M.ae_i ω k) M.sharedPhase (fun ω ↦ M.ae_i0 ω l) P = 0 :=
  condMutualInfoRV_comp_eq_zero_of_indepFun
    M.measurable_eveAll.aemeasurable M.measurable_sharedPhase.aemeasurable
    (fun e ↦ e.1 k) (fun e ↦ e.2.1 l) id ((measurable_pi_apply k).comp measurable_fst)
    ((measurable_pi_apply l).comp (measurable_fst.comp measurable_snd))
    measurable_id M.indep_eve_sharedPhase
/-- Full $n$-antenna vector Alice-to-Eve conditional mutual information vanishing:
$I\left([\mathbf{ae}^i]; (\mathsf{ab}^{i_0} \ominus \mathsf{ab}^i) \mid [\mathbf{ae}^{i_0}]\right)
  = 0$. -/
theorem condMutualInfo_ae_tuple [IsProbabilityMeasure P]
    (M : TwoAntennaSecrecyModel Ω n P) :
    condMutualInfoRV M.ae_i M.revSharedPhase M.ae_i0 P = 0 :=
  condMutualInfoRV_comp_eq_zero_of_indepFun
    M.measurable_eveAll.aemeasurable M.measurable_revSharedPhase.aemeasurable
    (fun e ↦ e.1) (fun e ↦ e.2.1) id measurable_fst (measurable_fst.comp measurable_snd)
    measurable_id M.indep_eve_revSharedPhase
/-- Full $n$-antenna vector Alice-to-Eve conditional mutual information vanishing for
$\mathsf{ab}^i \ominus \mathsf{ab}^{i_0}$:
$I\left([\mathbf{ae}^i]; (\mathsf{ab}^i \ominus \mathsf{ab}^{i_0}) \mid [\mathbf{ae}^{i_0}]\right)
  = 0$. -/
theorem condMutualInfo_ae_tuple_sharedPhase [IsProbabilityMeasure P]
    (M : TwoAntennaSecrecyModel Ω n P) :
    condMutualInfoRV M.ae_i M.sharedPhase M.ae_i0 P = 0 :=
  condMutualInfoRV_comp_eq_zero_of_indepFun
    M.measurable_eveAll.aemeasurable M.measurable_sharedPhase.aemeasurable
    (fun e ↦ e.1) (fun e ↦ e.2.1) id measurable_fst (measurable_fst.comp measurable_snd)
    measurable_id M.indep_eve_sharedPhase
/-- Single-antenna Bob-to-Eve conditional mutual information vanishing:
$I\left(\mathsf{be}_k; (\mathsf{ab}^i \ominus \mathsf{ab}^{i_0}) \mid \mathsf{be}_k\right) = 0$. -/
theorem condMutualInfo_be_single [IsProbabilityMeasure P]
    (M : TwoAntennaSecrecyModel Ω n P) (k : Fin n) :
    condMutualInfoRV (fun ω ↦ M.be ω k) M.sharedPhase (fun ω ↦ M.be ω k) P = 0 :=
  condMutualInfoRV_comp_eq_zero_of_indepFun
    M.measurable_eveAll.aemeasurable M.measurable_sharedPhase.aemeasurable
    (fun e ↦ e.2.2 k) (fun e ↦ e.2.2 k) id
    ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
    ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
    measurable_id M.indep_eve_sharedPhase
/-- Single-antenna Bob-to-Eve conditional mutual information vanishing for
$\mathsf{ab}^{i_0} \ominus \mathsf{ab}^i$:
$I\left(\mathsf{be}_k; (\mathsf{ab}^{i_0} \ominus \mathsf{ab}^i) \mid \mathsf{be}_k\right) = 0$. -/
theorem condMutualInfo_be_single_revSharedPhase [IsProbabilityMeasure P]
    (M : TwoAntennaSecrecyModel Ω n P) (k : Fin n) :
    condMutualInfoRV (fun ω ↦ M.be ω k) M.revSharedPhase (fun ω ↦ M.be ω k) P = 0 :=
  condMutualInfoRV_comp_eq_zero_of_indepFun
    M.measurable_eveAll.aemeasurable M.measurable_revSharedPhase.aemeasurable
    (fun e ↦ e.2.2 k) (fun e ↦ e.2.2 k) id
    ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
    ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
    measurable_id M.indep_eve_revSharedPhase
/-- Full $n$-antenna vector Bob-to-Eve conditional mutual information vanishing:
$I\left([\mathbf{be}]; (\mathsf{ab}^{i_0} \ominus \mathsf{ab}^i) \mid [\mathbf{be}]\right) = 0$. -/
theorem condMutualInfo_be_tuple [IsProbabilityMeasure P]
    (M : TwoAntennaSecrecyModel Ω n P) :
    condMutualInfoRV M.be M.revSharedPhase M.be P = 0 :=
  condMutualInfoRV_comp_eq_zero_of_indepFun
    M.measurable_eveAll.aemeasurable M.measurable_revSharedPhase.aemeasurable
    (fun e ↦ e.2.2) (fun e ↦ e.2.2) id
    (measurable_snd.comp measurable_snd) (measurable_snd.comp measurable_snd)
    measurable_id M.indep_eve_revSharedPhase
/-- Full $n$-antenna vector Bob-to-Eve conditional mutual information vanishing for
$\mathsf{ab}^i \ominus \mathsf{ab}^{i_0}$:
$I\left([\mathbf{be}]; (\mathsf{ab}^i \ominus \mathsf{ab}^{i_0}) \mid [\mathbf{be}]\right) = 0$. -/
theorem condMutualInfo_be_tuple_sharedPhase [IsProbabilityMeasure P]
    (M : TwoAntennaSecrecyModel Ω n P) :
    condMutualInfoRV M.be M.sharedPhase M.be P = 0 :=
  condMutualInfoRV_comp_eq_zero_of_indepFun
    M.measurable_eveAll.aemeasurable M.measurable_sharedPhase.aemeasurable
    (fun e ↦ e.2.2) (fun e ↦ e.2.2) id
    (measurable_snd.comp measurable_snd) (measurable_snd.comp measurable_snd)
    measurable_id M.indep_eve_sharedPhase
/-- Cross Alice-to-Eve given Bob-to-Eve conditional mutual information vanishing:
$I\left([\mathbf{ae}^i]; (\mathsf{ab}^{i_0} \ominus \mathsf{ab}^i) \mid [\mathbf{be}]\right) = 0$.
-/
theorem condMutualInfo_ae_given_be [IsProbabilityMeasure P]
    (M : TwoAntennaSecrecyModel Ω n P) :
    condMutualInfoRV M.ae_i M.revSharedPhase M.be P = 0 :=
  condMutualInfoRV_comp_eq_zero_of_indepFun
    M.measurable_eveAll.aemeasurable M.measurable_revSharedPhase.aemeasurable
    (fun e ↦ e.1) (fun e ↦ e.2.2) id measurable_fst (measurable_snd.comp measurable_snd)
    measurable_id M.indep_eve_revSharedPhase
/-- Cross Alice-to-Eve given Bob-to-Eve conditional mutual information vanishing for
$\mathsf{ab}^i \ominus \mathsf{ab}^{i_0}$:
$I\left([\mathbf{ae}^i]; (\mathsf{ab}^i \ominus \mathsf{ab}^{i_0}) \mid [\mathbf{be}]\right) = 0$.
-/
theorem condMutualInfo_ae_given_be_sharedPhase [IsProbabilityMeasure P]
    (M : TwoAntennaSecrecyModel Ω n P) :
    condMutualInfoRV M.ae_i M.sharedPhase M.be P = 0 :=
  condMutualInfoRV_comp_eq_zero_of_indepFun
    M.measurable_eveAll.aemeasurable M.measurable_sharedPhase.aemeasurable
    (fun e ↦ e.1) (fun e ↦ e.2.2) id measurable_fst (measurable_snd.comp measurable_snd)
    measurable_id M.indep_eve_sharedPhase
/-- Cross Bob-to-Eve given Alice-to-Eve conditional mutual information vanishing:
$I\left([\mathbf{be}]; (\mathsf{ab}^{i_0} \ominus \mathsf{ab}^i) \mid [\mathbf{ae}^{i_0}]\right)
  = 0$. -/
theorem condMutualInfo_be_given_ae [IsProbabilityMeasure P]
    (M : TwoAntennaSecrecyModel Ω n P) :
    condMutualInfoRV M.be M.revSharedPhase M.ae_i0 P = 0 :=
  condMutualInfoRV_comp_eq_zero_of_indepFun
    M.measurable_eveAll.aemeasurable M.measurable_revSharedPhase.aemeasurable
    (fun e ↦ e.2.2) (fun e ↦ e.2.1) id
    (measurable_snd.comp measurable_snd) (measurable_fst.comp measurable_snd)
    measurable_id M.indep_eve_revSharedPhase
/-- Cross Bob-to-Eve given Alice-to-Eve conditional mutual information vanishing for
$\mathsf{ab}^i \ominus \mathsf{ab}^{i_0}$:
$I\left([\mathbf{be}]; (\mathsf{ab}^i \ominus \mathsf{ab}^{i_0}) \mid [\mathbf{ae}^{i_0}]\right)
  = 0$. -/
theorem condMutualInfo_be_given_ae_sharedPhase [IsProbabilityMeasure P]
    (M : TwoAntennaSecrecyModel Ω n P) :
    condMutualInfoRV M.be M.sharedPhase M.ae_i0 P = 0 :=
  condMutualInfoRV_comp_eq_zero_of_indepFun
    M.measurable_eveAll.aemeasurable M.measurable_sharedPhase.aemeasurable
    (fun e ↦ e.2.2) (fun e ↦ e.2.1) id
    (measurable_snd.comp measurable_snd) (measurable_fst.comp measurable_snd)
    measurable_id M.indep_eve_sharedPhase
/-- Full-cycle two-antenna conditional mutual information secrecy theorem (for
$\mathsf{ab}^{i_0} \ominus \mathsf{ab}^i$): conditioning on all Eve observations
$[\mathbf{ae}^{i_0}, \mathbf{be}]$ in reference state $i_0$, Eve's observations
$[\mathbf{ae}^i, \mathbf{be}]$ in state $i$ convey zero mutual information about the shared phase:
$I\left([\mathbf{ae}^i, \mathbf{be}]; (\mathsf{ab}^{i_0} \ominus \mathsf{ab}^i) \mid
  [\mathbf{ae}^{i_0}, \mathbf{be}]\right) = 0$. -/
theorem condMutualInfo_full_cycle_revSharedPhase [IsProbabilityMeasure P]
    (M : TwoAntennaSecrecyModel Ω n P) :
    condMutualInfoRV (fun ω ↦ (M.ae_i ω, M.be ω)) M.revSharedPhase
      (fun ω ↦ (M.ae_i0 ω, M.be ω)) P = 0 :=
  condMutualInfoRV_comp_eq_zero_of_indepFun
    M.measurable_eveAll.aemeasurable M.measurable_revSharedPhase.aemeasurable
    (fun e ↦ (e.1, e.2.2)) (fun e ↦ (e.2.1, e.2.2)) id
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))
    measurable_id M.indep_eve_revSharedPhase
/-- Full-cycle two-antenna conditional mutual information secrecy theorem (for
$\mathsf{ab}^i \ominus \mathsf{ab}^{i_0}$):
$I\left([\mathbf{ae}^i, \mathbf{be}]; (\mathsf{ab}^i \ominus \mathsf{ab}^{i_0}) \mid
  [\mathbf{ae}^{i_0}, \mathbf{be}]\right) = 0$. -/
theorem condMutualInfo_full_cycle_sharedPhase [IsProbabilityMeasure P]
    (M : TwoAntennaSecrecyModel Ω n P) :
    condMutualInfoRV (fun ω ↦ (M.ae_i ω, M.be ω)) M.sharedPhase
      (fun ω ↦ (M.ae_i0 ω, M.be ω)) P = 0 :=
  condMutualInfoRV_comp_eq_zero_of_indepFun
    M.measurable_eveAll.aemeasurable M.measurable_sharedPhase.aemeasurable
    (fun e ↦ (e.1, e.2.2)) (fun e ↦ (e.2.1, e.2.2)) id
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))
    measurable_id M.indep_eve_sharedPhase
/-- Unconditional joint mutual information secrecy across all four transmissions: the mutual
information between Eve's complete observation tuple $([\mathbf{ae}^i], [\mathbf{ae}^{i_0}],
[\mathbf{be}])$ and the shared key phase $\mathsf{ab}^i \ominus \mathsf{ab}^{i_0}$ is zero. -/
theorem mutualInfoRV_all_eve_sharedPhase [IsProbabilityMeasure P]
    (M : TwoAntennaSecrecyModel Ω n P) :
    InformationTheory.mutualInfoRV M.eveAll M.sharedPhase P = 0 :=
  (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun
    M.measurable_eveAll.aemeasurable M.measurable_sharedPhase.aemeasurable).mpr
    M.indep_eve_sharedPhase
/-- Unconditional joint mutual information secrecy for the reversed differential phase
$\mathsf{ab}^{i_0} \ominus \mathsf{ab}^i$. -/
theorem mutualInfoRV_all_eve_revSharedPhase [IsProbabilityMeasure P]
    (M : TwoAntennaSecrecyModel Ω n P) :
    InformationTheory.mutualInfoRV M.eveAll M.revSharedPhase P = 0 :=
  (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun
    M.measurable_eveAll.aemeasurable M.measurable_revSharedPhase.aemeasurable).mpr
    M.indep_eve_revSharedPhase
/-- Uniformity of the shared key phase $\mathsf{ab}^i \ominus \mathsf{ab}^{i_0}$ on $[0, 2\pi)$:
if $\mathsf{ab}^i$ is uniformly distributed on $[0, 2\pi)$ and independent of $\mathsf{ab}^{i_0}$,
then `M.sharedPhase` has law `uniformPhaseMeasure`. -/
theorem hasLaw_sharedPhase_uniform (M : TwoAntennaSecrecyModel Ω n P)
    (h_unif : HasLaw M.ab_i uniformPhaseMeasure P) (h_ind : IndepFun M.ab_i M.ab_i0 P) :
    HasLaw M.sharedPhase uniformPhaseMeasure P :=
  hasLaw_subModTwoPi_of_indepFun_left h_unif M.measurable_ab_i0.aemeasurable h_ind
/-- Uniformity of the reversed differential phase $\mathsf{ab}^{i_0} \ominus \mathsf{ab}^i$ on
$[0, 2\pi)$: if $\mathsf{ab}^i$ is uniformly distributed on $[0, 2\pi)$ and independent of
$\mathsf{ab}^{i_0}$, then `M.revSharedPhase` has law `uniformPhaseMeasure`. -/
theorem hasLaw_revSharedPhase_uniform (M : TwoAntennaSecrecyModel Ω n P)
    (h_unif : HasLaw M.ab_i uniformPhaseMeasure P) (h_ind : IndepFun M.ab_i M.ab_i0 P) :
    HasLaw M.revSharedPhase uniformPhaseMeasure P :=
  hasLaw_subModTwoPi_of_indepFun_right M.measurable_ab_i0.aemeasurable h_unif h_ind.symm

end TwoAntennaSecrecyModel

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witness -/

/-- The canonical sample space `((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) × (ℝ × ℝ)` for an
$n$-antenna eavesdropper and the legitimate Alice–Bob two-antenna link, storing
`((ae_i, ae_i0, be), (ab_i, ab_i0))`. -/
abbrev TwoAntennaCanonicalSpace (n : ℕ) : Type :=
  ((Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) × (ℝ × ℝ)
/-- The product uniform phase probability measure on `Fin n → ℝ`, modeling $n$ independent
uniformly distributed antenna phases in $[0, 2\pi)$. -/
noncomputable def uniformPhaseVecMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ uniformPhaseMeasure
/-- `uniformPhaseVecMeasure n` is a probability measure on `Fin n → ℝ`. -/
instance isProbabilityMeasure_uniformPhaseVecMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformPhaseVecMeasure n) := by
  unfold uniformPhaseVecMeasure; infer_instance
/-- The canonical product probability measure on `TwoAntennaCanonicalSpace n` under which
`ae_i`, `ae_i0`, `be` are independent `uniformPhaseVecMeasure n` random vectors and `ab_i`, `ab_i0`
are independent `uniformPhaseMeasure` random phases. -/
noncomputable def twoAntennaCanonicalMeasure (n : ℕ) : Measure (TwoAntennaCanonicalSpace n) :=
  ((uniformPhaseVecMeasure n).prod
    ((uniformPhaseVecMeasure n).prod (uniformPhaseVecMeasure n))).prod
    (uniformPhaseMeasure.prod uniformPhaseMeasure)
/-- `twoAntennaCanonicalMeasure n` is a probability measure. -/
instance isProbabilityMeasure_twoAntennaCanonicalMeasure (n : ℕ) :
    IsProbabilityMeasure (twoAntennaCanonicalMeasure n) := by
  unfold twoAntennaCanonicalMeasure; infer_instance

/-- Under any binary product of probability measures $\mu \otimes \nu$, the first and second
coordinate projections `Prod.fst` and `Prod.snd` are statistically independent. -/
theorem indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) (Prod.snd : α × β → β) (μ.prod ν) := by
  have hfst : HasLaw (Prod.fst : α × β → α) μ (μ.prod ν) :=
    ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
  have hsnd : HasLaw (Prod.snd : α × β → β) ν (μ.prod ν) :=
    ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩
  exact (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr ⟨measurable_id.aemeasurable, Measure.map_id⟩
/-- Pulling two independent measurable random variables back along a measure-preserving map
preserves statistical independence. -/
theorem indepFun_comp_measurePreserving {α β γ Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure γ} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {π : Ω → γ} (hπ : MeasurePreserving π P μ) (f : γ → α) (g : γ → β)
    (hf : Measurable f) (hg : Measurable g) (hind : IndepFun f g μ) :
    IndepFun (fun ω ↦ f (π ω)) (fun ω ↦ g (π ω)) P := by
  change (f ∘ π) ⟂ᵢ[P] (g ∘ π)
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf.comp hπ.measurable).aemeasurable
    (hg.comp hπ.measurable).aemeasurable]
  have h1 : P.map (fun ω ↦ ((f ∘ π) ω, (g ∘ π) ω)) = μ.map (fun x ↦ (f x, g x)) := by
    rw [← hπ.map_eq, Measure.map_map (hf.prodMk hg) hπ.measurable]; rfl
  have h2 : P.map (f ∘ π) = μ.map f := by rw [← hπ.map_eq, Measure.map_map hf hπ.measurable]
  have h3 : P.map (g ∘ π) = μ.map g := by rw [← hπ.map_eq, Measure.map_map hg hπ.measurable]
  rw [h1, h2, h3]
  exact (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp hind

/-- Concrete instantiation of `TwoAntennaSecrecyModel` on `TwoAntennaCanonicalSpace n` equipped with
`twoAntennaCanonicalMeasure n` for arbitrary $n \in \mathbb{N}$. -/
noncomputable def canonicalTwoAntennaSecrecyModel (n : ℕ) :
    TwoAntennaSecrecyModel (TwoAntennaCanonicalSpace n) n (twoAntennaCanonicalMeasure n) where
  ab_i0 ω := ω.2.2
  ab_i ω := ω.2.1
  ae_i0 ω := ω.1.2.1
  ae_i ω := ω.1.1
  be ω := ω.1.2.2
  measurable_ab_i0 := measurable_snd.comp measurable_snd
  measurable_ab_i := measurable_fst.comp measurable_snd
  measurable_ae_i0 := measurable_fst.comp (measurable_snd.comp measurable_fst)
  measurable_ae_i := measurable_fst.comp measurable_fst
  measurable_be := measurable_snd.comp (measurable_snd.comp measurable_fst)
  indep_ae_i_ae_i0 := by
    let μV := uniformPhaseVecMeasure n; let μE := μV.prod (μV.prod μV)
    have hpres : MeasurePreserving (Prod.fst : TwoAntennaCanonicalSpace n → _)
        (twoAntennaCanonicalMeasure n) μE := measurePreserving_fst
    have hindE : IndepFun (Prod.fst : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
        (fun x ↦ x.2.1) μE :=
      (indepFun_fst_snd_prod μV (μV.prod μV)).comp measurable_id measurable_fst
    exact indepFun_comp_measurePreserving hpres
      (fun x : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦ x.1)
      (fun x : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦ x.2.1)
      measurable_fst (measurable_fst.comp measurable_snd) hindE
  indep_ae_i_be := by
    let μV := uniformPhaseVecMeasure n; let μE := μV.prod (μV.prod μV)
    have hpres : MeasurePreserving (Prod.fst : TwoAntennaCanonicalSpace n → _)
        (twoAntennaCanonicalMeasure n) μE := measurePreserving_fst
    have hindE : IndepFun (Prod.fst : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
        (fun x ↦ x.2.2) μE :=
      (indepFun_fst_snd_prod μV (μV.prod μV)).comp measurable_id measurable_snd
    exact indepFun_comp_measurePreserving hpres
      (fun x : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦ x.1)
      (fun x : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦ x.2.2)
      measurable_fst (measurable_snd.comp measurable_snd) hindE
  indep_eve_ab :=
    indepFun_fst_snd_prod
      ((uniformPhaseVecMeasure n).prod
        ((uniformPhaseVecMeasure n).prod (uniformPhaseVecMeasure n)))
      (uniformPhaseMeasure.prod uniformPhaseMeasure)

/-- In `canonicalTwoAntennaSecrecyModel n`, the phase $\mathsf{ab}^i$ has law
`uniformPhaseMeasure`. -/
theorem hasLaw_ab_i_canonicalTwoAntennaSecrecyModel (n : ℕ) :
    HasLaw (canonicalTwoAntennaSecrecyModel n).ab_i uniformPhaseMeasure
      (twoAntennaCanonicalMeasure n) := by
  have h1 : HasLaw (Prod.snd : TwoAntennaCanonicalSpace n → ℝ × ℝ)
      (uniformPhaseMeasure.prod uniformPhaseMeasure) (twoAntennaCanonicalMeasure n) :=
    ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩
  exact (measurePreserving_fst (μ := uniformPhaseMeasure)
    (ν := uniformPhaseMeasure)).comp_hasLaw h1
/-- In `canonicalTwoAntennaSecrecyModel n`, the reference phase $\mathsf{ab}^{i_0}$ has law
`uniformPhaseMeasure`. -/
theorem hasLaw_ab_i0_canonicalTwoAntennaSecrecyModel (n : ℕ) :
    HasLaw (canonicalTwoAntennaSecrecyModel n).ab_i0 uniformPhaseMeasure
      (twoAntennaCanonicalMeasure n) := by
  have h1 : HasLaw (Prod.snd : TwoAntennaCanonicalSpace n → ℝ × ℝ)
      (uniformPhaseMeasure.prod uniformPhaseMeasure) (twoAntennaCanonicalMeasure n) :=
    ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩
  exact (measurePreserving_snd (μ := uniformPhaseMeasure)
    (ν := uniformPhaseMeasure)).comp_hasLaw h1
/-- In `canonicalTwoAntennaSecrecyModel n`, $\mathsf{ab}^i$ and $\mathsf{ab}^{i_0}$ are
independent. -/
theorem indep_ab_i_ab_i0_canonicalTwoAntennaSecrecyModel (n : ℕ) :
    IndepFun (canonicalTwoAntennaSecrecyModel n).ab_i
      (canonicalTwoAntennaSecrecyModel n).ab_i0 (twoAntennaCanonicalMeasure n) := by
  have hpres : MeasurePreserving (Prod.snd : TwoAntennaCanonicalSpace n → ℝ × ℝ)
      (twoAntennaCanonicalMeasure n) (uniformPhaseMeasure.prod uniformPhaseMeasure) :=
    measurePreserving_snd
  exact indepFun_comp_measurePreserving hpres (fun x : ℝ × ℝ ↦ x.1) (fun x : ℝ × ℝ ↦ x.2)
    measurable_fst measurable_snd
    (indepFun_fst_snd_prod uniformPhaseMeasure uniformPhaseMeasure)
/-- In `canonicalTwoAntennaSecrecyModel n`, the shared key phase
$\mathsf{ab}^i \ominus \mathsf{ab}^{i_0}$ is uniformly distributed on $[0, 2\pi)$. -/
theorem hasLaw_sharedPhase_canonicalTwoAntennaSecrecyModel (n : ℕ) :
    HasLaw (canonicalTwoAntennaSecrecyModel n).sharedPhase uniformPhaseMeasure
      (twoAntennaCanonicalMeasure n) :=
  (canonicalTwoAntennaSecrecyModel n).hasLaw_sharedPhase_uniform
    (hasLaw_ab_i_canonicalTwoAntennaSecrecyModel n)
    (indep_ab_i_ab_i0_canonicalTwoAntennaSecrecyModel n)

/-- Joint non-vacuity theorem for the two-antenna secrecy model: for every $n \in \mathbb{N}$,
`canonicalTwoAntennaSecrecyModel n` simultaneously satisfies:
1. uniform phase distribution of the shared key phase $\mathsf{ab}^i \ominus \mathsf{ab}^{i_0}$ on
   $[0, 2\pi)$;
2. single-antenna conditional mutual information vanishing for every Eve antenna $k$;
3. full-cycle multi-antenna conditional mutual information vanishing; and
4. unconditional joint mutual information vanishing between all Eve observations and the shared
   phase. -/
theorem exists_twoAntennaSecrecyModel_uniform (n : ℕ) :
    ∃ (M : TwoAntennaSecrecyModel (TwoAntennaCanonicalSpace n) n (twoAntennaCanonicalMeasure n)),
      HasLaw M.sharedPhase uniformPhaseMeasure (twoAntennaCanonicalMeasure n) ∧
      (∀ k : Fin n,
        condMutualInfoRV (fun ω ↦ M.ae_i ω k) M.sharedPhase (fun ω ↦ M.ae_i0 ω k)
          (twoAntennaCanonicalMeasure n) = 0) ∧
      condMutualInfoRV (fun ω ↦ (M.ae_i ω, M.be ω)) M.revSharedPhase
        (fun ω ↦ (M.ae_i0 ω, M.be ω)) (twoAntennaCanonicalMeasure n) = 0 ∧
      condMutualInfoRV (fun ω ↦ (M.ae_i ω, M.be ω)) M.sharedPhase
        (fun ω ↦ (M.ae_i0 ω, M.be ω)) (twoAntennaCanonicalMeasure n) = 0 ∧
      InformationTheory.mutualInfoRV M.eveAll M.sharedPhase (twoAntennaCanonicalMeasure n) = 0 :=
  ⟨canonicalTwoAntennaSecrecyModel n,
    hasLaw_sharedPhase_canonicalTwoAntennaSecrecyModel n,
    fun k ↦ (canonicalTwoAntennaSecrecyModel n).lemma1_condMutualInfo_sharedPhase k,
    (canonicalTwoAntennaSecrecyModel n).condMutualInfo_full_cycle_revSharedPhase,
    (canonicalTwoAntennaSecrecyModel n).condMutualInfo_full_cycle_sharedPhase,
    (canonicalTwoAntennaSecrecyModel n).mutualInfoRV_all_eve_sharedPhase⟩

end Papers.arxiv_2111_15046
