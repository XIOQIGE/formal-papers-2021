module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Vahid, Shih-Chun Lin, I-Hsiang
   Wang, Yi-Chun Lai, "Content Delivery over Broadcast Erasure Channels with Distributed Random
   Cache", arXiv:2105.00323 (v1), https://arxiv.org/abs/2105.00323, DOI:
   https://doi.org/10.1109/JSAIT.2021.3126622. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00323.RateRegions
public import Papers.arxiv_2105_00323.TimeSharing

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Delayed-CSIT Protocol Equations and Finite-Horizon ARQ Excursion Concentration

This module formalizes the Section VI and
Section VII (`\label{Section:Section:Achievability_BIC_DN}` in `Hetro_BIC.tex`) delayed-CSIT
protocol equations, interference-alignment identities, causal ARQ pointers, and finite-horizon ARQ
excursion concentration (`arq_excursion_s2_chebyshev`) of `arXiv:2105.00323v1`.
-/

public section

namespace Papers.arxiv_2105_00323

open scoped BigOperators ENNReal NNReal

private lemma zmod2_add_four_cancel_left (a x y : ZMod 2) : (a + x) + (a + y) = x + y := by
  revert a x y; decide

/-! ### 1. Section VI symmetric blind DD protocol identities -/

section SectionVIIdentities

/-- Phase I XOR packet $\vec{c} = \vec{a} \oplus \vec{b}$ in Section VI (`main.tex` line 778). -/
def ddPhaseIXorPacket {m : ℕ} (a b : Fin m → ZMod 2) : Fin m → ZMod 2 := a + b
lemma ddPhaseIXorPacket_def {m : ℕ} (a b : Fin m → ZMod 2) : ddPhaseIXorPacket a b = a + b := by
  rfl
@[simp, grind =] theorem ddPhaseIXorPacket_apply {m : ℕ} (a b : Fin m → ZMod 2) (j : Fin m) :
    ddPhaseIXorPacket a b j = a j + b j := by rfl
theorem ddPhaseIXorPacket_cancel_right {m : ℕ} (a b : Fin m → ZMod 2) (j : Fin m) :
    ddPhaseIXorPacket a b j + b j = a j := f2XorCancelRight (a j) (b j)
theorem ddPhaseIXorPacket_cancel_left {m : ℕ} (a b : Fin m → ZMod 2) (j : Fin m) :
    ddPhaseIXorPacket a b j + a j = b j := f2XorCancelLeft (a j) (b j)

/-- Symmetric corner point $\bigl(\frac{1-\delta^2}{1+\delta+\epsilon},
\frac{1-\delta^2}{1+\delta+\epsilon}\bigr)$. -/
noncomputable def symmetricDelayedCorner (δ ε : ℝ) : ℝ × ℝ :=
  ((1 - δ ^ 2) / (1 + δ + ε), (1 - δ ^ 2) / (1 + δ + ε))
lemma symmetricDelayedCorner_def (δ ε : ℝ) : symmetricDelayedCorner δ ε =
    ((1 - δ ^ 2) / (1 + δ + ε), (1 - δ ^ 2) / (1 + δ + ε)) := by rfl
/-- Maximum symmetric sum-rate $\frac{2(1-\delta^2)}{1+\delta+\epsilon}$. -/
noncomputable def symmetricDelayedSumRate (δ ε : ℝ) : ℝ := 2 * (1 - δ ^ 2) / (1 + δ + ε)
lemma symmetricDelayedSumRate_def (δ ε : ℝ) :
    symmetricDelayedSumRate δ ε = 2 * (1 - δ ^ 2) / (1 + δ + ε) := by rfl

/-- Reduction of `delayedCSITCorner δ δ ε ε` to `symmetricDelayedCorner δ ε`. -/
theorem delayedCSITCorner_self {δ ε : ℝ} (hδ1 : δ ≠ 1) (hδ2 : 1 + δ ≠ 0)
    (hden1 : 1 + δ + ε ≠ 0) (hden2 : 1 + δ - ε ≠ 0) :
    delayedCSITCorner δ δ ε ε = symmetricDelayedCorner δ ε := by
  have hbeta : betaDelayed1 δ δ ε = ε / (1 + δ) := by
    rw [betaDelayed1_def, show 1 - δ * δ = (1 - δ) * (1 + δ) by ring]
    field_simp [sub_ne_zero.mpr hδ1.symm, hδ2]
  have hcoord : ((1 - δ) - (ε / (1 + δ)) * (1 - δ)) /
      (1 - (ε / (1 + δ)) * (ε / (1 + δ))) = (1 - δ ^ 2) / (1 + δ + ε) := by
    have hnum : (1 - δ) - ε / (1 + δ) * (1 - δ) = (1 - δ) * (1 + δ - ε) / (1 + δ) := by
      field_simp [hδ2]
    have hdenom : 1 - ε / (1 + δ) * (ε / (1 + δ)) =
        (1 + δ - ε) * (1 + δ + ε) / (1 + δ) ^ 2 := by field_simp [hδ2]; ring
    rw [hnum, hdenom]; field_simp [hδ2, hden1, hden2]; ring
  have hbeta2 : betaDelayed2 δ δ ε = ε / (1 + δ) := by rw [← betaDelayed1_swap, hbeta]
  ext <;> simp only [delayedCSITCorner_def, quadCorner_fst, quadCorner_snd,
    symmetricDelayedCorner_def, hbeta, hbeta2, hcoord]

/-- Expected Phase I duration $m / (1 - \delta^2)$ in Section VI. -/
noncomputable def ddSymPhaseILength (δ m : ℝ) : ℝ := m / (1 - δ ^ 2)
/-- Expected per-receiver Phase I received bits $m / (1 + \delta)$. -/
noncomputable def ddSymPhaseIReceivedBits (δ m : ℝ) : ℝ := m / (1 + δ)
/-- Expected Phase I overheard bits $\frac{\delta}{1 + \delta} m$. -/
noncomputable def ddSymPhaseIOverheardBits (δ m : ℝ) : ℝ := δ / (1 + δ) * m

theorem ddSymPhaseIReceivedBits_eq_mul_length {δ : ℝ} (hδ : δ ≠ 1) (m : ℝ) :
    (1 - δ) * ddSymPhaseILength δ m = ddSymPhaseIReceivedBits δ m := by
  dsimp only [ddSymPhaseILength, ddSymPhaseIReceivedBits]
  rw [show 1 - δ ^ 2 = (1 - δ) * (1 + δ) by ring, ← div_div, ← mul_div_assoc,
    mul_div_cancel₀ _ (sub_ne_zero.mpr hδ.symm)]

theorem ddSymPhaseIOverheardBits_eq_mul_length {δ : ℝ} (hδ : δ ≠ 1) (m : ℝ) :
    δ * (1 - δ) * ddSymPhaseILength δ m = ddSymPhaseIOverheardBits δ m := by
  rw [mul_assoc, ddSymPhaseIReceivedBits_eq_mul_length hδ]
  dsimp only [ddSymPhaseIReceivedBits, ddSymPhaseIOverheardBits]; ring

/-- Scenario 1 ($\epsilon \le \delta$) Phase II/III duration $\epsilon m / (1 - \delta^2)$. -/
noncomputable def ddSymScen1PhaseIILength (δ ε m : ℝ) : ℝ := ε * m / (1 - δ ^ 2)
/-- Scenario 1 equation count after Phase III. -/
noncomputable def ddSymScen1AfterPhaseIIIEquations (δ ε m : ℝ) : ℝ :=
  m / (1 + δ) + ε * m / (1 + δ)
/-- Scenario 1 Phase IV equation deficit $\frac{\delta - \epsilon}{1 + \delta} m$. -/
noncomputable def ddSymScen1PhaseIVDeficit (δ ε m : ℝ) : ℝ := (δ - ε) / (1 + δ) * m
/-- Scenario 1 Phase IV duration $\frac{\delta - \epsilon}{1 - \delta^2} m$. -/
noncomputable def ddSymScen1PhaseIVLength (δ ε m : ℝ) : ℝ := (δ - ε) / (1 - δ ^ 2) * m
/-- Expected total blocklength $\frac{1 + \delta + \epsilon}{1 - \delta^2} m$. -/
noncomputable def ddSymTotalTime (δ ε m : ℝ) : ℝ := (1 + δ + ε) / (1 - δ ^ 2) * m

theorem ddSymScen1_equation_recovery {δ : ℝ} (hδ : 1 + δ ≠ 0) (ε m : ℝ) :
    ddSymScen1AfterPhaseIIIEquations δ ε m + ddSymScen1PhaseIVDeficit δ ε m = m := by
  dsimp only [ddSymScen1AfterPhaseIIIEquations, ddSymScen1PhaseIVDeficit]; field_simp [hδ]; ring
theorem ddSymScen1_feasibility (δ ε m : ℝ) :
    ε * m / (1 + δ) + ddSymScen1PhaseIVDeficit δ ε m = ddSymPhaseIOverheardBits δ m := by
  dsimp only [ddSymScen1PhaseIVDeficit, ddSymPhaseIOverheardBits]; ring
theorem ddSymScen1_total_time (δ ε m : ℝ) :
    ddSymPhaseILength δ m + ddSymScen1PhaseIILength δ ε m +
      ddSymScen1PhaseIILength δ ε m + ddSymScen1PhaseIVLength δ ε m = ddSymTotalTime δ ε m := by
  dsimp only [ddSymPhaseILength, ddSymScen1PhaseIILength, ddSymScen1PhaseIVLength, ddSymTotalTime]
  ring

/-- Scenario 2 ($\epsilon > \delta$) Phase II/III duration $\delta m / (1 - \delta^2)$. -/
noncomputable def ddSymScen2PhaseIILength (δ m : ℝ) : ℝ := δ * m / (1 - δ ^ 2)
/-- Scenario 2 remaining interference $\frac{\epsilon - \delta}{1 + \delta} m$. -/
noncomputable def ddSymScen2RemainingInterference (δ ε m : ℝ) : ℝ := (ε - δ) / (1 + δ) * m
/-- Scenario 2 Phase IV duration $\frac{\epsilon - \delta}{1 - \delta^2} m$. -/
noncomputable def ddSymScen2PhaseIVLength (δ ε m : ℝ) : ℝ := (ε - δ) / (1 - δ ^ 2) * m

theorem ddSymScen2_total_time (δ ε m : ℝ) :
    ddSymPhaseILength δ m + ddSymScen2PhaseIILength δ m +
      ddSymScen2PhaseIILength δ m + ddSymScen2PhaseIVLength δ ε m = ddSymTotalTime δ ε m := by
  dsimp only [ddSymPhaseILength, ddSymScen2PhaseIILength, ddSymScen2PhaseIVLength, ddSymTotalTime]
  ring

theorem ddSymScen2_equation_recovery {δ : ℝ} (hδ : 1 + δ ≠ 0) (ε m : ℝ) :
    (1 - ε + δ) / (1 + δ) * m + ddSymScen2RemainingInterference δ ε m =
        ddSymPhaseIReceivedBits δ m ∧
      (1 - ε + δ) / (1 + δ) * m + δ * m / (1 + δ) +
          ddSymScen2RemainingInterference δ ε m = m ∧
      ddSymPhaseIReceivedBits δ m + δ * m / (1 + δ) = m := by
  dsimp only [ddSymScen2RemainingInterference, ddSymPhaseIReceivedBits]
  exact ⟨by ring, by field_simp [hδ]; ring, by field_simp [hδ]⟩

end SectionVIIdentities

/-! ### 2. Section VII one-sided DN protocol identities (`Hetro_BIC.tex`) -/

section SectionVIIIdentities

/-- ARQ-plus-fountain XOR symbol $a_j \oplus (\vec{g}_t)^\intercal \vec{b}$ (`Hetro_BIC.tex`). -/
def arqFountainXor {m₂ : ℕ} (aBit : ZMod 2) (g b : Fin m₂ → ZMod 2) : ZMod 2 :=
  aBit + f2LinearComb g b
lemma arqFountainXor_def {m₂ : ℕ} (aBit : ZMod 2) (g b : Fin m₂ → ZMod 2) :
    arqFountainXor aBit g b = aBit + f2LinearComb g b := by rfl
@[simp, grind =] theorem arqFountainXor_rx1_decode {m₂ : ℕ} (aBit : ZMod 2)
    (g b : Fin m₂ → ZMod 2) : arqFountainXor aBit g b + f2LinearComb g b = aBit :=
  f2XorCancelRight aBit (f2LinearComb g b)
@[simp, grind =] theorem arqFountainXor_rx2_cached_eq {m₂ : ℕ} (aBit : ZMod 2)
    (g b : Fin m₂ → ZMod 2) : arqFountainXor aBit g b + aBit = f2LinearComb g b :=
  f2XorCancelLeft aBit (f2LinearComb g b)
theorem arqFountainXor_rx2_interference_align {m₂ : ℕ} (aBit : ZMod 2)
    (g₁ g₂ b : Fin m₂ → ZMod 2) :
    arqFountainXor aBit g₁ b + arqFountainXor aBit g₂ b = f2LinearComb (g₁ + g₂) b := by
  rw [arqFountainXor_def, arqFountainXor_def, zmod2_add_four_cancel_left, f2LinearComb_add_left]

/-- Expected $\mathsf{Rx}_2$ receptions per ARQ bit. -/
noncomputable def dnExpectedReceptionsPerBit (δ₁ δ₂ : ℝ) : ℝ := (1 - δ₂) / (1 - δ₁)
/-- Expected aligned pure equations per uncached ARQ bit. -/
noncomputable def dnExpectedAlignedEquationsPerBit (δ₁ δ₂ : ℝ) : ℝ :=
  (δ₁ - δ₂) / (1 - δ₁) + (δ₂ - δ₁ * δ₂) / (1 - δ₁ * δ₂)

theorem dnExpectedAlignedEquationsPerBit_eq_sub {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ≠ 1) (hδ₁₂ : δ₁ * δ₂ ≠ 1) :
    dnExpectedAlignedEquationsPerBit δ₁ δ₂ =
      (1 - δ₂) / (1 - δ₁) - (1 - δ₂) / (1 - δ₁ * δ₂) := by
  dsimp only [dnExpectedAlignedEquationsPerBit]
  field_simp [sub_ne_zero.mpr hδ₁.symm, sub_ne_zero.mpr hδ₁₂.symm]; ring

/-- Geometric-ARQ series. -/
theorem hasSum_geometric_prob_K_pos {δ₁ δ₂ : ℝ} (hδ₁ : |δ₁| < 1) (hδ₁₂ : |δ₁ * δ₂| < 1) :
    HasSum (fun n : ℕ ↦ (1 - δ₁) * δ₁ ^ n * (1 - δ₂ ^ (n + 1))) ((1 - δ₂) / (1 - δ₁ * δ₂)) := by
  have h1 : 1 - δ₁ ≠ 0 := by linarith [(abs_lt.mp hδ₁).2]
  have h2 : 1 - δ₁ * δ₂ ≠ 0 := by linarith [(abs_lt.mp hδ₁₂).2]
  have hsub := ((hasSum_geometric_of_abs_lt_one hδ₁).mul_left (1 - δ₁)).sub
    ((hasSum_geometric_of_abs_lt_one hδ₁₂).mul_left ((1 - δ₁) * δ₂))
  have hfun : (fun n : ℕ ↦ (1 - δ₁) * δ₁ ^ n - (1 - δ₁) * δ₂ * (δ₁ * δ₂) ^ n) =
      fun n : ℕ ↦ (1 - δ₁) * δ₁ ^ n * (1 - δ₂ ^ (n + 1)) := by ext n; rw [mul_pow, pow_succ]; ring
  have hlim : (1 - δ₁) * (1 - δ₁)⁻¹ - (1 - δ₁) * δ₂ * (1 - δ₁ * δ₂)⁻¹ =
      (1 - δ₂) / (1 - δ₁ * δ₂) := by field_simp [h1, h2]; ring
  rwa [hfun, hlim] at hsub

/-- Total pure equations collected at $\mathsf{Rx}_2$ in Case B (`Hetro_BIC.tex`). -/
noncomputable def dnCaseBTotalPureEquations (δ₁ δ₂ ε₂ m₁ : ℝ) : ℝ :=
  m₁ * (1 - δ₂) * (1 / (1 - δ₁) - ε₂ / (1 - δ₁ * δ₂))

theorem dnCaseB_cached_add_uncached_equations {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ≠ 1)
    (hδ₁₂ : δ₁ * δ₂ ≠ 1) (ε₂ m₁ : ℝ) :
    m₁ * (1 - ε₂) * dnExpectedReceptionsPerBit δ₁ δ₂ +
      m₁ * ε₂ * dnExpectedAlignedEquationsPerBit δ₁ δ₂ =
      dnCaseBTotalPureEquations δ₁ δ₂ ε₂ m₁ := by
  rw [dnExpectedAlignedEquationsPerBit_eq_sub hδ₁ hδ₁₂]
  dsimp only [dnExpectedReceptionsPerBit, dnCaseBTotalPureEquations]; ring

/-- Corner point achieved by the Case B protocol. -/
noncomputable def dnCaseBCorner (δ₁ δ₂ ε₂ : ℝ) : ℝ × ℝ :=
  (1 - δ₁, (1 - δ₂) * (1 - ε₂ * ((1 - δ₁) / (1 - δ₁ * δ₂))))
lemma dnCaseBCorner_def (δ₁ δ₂ ε₂ : ℝ) : dnCaseBCorner δ₁ δ₂ ε₂ =
    (1 - δ₁, (1 - δ₂) * (1 - ε₂ * ((1 - δ₁) / (1 - δ₁ * δ₂)))) := by rfl
@[simp, grind =] theorem delayedCSITCorner_eps1_zero (δ₁ δ₂ ε₂ : ℝ) :
    delayedCSITCorner δ₁ δ₂ 0 ε₂ = dnCaseBCorner δ₁ δ₂ ε₂ := by
  ext <;> simp [delayedCSITCorner_def, quadCorner_def, dnCaseBCorner_def, betaDelayed1_def]; ring

/-- Double random-linear pre-encoder symbol in Case C (`Hetro_BIC.tex` lines 58–62). -/
def dnCaseCDoublePreEncoder {k₁ k₂ : ℕ} (aBit : ZMod 2)
    (g bTilde₁ : Fin k₁ → ZMod 2) (g' b₁ : Fin k₂ → ZMod 2) : ZMod 2 :=
  aBit + (f2LinearComb g bTilde₁ + f2LinearComb g' b₁)
lemma dnCaseCDoublePreEncoder_def {k₁ k₂ : ℕ} (aBit : ZMod 2)
    (g bTilde₁ : Fin k₁ → ZMod 2) (g' b₁ : Fin k₂ → ZMod 2) :
    dnCaseCDoublePreEncoder aBit g bTilde₁ g' b₁ =
      aBit + (f2LinearComb g bTilde₁ + f2LinearComb g' b₁) := by rfl
theorem dnCaseCDoublePreEncoder_rx2_interference_align {k₁ k₂ : ℕ} (aBit : ZMod 2)
    (g₁ g₂ bTilde₁ : Fin k₁ → ZMod 2) (g'₁ g'₂ b₁ : Fin k₂ → ZMod 2) :
    dnCaseCDoublePreEncoder aBit g₁ bTilde₁ g'₁ b₁ +
      dnCaseCDoublePreEncoder aBit g₂ bTilde₁ g'₂ b₁ =
      f2LinearComb (g₁ + g₂) bTilde₁ + f2LinearComb (g'₁ + g'₂) b₁ := by
  rw [dnCaseCDoublePreEncoder_def, dnCaseCDoublePreEncoder_def, zmod2_add_four_cancel_left,
    f2LinearComb_add_left, f2LinearComb_add_left]; abel

/-- Expected Phase I duration $\epsilon_2 m_1$ in Case C. -/
def dnCaseCPhaseILength (ε₂ m₁ : ℝ) : ℝ := ε₂ * m₁

lemma dnCaseCPhaseILength_def (ε₂ m₁ : ℝ) : dnCaseCPhaseILength ε₂ m₁ = ε₂ * m₁ := by rfl

/-- Expected Phase II duration $\epsilon_1 m_2 / (1 - \delta_1 \delta_2)$ in Case C. -/
noncomputable def dnCaseCPhaseIILength (δ₁ δ₂ ε₁ m₂ : ℝ) : ℝ := ε₁ * m₂ / (1 - δ₁ * δ₂)

lemma dnCaseCPhaseIILength_def (δ₁ δ₂ ε₁ m₂ : ℝ) :
    dnCaseCPhaseIILength δ₁ δ₂ ε₁ m₂ = ε₁ * m₂ / (1 - δ₁ * δ₂) := by rfl

/-- Expected Phase III duration $(1 - \epsilon_2) m_1 / (1 - \delta_1)$ in Case C. -/
noncomputable def dnCaseCPhaseIIILength (δ₁ ε₂ m₁ : ℝ) : ℝ := (1 - ε₂) * m₁ / (1 - δ₁)

lemma dnCaseCPhaseIIILength_def (δ₁ ε₂ m₁ : ℝ) :
    dnCaseCPhaseIIILength δ₁ ε₂ m₁ = (1 - ε₂) * m₁ / (1 - δ₁) := by rfl

/-- Expected Phase IV duration $\delta_1 \epsilon_2 m_1 / (1 - \delta_1)$ in Case C. -/
noncomputable def dnCaseCPhaseIVLength (δ₁ ε₂ m₁ : ℝ) : ℝ := δ₁ * ε₂ * m₁ / (1 - δ₁)

lemma dnCaseCPhaseIVLength_def (δ₁ ε₂ m₁ : ℝ) :
    dnCaseCPhaseIVLength δ₁ ε₂ m₁ = δ₁ * ε₂ * m₁ / (1 - δ₁) := by rfl
/-- Expected total blocklength in Case C. -/
noncomputable def dnCaseCTotalTime (δ₁ δ₂ ε₁ m₁ m₂ : ℝ) : ℝ :=
  m₁ / (1 - δ₁) + ε₁ * m₂ / (1 - δ₁ * δ₂)

theorem dnCaseC_total_time_eq {δ₁ : ℝ} (hδ₁ : δ₁ ≠ 1) (δ₂ ε₁ ε₂ m₁ m₂ : ℝ) :
    dnCaseCPhaseILength ε₂ m₁ + dnCaseCPhaseIILength δ₁ δ₂ ε₁ m₂ +
      dnCaseCPhaseIIILength δ₁ ε₂ m₁ + dnCaseCPhaseIVLength δ₁ ε₂ m₁ =
      dnCaseCTotalTime δ₁ δ₂ ε₁ m₁ m₂ := by
  dsimp only [dnCaseCPhaseILength, dnCaseCPhaseIILength, dnCaseCPhaseIIILength,
    dnCaseCPhaseIVLength, dnCaseCTotalTime]
  field_simp [sub_ne_zero.mpr hδ₁.symm]; ring

/-- Super-message length $t_2 (1 - \delta_1) + (1 - \epsilon_1) m_2$ at $\mathsf{Rx}_2$. -/
def dnCaseCRx2SuperMsgLength (δ₁ ε₁ t₂ m₂ : ℝ) : ℝ := t₂ * (1 - δ₁) + (1 - ε₁) * m₂

lemma dnCaseCRx2SuperMsgLength_def (δ₁ ε₁ t₂ m₂ : ℝ) :
    dnCaseCRx2SuperMsgLength δ₁ ε₁ t₂ m₂ = t₂ * (1 - δ₁) + (1 - ε₁) * m₂ := by rfl

/-- Total equations collected for the super-message at $\mathsf{Rx}_2$.
-/
noncomputable def dnCaseCRx2TotalEquations (δ₁ δ₂ ε₂ t₁ t₂ m₁ : ℝ) : ℝ :=
  t₂ * (1 - δ₁ - δ₂ + δ₁ * δ₂) + (1 - ε₂) * m₁ * ((1 - δ₂) / (1 - δ₁)) +
    t₁ * δ₁ * (1 - δ₂) * (1 / (1 - δ₁) - δ₂ / (1 - δ₁ * δ₂))

lemma dnCaseCRx2TotalEquations_def (δ₁ δ₂ ε₂ t₁ t₂ m₁ : ℝ) :
    dnCaseCRx2TotalEquations δ₁ δ₂ ε₂ t₁ t₂ m₁ =
      t₂ * (1 - δ₁ - δ₂ + δ₁ * δ₂) + (1 - ε₂) * m₁ * ((1 - δ₂) / (1 - δ₁)) +
        t₁ * δ₁ * (1 - δ₂) * (1 / (1 - δ₁) - δ₂ / (1 - δ₁ * δ₂)) := by rfl

private lemma dnCaseC_rx2_decodability_sub_eq {δ₁ δ₂ ε₁ ε₂ m₁ m₂ : ℝ}
    (hδ₁ : δ₁ ≠ 1) (hδ₂ : δ₂ ≠ 1) (hδ₁₂ : δ₁ * δ₂ ≠ 1) (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) :
    dnCaseCRx2TotalEquations δ₁ δ₂ ε₂
        (dnCaseCPhaseILength ε₂ m₁) (dnCaseCPhaseIILength δ₁ δ₂ ε₁ m₂) m₁ -
      dnCaseCRx2SuperMsgLength δ₁ ε₁ (dnCaseCPhaseIILength δ₁ δ₂ ε₁ m₂) m₂ =
      (1 - δ₂) * ((dnCaseCPhaseILength ε₂ m₁ / (ε₂ * (1 - δ₁)) +
          dnCaseCPhaseIILength δ₁ δ₂ ε₁ m₂) -
        (dnCaseCPhaseILength ε₂ m₁ / (1 - δ₁ * δ₂) +
          (1 - δ₁ * δ₂) / (ε₁ * (1 - δ₂)) * dnCaseCPhaseIILength δ₁ δ₂ ε₁ m₂)) := by
  dsimp only [dnCaseCPhaseILength, dnCaseCPhaseIILength, dnCaseCRx2TotalEquations,
    dnCaseCRx2SuperMsgLength]
  field_simp [sub_ne_zero.mpr hδ₁.symm, sub_ne_zero.mpr hδ₂.symm,
    sub_ne_zero.mpr hδ₁₂.symm, hε₁, hε₂]; ring

theorem dnCaseC_rx2_decodability_iff {δ₁ δ₂ ε₁ ε₂ m₁ m₂ : ℝ}
    (hδ₁ : δ₁ < 1) (hδ₂ : δ₂ < 1) (hδ₁₂ : δ₁ * δ₂ ≠ 1) (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) :
    dnCaseCRx2SuperMsgLength δ₁ ε₁ (dnCaseCPhaseIILength δ₁ δ₂ ε₁ m₂) m₂ ≤
        dnCaseCRx2TotalEquations δ₁ δ₂ ε₂
          (dnCaseCPhaseILength ε₂ m₁) (dnCaseCPhaseIILength δ₁ δ₂ ε₁ m₂) m₁ ↔
      dnCaseCPhaseILength ε₂ m₁ / (1 - δ₁ * δ₂) +
          (1 - δ₁ * δ₂) / (ε₁ * (1 - δ₂)) * dnCaseCPhaseIILength δ₁ δ₂ ε₁ m₂ ≤
        dnCaseCPhaseILength ε₂ m₁ / (ε₂ * (1 - δ₁)) +
          dnCaseCPhaseIILength δ₁ δ₂ ε₁ m₂ := by
  rw [← sub_nonneg, dnCaseC_rx2_decodability_sub_eq hδ₁.ne hδ₂.ne hδ₁₂ hε₁ hε₂,
    mul_nonneg_iff_of_pos_left (sub_pos.mpr hδ₂), sub_nonneg]

theorem dnCaseC_achieves_delayedCSITCorner {δ₁ δ₂ ε₁ ε₂ : ℝ}
    (hδ₁ : δ₁ ≠ 1) (hδ₁₂ : δ₁ * δ₂ ≠ 1)
    (hden : 1 - betaDelayed1 δ₁ δ₂ ε₂ * betaDelayed2 δ₁ δ₂ ε₁ ≠ 0) (T : ℝ) :
    dnCaseCTotalTime δ₁ δ₂ ε₁
        (T * (delayedCSITCorner δ₁ δ₂ ε₁ ε₂).1) (T * (delayedCSITCorner δ₁ δ₂ ε₁ ε₂).2) = T ∧
      dnCaseCRx2SuperMsgLength δ₁ ε₁
          (dnCaseCPhaseIILength δ₁ δ₂ ε₁ (T * (delayedCSITCorner δ₁ δ₂ ε₁ ε₂).2))
          (T * (delayedCSITCorner δ₁ δ₂ ε₁ ε₂).2) =
        dnCaseCRx2TotalEquations δ₁ δ₂ ε₂
          (dnCaseCPhaseILength ε₂ (T * (delayedCSITCorner δ₁ δ₂ ε₁ ε₂).1))
          (dnCaseCPhaseIILength δ₁ δ₂ ε₁ (T * (delayedCSITCorner δ₁ δ₂ ε₁ ε₂).2))
          (T * (delayedCSITCorner δ₁ δ₂ ε₁ ε₂).1) := by
  have h1 : 1 - δ₁ ≠ 0 := sub_ne_zero.mpr hδ₁.symm
  have h12 : 1 - δ₁ * δ₂ ≠ 0 := sub_ne_zero.mpr hδ₁₂.symm
  have h12' : 1 - δ₂ * δ₁ ≠ 0 := by rwa [mul_comm]
  set R₁ := (delayedCSITCorner δ₁ δ₂ ε₁ ε₂).1
  set R₂ := (delayedCSITCorner δ₁ δ₂ ε₁ ε₂).2
  have hhyp1 : betaDelayed1 δ₁ δ₂ ε₂ * R₁ + R₂ = 1 - δ₂ := by
    simp only [R₁, R₂, delayedCSITCorner_def, quadCorner_fst, quadCorner_snd,
      mul_div_assoc', ← add_div, div_eq_iff hden]; ring
  have hhyp2 : R₁ + betaDelayed2 δ₁ δ₂ ε₁ * R₂ = 1 - δ₁ := by
    simp only [R₁, R₂, delayedCSITCorner_def, quadCorner_fst, quadCorner_snd,
      mul_div_assoc', ← add_div, div_eq_iff hden]; ring
  rw [betaDelayed1_def] at hhyp1; rw [betaDelayed2_def] at hhyp2
  have h1' : (1 - δ₂) * ε₂ * R₁ + R₂ * (1 - δ₁ * δ₂) = (1 - δ₂) * (1 - δ₁ * δ₂) := by
    field_simp [h12, h12'] at hhyp1; linarith
  have h2' : R₁ * (1 - δ₁ * δ₂) + ε₁ * R₂ * (1 - δ₁) = (1 - δ₁) * (1 - δ₁ * δ₂) := by
    field_simp [h12, h12'] at hhyp2; linarith
  refine ⟨by dsimp only [dnCaseCTotalTime]; field_simp [h1, h12]; linear_combination T * h2', ?_⟩
  dsimp only [dnCaseCRx2SuperMsgLength, dnCaseCRx2TotalEquations, dnCaseCPhaseILength,
    dnCaseCPhaseIILength]
  field_simp [h1, h12]; linear_combination T * (1 - δ₁) * h1' - T * (1 - δ₂) * h2'

end SectionVIIIdentities

/-! ### 3. Causal ARQ pointer and finite-horizon excursion concentration -/

section ARQExcursions

/-- Causal count of prior `true` slots in a strict channel-state prefix `sp`. -/
def arqPrefixCount {T : ℕ} {t : Fin T} (sp : {ℓ : Fin T // ℓ < t} → Bool) : ℕ :=
  (Finset.univ.filter fun ℓ : {ℓ : Fin T // ℓ < t} ↦ sp ℓ = true).card
lemma arqPrefixCount_def {T : ℕ} {t : Fin T} (sp : {ℓ : Fin T // ℓ < t} → Bool) :
    arqPrefixCount sp = (Finset.univ.filter fun ℓ ↦ sp ℓ = true).card := by rfl
/-- Step index $k_t = \#\{\tau < t \mid s(\tau) = \mathrm{true}\}$ on a full sequence `s`. -/
def arqStepIndex {T : ℕ} (s : Fin T → Bool) (t : Fin T) : ℕ :=
  (Finset.univ.filter fun τ : Fin T ↦ τ < t ∧ s τ = true).card
lemma arqStepIndex_def {T : ℕ} (s : Fin T → Bool) (t : Fin T) :
    arqStepIndex s t = (Finset.univ.filter fun τ : Fin T ↦ τ < t ∧ s τ = true).card := by rfl

@[simp] theorem arqPrefixCount_statePrefix {T : ℕ} (s : Fin T → Bool) (t : Fin T) :
    arqPrefixCount (statePrefix s t) = arqStepIndex s t := by
  rw [arqPrefixCount_def, arqStepIndex_def]
  exact Finset.card_bij (fun ℓ _ ↦ ℓ.1)
    (fun ℓ hℓ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, statePrefix_apply] at hℓ ⊢
      exact ⟨ℓ.2, hℓ⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun τ hτ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      exact ⟨⟨τ, hτ.1⟩, by simp [hτ.2], rfl⟩)

theorem arqStepIndex_mono {T : ℕ} (s : Fin T → Bool) {t₁ t₂ : Fin T} (hle : t₁ ≤ t₂) :
    arqStepIndex s t₁ ≤ arqStepIndex s t₂ :=
  Finset.card_le_card fun τ hτ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact ⟨lt_of_lt_of_le hτ.1 hle, hτ.2⟩

theorem arqStepIndex_lt_of_lt_true {T : ℕ} (s : Fin T → Bool) {t₁ t₂ : Fin T}
    (hlt : t₁ < t₂) (hs : s t₁ = true) : arqStepIndex s t₁ < arqStepIndex s t₂ := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun τ hτ ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact ⟨lt_trans hτ.1 hlt, hτ.2⟩
  · have hmem : t₁ ∈ Finset.univ.filter (fun τ : Fin T ↦ τ < t₂ ∧ s τ = true) := by simp [hlt, hs]
    rw [← heq] at hmem; simp at hmem

theorem arqStepIndex_image_filter_true {T : ℕ} (s : Fin T → Bool) :
    (Finset.univ.filter fun t : Fin T ↦ s t = true).image (arqStepIndex s) =
      Finset.range (cachedBitCount s) := by
  let S := Finset.univ.filter fun t : Fin T ↦ s t = true
  have hinj : Set.InjOn (arqStepIndex s) S := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    exact (lt_trichotomy t₁ t₂).elim (fun h ↦ absurd heq (arqStepIndex_lt_of_lt_true s h ht₁).ne)
      fun h ↦ h.elim id fun hgt ↦ absurd heq.symm (arqStepIndex_lt_of_lt_true s hgt ht₂).ne
  have hsub : S.image (arqStepIndex s) ⊆ Finset.range (cachedBitCount s) := fun k hk ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [Finset.mem_range, cachedBitCount_def]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun τ hτ ↦ ?_, fun heq ↦ ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢; exact hτ.2
    · have hmem : t ∈ Finset.univ.filter (fun ℓ : Fin T ↦ s ℓ = true) := by simp [ht]
      rw [← heq] at hmem; simp at hmem
  exact Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, cachedBitCount_def])

theorem exists_unique_slot_of_lt_cachedBitCount {T : ℕ} (s : Fin T → Bool) {j : ℕ}
    (hj : j < cachedBitCount s) : ∃ t : Fin T, (s t = true ∧ arqStepIndex s t = j) ∧
      ∀ t' : Fin T, s t' = true ∧ arqStepIndex s t' = j → t' = t := by
  have hmem : j ∈ (Finset.univ.filter fun t : Fin T ↦ s t = true).image (arqStepIndex s) := by
    rw [arqStepIndex_image_filter_true]; exact Finset.mem_range.mpr hj
  obtain ⟨t, ht, hjt⟩ := Finset.mem_image.mp hmem
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  refine ⟨t, ⟨ht, hjt⟩, fun t' ⟨ht', hjt'⟩ ↦ (lt_trichotomy t' t).elim
    (fun hlt ↦ absurd (hjt'.trans hjt.symm) (arqStepIndex_lt_of_lt_true s hlt ht').ne)
    (fun h ↦ h.elim id fun hgt ↦
      absurd (hjt.trans hjt'.symm) (arqStepIndex_lt_of_lt_true s hgt ht).ne)⟩

/-- Sequential ARQ decoder extracting bit `j` from the unique slot with `s t = true` and
`arqStepIndex s t = j`. -/
noncomputable def arqDecodeSeq {T K : ℕ} (s : Fin T → Bool) (clean : Fin T → ZMod 2) :
    Fin K → ZMod 2 := fun j ↦
  if h : ∃ t : Fin T, s t = true ∧ arqStepIndex s t = j.1 then clean (Classical.choose h) else 0

theorem arqDecodeSeq_eq {T K : ℕ} {s : Fin T → Bool} {clean : Fin T → ZMod 2}
    {u : Fin K → ZMod 2} (hK : K ≤ cachedBitCount s)
    (hclean : ∀ t : Fin T, s t = true →
      clean t = if hk : arqStepIndex s t < K then u ⟨arqStepIndex s t, hk⟩ else 0) :
    arqDecodeSeq s clean = u := by
  ext j
  obtain ⟨t₀, ⟨hs₀, hk₀⟩, _⟩ := exists_unique_slot_of_lt_cachedBitCount s (j.2.trans_le hK)
  have hex : ∃ t : Fin T, s t = true ∧ arqStepIndex s t = j.1 := ⟨t₀, hs₀, hk₀⟩
  simp only [arqDecodeSeq, hex, ↓reduceDIte]
  obtain ⟨hst, hkt⟩ := Classical.choose_spec hex
  rw [hclean _ hst]; simp only [hkt, j.2, ↓reduceDIte, Fin.eta]

/-- Causal tracker recording whether `s₂` has been `true` in the current `s₁`-excursion. -/
def prevSeenS2 {T : ℕ} (s₁ s₂ : Fin T → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => if hk : k < T then (!s₁ ⟨k, hk⟩) && (prevSeenS2 s₁ s₂ k || s₂ ⟨k, hk⟩) else false
/-- Indicator of the first non-erased slot (`s₁ t || s₂ t = true`) in an `s₁`-excursion. -/
def arqFirstAny {T : ℕ} (s₁ s₂ : Fin T → Bool) (t : Fin T) : Bool :=
  !prevSeenS2 s₁ s₂ t.1 && (s₁ t || s₂ t)
/-- Indicator of the first `s₂ = true` slot in an `s₁`-excursion. -/
def arqFirstS2 {T : ℕ} (s₁ s₂ : Fin T → Bool) (t : Fin T) : Bool :=
  !prevSeenS2 s₁ s₂ t.1 && s₂ t

private lemma prevSeenS2_iff {T : ℕ} (s₁ s₂ : Fin T → Bool) :
    ∀ k : ℕ, k ≤ T → (prevSeenS2 s₁ s₂ k = true ↔
      ∃ τ : Fin T, τ.1 < k ∧ s₂ τ = true ∧ ∀ u : Fin T, τ.1 ≤ u.1 → u.1 < k → s₁ u = false)
  | 0, _ => by simp [prevSeenS2]
  | k + 1, hk1 => by
    have hk : k < T := Nat.lt_of_succ_le hk1
    simp only [prevSeenS2, hk, ↓reduceDIte, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_true, prevSeenS2_iff s₁ s₂ k hk.le]
    refine ⟨?_, ?_⟩
    · rintro ⟨hsk, ⟨τ, hτk, hs2τ, hall⟩ | hs2k⟩
      · exact ⟨τ, Nat.lt_succ_of_lt hτk, hs2τ, fun u h1 h2 ↦
          (Nat.lt_succ_iff_lt_or_eq.mp h2).elim (hall u h1) fun heq ↦
            (Fin.ext heq : u = ⟨k, hk⟩) ▸ hsk⟩
      · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hs2k, fun u h1 h2 ↦
          (Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp h2) h1) : u = ⟨k, hk⟩) ▸ hsk⟩
    · rintro ⟨τ, hτk1, hs2τ, hall⟩
      exact ⟨hall ⟨k, hk⟩ (Nat.le_of_lt_succ hτk1) (Nat.lt_succ_self k),
        (Nat.lt_succ_iff_lt_or_eq.mp hτk1).elim
          (fun hlt ↦ Or.inl ⟨τ, hlt, hs2τ, fun u h1 h2 ↦ hall u h1 (Nat.lt_succ_of_lt h2)⟩)
          (fun heq ↦ Or.inr ((Fin.ext heq : τ = ⟨k, hk⟩) ▸ hs2τ))⟩

private lemma arqStepIndex_eq_iff_of_le {T : ℕ} (s₁ : Fin T → Bool) {τ t : Fin T} (hle : τ ≤ t) :
    arqStepIndex s₁ τ = arqStepIndex s₁ t ↔
      ∀ u : Fin T, τ.1 ≤ u.1 → u.1 < t.1 → s₁ u = false := by
  refine ⟨fun heq u h1 h2 ↦ ?_, fun hall ↦ le_antisymm (arqStepIndex_mono s₁ hle) ?_⟩
  · cases hsu : s₁ u with
    | false => rfl
    | true => have := arqStepIndex_mono s₁ h1; have := arqStepIndex_lt_of_lt_true s₁ h2 hsu; omega
  · refine Finset.card_le_card fun u hu ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨by by_contra hnot; have hf := hall u (Nat.le_of_not_lt hnot) hu.1; simp [hu.2] at hf,
      hu.2⟩

theorem prevSeenS2_eq_true_iff_excursion {T : ℕ} (s₁ s₂ : Fin T → Bool) (t : Fin T) :
    prevSeenS2 s₁ s₂ t.1 = true ↔
      ∃ τ : Fin T, τ < t ∧ arqStepIndex s₁ τ = arqStepIndex s₁ t ∧ s₂ τ = true := by
  rw [prevSeenS2_iff s₁ s₂ t.1 t.2.le]
  exact ⟨fun ⟨τ, hlt, hs2, hall⟩ ↦ ⟨τ, hlt,
    (arqStepIndex_eq_iff_of_le s₁ (le_of_lt hlt)).mpr hall, hs2⟩,
    fun ⟨τ, hlt, heq, hs2⟩ ↦ ⟨τ, hlt, hs2, (arqStepIndex_eq_iff_of_le s₁ (le_of_lt hlt)).mp heq⟩⟩

theorem arqFirstS2_unique_in_excursion {T : ℕ} (s₁ s₂ : Fin T → Bool) {t₁ t₂ : Fin T}
    (hk : arqStepIndex s₁ t₁ = arqStepIndex s₁ t₂)
    (h1 : arqFirstS2 s₁ s₂ t₁ = true) (h2 : arqFirstS2 s₁ s₂ t₂ = true) : t₁ = t₂ := by
  simp only [arqFirstS2, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · have hp := (prevSeenS2_eq_true_iff_excursion s₁ s₂ t₂).mpr ⟨t₁, hlt, hk, h1.2⟩
    rw [h2.1] at hp; exact Bool.noConfusion hp
  · rfl
  · have hp := (prevSeenS2_eq_true_iff_excursion s₁ s₂ t₁).mpr ⟨t₂, hgt, hk.symm, h2.2⟩
    rw [h1.1] at hp; exact Bool.noConfusion hp

theorem exists_s2_iff_exists_arqFirstS2 {T : ℕ} (s₁ s₂ : Fin T → Bool) (j : ℕ) :
    (∃ t : Fin T, arqStepIndex s₁ t = j ∧ s₂ t = true) ↔
      (∃ t : Fin T, arqStepIndex s₁ t = j ∧ arqFirstS2 s₁ s₂ t = true) := by
  refine ⟨fun ⟨t₀, ht₀⟩ ↦ ?_, fun ⟨t, hk, hf⟩ ↦ ⟨t, hk, by
    simp only [arqFirstS2, Bool.and_eq_true] at hf; exact hf.2⟩⟩
  let A := Finset.univ.filter fun t : Fin T ↦ arqStepIndex s₁ t = j ∧ s₂ t = true
  have hne : A.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩⟩
  have htMin := Finset.min'_mem A hne
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at htMin
  refine ⟨A.min' hne, htMin.1, ?_⟩
  simp only [arqFirstS2, Bool.and_eq_true, Bool.not_eq_true']; refine ⟨?_, htMin.2⟩
  by_contra hprev
  obtain ⟨τ, hlt, hkτ, hs2τ⟩ :=
    (prevSeenS2_eq_true_iff_excursion s₁ s₂ (A.min' hne)).mp (Bool.eq_true_of_not_eq_false hprev)
  exact not_le_of_gt hlt (Finset.min'_le A τ
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkτ.trans htMin.1, hs2τ⟩))

theorem card_excursions_s2_eq_card_arqFirstS2 {T : ℕ} (s₁ s₂ : Fin T → Bool) (m : ℕ) :
    ((Finset.range m).filter fun j ↦ ∃ t : Fin T, arqStepIndex s₁ t = j ∧ s₂ t = true).card =
      (Finset.univ.filter fun t : Fin T ↦ arqStepIndex s₁ t < m ∧ arqFirstS2 s₁ s₂ t = true).card :=
  (Finset.card_bij (fun t _ ↦ arqStepIndex s₁ t)
    (fun t ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at ht ⊢
      exact ⟨ht.1, (exists_s2_iff_exists_arqFirstS2 s₁ s₂ _).mpr ⟨t, rfl, ht.2⟩⟩)
    (fun t₁ ht₁ t₂ ht₂ heq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      exact arqFirstS2_unique_in_excursion s₁ s₂ heq ht₁.2 ht₂.2)
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨t, rfl, hf⟩ := (exists_s2_iff_exists_arqFirstS2 s₁ s₂ j).mp hj.2
      exact ⟨t, by simp [hj.1, hf], rfl⟩)).symm

private lemma card_arqFirstAny_bounds {T : ℕ} (s₁ s₂ : Fin T → Bool) (m : ℕ) :
    let cAny := (Finset.univ.filter fun t : Fin T ↦
      arqStepIndex s₁ t < m ∧ arqFirstAny s₁ s₂ t = true).card
    ((min m (cachedBitCount s₁) : ℕ) : ℝ) ≤ (cAny : ℝ) ∧
      (cAny : ℝ) ≤ ((min m (cachedBitCount s₁) : ℕ) : ℝ) + 1 := by
  intro cAny
  let cnt : ℕ → ℕ := fun k ↦ (Finset.univ.filter fun τ : Fin T ↦ τ.1 < k ∧ s₁ τ = true).card
  let pot : ℕ → ℝ := fun k ↦ if cnt k < m ∧ prevSeenS2 s₁ s₂ k = true then 1 else 0
  have hcnt_eq (t : Fin T) : cnt t.1 = arqStepIndex s₁ t := rfl
  have hcnt_step (t : Fin T) : cnt (t.1 + 1) = cnt t.1 + if s₁ t then 1 else 0 := by
    by_cases hs : s₁ t = true
    · have heq : (Finset.univ.filter fun τ : Fin T ↦ τ.1 < t.1 + 1 ∧ s₁ τ = true) =
          insert t (Finset.univ.filter fun τ : Fin T ↦ τ.1 < t.1 ∧ s₁ τ = true) := by
        ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        refine ⟨fun ⟨h1, h2⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp h1).elim (fun hlt ↦ Or.inr ⟨hlt, h2⟩)
          (fun heq' ↦ Or.inl (Fin.ext heq')), ?_⟩
        rintro (rfl | ⟨hlt, h2⟩)
        · exact ⟨Nat.lt_succ_self _, hs⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, h2⟩
      simp only [cnt, heq, hs, ↓reduceIte]; exact Finset.card_insert_of_notMem (by simp)
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, add_zero, cnt]
      refine congrArg Finset.card (Finset.filter_congr fun τ _ ↦
        ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨Nat.lt_succ_of_lt h1, h2⟩⟩)
      exact (Nat.lt_succ_iff_lt_or_eq.mp h1).elim id fun heq' ↦ absurd (Fin.ext heq' ▸ h2) hs
  have hstep (t : Fin T) :
      (if arqStepIndex s₁ t < m ∧ arqFirstAny s₁ s₂ t = true then (1 : ℝ) else 0) -
        (if arqStepIndex s₁ t < m ∧ s₁ t = true then 1 else 0) = pot (t.1 + 1) - pot t.1 := by
    by_cases hkm : arqStepIndex s₁ t < m
    · by_cases hs1 : s₁ t = true <;> by_cases hp : prevSeenS2 s₁ s₂ t.1 = true <;>
        by_cases hs2 : s₂ t = true <;>
        simp [pot, hcnt_step, hcnt_eq, arqFirstAny, prevSeenS2, t.2, hkm, hs1, hp, hs2]
    · have hkm' : ¬(arqStepIndex s₁ t + (if s₁ t = true then 1 else 0) < m) := by omega
      simp [pot, hcnt_step, hcnt_eq, hkm, hkm']
  have htel : ∑ t : Fin T, (pot (t.1 + 1) - pot t.1) = pot T - pot 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ pot (k + 1) - pot k) T]; exact Finset.sum_range_sub pot T
  have hs1_card : (Finset.univ.filter fun t : Fin T ↦
      arqStepIndex s₁ t < m ∧ s₁ t = true).card = min m (cachedBitCount s₁) := by
    let S1 := Finset.univ.filter fun t : Fin T ↦ arqStepIndex s₁ t < m ∧ s₁ t = true
    have himg : S1.image (arqStepIndex s₁) = Finset.range (min m (cachedBitCount s₁)) := by
      ext j
      simp only [S1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range, lt_min_iff]
      refine ⟨fun ⟨t, ⟨hjm, hst⟩, hjt⟩ ↦ ⟨hjt ▸ hjm, ?_⟩, fun ⟨hjm, hjc⟩ ↦ ?_⟩
      · have hm : j ∈ (Finset.univ.filter fun u : Fin T ↦ s₁ u = true).image (arqStepIndex s₁) :=
          Finset.mem_image.mpr ⟨t, by simp [hst], hjt⟩
        rwa [arqStepIndex_image_filter_true, Finset.mem_range] at hm
      · obtain ⟨t, ⟨hst, hjt⟩, _⟩ := exists_unique_slot_of_lt_cachedBitCount s₁ hjc
        exact ⟨t, ⟨hjt ▸ hjm, hst⟩, hjt⟩
    have hinj : Set.InjOn (arqStepIndex s₁) S1 := fun t₁ ht₁ t₂ ht₂ heq ↦ by
      simp only [S1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exact absurd heq (arqStepIndex_lt_of_lt_true s₁ hlt ht₁.2).ne
      · rfl
      · exact absurd heq.symm (arqStepIndex_lt_of_lt_true s₁ hgt ht₂.2).ne
    rw [← Finset.card_range (min m (cachedBitCount s₁)), ← himg, Finset.card_image_of_injOn hinj]
  have hsum := Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) ↦ hstep t
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, hs1_card, htel] at hsum
  have hp0 : pot 0 = 0 := by simp [pot, prevSeenS2]
  have hpT : 0 ≤ pot T ∧ pot T ≤ 1 := by dsimp only [pot]; split_ifs <;> norm_num
  exact ⟨by linarith [hpT.1], by linarith [hpT.2]⟩

private lemma sum_iidBernoulliPMF_decomp_coord {T : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (t₀ : Fin T) (F : (Fin T → Bool) → ℝ) :
    ∑ s : Fin T → Bool, (iidBernoulliPMF T δ hδ0 hδ1 s).toReal * F s =
      ∑ s : Fin T → Bool, (iidBernoulliPMF T δ hδ0 hδ1 s).toReal *
        ((1 - δ) * F (Function.update s t₀ true) + δ * F (Function.update s t₀ false)) := by
  classical
  let e : (Bool × ({t : Fin T // t ≠ t₀} → Bool)) ≃ (Fin T → Bool) :=
    { toFun := fun p t ↦ if h : t = t₀ then p.1 else p.2 ⟨t, h⟩
      invFun := fun s ↦ (s t₀, fun u ↦ s u.1)
      left_inv := fun ⟨b, r⟩ ↦ Prod.ext (by simp) (by ext u; simp [u.2])
      right_inv := fun s ↦ by ext t; by_cases h : t = t₀ <;> simp [h] }
  have hprob (b : Bool) (r : {t : Fin T // t ≠ t₀} → Bool) :
      (iidBernoulliPMF T δ hδ0 hδ1 (e (b, r))).toReal = (if b then 1 - δ else δ) *
        ∏ u : {t : Fin T // t ≠ t₀}, (bernoulliBoolPMF δ hδ0 hδ1 (r u)).toReal := by
    rw [iidBernoulliPMF_apply, ENNReal.toReal_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀)]
    congr 1
    · cases b <;> simp [e] <;> linarith
    · refine Finset.prod_bij (fun t ht ↦ ⟨t, (Finset.mem_erase.mp ht).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
        (fun u _ ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, rfl⟩)
        (fun t ht ↦ by simp [e, (Finset.mem_erase.mp ht).1])
  have hupd (b b' : Bool) (r : {t : Fin T // t ≠ t₀} → Bool) :
      Function.update (e (b, r)) t₀ b' = e (b', r) := by
    ext t; by_cases h : t = t₀ <;> simp [Function.update, e, h]
  conv_lhs => rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp_rw [hprob, hupd]; rw [Fintype.sum_bool, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]; ring

private lemma arqStepIndex_update_of_le {T : ℕ} (s : Fin T → Bool) {t t₀ : Fin T}
    (hle : t ≤ t₀) (b : Bool) : arqStepIndex (Function.update s t₀ b) t = arqStepIndex s t := by
  simp only [arqStepIndex_def]
  exact congrArg Finset.card (Finset.filter_congr fun τ _ ↦
    and_congr_right fun hlt ↦ by simp [(lt_of_lt_of_le hlt hle).ne])
private lemma prevSeenS2_update_of_le {T : ℕ} (s₁ s₂ : Fin T → Bool) (t₀ : Fin T)
    (b₁ b₂ : Bool) : ∀ k : ℕ, k ≤ t₀.1 →
      prevSeenS2 (Function.update s₁ t₀ b₁) (Function.update s₂ t₀ b₂) k = prevSeenS2 s₁ s₂ k
  | 0, _ => rfl
  | k + 1, hk1 => by
    have hkT : k < T := lt_of_lt_of_le hk1 t₀.2.le
    have hne : (⟨k, hkT⟩ : Fin T) ≠ t₀ := Fin.ne_of_lt hk1
    simp only [prevSeenS2, hkT, ↓reduceDIte, Function.update_of_ne hne,
      prevSeenS2_update_of_le s₁ s₂ t₀ b₁ b₂ k (Nat.le_of_succ_le hk1)]
private lemma arqFirstS2_update_of_lt {T : ℕ} (s₁ s₂ : Fin T → Bool) {t₁ t₂ : Fin T}
    (hlt : t₁ < t₂) (b₁ b₂ : Bool) :
    arqFirstS2 (Function.update s₁ t₂ b₁) (Function.update s₂ t₂ b₂) t₁ = arqFirstS2 s₁ s₂ t₁ := by
  simp only [arqFirstS2, prevSeenS2_update_of_le s₁ s₂ t₂ b₁ b₂ t₁.1 hlt.le,
    Function.update_of_ne hlt.ne]
private lemma arqFirstAny_update_of_lt {T : ℕ} (s₁ s₂ : Fin T → Bool) {t₁ t₂ : Fin T}
    (hlt : t₁ < t₂) (b₁ b₂ : Bool) :
    arqFirstAny (Function.update s₁ t₂ b₁) (Function.update s₂ t₂ b₂) t₁ =
      arqFirstAny s₁ s₂ t₁ := by
  simp only [arqFirstAny, prevSeenS2_update_of_le s₁ s₂ t₂ b₁ b₂ t₁.1 hlt.le,
    Function.update_of_ne hlt.ne]
private lemma arqFirstS2_update_self {T : ℕ} (s₁ s₂ : Fin T → Bool) (t : Fin T) (b₁ b₂ : Bool) :
    arqFirstS2 (Function.update s₁ t b₁) (Function.update s₂ t b₂) t =
      (!prevSeenS2 s₁ s₂ t.1 && b₂) := by
  simp only [arqFirstS2, prevSeenS2_update_of_le s₁ s₂ t b₁ b₂ t.1 le_rfl, Function.update_self]
private lemma arqFirstAny_update_self {T : ℕ} (s₁ s₂ : Fin T → Bool) (t : Fin T) (b₁ b₂ : Bool) :
    arqFirstAny (Function.update s₁ t b₁) (Function.update s₂ t b₂) t =
      (!prevSeenS2 s₁ s₂ t.1 && (b₁ || b₂)) := by
  simp only [arqFirstAny, prevSeenS2_update_of_le s₁ s₂ t b₁ b₂ t.1 le_rfl, Function.update_self]

/-- **Finite-horizon ARQ excursion concentration**: under independent `iidBernoulliPMF T δ₁` and
`iidBernoulliPMF T δ₂` (`δ₁ < 1`), the probability that
$\bigl|\#\{j < m \mid \exists t,\, k_t = j \land s_2(t)\} -
\frac{1 - \delta_2}{1 - \delta_1 \delta_2} \min(m, \#\{t \mid s_1(t)\})\bigr| \ge \Delta + 1$ is
at most $T / \Delta^2$. -/
theorem arq_excursion_s2_chebyshev {T : ℕ} {δ₁ δ₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (m : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    let q : ℝ := (1 - δ₂) / (1 - δ₁ * δ₂)
    ∑ s₁ : Fin T → Bool, (iidBernoulliPMF T δ₁ hδ₁0 hδ₁1.le s₁).toReal *
      ∑ s₂ : Fin T → Bool, (iidBernoulliPMF T δ₂ hδ₂0 hδ₂1 s₂).toReal *
        (if Δ + 1 ≤ |((((Finset.range m).filter fun j ↦
              ∃ t : Fin T, arqStepIndex s₁ t = j ∧ s₂ t = true).card : ℝ) -
            q * ((min m (cachedBitCount s₁) : ℕ) : ℝ))| then 1 else 0) ≤ (T : ℝ) / Δ ^ 2 := by
  intro q
  have h12_pos : 0 < 1 - δ₁ * δ₂ := by nlinarith
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hδ₂1) h12_pos.le
  have hq1 : q ≤ 1 := (div_le_one h12_pos).mpr (by nlinarith)
  let W : (Fin T → Bool) → (Fin T → Bool) → Fin T → ℝ := fun s₁ s₂ t ↦ if arqStepIndex s₁ t < m
    then (if arqFirstS2 s₁ s₂ t then 1 else 0) - q * (if arqFirstAny s₁ s₂ t then 1 else 0) else 0
  have hW_sq (s₁ s₂ : Fin T → Bool) (t : Fin T) : (W s₁ s₂ t) ^ 2 ≤ 1 := by
    dsimp only [W]; split_ifs <;> nlinarith
  have hW_upd_lt (s₁ s₂ : Fin T → Bool) {t₁ t₂ : Fin T} (hlt : t₁ < t₂) (b₁ b₂ : Bool) :
      W (Function.update s₁ t₂ b₁) (Function.update s₂ t₂ b₂) t₁ = W s₁ s₂ t₁ := by
    simp only [W, arqStepIndex_update_of_le s₁ hlt.le b₁,
      arqFirstS2_update_of_lt s₁ s₂ hlt b₁ b₂, arqFirstAny_update_of_lt s₁ s₂ hlt b₁ b₂]
  have horth {t₁ t₂ : Fin T} (hlt : t₁ < t₂) :
      ∑ s₁, (iidBernoulliPMF T δ₁ hδ₁0 hδ₁1.le s₁).toReal *
        ∑ s₂, (iidBernoulliPMF T δ₂ hδ₂0 hδ₂1 s₂).toReal * (W s₁ s₂ t₁ * W s₁ s₂ t₂) = 0 := by
    have hs2 (s₁ : Fin T → Bool) :
        ∑ s₂, (iidBernoulliPMF T δ₂ hδ₂0 hδ₂1 s₂).toReal * (W s₁ s₂ t₁ * W s₁ s₂ t₂) =
          ∑ s₂, (iidBernoulliPMF T δ₂ hδ₂0 hδ₂1 s₂).toReal * (W s₁ s₂ t₁ *
            ((1 - δ₂) * W s₁ (Function.update s₂ t₂ true) t₂ +
              δ₂ * W s₁ (Function.update s₂ t₂ false) t₂)) := by
      rw [sum_iidBernoulliPMF_decomp_coord hδ₂0 hδ₂1 t₂ (fun s₂ ↦ W s₁ s₂ t₁ * W s₁ s₂ t₂)]
      refine Finset.sum_congr rfl fun s₂ _ ↦ congrArg _ ?_
      have h1 := hW_upd_lt s₁ s₂ hlt (s₁ t₂) true; have h2 := hW_upd_lt s₁ s₂ hlt (s₁ t₂) false
      rw [Function.update_eq_self] at h1 h2; rw [h1, h2]; ring
    simp_rw [hs2, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s₂ _ ↦ ?_
    simp_rw [← mul_assoc, mul_comm _ ((iidBernoulliPMF T δ₂ hδ₂0 hδ₂1 s₂).toReal), mul_assoc,
      ← Finset.mul_sum]
    refine mul_eq_zero_of_right _ ?_
    rw [sum_iidBernoulliPMF_decomp_coord hδ₁0 hδ₁1.le t₂]
    refine Finset.sum_eq_zero fun s₁ _ ↦ mul_eq_zero_of_right _ ?_
    have hstep (b₁ b₂ : Bool) :
        W (Function.update s₁ t₂ b₁) (Function.update s₂ t₂ b₂) t₂ =
          if arqStepIndex s₁ t₂ < m then
            (if (!prevSeenS2 s₁ s₂ t₂.1 && b₂) = true then 1 else 0) -
              q * (if (!prevSeenS2 s₁ s₂ t₂.1 && (b₁ || b₂)) = true then 1 else 0) else 0 := by
      simp only [W, arqStepIndex_update_of_le s₁ le_rfl,
        arqFirstS2_update_self, arqFirstAny_update_self]
    have hu1 : W (Function.update s₁ t₂ true) s₂ t₁ = W s₁ s₂ t₁ := by
      simpa using hW_upd_lt s₁ s₂ hlt true (s₂ t₂)
    have hu2 : W (Function.update s₁ t₂ false) s₂ t₁ = W s₁ s₂ t₁ := by
      simpa using hW_upd_lt s₁ s₂ hlt false (s₂ t₂)
    rw [hu1, hu2, hstep, hstep, hstep, hstep]
    by_cases hkm : arqStepIndex s₁ t₂ < m
    · simp only [hkm, ↓reduceIte]
      cases prevSeenS2 s₁ s₂ t₂.1
      · simp only [Bool.not_false, Bool.true_and, Bool.or_true, Bool.or_false, ↓reduceIte,
          Bool.false_eq_true]; dsimp only [q]; field_simp [h12_pos.ne']; ring
      · simp
    · simp [hkm]
  have hcov (t₁ t₂ : Fin T) (hne : t₁ ≠ t₂) :
      ∑ s₁, (iidBernoulliPMF T δ₁ hδ₁0 hδ₁1.le s₁).toReal *
        ∑ s₂, (iidBernoulliPMF T δ₂ hδ₂0 hδ₂1 s₂).toReal * (W s₁ s₂ t₁ * W s₁ s₂ t₂) = 0 :=
    (lt_trichotomy t₁ t₂).elim horth fun h ↦
      h.elim (fun heq ↦ absurd heq hne) fun hgt ↦ by simp_rw [mul_comm (W _ _ t₁)]; exact horth hgt
  have hvar : ∑ s₁, (iidBernoulliPMF T δ₁ hδ₁0 hδ₁1.le s₁).toReal *
      ∑ s₂, (iidBernoulliPMF T δ₂ hδ₂0 hδ₂1 s₂).toReal * (∑ t : Fin T, W s₁ s₂ t) ^ 2 ≤
      (T : ℝ) := by
    have hswap : ∑ s₁, (iidBernoulliPMF T δ₁ hδ₁0 hδ₁1.le s₁).toReal *
        ∑ s₂, (iidBernoulliPMF T δ₂ hδ₂0 hδ₂1 s₂).toReal * (∑ t : Fin T, W s₁ s₂ t) ^ 2 =
        ∑ t₁ : Fin T, ∑ t₂ : Fin T, ∑ s₁, (iidBernoulliPMF T δ₁ hδ₁0 hδ₁1.le s₁).toReal *
          ∑ s₂, (iidBernoulliPMF T δ₂ hδ₂0 hδ₂1 s₂).toReal * (W s₁ s₂ t₁ * W s₁ s₂ t₂) := by
      have hexp (s₁ s₂ : Fin T → Bool) :
          (iidBernoulliPMF T δ₂ hδ₂0 hδ₂1 s₂).toReal * (∑ t : Fin T, W s₁ s₂ t) ^ 2 =
            ∑ t₁ : Fin T, ∑ t₂ : Fin T,
              (iidBernoulliPMF T δ₂ hδ₂0 hδ₂1 s₂).toReal * (W s₁ s₂ t₁ * W s₁ s₂ t₂) := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t₁ _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [hexp]
      have hs2_swap (s₁ : Fin T → Bool) :
          (iidBernoulliPMF T δ₁ hδ₁0 hδ₁1.le s₁).toReal *
            ∑ s₂, ∑ t₁ : Fin T, ∑ t₂ : Fin T,
              (iidBernoulliPMF T δ₂ hδ₂0 hδ₂1 s₂).toReal * (W s₁ s₂ t₁ * W s₁ s₂ t₂) =
          ∑ t₁ : Fin T, ∑ t₂ : Fin T, (iidBernoulliPMF T δ₁ hδ₁0 hδ₁1.le s₁).toReal *
            ∑ s₂, (iidBernoulliPMF T δ₂ hδ₂0 hδ₂1 s₂).toReal * (W s₁ s₂ t₁ * W s₁ s₂ t₂) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_comm, Finset.mul_sum]
      simp_rw [hs2_swap]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap]
    refine (Finset.sum_le_sum fun t₁ _ ↦ ?_).trans (by simp : ∑ _t₁ : Fin T, (1 : ℝ) ≤ (T : ℝ))
    rw [Finset.sum_eq_single t₁ (fun t₂ _ hne ↦ hcov t₁ t₂ (Ne.symm hne))
      (fun h ↦ absurd (Finset.mem_univ t₁) h)]
    simp_rw [← sq]
    refine (Finset.sum_le_sum fun s₁ _ ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun s₂ _ ↦ mul_le_mul_of_nonneg_left (hW_sq s₁ s₂ t₁)
        ENNReal.toReal_nonneg) ENNReal.toReal_nonneg).trans ?_
    simp_rw [mul_one, (iidBernoulliPMF T δ₂ hδ₂0 hδ₂1).sum_toReal_eq_one, mul_one,
      (iidBernoulliPMF T δ₁ hδ₁0 hδ₁1.le).sum_toReal_eq_one]; exact le_rfl
  have hpt (s₁ s₂ : Fin T → Bool) :
      Δ ^ 2 * (if Δ + 1 ≤ |((((Finset.range m).filter fun j ↦
            ∃ t : Fin T, arqStepIndex s₁ t = j ∧ s₂ t = true).card : ℝ) -
          q * ((min m (cachedBitCount s₁) : ℕ) : ℝ))| then (1 : ℝ) else 0) ≤
        (∑ t : Fin T, W s₁ s₂ t) ^ 2 := by
    split_ifs with hge
    · rw [mul_one]; rw [card_excursions_s2_eq_card_arqFirstS2] at hge
      have hsumW : ∑ t : Fin T, W s₁ s₂ t =
          ((Finset.univ.filter fun t : Fin T ↦
            arqStepIndex s₁ t < m ∧ arqFirstS2 s₁ s₂ t = true).card : ℝ) -
          q * ((Finset.univ.filter fun t : Fin T ↦
            arqStepIndex s₁ t < m ∧ arqFirstAny s₁ s₂ t = true).card : ℝ) := by
        have hsplit (t : Fin T) : W s₁ s₂ t =
            (if arqStepIndex s₁ t < m ∧ arqFirstS2 s₁ s₂ t = true then (1 : ℝ) else 0) -
            q * (if arqStepIndex s₁ t < m ∧ arqFirstAny s₁ s₂ t = true then 1 else 0) := by
          by_cases h1 : arqStepIndex s₁ t < m <;> by_cases h2 : arqFirstS2 s₁ s₂ t = true <;>
            by_cases h3 : arqFirstAny s₁ s₂ t = true <;>
            simp only [W, h1, h2, h3, and_self, and_false, false_and, Bool.false_eq_true,
              ↓reduceIte, sub_zero, mul_zero]
        simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
      obtain ⟨hlow, hhigh⟩ := card_arqFirstAny_bounds s₁ s₂ m
      set cS2 : ℝ := ((Finset.univ.filter fun t : Fin T ↦
        arqStepIndex s₁ t < m ∧ arqFirstS2 s₁ s₂ t = true).card : ℝ)
      set mMin : ℝ := ((min m (cachedBitCount s₁) : ℕ) : ℝ)
      have habs : Δ ≤ |∑ t : Fin T, W s₁ s₂ t| := by
        rcases le_or_gt (cS2 - q * mMin) 0 with hneg | hpos
        · rw [abs_of_nonpos hneg] at hge
          exact (by rw [hsumW]; nlinarith : Δ ≤ -(∑ t : Fin T, W s₁ s₂ t)).trans (neg_le_abs _)
        · rw [abs_of_pos hpos] at hge
          exact (by rw [hsumW]; nlinarith : Δ ≤ ∑ t : Fin T, W s₁ s₂ t).trans (le_abs_self _)
      rw [← sq_abs (∑ t : Fin T, W s₁ s₂ t)]; exact pow_le_pow_left₀ hΔ.le habs 2
    · rw [mul_zero]; exact sq_nonneg _
  rw [le_div_iff₀ (pow_pos hΔ 2), mul_comm _ (Δ ^ 2), Finset.mul_sum]
  refine (Finset.sum_le_sum fun s₁ _ ↦ ?_).trans hvar
  rw [← mul_assoc, mul_comm (Δ ^ 2), mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s₂ _ ↦ ?_) ENNReal.toReal_nonneg
  rw [← mul_assoc, mul_comm (Δ ^ 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hpt s₁ s₂) ENNReal.toReal_nonneg

end ARQExcursions

end Papers.arxiv_2105_00323

end
