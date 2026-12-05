module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. M. B. Nascimento, "Multiple Phase
   Transitions for an Infinite System of Spiking Neurons", arXiv:2102.03416,
   https://arxiv.org/abs/2102.03416, DOI: https://doi.org/10.1007/s10955-022-02931-5. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ContactProcessPhaseTransition.TreeGeometry
public import Papers.arxiv_2102_03416.BinaryCoupling

import Mathlib.Data.Int.Interval
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Renewal.Excess.Memoryless

/-!
# Integer Line Embedding, Good Intervals, and Deterministic Front Propagation

This module sets up the canonical embedding `ℤ ↪g 𝕋_d`, good interval configurations on `ℤ`,
front arrival times `frontTime`, and deterministic block-renormalization propagation lemmas for
`etaBoxProcess` on `intGraph`.

## Main declarations

* `Papers.«arxiv-2102.03416».intGraph`, `intToRegularTreeEmb`, `intToRegularTreeEmb_zero`,
  `intGraph_degree_le`: integer line graph and its canonical embedding into `regularTreeGraph d`.
* `Papers.«arxiv-2102.03416».IsGoodInterval`, `restrictBinary`, `spatialBox`: good intervals,
  restricted binary configurations, and finite spatial boxes on `ℤ`.
* `Papers.«arxiv-2102.03416».frontFirstArrivalAfter`, `frontTime`,
  `frontFirstArrivalAfter_eq_add_renewalExcess`, `frontTime_neuronBefore_le_iff`: deterministic
  one-step and multi-step front arrival times.
* `Papers.«arxiv-2102.03416».etaBoxProcess_block_goodInterval`,
  `Papers.«arxiv-2102.03416».etaBoxProcess_origin_visit`,
  `Papers.«arxiv-2102.03416».etaBoxProcess_unitConfig_goodInterval`: finite-box good-interval
  propagation and origin activation lemmas.

## Source correspondence

* `main.tex`: Section `\label{SEC3}`, Proposition `\label{prop4}`
  (line embedding and deterministic Bramson–Durrett block propagation).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_03416

/-! ### Part 1: Integer Line Graph and Embedding into Regular Trees -/

/-- Canonical nearest-neighbor integer line graph $\mathbb{Z}$. -/
abbrev intGraph : SimpleGraph ℤ := SimpleGraph.intLineGraph

/-- Canonical induced graph embedding `intGraph ↪g regularTreeGraph d` for `d ≥ 2`, sending `0` to
`regularTreeRoot d`. -/
def intToRegularTreeEmb {d : ℕ} (hd : 2 ≤ d) : intGraph ↪g regularTreeGraph d :=
  SimpleGraph.intLineToRegularTreeEmbedding hd

/-- Definitional expansion of `intToRegularTreeEmb`. -/
theorem intToRegularTreeEmb_def {d : ℕ} (hd : 2 ≤ d) :
    intToRegularTreeEmb hd = SimpleGraph.intLineToRegularTreeEmbedding hd := by
  unfold intToRegularTreeEmb; rfl

/-- The embedding `intToRegularTreeEmb hd` sends `0` to `regularTreeRoot d`. -/
@[simp]
theorem intToRegularTreeEmb_zero {d : ℕ} (hd : 2 ≤ d) :
    intToRegularTreeEmb hd 0 = regularTreeRoot d := by
  rw [intToRegularTreeEmb_def]; exact SimpleGraph.intLineToRegularTreeEmbedding_zero hd

/-- Adjacency characterization in `intGraph`. -/
theorem intGraph_adj_iff {x y : ℤ} : intGraph.Adj x y ↔ y = x + 1 ∨ y = x - 1 :=
  SimpleGraph.intLineGraph_adj_iff_eq_add_or_sub x y

/-- Uniform degree bound `intGraph.degree x ≤ 2`. -/
theorem intGraph_degree_le (x : ℤ) : intGraph.degree x ≤ 2 :=
  (SimpleGraph.intLineGraph_degree x).le

/-! ### Part 2: Good Intervals, Good Spans, and Deterministic Front Dynamics -/

/-- An interval `[a, b]` is good in `ξ` if no two adjacent vertices in `[a, b]` are both `0`. -/
def IsGoodInterval (a b : ℤ) (ξ : NeuronConfig ℤ) : Prop :=
  ∀ x : ℤ, a ≤ x → x + 1 ≤ b → 1 ≤ ξ x ∨ 1 ≤ ξ (x + 1)

/-- Definitional characterization of `IsGoodInterval`. -/
theorem isGoodInterval_iff (a b : ℤ) (ξ : NeuronConfig ℤ) :
    IsGoodInterval a b ξ ↔ ∀ x : ℤ, a ≤ x → x + 1 ≤ b → 1 ≤ ξ x ∨ 1 ≤ ξ (x + 1) :=
  Iff.rfl

private def GoodSpan (a b : ℤ) (ξ : NeuronConfig ℤ) : Prop :=
  a ≤ b ∧ 1 ≤ ξ a ∧ 1 ≤ ξ b ∧ IsGoodInterval a b ξ

/-- Monotonicity of `IsGoodInterval` under pointwise configuration ordering. -/
theorem isGoodInterval_mono_config {a b : ℤ} {ξ₁ ξ₂ : NeuronConfig ℤ} (hle : ξ₁ ≤ ξ₂)
    (hg : IsGoodInterval a b ξ₁) : IsGoodInterval a b ξ₂ := fun x h1 h2 ↦
  (hg x h1 h2).imp (fun h ↦ h.trans (hle x)) (fun h ↦ h.trans (hle (x + 1)))

/-- Restriction of `IsGoodInterval` to a subinterval `[a₂, b₂] ⊆ [a₁, b₁]`. -/
theorem isGoodInterval_subinterval {a₁ a₂ b₁ b₂ : ℤ} {ξ : NeuronConfig ℤ}
    (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) (hg : IsGoodInterval a₁ b₁ ξ) : IsGoodInterval a₂ b₂ ξ :=
  fun x hx1 hx2 ↦ hg x (ha.trans hx1) (hx2.trans hb)

private lemma exists_goodSpan_of_isGoodInterval {a b : ℤ} {ξ : NeuronConfig ℤ}
    (hab : a + 3 ≤ b) (hg : IsGoodInterval a b ξ) :
    ∃ a' b' : ℤ, (a' = a ∨ a' = a + 1) ∧ (b' = b - 1 ∨ b' = b) ∧ GoodSpan a' b' ξ := by
  obtain ⟨a', ha', hξa⟩ : ∃ a', (a' = a ∨ a' = a + 1) ∧ 1 ≤ ξ a' :=
    (hg a le_rfl (by omega)).elim (fun h ↦ ⟨a, .inl rfl, h⟩) (fun h ↦ ⟨a + 1, .inr rfl, h⟩)
  obtain ⟨b', hb', hξb⟩ : ∃ b', (b' = b - 1 ∨ b' = b) ∧ 1 ≤ ξ b' :=
    (hg (b - 1) (by omega) (by omega)).elim (fun h ↦ ⟨b - 1, .inl rfl, h⟩)
      (fun h ↦ ⟨b, .inr rfl, by simpa using h⟩)
  exact ⟨a', b', ha', hb', by omega, hξa, hξb, isGoodInterval_subinterval (by omega) (by omega) hg⟩

/-- Binary truncation of a configuration `ξ` to a finite set `I`. -/
def restrictBinary (I : Finset ℤ) (ξ : NeuronConfig ℤ) : NeuronConfig ℤ :=
  Finsupp.onFinset I (fun x ↦ if x ∈ I ∧ 1 ≤ ξ x then 1 else 0) fun _ hx ↦ by
    split_ifs at hx with h <;> [exact h.1; exact absurd rfl hx]

/-- Basic properties of `restrictBinary (Finset.Icc a b) ξ`. -/
theorem restrictBinary_props (a b : ℤ) (ξ : NeuronConfig ℤ) :
    (∀ x, restrictBinary (Finset.Icc a b) ξ x ≤ 1) ∧ restrictBinary (Finset.Icc a b) ξ ≤ ξ ∧
    (restrictBinary (Finset.Icc a b) ξ).support ⊆ Finset.Icc a b ∧
    (IsGoodInterval a b ξ → IsGoodInterval a b (restrictBinary (Finset.Icc a b) ξ)) := by
  have hap (x : ℤ) :
      restrictBinary (Finset.Icc a b) ξ x = if x ∈ Finset.Icc a b ∧ 1 ≤ ξ x then 1 else 0 := rfl
  refine ⟨fun x ↦ by rw [hap]; split_ifs <;> omega,
    fun x ↦ by rw [hap]; split_ifs with h <;> [exact h.2; exact Nat.zero_le _],
    fun x hx ↦ by rw [Finsupp.mem_support_iff, hap] at hx; split_ifs at hx with h <;> tauto,
    fun hg x hx1 hx2 ↦ (hg x hx1 hx2).imp
      (fun h ↦ by rw [hap, ite_eq_left ⟨Finset.mem_Icc.mpr ⟨hx1, by omega⟩, h⟩])
      (fun h ↦ by rw [hap, ite_eq_left ⟨Finset.mem_Icc.mpr ⟨by omega, hx2⟩, h⟩])⟩

private lemma goodSpan_etaSpikeJumpOn {L R a b i : ℤ} {ξ : NeuronConfig ℤ}
    (hL : L + 1 < a) (hR : b < R - 1) (hi : i ∈ Finset.Ioo L R) (hg : GoodSpan a b ξ) :
    GoodSpan (if i = a then a - 1 else a) (if i = b then b + 1 else b)
      (etaSpikeJumpOn intGraph (Finset.Ioo L R) i ξ) := by
  rcases hg with ⟨hab, hξa, hξb, hgood⟩
  by_cases hξi : 1 ≤ ξ i
  · have hval (j : ℤ) : etaSpikeJumpOn intGraph (Finset.Ioo L R) i ξ j =
        if j = i then 0 else if j ∈ Finset.Ioo L R ∧ intGraph.Adj i j then 1 else ξ j := by
      rw [etaSpikeJumpOn_apply, ite_eq_left ⟨hi, hξi⟩]
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    have h1_ne {j : ℤ} (hji : j ≠ i) (hj : 1 ≤ ξ j) :
        1 ≤ etaSpikeJumpOn intGraph (Finset.Ioo L R) i ξ j := by
      rw [hval j, ite_eq_right hji]; split_ifs <;> omega
    have h1_adj {j : ℤ} (hjW : j ∈ Finset.Ioo L R) (hadj : intGraph.Adj i j) :
        1 ≤ etaSpikeJumpOn intGraph (Finset.Ioo L R) i ξ j := by
      rw [hval j, ite_eq_right (intGraph.ne_of_adj hadj).symm, ite_eq_left ⟨hjW, hadj⟩]
    refine ⟨by split_ifs <;> omega, ?_, ?_, fun x hx1 hx2 ↦ ?_⟩
    · split_ifs with hia <;> [exact h1_adj (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
        (hia ▸ intGraph_adj_iff.mpr (.inr rfl)); exact h1_ne (Ne.symm hia) hξa]
    · split_ifs with hib <;> [exact h1_adj (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
        (hib ▸ intGraph_adj_iff.mpr (.inl rfl)); exact h1_ne (Ne.symm hib) hξb]
    · have hiW := Finset.mem_Ioo.mp hi
      by_cases hxi : x = i
      · exact .inr (h1_adj (Finset.mem_Ioo.mpr ⟨by omega, by split_ifs at hx2 <;> omega⟩)
          (intGraph_adj_iff.mpr (.inl (by omega))))
      · by_cases hx1i : x + 1 = i
        · exact .inl (h1_adj (Finset.mem_Ioo.mpr ⟨by split_ifs at hx1 <;> omega, by omega⟩)
            (intGraph_adj_iff.mpr (.inr (by omega))))
        · exact (hgood x (by split_ifs at hx1 <;> omega) (by split_ifs at hx2 <;> omega)).imp
            (h1_ne hxi) (h1_ne hx1i)
  · rw [etaSpikeJumpOn_of_eq_zero intGraph (Finset.Ioo L R) (by omega),
      ite_eq_right (by rintro rfl; exact hξi hξa), ite_eq_right (by rintro rfl; exact hξi hξb)]
    exact ⟨hab, hξa, hξb, hgood⟩

private lemma streamArrival_one_eq (n : ℕ) (w : ℕ → ℝ) :
    streamArrival 1 n w = (arrival streamCoord (n + 1) w : ℝ) := by
  rw [streamArrival_def, ite_eq_left one_pos, div_one, ← coe_arrival_streamCoord]

/-- First arrival time of a rate-`1` Poisson stream strictly after time `s`. -/
def frontFirstArrivalAfter (s : ℝ) (w : ℕ → ℝ) : ℝ :=
  streamArrival 1 (renewalCountNat streamCoord s.toNNReal w) w

/-- Definitional expansion of `frontFirstArrivalAfter`. -/
theorem frontFirstArrivalAfter_def (s : ℝ) (w : ℕ → ℝ) :
    frontFirstArrivalAfter s w = streamArrival 1 (renewalCountNat streamCoord s.toNNReal w) w := by
  unfold frontFirstArrivalAfter; rfl

/-- Deterministic sequential front propagation time along `(b₀, b₀ + step, ...)` for `r` steps. -/
def frontTime (ω : NeuronClockSample ℤ) (b₀ step : ℤ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => frontFirstArrivalAfter (frontTime ω b₀ step r) (ω (.inl (b₀ + (r : ℤ) * step)))

/-- `frontTime` at step `0` is `0`. -/
@[simp]
theorem frontTime_zero (ω : NeuronClockSample ℤ) (b₀ step : ℤ) :
    frontTime ω b₀ step 0 = 0 := by
  unfold frontTime; rfl

/-- Recursive step identity for `frontTime`. -/
@[simp]
theorem frontTime_succ (ω : NeuronClockSample ℤ) (b₀ step : ℤ) (r : ℕ) :
    frontTime ω b₀ step (r + 1) =
      frontFirstArrivalAfter (frontTime ω b₀ step r) (ω (.inl (b₀ + (r : ℤ) * step))) := by
  conv_lhs => unfold frontTime

/-- `frontTime` is always nonnegative. -/
theorem frontTime_nonneg (ω : NeuronClockSample ℤ) (b₀ step : ℤ) (r : ℕ) :
    0 ≤ frontTime ω b₀ step r := by
  cases r with
  | zero => simp
  | succ _ =>
    rw [frontTime_succ, frontFirstArrivalAfter_def, streamArrival_one_eq]
    exact NNReal.coe_nonneg _

/-- Excess-time decomposition for `frontFirstArrivalAfter`. -/
theorem frontFirstArrivalAfter_eq_add_renewalExcess {s : ℝ} (hs : 0 ≤ s) {w : ℕ → ℝ}
    (hlim : Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop) :
    frontFirstArrivalAfter s w = s + (renewalExcess streamCoord s.toNNReal w : ℝ) := by
  rw [frontFirstArrivalAfter_def, streamArrival_one_eq, ← add_renewalExcess hlim s.toNNReal,
    NNReal.coe_add, Real.coe_toNNReal s hs]

private lemma frontTime_le_shift {ω : NeuronClockSample ℤ}
    (hlim : ∀ c, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop) (b₀ step : ℤ) (r : ℕ) :
    frontTime ω (b₀ + step) step r ≤ frontTime ω b₀ step (r + 1) := by
  induction r with
  | zero => exact frontTime_nonneg ω b₀ step 1
  | succ r ih =>
    let c : NeuronClockIndex ℤ := .inl (b₀ + ((r + 1 : ℕ) : ℤ) * step)
    rw [frontTime_succ, frontTime_succ,
      show b₀ + step + (r : ℤ) * step = b₀ + ((r + 1 : ℕ) : ℤ) * step by push_cast; ring,
      frontFirstArrivalAfter_def, frontFirstArrivalAfter_def,
      streamArrival_one_eq, streamArrival_one_eq]
    exact NNReal.coe_le_coe.mpr (monotone_arrival (T := streamCoord) (ω c) (Nat.add_le_add_right
      ((le_renewalCountNat_iff (hlim c)).mpr
        (((le_renewalCountNat_iff (hlim c)).mp le_rfl).trans (Real.toNNReal_le_toNNReal ih))) 1))

private lemma frontFirstArrivalAfter_le_of_lt {s : ℝ} (hs : 0 ≤ s) {w : ℕ → ℝ}
    (hlim : Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop)
    {n : ℕ} (hlt : s < streamArrival 1 n w) :
    frontFirstArrivalAfter s w ≤ streamArrival 1 n w := by
  rw [frontFirstArrivalAfter_def, streamArrival_one_eq]; rw [streamArrival_one_eq] at hlt ⊢
  refine NNReal.coe_le_coe.mpr (monotone_arrival (T := streamCoord) w (Nat.add_le_add_right ?_ 1))
  by_contra hgt
  have := NNReal.coe_le_coe.mpr ((le_renewalCountNat_iff hlim).mp
    (by omega : n + 1 ≤ renewalCountNat streamCoord s.toNNReal w))
  rw [Real.coe_toNNReal s hs] at this; linarith

private lemma strictMono_frontTime {ω : NeuronClockSample ℤ}
    (hlim : ∀ c : NeuronClockIndex ℤ, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop)
    (b₀ step : ℤ) : StrictMono (frontTime ω b₀ step) := strictMono_nat_of_lt_succ fun _ ↦ by
  rw [frontTime_succ,
    frontFirstArrivalAfter_eq_add_renewalExcess (frontTime_nonneg _ _ _ _) (hlim _)]
  exact lt_add_of_pos_right _ (NNReal.coe_pos.mpr (renewalExcess_pos (hlim _) _))

private lemma tendsto_arrival_streamBefore (T : ℝ≥0) (w : ℕ → ℝ) :
    Tendsto (fun n ↦ arrival streamCoord n (streamBefore T w)) atTop atTop :=
  tendsto_arrival_atTop_of_frequently_le (a := (1 : ℝ≥0)) one_pos <| Filter.frequently_atTop.mpr
    fun n ↦ ⟨max n (renewalCountNat streamCoord T w), le_max_left _ _, by
      rw [streamCoord_apply, streamBefore_apply, ite_eq_right (not_lt.mpr (le_max_right _ _)),
        ← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [T.coe_nonneg]), NNReal.coe_one]
      linarith [T.coe_nonneg]⟩

private lemma arrival_streamBefore_eq_of_le (T : ℝ≥0) (w : ℕ → ℝ) {n : ℕ}
    (hn : n ≤ renewalCountNat streamCoord T w) :
    arrival streamCoord n (streamBefore T w) = arrival streamCoord n w := by
  rw [arrival_def, arrival_def]
  exact Finset.sum_congr rfl fun _ hk ↦ by
    rw [streamCoord_apply, streamBefore_apply,
      ite_eq_left ((Finset.mem_range.mp hk).trans_le hn), Real.toNNReal_coe]

private lemma renewalCountNat_streamBefore_eq {s T : ℝ≥0} (hsT : s ≤ T) {w : ℕ → ℝ}
    (hlim : Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop) :
    renewalCountNat streamCoord s (streamBefore T w) = renewalCountNat streamCoord s w := by
  let m := renewalCountNat streamCoord T w; let n₀ := renewalCountNat streamCoord s w
  have hn₀m : n₀ ≤ m :=
    (le_renewalCountNat_iff hlim).mpr (((le_renewalCountNat_iff hlim).mp le_rfl).trans hsT)
  have hlim' := tendsto_arrival_streamBefore T w
  refine le_antisymm ?_ ((le_renewalCountNat_iff hlim').mpr (by
    rw [arrival_streamBefore_eq_of_le T w hn₀m]; exact (le_renewalCountNat_iff hlim).mp le_rfl))
  by_contra hgt
  have hle := (le_renewalCountNat_iff hlim').mp
    (by omega : n₀ + 1 ≤ renewalCountNat streamCoord s (streamBefore T w))
  by_cases hlt : n₀ < m
  · rw [arrival_streamBefore_eq_of_le T w (Nat.succ_le_of_lt hlt)] at hle
    have := (le_renewalCountNat_iff hlim).mpr hle; omega
  · rw [show n₀ = m by omega, arrival_succ, arrival_streamBefore_eq_of_le T w le_rfl,
      streamCoord_apply, streamBefore_apply, ite_eq_right (lt_irrefl m)] at hle
    have hreal := NNReal.coe_le_coe.mpr hle
    rw [NNReal.coe_add, Real.coe_toNNReal _ (by linarith [T.coe_nonneg])] at hreal
    linarith [(show (s : ℝ) ≤ (T : ℝ) from hsT), (arrival streamCoord m w).coe_nonneg]

/-- Zero-th increment of `streamBefore T.toNNReal w` under nonexplosiveness. -/
theorem streamBefore_zero_eq {T : ℝ} (hT : 0 ≤ T) {w : ℕ → ℝ}
    (hlim : Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop) :
    streamBefore T.toNNReal w 0 = if w 0 ≤ T then ((w 0).toNNReal : ℝ) else T + 1 := by
  have h1_iff : 0 < renewalCountNat streamCoord T.toNNReal w ↔ w 0 ≤ T := by
    rw [Nat.pos_iff_ne_zero, ← Nat.one_le_iff_ne_zero, le_renewalCountNat_iff hlim]
    simp only [arrival_def, Finset.range_one, Finset.sum_singleton, streamCoord_apply]
    exact ⟨fun h ↦ if hp : 0 ≤ w 0 then by
        have := NNReal.coe_le_coe.mpr h
        rwa [Real.coe_toNNReal _ hp, Real.coe_toNNReal T hT] at this
      else by linarith, fun h ↦ Real.toNNReal_le_toNNReal h⟩
  rw [streamBefore_apply, streamCoord_apply, Real.coe_toNNReal T hT]
  by_cases h0 : w 0 ≤ T <;> [rw [ite_eq_left (h1_iff.mpr h0), ite_eq_left h0];
    rw [ite_eq_right (mt h1_iff.mp h0), ite_eq_right h0]]

/-- Equivalence `T < streamBefore T.toNNReal w 0 ↔ T < w 0`. -/
theorem streamBefore_zero_gt_iff {T : ℝ} (hT : 0 ≤ T) {w : ℕ → ℝ}
    (hlim : Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop) :
    T < streamBefore T.toNNReal w 0 ↔ T < w 0 := by
  rw [streamBefore_zero_eq hT hlim]; split_ifs with h
  · have hcoe : ((w 0).toNNReal : ℝ) ≤ T := by
      have := NNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal h)
      rwa [Real.coe_toNNReal T hT] at this
    exact ⟨fun hc ↦ absurd hc (not_lt.mpr hcoe), fun hc ↦ absurd hc (not_lt.mpr h)⟩
  · exact ⟨fun _ ↦ not_le.mp h, fun _ ↦ by linarith⟩

/-- Open-interval equivalence for `streamBefore T.toNNReal w 0` inside `[0, T]`. -/
theorem streamBefore_zero_mem_Ioo_iff {u v T : ℝ} (hu : 0 ≤ u) (hT : 0 ≤ T) (hvT : v ≤ T)
    {w : ℕ → ℝ} (hlim : Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop) :
    (u < streamBefore T.toNNReal w 0 ∧ streamBefore T.toNNReal w 0 < v) ↔ (u < w 0 ∧ w 0 < v) := by
  rw [streamBefore_zero_eq hT hlim]; split_ifs with h
  · by_cases hp : 0 ≤ w 0
    · rw [Real.coe_toNNReal _ hp]
    · rw [Real.toNNReal_of_nonpos (le_of_not_ge hp), NNReal.coe_zero]
      constructor <;> rintro ⟨_, _⟩ <;> linarith
  · constructor <;> rintro ⟨_, _⟩ <;> linarith

/-- Equivalence and agreement of `frontTime` under `neuronBefore γ T`. -/
theorem frontTime_neuronBefore_le_iff {γ T : ℝ} (hT : 0 ≤ T) {ω : NeuronClockSample ℤ}
    (hlim : ∀ c : NeuronClockIndex ℤ, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop)
    (b₀ step : ℤ) (r : ℕ) :
    (frontTime (neuronBefore γ T ω) b₀ step r ≤ T ↔ frontTime ω b₀ step r ≤ T) ∧
    (frontTime ω b₀ step r ≤ T →
      frontTime (neuronBefore γ T ω) b₀ step r = frontTime ω b₀ step r) := by
  induction r with
  | zero => simp [hT]
  | succ r ih =>
    have hlim' : ∀ c, Tendsto (fun n ↦ arrival streamCoord n (neuronBefore γ T ω c)) atTop atTop :=
      fun c ↦ by rcases c with _ | ⟨_, _⟩ <;> exact tendsto_arrival_streamBefore _ _
    set s := frontTime ω b₀ step r; set w := ω (.inl (b₀ + (r : ℤ) * step))
    have heq_of_le (hle : frontTime ω b₀ step (r + 1) ≤ T) :
        frontTime (neuronBefore γ T ω) b₀ step (r + 1) = frontTime ω b₀ step (r + 1) := by
      have hr := (strictMono_frontTime hlim b₀ step (Nat.lt_succ_self r)).le.trans hle
      rw [frontTime_succ, frontTime_succ, ih.2 hr, neuronBefore_inl,
        frontFirstArrivalAfter_def, frontFirstArrivalAfter_def,
        renewalCountNat_streamBefore_eq (Real.toNNReal_le_toNNReal hr) (hlim _),
        streamArrival_one_eq, streamArrival_one_eq]
      rw [frontTime_succ, frontFirstArrivalAfter_def, streamArrival_one_eq] at hle
      rw [arrival_streamBefore_eq_of_le T.toNNReal w ((le_renewalCountNat_iff (hlim _)).mpr
        (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal T hT]; exact hle))]
    refine ⟨⟨fun hle' ↦ ?_, fun hle ↦ (heq_of_le hle).le.trans hle⟩, heq_of_le⟩
    have hr := ih.1.mp ((strictMono_frontTime hlim' b₀ step (Nat.lt_succ_self r)).le.trans hle')
    by_contra hgt; push Not at hgt
    rw [frontTime_succ, ih.2 hr, neuronBefore_inl, frontFirstArrivalAfter_def,
      renewalCountNat_streamBefore_eq (Real.toNNReal_le_toNNReal hr) (hlim _),
      streamArrival_one_eq] at hle'
    have hn₀m : renewalCountNat streamCoord s.toNNReal w ≤
        renewalCountNat streamCoord T.toNNReal w := (le_renewalCountNat_iff (hlim _)).mpr
      (((le_renewalCountNat_iff (hlim _)).mp le_rfl).trans (Real.toNNReal_le_toNNReal hr))
    have heq : renewalCountNat streamCoord s.toNNReal w =
        renewalCountNat streamCoord T.toNNReal w := by
      by_contra hne
      have hreal := NNReal.coe_le_coe.mpr ((le_renewalCountNat_iff (hlim _)).mp
        (by omega : renewalCountNat streamCoord s.toNNReal w + 1 ≤
          renewalCountNat streamCoord T.toNNReal w))
      rw [Real.coe_toNNReal T hT] at hreal
      rw [frontTime_succ, frontFirstArrivalAfter_def, streamArrival_one_eq] at hgt; linarith
    rw [heq, arrival_succ, arrival_streamBefore_eq_of_le T.toNNReal w le_rfl,
      streamCoord_apply, streamBefore_apply, ite_eq_right (lt_irrefl _), NNReal.coe_add,
      Real.coe_toNNReal _ (by linarith [T.toNNReal.coe_nonneg]), Real.coe_toNNReal T hT] at hle'
    linarith [(arrival streamCoord (renewalCountNat streamCoord T.toNNReal w) w).coe_nonneg]

private lemma streamArrival_one_zero_eq {w : ℕ → ℝ} (h0 : 0 < w 0) :
    streamArrival 1 0 w = w 0 := by
  rw [streamArrival_def, ite_eq_left one_pos, streamPartialSum_succ, streamPartialSum_zero,
    zero_add, max_eq_left h0.le, div_one]

private lemma le_streamArrival_one {w : ℕ → ℝ} (h0 : 0 < w 0) (n : ℕ) :
    w 0 ≤ streamArrival 1 n w := by
  rw [← streamArrival_one_zero_eq h0, streamArrival_one_eq, streamArrival_one_eq]
  exact NNReal.coe_le_coe.mpr
    (monotone_arrival (T := streamCoord) w (Nat.succ_le_succ (Nat.zero_le n)))

private lemma etaBoxLeakEvents_eq_empty_of_first_gt {γ T : ℝ} (hγ : 0 < γ) (W : Finset ℤ)
    {ω : NeuronClockSample ℤ} (hpos : ∀ c k, 0 < ω c k)
    (hgt : ∀ i ∈ W, γ * T < ω (.inr (i, 0)) 0) :
    etaBoxLeakEvents γ W ω T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ hp ↦ by
  obtain ⟨i, hi, n, _, rfl, _, hle⟩ := mem_etaBoxLeakEvents_iff.mp hp
  have hmono : ω (.inr (i, 0)) 0 / γ ≤ streamArrival γ n (ω (.inr (i, 0))) := by
    rw [streamArrival_def, ite_eq_left hγ]; refine div_le_div_of_nonneg_right ?_ hγ.le
    have := le_streamArrival_one (hpos (.inr (i, 0)) 0) n
    rwa [streamArrival_def, ite_eq_left one_pos, div_one] at this
  linarith [(lt_div_iff₀ hγ).mpr (by linarith [hgt i hi] : T * γ < ω (.inr (i, 0)) 0)]

private def sortedBoxSpikes {V : Type*} [DecidableEq V] (γ : ℝ) (W : Finset V)
    (ω : NeuronClockSample V) (t : ℝ) : List (NeuronClockIndex V × ℕ) :=
  let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
  (boxSpikeEvents W ω t).sort (· ≤ ·)

private lemma mem_sortedBoxSpikes_iff {V : Type*} [DecidableEq V] (γ : ℝ) (W : Finset V)
    (ω : NeuronClockSample V) (t : ℝ) (p : NeuronClockIndex V × ℕ) :
    p ∈ sortedBoxSpikes γ W ω t ↔ p ∈ boxSpikeEvents W ω t :=
  let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
  (boxSpikeEvents W ω t).mem_sort (· ≤ ·)

private lemma etaBoxProcess_eq_foldl_sortedBoxSpikes {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] {γ : ℝ} {W : Finset V} (η : NeuronConfig V) {ω : NeuronClockSample V}
    {t : ℝ} (hnoLeak : etaBoxLeakEvents γ W ω t = ∅) :
    etaBoxProcess G γ W η ω t = (sortedBoxSpikes γ W ω t).foldl (applyEtaBoxEvent G W) η := by
  rw [etaBoxProcess_def, hnoLeak, Finset.union_empty]; rfl

private lemma sortedBoxSpikes_split {V : Type*} [DecidableEq V] {γ : ℝ} {ω : NeuronClockSample V}
    (hlim : ∀ c : NeuronClockIndex V, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop)
    (W : Finset V) {s t : ℝ} (hst : s ≤ t) :
    ∃ l_mid, sortedBoxSpikes γ W ω t = sortedBoxSpikes γ W ω s ++ l_mid ∧
      ∀ p, p ∈ l_mid ↔ p ∈ boxSpikeEvents W ω t ∧ s < clockArrivalTime γ ω p := by
  let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
  classical
  let E := boxSpikeEvents W ω t; let P (p : NeuronClockIndex V × ℕ) := clockArrivalTime γ ω p ≤ s
  have hlt (a b : NeuronClockIndex V × ℕ) (ha : P a) (hb : ¬ P b) : a < b := by
    let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
    have hk : neuronEventKey γ ω a < neuronEventKey γ ω b := by
      rcases a with ⟨_ | ⟨_, _⟩, _⟩ <;> rcases b with ⟨_ | ⟨_, _⟩, _⟩ <;>
        exact Prod.Lex.lt_iff.mpr (.inl (lt_of_le_of_lt ha (not_le.mp hb)))
    exact lt_of_le_of_ne hk.le fun h ↦ by
      have := injective_neuronEventKey γ ω h; subst this; linarith [not_le.mp hb]
  let L := (E.filter P).sort (· ≤ ·) ++ (E.filter fun a ↦ ¬ P a).sort (· ≤ ·)
  have hsplit : E.sort (· ≤ ·) = L := by
    have hto : L.toFinset = E := by ext x; simp [L]; tauto
    conv_lhs => rw [← hto]
    exact (List.toFinset_sort (· ≤ ·) (List.nodup_append.mpr ⟨Finset.sort_nodup _ _,
      Finset.sort_nodup _ _, fun _ ha _ hb hab ↦ by
        subst hab; exact (Finset.mem_filter.mp (((E.filter fun x ↦ ¬ P x).mem_sort _).mp hb)).2
          (Finset.mem_filter.mp (((E.filter P).mem_sort _).mp ha)).2⟩)).mpr
      (List.pairwise_append.mpr ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _, fun a ha b hb ↦
        (hlt a b (Finset.mem_filter.mp (((E.filter P).mem_sort _).mp ha)).2
          (Finset.mem_filter.mp (((E.filter fun x ↦ ¬ P x).mem_sort _).mp hb)).2).le⟩)
  have hE1 : E.filter P = boxSpikeEvents W ω s := by
    ext p; simp only [E, P, Finset.mem_filter, mem_boxSpikeEvents_le_iff hlim]
    exact ⟨fun ⟨⟨i, hi, n, hEq, h0, _⟩, hle⟩ ↦ ⟨i, hi, n, hEq, h0, by subst hEq; exact hle⟩,
      fun ⟨i, hi, n, hEq, h0, hle⟩ ↦ ⟨⟨i, hi, n, hEq, h0, hle.trans hst⟩, by subst hEq; exact hle⟩⟩
  exact ⟨(E.filter fun a ↦ ¬ P a).sort (· ≤ ·),
    by rw [sortedBoxSpikes, sortedBoxSpikes, ← hE1]; exact hsplit,
    fun p ↦ by rw [(E.filter fun a ↦ ¬ P a).mem_sort (· ≤ ·), Finset.mem_filter]; simp [P, E]⟩

private lemma pairwise_lt_sortedBoxSpikes {V : Type*} [DecidableEq V] {γ : ℝ}
    {ω : NeuronClockSample V}
    (hdist : ∀ (i j : V) (n m : ℕ), i ≠ j →
      streamArrival 1 n (ω (.inl i)) ≠ streamArrival 1 m (ω (.inl j)))
    (hpos : ∀ c k, 0 < ω c k) (W : Finset V) (t : ℝ) :
    (sortedBoxSpikes γ W ω t).Pairwise
      (fun p q ↦ clockArrivalTime 1 ω p < clockArrivalTime 1 ω q) := by
  let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
  refine (((boxSpikeEvents W ω t).pairwise_sort (· ≤ ·)).and
    ((boxSpikeEvents W ω t).sort_nodup (· ≤ ·))).imp_of_mem fun {p q} hp hq ⟨hle, hne⟩ ↦ ?_
  obtain ⟨i, _, n, _, rfl, _⟩ :=
    mem_boxSpikeEvents_iff.mp ((boxSpikeEvents W ω t).mem_sort _ |>.mp hp)
  obtain ⟨j, _, m, _, rfl, _⟩ :=
    mem_boxSpikeEvents_iff.mp ((boxSpikeEvents W ω t).mem_sort _ |>.mp hq)
  have hle_arr : clockArrivalTime γ ω (.inl i, n) ≤ clockArrivalTime γ ω (.inl j, m) := by
    let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
    exact (Prod.Lex.toLex_le_toLex.mp (show neuronEventKey γ ω _ ≤ _ from hle)).elim
      le_of_lt (fun h ↦ le_of_eq h.1)
  refine lt_of_le_of_ne hle_arr (if hij : i = j then by
    subst hij
    have hsm : StrictMono fun k ↦ streamArrival 1 k (ω (Sum.inl i)) :=
      strictMono_nat_of_lt_succ fun k ↦ by
        rw [streamArrival_one_eq, streamArrival_one_eq, NNReal.coe_lt_coe,
          arrival_succ (T := streamCoord) (k + 1)]
        exact lt_add_of_pos_right _ (Real.toNNReal_pos.mpr (hpos (.inl i) (k + 1)))
    exact (lt_or_gt_of_ne fun h ↦ hne (congrArg (Prod.mk (Sum.inl i)) h)).elim
      (fun h ↦ (hsm h).ne) (fun h ↦ (hsm h).ne')
  else hdist i j n m hij)

private def trackSpan : ℤ × ℤ → List (NeuronClockIndex ℤ × ℕ) → ℤ × ℤ
  | ab, [] => ab
  | (a, b), p :: l => match p.1 with
    | .inl i => trackSpan (if i = a then a - 1 else a, if i = b then b + 1 else b) l
    | .inr _ => trackSpan (a, b) l

private lemma trackSpan_append (ab : ℤ × ℤ) (l₁ l₂ : List (NeuronClockIndex ℤ × ℕ)) :
    trackSpan ab (l₁ ++ l₂) = trackSpan (trackSpan ab l₁) l₂ := by
  induction l₁ generalizing ab with
  | nil => rfl
  | cons p _ ih => rcases ab with ⟨_, _⟩; rcases p with ⟨_ | ⟨_, _⟩, _⟩ <;> exact ih _

private lemma trackSpan_mono (ab : ℤ × ℤ) (l : List (NeuronClockIndex ℤ × ℕ)) :
    (trackSpan ab l).1 ≤ ab.1 ∧ ab.2 ≤ (trackSpan ab l).2 := by
  induction l generalizing ab with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons p _ ih =>
    rcases ab with ⟨a, b⟩; rcases p with ⟨i | ⟨_, _⟩, _⟩
    · have h := ih (if i = a then a - 1 else a, if i = b then b + 1 else b)
      exact ⟨h.1.trans (by split_ifs <;> omega), le_trans (by split_ifs <;> omega) h.2⟩
    · exact ih (a, b)

private lemma trackSpan_right_ge_of_mem {ab : ℤ × ℤ} {b : ℤ} {n : ℕ}
    {l : List (NeuronClockIndex ℤ × ℕ)} (hb : b ≤ ab.2) (hmem : (.inl b, n) ∈ l) :
    b + 1 ≤ (trackSpan ab l).2 := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
  rw [trackSpan_append]; have h1 := hb.trans (trackSpan_mono ab l₁).2
  rcases hEq : trackSpan ab l₁ with ⟨a₁, b₁⟩; rw [hEq] at h1
  dsimp only [trackSpan]; exact le_trans (by split_ifs <;> omega) (trackSpan_mono _ l₂).2

private lemma trackSpan_left_le_of_mem {ab : ℤ × ℤ} {a : ℤ} {n : ℕ}
    {l : List (NeuronClockIndex ℤ × ℕ)} (ha : ab.1 ≤ a) (hmem : (.inl a, n) ∈ l) :
    (trackSpan ab l).1 ≤ a - 1 := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
  rw [trackSpan_append]; have h1 := (trackSpan_mono ab l₁).1.trans ha
  rcases hEq : trackSpan ab l₁ with ⟨a₁, b₁⟩; rw [hEq] at h1
  dsimp only [trackSpan]; exact (trackSpan_mono _ l₂).1.trans (by split_ifs <;> omega)

private lemma foldl_containment_dir {ω : NeuronClockSample ℤ}
    (hlim : ∀ c : NeuronClockIndex ℤ, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop)
    (W : Finset ℤ) (c₀ dir : ℤ) (hdir : dir = 1 ∨ dir = -1) (T : ℝ) :
    ∀ (l : List (NeuronClockIndex ℤ × ℕ)) (ξ : NeuronConfig ℤ) (s : ℝ), 0 ≤ s → s ≤ T →
      l.Pairwise (fun p q ↦ clockArrivalTime 1 ω p < clockArrivalTime 1 ω q) →
      (∀ p ∈ l, ∃ i ∈ W, ∃ n, p = (.inl i, n) ∧ s < streamArrival 1 n (ω (.inl i)) ∧
        streamArrival 1 n (ω (.inl i)) ≤ T) →
      (∀ r : ℕ, 1 ≤ r → 1 ≤ ξ (c₀ + (r : ℤ) * dir) → frontTime ω c₀ dir r ≤ s) →
      ∀ r : ℕ, 1 ≤ r → 1 ≤ (l.foldl (applyEtaBoxEvent intGraph W) ξ) (c₀ + (r : ℤ) * dir) →
        frontTime ω c₀ dir r ≤ T := by
  intro l; induction l with
  | nil => exact fun _ _ _ hsT _ _ hR r hr h1 ↦ (hR r hr h1).trans hsT
  | cons p l ih =>
    intro ξ s hs _ hpair hmem hR
    obtain ⟨i, hiW, n, rfl, hsp, hpT⟩ := hmem p List.mem_cons_self
    set τ := streamArrival 1 n (ω (.inl i))
    refine ih _ τ (hs.trans hsp.le) hpT (List.pairwise_cons.mp hpair).2 (fun q hq ↦ ?_)
      fun r hr h1 ↦ ?_
    · obtain ⟨j, hjW, m, rfl, _, hqT⟩ := hmem q (List.mem_cons_of_mem _ hq)
      exact ⟨j, hjW, m, rfl, (List.pairwise_cons.mp hpair).1 (.inl j, m) hq, hqT⟩
    · rw [applyEtaBoxEvent_inl, etaSpikeJumpOn_apply] at h1
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at h1
      split_ifs at h1 with hact heq hadj
      · omega
      · rcases (by rcases hdir with rfl | rfl <;>
            rcases intGraph_adj_iff.mp hadj.2 with h | h <;> omega :
            i = c₀ + ((r - 1 : ℕ) : ℤ) * dir ∨ i = c₀ + ((r + 1 : ℕ) : ℤ) * dir) with hprev | hnext
        · have hft : frontTime ω c₀ dir (r - 1) < τ := by
            cases hr1 : r - 1 with
            | zero => rw [frontTime_zero]; exact hs.trans_lt hsp
            | succ m =>
              exact (hR (m + 1) (Nat.succ_pos m)
                ((show i = c₀ + ((m + 1 : ℕ) : ℤ) * dir by rw [hprev, hr1]) ▸ hact.2)).trans_lt hsp
          rw [show r = (r - 1) + 1 by omega, frontTime_succ, ← hprev]
          exact frontFirstArrivalAfter_le_of_lt (frontTime_nonneg ω c₀ dir (r - 1)) (hlim _) hft
        · exact (strictMono_frontTime hlim c₀ dir (Nat.lt_succ_self r)).le.trans
            ((hR (r + 1) (by omega) (hnext ▸ hact.2)).trans hsp.le)
      · exact (hR r hr h1).trans hsp.le
      · exact (hR r hr h1).trans hsp.le

private lemma goodSpan_foldl_of_contained {L R : ℤ} :
    ∀ (l : List (NeuronClockIndex ℤ × ℕ)) (a b : ℤ) (ξ : NeuronConfig ℤ), GoodSpan a b ξ →
      (∀ p ∈ l, ∃ i ∈ Finset.Ioo L R, ∃ n, p = (.inl i, n)) →
      (∀ l₁ l₂, l = l₁ ++ l₂ →
        (l₁.foldl (applyEtaBoxEvent intGraph (Finset.Ioo L R)) ξ).support ⊆
          Finset.Ioo (L + 1) (R - 1)) →
      GoodSpan (trackSpan (a, b) l).1 (trackSpan (a, b) l).2
        (l.foldl (applyEtaBoxEvent intGraph (Finset.Ioo L R)) ξ) := by
  intro l; induction l with
  | nil => exact fun _ _ _ hg _ _ ↦ hg
  | cons p l ih =>
    intro a b ξ hg hmem hsupp; obtain ⟨i, hi, n, rfl⟩ := hmem p List.mem_cons_self
    have hξ := hsupp [] ((.inl i, n) :: l) rfl
    have ha := Finset.mem_Ioo.mp (hξ (Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hg.2.1)))
    have hb := Finset.mem_Ioo.mp
      (hξ (Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hg.2.2.1)))
    rw [List.foldl_cons, applyEtaBoxEvent_inl]; dsimp only [trackSpan]
    exact ih _ _ _ (goodSpan_etaSpikeJumpOn ha.1 hb.2 hi hg)
      (fun q hq ↦ hmem q (List.mem_cons_of_mem _ hq)) fun l₁ l₂ hl ↦ by
        simpa [List.foldl_cons, applyEtaBoxEvent_inl] using
          hsupp ((.inl i, n) :: l₁) l₂ (by simp [hl])

/-- Spatial box `Ioo (2 m N - 4 N) (2 m N + 4 N)` for block `(m, k)` at scale `N`. -/
def spatialBox (N : ℕ) (m : ℤ) : Finset ℤ :=
  Finset.Ioo (2 * m * (N : ℤ) - 4 * (N : ℤ)) (2 * m * (N : ℤ) + 4 * (N : ℤ))

/-- Membership characterization for `spatialBox`. -/
@[simp]
theorem mem_spatialBox_iff {N : ℕ} {m x : ℤ} :
    x ∈ spatialBox N m ↔ 2 * m * (N : ℤ) - 4 * (N : ℤ) < x ∧ x < 2 * m * (N : ℤ) + 4 * (N : ℤ) :=
  Finset.mem_Ioo

/-- Definitional expansion of `spatialBox`. -/
theorem spatialBox_def (N : ℕ) (m : ℤ) :
    spatialBox N m =
      Finset.Ioo (2 * m * (N : ℤ) - 4 * (N : ℤ)) (2 * m * (N : ℤ) + 4 * (N : ℤ)) := by
  unfold spatialBox; rfl

/-- Deterministic block good-interval propagation across a slab of length `(5/2) * N`. -/
theorem etaBoxProcess_block_goodInterval {N : ℕ} (hN : 8 ≤ N) (m : ℤ) {γ : ℝ} (hγ : 0 < γ)
    {η : NeuronConfig ℤ} {ω : NeuronClockSample ℤ} (hgood : ω ∈ GoodNeuronSample ℤ)
    (hsupp : η.support ⊆ Finset.Icc (2 * m * (N : ℤ) - (N : ℤ)) (2 * m * (N : ℤ) + (N : ℤ)))
    (hI : IsGoodInterval (2 * m * (N : ℤ) - (N : ℤ)) (2 * m * (N : ℤ) + (N : ℤ)) η)
    (h1 : ∀ i ∈ spatialBox N m, γ * ((5 / 2 : ℝ) * (N : ℝ)) < ω (.inr (i, 0)) 0)
    (h2 : frontTime ω (2 * m * (N : ℤ) + (N : ℤ) - 1) 1 (2 * N + 1) ≤ (5 / 2 : ℝ) * (N : ℝ))
    (h4 : frontTime ω (2 * m * (N : ℤ) - (N : ℤ) + 1) (-1) (2 * N + 1) ≤ (5 / 2 : ℝ) * (N : ℝ))
    (h6 : (5 / 2 : ℝ) * (N : ℝ) < frontTime ω (2 * m * (N : ℤ) + (N : ℤ)) 1 (3 * N - 2))
    (h7 : (5 / 2 : ℝ) * (N : ℝ) < frontTime ω (2 * m * (N : ℤ) - (N : ℤ)) (-1) (3 * N - 2)) :
    IsGoodInterval (2 * m * (N : ℤ) - 3 * (N : ℤ)) (2 * m * (N : ℤ) + 3 * (N : ℤ))
      (etaBoxProcess intGraph γ (spatialBox N m) η ω ((5 / 2 : ℝ) * (N : ℝ))) := by
  let T : ℝ := (5 / 2 : ℝ) * (N : ℝ); let W := spatialBox N m
  let L : ℤ := 2 * m * N - 4 * N; let R : ℤ := 2 * m * N + 4 * N
  let a₀ : ℤ := 2 * m * N - N; let b₀ : ℤ := 2 * m * N + N
  rcases mem_goodNeuronSample_iff.mp hgood with ⟨hpos, hlim, hdist⟩
  obtain ⟨a_i, b_i, ha_i, hb_i, hspan0⟩ := exists_goodSpan_of_isGoodInterval (by omega) hI
  let sp (t : ℝ) := trackSpan (a_i, b_i) (sortedBoxSpikes γ W ω t)
  let fl (t : ℝ) := (sortedBoxSpikes γ W ω t).foldl (applyEtaBoxEvent intGraph W) η
  have hmem_sp {t : ℝ} (ht : t ≤ T) (p) (hp : p ∈ sortedBoxSpikes γ W ω t) :
      ∃ i ∈ W, ∃ n, p = (.inl i, n) ∧ 0 < streamArrival 1 n (ω (.inl i)) ∧
        streamArrival 1 n (ω (.inl i)) ≤ T := by
    obtain ⟨i, hi, n, _, rfl, h0, hle⟩ :=
      mem_boxSpikeEvents_iff.mp ((mem_sortedBoxSpikes_iff γ W ω t p).mp hp)
    exact ⟨i, hi, n, rfl, h0, hle.trans ht⟩
  have hpair_T := pairwise_lt_sortedBoxSpikes (γ := γ) hdist hpos W T
  have hpref_supp (l₁ l₂ : List _) (hl : sortedBoxSpikes γ W ω T = l₁ ++ l₂) :
      (l₁.foldl (applyEtaBoxEvent intGraph W) η).support ⊆ Finset.Ioo (L + 1) (R - 1) := by
    intro x hx; have h1x := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx))
    have hbd (c₀ dir : ℤ) (hd : dir = 1 ∨ dir = -1) (hfar : T < frontTime ω c₀ dir (3 * N - 2))
        (hinit : ∀ r : ℕ, 1 ≤ r → c₀ + (r : ℤ) * dir ∉ Finset.Icc a₀ b₀) (r : ℕ)
        (hr : 3 * N - 2 ≤ r) (hx_eq : x = c₀ + (r : ℤ) * dir) : False :=
      not_le.mpr (hfar.trans_le ((strictMono_frontTime hlim c₀ dir).monotone hr))
        (foldl_containment_dir hlim W c₀ dir hd T l₁ η 0 le_rfl (by positivity)
          (List.pairwise_append.mp (hl ▸ hpair_T)).1
          (fun p hp ↦ hmem_sp le_rfl p (hl ▸ List.mem_append_left l₂ hp))
          (fun k hk h1k ↦ absurd (hsupp (Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp h1k)))
            (hinit k hk)) r (by omega) (hx_eq ▸ h1x))
    exact Finset.mem_Ioo.mpr ⟨by_contra fun _ ↦ hbd a₀ (-1) (.inr rfl) h7
        (fun _ _ hm ↦ by rw [Finset.mem_Icc] at hm; omega) (a₀ - x).toNat (by omega) (by omega),
      by_contra fun _ ↦ hbd b₀ 1 (.inl rfl) h6
        (fun _ _ hm ↦ by rw [Finset.mem_Icc] at hm; omega) (x - b₀).toNat (by omega) (by omega)⟩
  have hspan_t {t : ℝ} (ht : t ≤ T) :
      GoodSpan (sp t).1 (sp t).2 (fl t) ∧ (fl t).support ⊆ Finset.Ioo (L + 1) (R - 1) := by
    obtain ⟨l_mid, hl_eq, _⟩ := sortedBoxSpikes_split (γ := γ) hlim W ht
    exact ⟨goodSpan_foldl_of_contained _ a_i b_i η hspan0
      (fun p hp ↦ by obtain ⟨i, hi, n, hEq, _⟩ := hmem_sp ht p hp; exact ⟨i, hi, n, hEq⟩)
      (fun l₁ l₂ h12 ↦ hpref_supp l₁ (l₂ ++ l_mid) (by rw [hl_eq, h12, List.append_assoc])),
      hpref_supp _ l_mid hl_eq⟩
  have hmk_mem {c dir : ℤ} {j : ℕ} (ht : frontTime ω c dir (j + 1) ≤ T)
      {l_mid : List (NeuronClockIndex ℤ × ℕ)}
      (hmid_iff : ∀ p, p ∈ l_mid ↔ p ∈ boxSpikeEvents W ω (frontTime ω c dir (j + 1)) ∧
        frontTime ω c dir j < clockArrivalTime γ ω p)
      (h1x : 1 ≤ fl (frontTime ω c dir j) (c + (j : ℤ) * dir)) :
      (.inl (c + (j : ℤ) * dir), renewalCountNat streamCoord (frontTime ω c dir j).toNNReal
          (ω (.inl (c + (j : ℤ) * dir)))) ∈ l_mid := by
    have hlt := strictMono_frontTime hlim c dir (Nat.lt_succ_self j)
    have hW := Finset.mem_Ioo.mp
      ((hspan_t (hlt.le.trans ht)).2 (Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp h1x)))
    have harr : streamArrival 1 _ (ω (.inl (c + (j : ℤ) * dir))) = frontTime ω c dir (j + 1) := rfl
    exact (hmid_iff _).mpr ⟨(mem_boxSpikeEvents_le_iff hlim).mpr ⟨_, Finset.mem_Ioo.mpr
      ⟨by omega, by omega⟩, _, rfl, by rw [harr]; exact (frontTime_nonneg _ _ _ _).trans_lt hlt,
      harr.le⟩, by rw [clockArrivalTime_inl, harr]; exact hlt⟩
  have hR_exp : ∀ j, frontTime ω b_i 1 j ≤ T → b_i + (j : ℤ) ≤ (sp (frontTime ω b_i 1 j)).2 := by
    intro j; induction j with
    | zero => intro _; simpa [sp] using (trackSpan_mono (a_i, b_i) _).2
    | succ j ih =>
      intro hle; have hlt := strictMono_frontTime hlim b_i 1 (Nat.lt_succ_self j)
      obtain ⟨l_mid, hl_eq, hmid_iff⟩ := sortedBoxSpikes_split (γ := γ) hlim W hlt.le
      dsimp only [sp]; rw [hl_eq, trackSpan_append]
      by_cases hgt : b_i + (j : ℤ) + 1 ≤ (sp (frontTime ω b_i 1 j)).2
      · exact (by omega : b_i + ((j + 1 : ℕ) : ℤ) ≤ _).trans (hgt.trans (trackSpan_mono _ l_mid).2)
      · have hbj := ih (hlt.le.trans hle)
        have hsp_eq : (sp (frontTime ω b_i 1 j)).2 = b_i + (j : ℤ) * 1 := by omega
        have hmem := hmk_mem hle hmid_iff (hsp_eq ▸ (hspan_t (hlt.le.trans hle)).1.2.2.1)
        rw [mul_one] at hmem
        exact (by omega : b_i + ((j + 1 : ℕ) : ℤ) ≤ _).trans (trackSpan_right_ge_of_mem hbj hmem)
  have hL_exp : ∀ j, frontTime ω a_i (-1) j ≤ T →
      (sp (frontTime ω a_i (-1) j)).1 ≤ a_i - (j : ℤ) := by
    intro j; induction j with
    | zero => intro _; simpa [sp] using (trackSpan_mono (a_i, b_i) _).1
    | succ j ih =>
      intro hle; have hlt := strictMono_frontTime hlim a_i (-1) (Nat.lt_succ_self j)
      obtain ⟨l_mid, hl_eq, hmid_iff⟩ := sortedBoxSpikes_split (γ := γ) hlim W hlt.le
      dsimp only [sp]; rw [hl_eq, trackSpan_append]
      by_cases hlt1 : (sp (frontTime ω a_i (-1) j)).1 ≤ a_i - (j : ℤ) - 1
      · exact ((trackSpan_mono _ l_mid).1.trans hlt1).trans (by omega)
      · have haj := ih (hlt.le.trans hle)
        have hsp_eq : (sp (frontTime ω a_i (-1) j)).1 = a_i + (j : ℤ) * (-1) := by omega
        have hmem := hmk_mem hle hmid_iff (hsp_eq ▸ (hspan_t (hlt.le.trans hle)).1.2.1)
        rw [show a_i + (j : ℤ) * (-1) = a_i - (j : ℤ) by ring] at hmem
        exact (trackSpan_left_le_of_mem haj hmem).trans (by omega)
  have hsp_mono {t : ℝ} (ht : t ≤ T) : (sp T).1 ≤ (sp t).1 ∧ (sp t).2 ≤ (sp T).2 := by
    obtain ⟨l_mid, hl_eq, _⟩ := sortedBoxSpikes_split (γ := γ) hlim W ht
    dsimp only [sp]; rw [hl_eq, trackSpan_append]; exact trackSpan_mono _ l_mid
  have hfinal_R : 2 * m * (N : ℤ) + 3 * (N : ℤ) ≤ (sp T).2 := by
    rcases hb_i with rfl | rfl
    · exact ((by omega : _ ≤ b₀ - 1 + _).trans (hR_exp (2 * N + 1) h2)).trans (hsp_mono h2).2
    · have h3 : frontTime ω b₀ 1 (2 * N) ≤ T :=
        ((sub_add_cancel b₀ 1) ▸ frontTime_le_shift hlim (b₀ - 1) 1 (2 * N)).trans h2
      exact ((by omega : _ ≤ b₀ + _).trans (hR_exp (2 * N) h3)).trans (hsp_mono h3).2
  have hfinal_L : (sp T).1 ≤ 2 * m * (N : ℤ) - 3 * (N : ℤ) := by
    rcases ha_i with rfl | rfl
    · have h5 : frontTime ω a₀ (-1) (2 * N) ≤ T :=
        ((show a₀ + 1 + (-1 : ℤ) = a₀ by ring) ▸
          frontTime_le_shift hlim (a₀ + 1) (-1) (2 * N)).trans h4
      exact (hsp_mono h5).1.trans ((hL_exp (2 * N) h5).trans (by omega))
    · exact (hsp_mono h4).1.trans ((hL_exp (2 * N + 1) h4).trans (by omega))
  change IsGoodInterval _ _ (etaBoxProcess intGraph γ W η ω T)
  rw [etaBoxProcess_eq_foldl_sortedBoxSpikes intGraph η
    (etaBoxLeakEvents_eq_empty_of_first_gt hγ W hpos h1)]
  exact isGoodInterval_subinterval hfinal_L hfinal_R (hspan_t le_rfl).1.2.2.2

/-- Origin activation from site `1` within time `T` inside `spatialBox N 0`. -/
theorem etaBoxProcess_origin_visit {N : ℕ} (hN : 8 ≤ N) {γ T : ℝ} (hγ : 0 < γ)
    {ω : NeuronClockSample ℤ} (hgood : ω ∈ GoodNeuronSample ℤ)
    (hnoleak : ∀ i ∈ spatialBox N 0, γ * T < ω (.inr (i, 0)) 0) (ht1 : ω (.inl 1) 0 ≤ T) :
    0 < ω (.inl 1) 0 ∧ ω (.inl 1) 0 ≤ T ∧
      1 ≤ etaBoxProcess intGraph γ (spatialBox N 0) (unitConfig 1) ω (ω (.inl 1) 0) 0 := by
  rcases mem_goodNeuronSample_iff.mp hgood with ⟨hpos, hlim, hdist⟩
  set t₁ := ω (.inl 1) 0; have ht₁ : 0 < t₁ := hpos (.inl 1) 0; let W := spatialBox N 0
  have h1W : (1 : ℤ) ∈ W := by rw [mem_spatialBox_iff]; omega
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem ((mem_sortedBoxSpikes_iff γ W ω t₁ (Sum.inl 1, 0)).mpr
    ((mem_boxSpikeEvents_le_iff hlim).mpr ⟨1, h1W, 0, rfl,
      by rwa [streamArrival_one_zero_eq ht₁], by rw [streamArrival_one_zero_eq ht₁]⟩))
  have hpair := pairwise_lt_sortedBoxSpikes (γ := γ) hdist hpos W t₁
  have hl2 : l₂ = [] := by
    rcases l₂ with _ | ⟨q, _⟩; · rfl
    obtain ⟨j, _, m, _, rfl, _, hq_le⟩ := mem_boxSpikeEvents_iff.mp
      ((mem_sortedBoxSpikes_iff γ W ω t₁ q).mp
        (hl ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hlt := (List.pairwise_cons.mp (List.pairwise_append.mp (hl ▸ hpair)).2.1).1
      (Sum.inl j, m) List.mem_cons_self
    rw [clockArrivalTime_inl, streamArrival_one_zero_eq ht₁, clockArrivalTime_inl] at hlt; linarith
  subst hl2
  have hkeep : ∀ l' : List (NeuronClockIndex ℤ × ℕ),
      (∀ p ∈ l', ∃ i, i ≠ 1 ∧ ∃ n, p = (.inl i, n)) →
      l'.foldl (applyEtaBoxEvent intGraph W) (unitConfig 1) = unitConfig 1 := by
    intro l'; induction l' with
    | nil => exact fun _ ↦ rfl
    | cons p _ ih =>
      intro hp; obtain ⟨i, hi1, n, rfl⟩ := hp p List.mem_cons_self
      rw [List.foldl_cons, applyEtaBoxEvent_inl,
        etaSpikeJumpOn_of_eq_zero intGraph W (by rw [unitConfig_apply, ite_eq_right hi1.symm])]
      exact ih fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)
  have hl₁_ne : ∀ p ∈ l₁, ∃ i, i ≠ 1 ∧ ∃ n, p = (.inl i, n) := fun p hp ↦ by
    obtain ⟨i, _, n, _, rfl, _, _⟩ := mem_boxSpikeEvents_iff.mp
      ((mem_sortedBoxSpikes_iff γ W ω t₁ p).mp (hl ▸ List.mem_append_left _ hp))
    have hlt := (List.pairwise_append.mp (hl ▸ hpair)).2.2
      (Sum.inl i, n) hp (Sum.inl 1, 0) List.mem_cons_self
    rw [clockArrivalTime_inl, clockArrivalTime_inl, streamArrival_one_zero_eq ht₁] at hlt
    exact ⟨i, fun hi1 ↦ by subst hi1; linarith [le_streamArrival_one ht₁ n], n, rfl⟩
  refine ⟨ht₁, ht1, ?_⟩
  rw [etaBoxProcess_eq_foldl_sortedBoxSpikes intGraph (unitConfig 1)
      (etaBoxLeakEvents_eq_empty_of_first_gt hγ W hpos fun i hi ↦
        (mul_le_mul_of_nonneg_left ht1 hγ.le).trans_lt (hnoleak i hi)),
    hl, List.foldl_append, hkeep l₁ hl₁_ne, List.foldl_cons, List.foldl_nil, applyEtaBoxEvent_inl,
    etaSpikeJumpOn_apply, ite_eq_left ⟨h1W, by simp [unitConfig_apply]⟩,
    ite_eq_right (by omega : (0 : ℤ) ≠ 1), ite_eq_left (Finset.mem_inter.mpr
      ⟨by rw [mem_spatialBox_iff]; omega,
        (intGraph.mem_neighborFinset 1 0).mpr (intGraph_adj_iff.mpr (.inr rfl))⟩)]

/-- Seeding a good interval `[-N, N]` at time `1` from `unitConfig 0`. -/
theorem etaBoxProcess_unitConfig_goodInterval {N : ℕ} (hN : 8 ≤ N) {γ : ℝ} (hγ : 0 < γ)
    {ω : NeuronClockSample ℤ} (hgood : ω ∈ GoodNeuronSample ℤ)
    (hnoleak : ∀ i ∈ Finset.Ioo (-(N : ℤ) - 2) ((N : ℤ) + 2), γ < ω (.inr (i, 0)) 0)
    (hbdy : ∀ i ∈ ({-(N : ℤ), (N : ℤ)} : Finset ℤ), 1 < ω (.inl i) 0)
    (hsteps : ∀ j < N,
      ((j : ℝ) / (N : ℝ) < ω (.inl (j : ℤ)) 0 ∧ ω (.inl (j : ℤ)) 0 < ((j : ℝ) + 1) / (N : ℝ)) ∧
      ((j : ℝ) / (N : ℝ) < ω (.inl (-(j : ℤ))) 0 ∧
        ω (.inl (-(j : ℤ))) 0 < ((j : ℝ) + 1) / (N : ℝ))) :
    IsGoodInterval (-(N : ℤ)) (N : ℤ)
      (etaBoxProcess intGraph γ (Finset.Ioo (-(N : ℤ) - 2) ((N : ℤ) + 2)) (unitConfig 0) ω 1) := by
  let L : ℤ := -(N : ℤ) - 2; let R : ℤ := (N : ℤ) + 2; let W : Finset ℤ := Finset.Ioo L R
  rcases mem_goodNeuronSample_iff.mp hgood with ⟨hpos, hlim, _⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hfold_avoid : ∀ (l : List (NeuronClockIndex ℤ × ℕ)) (a b : ℤ) (ξ : NeuronConfig ℤ),
      -(N : ℤ) ≤ a → b ≤ (N : ℤ) → GoodSpan a b ξ →
      (∀ p ∈ l, ∃ i ∈ W, ∃ n, p = (.inl i, n) ∧ i ≠ -(N : ℤ) ∧ i ≠ (N : ℤ)) →
      GoodSpan (trackSpan (a, b) l).1 (trackSpan (a, b) l).2
        (l.foldl (applyEtaBoxEvent intGraph W) ξ) := by
    intro l; induction l with
    | nil => exact fun _ _ _ _ _ hg _ ↦ hg
    | cons p _ ih =>
      intro a b ξ ha hb hg hp; obtain ⟨i, hiW, n, rfl, hiL, hiR⟩ := hp p List.mem_cons_self
      rw [List.foldl_cons, applyEtaBoxEvent_inl]; dsimp only [trackSpan]
      exact ih _ _ _ (by split_ifs <;> omega) (by split_ifs <;> omega)
        (goodSpan_etaSpikeJumpOn (L := L) (R := R) (by omega) (by omega) hiW hg)
        fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)
  have hspan_final := hfold_avoid (sortedBoxSpikes γ W ω 1) 0 0 (unitConfig 0) (by omega) (by omega)
    ⟨le_rfl, by simp [unitConfig_apply], by simp [unitConfig_apply], fun _ h1 h2 ↦ by omega⟩
    fun p hp ↦ by
      obtain ⟨i, hiW, n, _, rfl, _, hle1⟩ :=
        mem_boxSpikeEvents_iff.mp ((mem_sortedBoxSpikes_iff γ W ω 1 p).mp hp)
      have hge := le_streamArrival_one (hpos (.inl i) 0) n
      exact ⟨i, hiW, n, rfl, fun hi ↦ by subst hi; linarith [hbdy (-(N : ℤ)) (by simp)],
        fun hi ↦ by subst hi; linarith [hbdy (N : ℤ) (by simp)]⟩
  have hreach : ∀ j ≤ N,
      (trackSpan (0, 0) (sortedBoxSpikes γ W ω ((j : ℝ) / (N : ℝ)))).1 ≤ -(j : ℤ) ∧
      (j : ℤ) ≤ (trackSpan (0, 0) (sortedBoxSpikes γ W ω ((j : ℝ) / (N : ℝ)))).2 := by
    intro j hjN; induction j with
    | zero => simpa [zero_div] using trackSpan_mono (0, 0) _
    | succ j ih =>
      obtain ⟨hLj, hRj⟩ := ih (by omega); have ⟨⟨hR1, hR2⟩, ⟨hL1, hL2⟩⟩ := hsteps j (by omega)
      obtain ⟨l_m, hlm_eq, hlm_iff⟩ := sortedBoxSpikes_split (γ := γ) hlim W
        (div_le_div_of_nonneg_right (by push_cast; linarith : (j : ℝ) ≤ (j + 1 : ℕ)) hNpos.le)
      have hmk (x : ℤ) (hxW : x ∈ W) (hx1 : (j : ℝ) / (N : ℝ) < ω (.inl x) 0)
          (hx2 : ω (.inl x) 0 < ((j : ℝ) + 1) / (N : ℝ)) : (.inl x, 0) ∈ l_m := (hlm_iff _).mpr
        ⟨(mem_boxSpikeEvents_le_iff hlim).mpr ⟨x, hxW, 0, rfl,
          by rw [streamArrival_one_zero_eq (hpos _ 0)]; exact hpos _ 0,
          by rw [streamArrival_one_zero_eq (hpos _ 0)]; push_cast; exact hx2.le⟩,
          by rw [clockArrivalTime_inl, streamArrival_one_zero_eq (hpos _ 0)]; exact hx1⟩
      rw [hlm_eq, trackSpan_append]
      exact ⟨(trackSpan_left_le_of_mem hLj
          (hmk (-(j : ℤ)) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) hL1 hL2)).trans (by omega),
        (by omega : ((j + 1 : ℕ) : ℤ) ≤ (j : ℤ) + 1).trans (trackSpan_right_ge_of_mem hRj
          (hmk (j : ℤ) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) hR1 hR2))⟩
  have ⟨hLN, hRN⟩ := hreach N le_rfl; rw [div_self hNpos.ne'] at hLN hRN
  change IsGoodInterval _ _ (etaBoxProcess intGraph γ W (unitConfig 0) ω 1)
  rw [etaBoxProcess_eq_foldl_sortedBoxSpikes intGraph (unitConfig 0)
    (etaBoxLeakEvents_eq_empty_of_first_gt (T := 1) hγ W hpos fun i hi ↦ by
      rw [mul_one]; exact hnoleak i hi)]
  exact isGoodInterval_subinterval hLN hRN hspan_final.2.2.2

end Papers.arxiv_2102_03416
