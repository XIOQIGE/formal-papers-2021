module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Carruth, Maximilian F. Eggl, Charles
   Fefferman, Clarence W. Rowley, Melanie Weber, "Controlling unknown linear dynamics with
   bounded multiplicative regret", arXiv:2109.06350, https://arxiv.org/abs/2109.06350, DOI:
   https://doi.org/10.4171/rmi/1377. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06350.Model
public import TauCeti.Probability.Process.HittingTime
public import TauCeti.Probability.Process.Predictable.Basic
public import TauCeti.Probability.Process.StochasticInterval

import TauCeti.Probability.Process.HittingTime.Countable

/-!
# Adaptive Strategy $\sigma_*$ and Pathwise Well-Posedness

Formalization of the pathwise adaptive feedback strategy $\sigma_*$ from Section 1.2 and Section 3
of `arXiv:2109.06350` (Jacob Carruth, Maximilian F. Eggl, Charles Fefferman, Clarence W. Rowley,
Melanie Weber, *"Controlling Unknown Linear Dynamics with Bounded Multiplicative Regret"*),
using nonnegative-integer index `k : ℕ` corresponding to paper epoch index $\nu = k - 1$:

1. **Pathwise inductive epoch construction (`epochStartPath`, `epochGainPath`,
   `epochBranchPath`)**: solves the piecewise linear SDE on each epoch interval $[t_\nu, t_{\nu+1})$
   with $a_{-1} = a_0 = 0$ and $a_\nu = C_0 \ln(2)/(t_\nu - t_{\nu-1}) + C_1 a_{\nu-1}$ for
   $\nu \ge 1$, proves strict monotonicity of finite epoch transitions, exponential gain growth,
   and deterministic finite-epoch termination (`exists_lt_epochStartPath`) for every continuous
   driving path `w`.
2. **Causal strategy $\sigma_*$ (`sigmaStar`) and global pathwise well-posedness**: non-anticipative
   causal feedback law (`CausalStrategy`), global continuous state and piecewise-continuous control
   trajectories (`starStatePath`, `starCtrlPath`), SDE solvability, and pathwise uniqueness
   (`eq_starStatePath_of_solves`).

## Main declarations

* `Papers.arxiv_2109_06350.EpochState`, `Papers.arxiv_2109_06350.epochStartPath`,
  `Papers.arxiv_2109_06350.epochGainPath`, `Papers.arxiv_2109_06350.epochStateInitPath`,
  `Papers.arxiv_2109_06350.epochBranchPath`
* `Papers.arxiv_2109_06350.exists_lt_epochStartPath`
* `Papers.arxiv_2109_06350.sigmaStar`, `Papers.arxiv_2109_06350.starStatePath`,
  `Papers.arxiv_2109_06350.starCtrlPath`, `Papers.arxiv_2109_06350.eq_starStatePath_of_solves`

## Source correspondence

* `bounded_regret.tex`:
  * Section 1.2 (``--``) and Section 3 (``,
    ``): `sigmaStar`, `epochStartPath`, `epochGainPath`,
    `exists_lt_epochStartPath`, `starStatePath`, `starCtrlPath`, `eq_starStatePath_of_solves`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2109_06350

/-! ### 1. Pathwise Inductive Epoch Construction and Finite-Epoch Termination -/

section PathwiseEpochs

/-- Inductive state bundling the epoch start time `start` (`t_{k-1}`), the adaptive gain
`gain` (`a_{k-1}`), and the initial position `yInit` (`q(t_{k-1})`) for epoch index `k : ℕ`
(corresponding to paper index $\nu = k - 1$). -/
structure EpochState where
  /-- Epoch entry time in `WithTop ℝ≥0` (`⊤` if the threshold was never reached). -/
  start : WithTop ℝ≥0
  /-- Adaptive gain parameter `a_{k-1}` active during the epoch. -/
  gain : ℝ
  /-- State value at the start of the epoch. -/
  yInit : ℝ

/-- Local shifted solution branch on `[0, ∞)` starting at `(s.start, s.yInit)` with closed-loop
drift `a - 2 * s.gain`. -/
def epochStepBranch (a : ℝ) (w : ℝ≥0 → ℝ) (s : EpochState) (τ : ℝ≥0) : ℝ :=
  linSol (a - 2 * s.gain) s.yInit (fun r ↦ w (s.start.untopD 0 + r) - w (s.start.untopD 0)) τ

/-- One inductive epoch transition from index `k` (state `s`) to `k + 1`. -/
def epochStep (a : ℝ) (w : ℝ≥0 → ℝ) (k : ℕ) (s : EpochState) : EpochState :=
  match s.start with
  | ⊤ => ⟨⊤, 0, 0⟩
  | some u =>
      let branch := epochStepBranch a w s
      match hittingAfter (fun r (_ : Unit) ↦ branch r) {x : ℝ | (2 : ℝ) ^ k ≤ |x|} 0 () with
      | ⊤ => ⟨⊤, 0, 0⟩
      | some d =>
          let gainNext :=
            match k with
            | 0 => 0
            | _ + 1 => if (0 : ℝ) < (d : ℝ) then C0 * Real.log 2 / (d : ℝ) + C1 * s.gain else 0
          ⟨((u + d : ℝ≥0) : WithTop ℝ≥0), gainNext, branch d⟩

/-- Sequence of inductive `EpochState`s along path `w` with linear drift `a`. -/
def epochStatePath (a : ℝ) (w : ℝ≥0 → ℝ) : ℕ → EpochState
  | 0 => ⟨(0 : ℝ≥0), 0, 0⟩
  | k + 1 => epochStep a w k (epochStatePath a w k)

/-- Definitional unfolding of `epochStepBranch`. -/
theorem epochStepBranch_def (a : ℝ) (w : ℝ≥0 → ℝ) (s : EpochState) (τ : ℝ≥0) :
    epochStepBranch a w s τ = linSol (a - 2 * s.gain) s.yInit
      (fun r ↦ w (s.start.untopD 0 + r) - w (s.start.untopD 0)) τ := rfl

/-- Definitional unfolding of `epochStep`. -/
theorem epochStep_def (a : ℝ) (w : ℝ≥0 → ℝ) (k : ℕ) (s : EpochState) :
    epochStep a w k s =
      match s.start with
      | ⊤ => ⟨⊤, 0, 0⟩
      | some u =>
          let branch := epochStepBranch a w s
          match hittingAfter (fun r (_ : Unit) ↦ branch r) {x : ℝ | (2 : ℝ) ^ k ≤ |x|} 0 () with
          | ⊤ => ⟨⊤, 0, 0⟩
          | some d =>
              let gainNext :=
                match k with
                | 0 => 0
                | _ + 1 =>
                    if (0 : ℝ) < (d : ℝ) then C0 * Real.log 2 / (d : ℝ) + C1 * s.gain else 0
              ⟨((u + d : ℝ≥0) : WithTop ℝ≥0), gainNext, branch d⟩ := rfl

/-- Definitional unfolding of `epochStatePath` at `0`. -/
theorem epochStatePath_zero_def (a : ℝ) (w : ℝ≥0 → ℝ) :
    epochStatePath a w 0 = ⟨(0 : ℝ≥0), 0, 0⟩ := rfl

/-- Definitional unfolding of `epochStatePath` at `k + 1`. -/
theorem epochStatePath_succ_def (a : ℝ) (w : ℝ≥0 → ℝ) (k : ℕ) :
    epochStatePath a w (k + 1) = epochStep a w k (epochStatePath a w k) := rfl

/-- Entry time `t_{k-1}` (in `WithTop ℝ≥0`) of epoch `k : ℕ` along driving path `w`.
For `k = 0` (`\nu = -1`), this is `0`; for `k = 1` (`\nu = 0`), it is `t_0`; in general it is
`t_{k-1}`. -/
def epochStartPath (a : ℝ) (w : ℝ≥0 → ℝ) (k : ℕ) : WithTop ℝ≥0 :=
  (epochStatePath a w k).start

/-- Adaptive gain `a_{k-1}` used during epoch `k : ℕ` along path `w`.
Thus `epochGainPath a w 0 = 0`, `epochGainPath a w 1 = 0`, and for `k ≥ 2` it equals `a_{k-1}`. -/
def epochGainPath (a : ℝ) (w : ℝ≥0 → ℝ) (k : ℕ) : ℝ :=
  (epochStatePath a w k).gain

/-- Initial state `q(t_{k-1})` at the start of epoch `k : ℕ` along path `w`. -/
def epochStateInitPath (a : ℝ) (w : ℝ≥0 → ℝ) (k : ℕ) : ℝ :=
  (epochStatePath a w k).yInit

/-- Local trajectory branch `epochBranchPath a w k τ` representing `q(t_{k-1} + τ)` for
`τ ∈ [0, t_k - t_{k-1}]`. -/
def epochBranchPath (a : ℝ) (w : ℝ≥0 → ℝ) (k : ℕ) (τ : ℝ≥0) : ℝ :=
  epochStepBranch a w (epochStatePath a w k) τ

/-- Definitional unfolding of `epochStartPath`. -/
theorem epochStartPath_def (a : ℝ) (w : ℝ≥0 → ℝ) (k : ℕ) :
    epochStartPath a w k = (epochStatePath a w k).start := rfl

/-- Definitional unfolding of `epochGainPath`. -/
theorem epochGainPath_def (a : ℝ) (w : ℝ≥0 → ℝ) (k : ℕ) :
    epochGainPath a w k = (epochStatePath a w k).gain := rfl

/-- Definitional unfolding of `epochStateInitPath`. -/
theorem epochStateInitPath_def (a : ℝ) (w : ℝ≥0 → ℝ) (k : ℕ) :
    epochStateInitPath a w k = (epochStatePath a w k).yInit := rfl

/-- Definitional unfolding of `epochBranchPath`. -/
theorem epochBranchPath_def (a : ℝ) (w : ℝ≥0 → ℝ) (k : ℕ) (τ : ℝ≥0) :
    epochBranchPath a w k τ = epochStepBranch a w (epochStatePath a w k) τ := rfl

/-- Prologue starts at `0`. -/
@[simp, grind =]
theorem epochStartPath_zero (a : ℝ) (w : ℝ≥0 → ℝ) :
    epochStartPath a w 0 = (0 : ℝ≥0) := rfl

/-- Prologue gain `a_{-1}` is `0`. -/
@[simp, grind =]
theorem epochGainPath_zero (a : ℝ) (w : ℝ≥0 → ℝ) :
    epochGainPath a w 0 = 0 := rfl

/-- Prologue initial position `q(0)` is `0`. -/
@[simp, grind =]
theorem epochStateInitPath_zero (a : ℝ) (w : ℝ≥0 → ℝ) :
    epochStateInitPath a w 0 = 0 := rfl

/-- Epoch `0` gain `a_0` is `0` regardless of whether Epoch `0` occurs. -/
@[simp, grind =]
theorem epochGainPath_one (a : ℝ) (w : ℝ≥0 → ℝ) :
    epochGainPath a w 1 = 0 := by
  simp only [epochGainPath_def, epochStatePath, epochStep]
  cases h : hittingAfter (fun r (_ : Unit) ↦ epochStepBranch a w ⟨(0 : ℝ≥0), 0, 0⟩ r)
      {x : ℝ | (2 : ℝ) ^ 0 ≤ |x|} 0 () with
  | top => rfl
  | coe d => rfl

/-- Sample-path continuity of `epochBranchPath a w k` whenever `w` is continuous. -/
theorem continuous_epochBranchPath (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (k : ℕ) :
    Continuous (epochBranchPath a w k) := by
  unfold epochBranchPath epochStepBranch
  refine continuous_linSol _ _ ?_
  exact (hw.comp (continuous_const.add continuous_id')).sub continuous_const

/-- Initial value of `epochBranchPath a w k` at `τ = 0` equals `epochStateInitPath a w k`. -/
@[simp, grind =]
theorem epochBranchPath_zero (a : ℝ) (w : ℝ≥0 → ℝ) (k : ℕ) :
    epochBranchPath a w k 0 = epochStateInitPath a w k := by
  unfold epochBranchPath epochStepBranch epochStateInitPath
  exact linSol_zero (by simp)

/-- Monotonicity of `epochStartPath a w` along `k : ℕ`. -/
theorem epochStartPath_mono (a : ℝ) (w : ℝ≥0 → ℝ) : Monotone (epochStartPath a w) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  change (epochStatePath a w k).start ≤ (epochStep a w k (epochStatePath a w k)).start
  cases hs : (epochStatePath a w k).start with
  | top => simp [epochStep, hs]
  | coe u =>
      simp only [epochStep, hs]
      cases hh : hittingAfter (fun r (_ : Unit) ↦ epochStepBranch a w (epochStatePath a w k) r)
          {x : ℝ | (2 : ℝ) ^ k ≤ |x|} 0 () with
      | top => exact le_top
      | coe d => exact WithTop.coe_le_coe.mpr le_self_add

private lemma isClosed_abs_ge (c : ℝ) : IsClosed {x : ℝ | c ≤ |x|} :=
  isClosed_Ici.preimage continuous_abs

private lemma abs_hittingAfter_eq_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) {c : ℝ}
    (h0 : |f 0| < c) {d : ℝ≥0}
    (hh : hittingAfter (fun r (_ : Unit) ↦ f r) {x : ℝ | c ≤ |x|} 0 () = (d : WithTop ℝ≥0)) :
    0 < d ∧ |f d| = c ∧ (∀ τ < d, |f τ| < c) := by
  have hne : hittingAfter (fun r (_ : Unit) ↦ f r) {x : ℝ | c ≤ |x|} 0 () ≠ ⊤ := by
    rw [hh]; exact WithTop.coe_ne_top
  obtain ⟨r, hr, _, hmem⟩ := (isClosed_abs_ge c).exists_hittingAfter_eq hf hne
  rw [hh] at hr
  obtain rfl : d = r := WithTop.coe_injective hr
  have hd_pos : 0 < d := by
    by_contra hd0
    have h0' : d = 0 := le_antisymm (not_lt.mp hd0) bot_le
    subst h0'
    exact h0.not_ge hmem
  have hlt : ∀ τ < d, |f τ| < c := fun τ hτ ↦ by
    have hlt_hit : (τ : WithTop ℝ≥0) <
        hittingAfter (fun r (_ : Unit) ↦ f r) {x : ℝ | c ≤ |x|} 0 () := by
      rw [hh]; exact WithTop.coe_lt_coe.mpr hτ
    exact lt_of_not_ge (notMem_of_lt_hittingAfter hlt_hit bot_le)
  have hle : |f d| ≤ c := by
    have hlim : Tendsto (fun τ : ℝ≥0 ↦ |f τ|) (𝓝[<] d) (𝓝 |f d|) :=
      (hf.abs.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have : (𝓝[<] d).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hd_pos⟩
    exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun τ hτ ↦ (hlt τ hτ).le)
  exact ⟨hd_pos, le_antisymm hle hmem, hlt⟩

private lemma epochStep_step_props (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (k : ℕ)
    (hinit : |epochStateInitPath a w k| < (2 : ℝ) ^ k)
    {u d : ℝ≥0} (hsk : epochStartPath a w k = (u : WithTop ℝ≥0))
    (hsk1 : epochStartPath a w (k + 1) = ((u + d : ℝ≥0) : WithTop ℝ≥0)) :
    0 < d ∧ |epochBranchPath a w k d| = (2 : ℝ) ^ k ∧
      epochStateInitPath a w (k + 1) = epochBranchPath a w k d ∧
      (∀ τ < d, |epochBranchPath a w k τ| < (2 : ℝ) ^ k) := by
  have hbranch_cont : Continuous (epochBranchPath a w k) := continuous_epochBranchPath a hw k
  have hs_coe : (epochStatePath a w k).start = (u : WithTop ℝ≥0) := hsk
  have hsk1' : (epochStep a w k (epochStatePath a w k)).start = ((u + d : ℝ≥0) : WithTop ℝ≥0) :=
    hsk1
  simp only [epochStep, hs_coe] at hsk1'
  cases hh : hittingAfter (fun r (_ : Unit) ↦ epochStepBranch a w (epochStatePath a w k) r)
      {x : ℝ | (2 : ℝ) ^ k ≤ |x|} 0 () with
  | top =>
      rw [hh] at hsk1'
      simp only [WithTop.coe_add] at hsk1'
      exact absurd hsk1' WithTop.top_ne_coe
  | coe d' =>
      simp only [hh] at hsk1'
      have hd_eq : u + d' = u + d := WithTop.coe_injective hsk1'
      have hd' : d' = d := add_left_cancel hd_eq
      subst hd'
      have hhit := abs_hittingAfter_eq_of_continuous hbranch_cont (by simpa using hinit) hh
      refine ⟨hhit.1, hhit.2.1, ?_, hhit.2.2⟩
      simp only [epochStateInitPath_def, epochStatePath, epochStep, hs_coe, hh]
      rfl

private lemma abs_epochStateInitPath_lt_pow (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    ∀ k : ℕ, |epochStateInitPath a w k| < (2 : ℝ) ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := abs_epochStateInitPath_lt_pow a hw k
      cases hs : (epochStatePath a w k).start with
      | top =>
          simp only [epochStateInitPath_def, epochStatePath, epochStep, hs, abs_zero]
          positivity
      | coe u =>
          cases hh : hittingAfter
              (fun r (_ : Unit) ↦ epochStepBranch a w (epochStatePath a w k) r)
              {x : ℝ | (2 : ℝ) ^ k ≤ |x|} 0 () with
          | top =>
              simp only [epochStateInitPath_def, epochStatePath, epochStep, hs, hh, abs_zero]
              positivity
          | coe d =>
              have hhit := abs_hittingAfter_eq_of_continuous (continuous_epochBranchPath a hw k)
                (by simpa using ih) hh
              have hinit_eq : epochStateInitPath a w (k + 1) = epochBranchPath a w k d := by
                simp only [epochStateInitPath_def, epochStatePath, epochStep, hs, hh]
                rfl
              rw [hinit_eq, hhit.2.1]
              have hpow : (2 : ℝ) ^ k < (2 : ℝ) ^ (k + 1) := by
                rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
              exact hpow

/-- Whenever epoch `k + 1` occurs along a continuous driving path `w`, the transition is strictly
increasing (`epochStartPath a w k < epochStartPath a w (k + 1)`), the branch attains threshold
`2 ^ k` at exit, and strictly remains below `2 ^ k` beforehand. -/
theorem epochStartPath_strict_step (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) {k : ℕ}
    (hk1 : epochStartPath a w (k + 1) < ⊤) :
    epochStartPath a w k < epochStartPath a w (k + 1) ∧
      ∃ u d : ℝ≥0, epochStartPath a w k = (u : WithTop ℝ≥0) ∧
        epochStartPath a w (k + 1) = ((u + d : ℝ≥0) : WithTop ℝ≥0) ∧
        0 < d ∧ |epochBranchPath a w k d| = (2 : ℝ) ^ k ∧
        epochStateInitPath a w (k + 1) = epochBranchPath a w k d ∧
        (∀ τ < d, |epochBranchPath a w k τ| < (2 : ℝ) ^ k) := by
  have hle : epochStartPath a w k ≤ epochStartPath a w (k + 1) := epochStartPath_mono a w k.le_succ
  have hk_lt : epochStartPath a w k < ⊤ := hle.trans_lt hk1
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hk_lt.ne
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hk1.ne
  have huv : u ≤ v := WithTop.coe_le_coe.mp (hu ▸ hv ▸ hle)
  let d : ℝ≥0 := v - u
  have hvd : u + d = v := add_tsub_cancel_of_le huv
  have hprops := epochStep_step_props a hw k (abs_epochStateInitPath_lt_pow a hw k)
    hu.symm (by rw [← hv, hvd])
  refine ⟨?_, u, d, hu.symm, by rw [← hv, hvd], hprops⟩
  rw [← hu, ← hv, ← hvd]
  exact WithTop.coe_lt_coe.mpr (lt_add_of_pos_right u hprops.1)

/-- Strict monotonicity of `epochStartPath a w` on all indices up to any finite epoch `N`. -/
theorem epochStartPath_strictMono_of_lt_top (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) {N : ℕ}
    (hN : epochStartPath a w N < ⊤) :
    ∀ ⦃i j : ℕ⦄, i < j → j ≤ N → epochStartPath a w i < epochStartPath a w j := by
  intro i j hij hjN
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ m ih =>
      have hm1 : epochStartPath a w (m + 1) < ⊤ :=
        (epochStartPath_mono a w hjN).trans_lt hN
      have hstep := (epochStartPath_strict_step a hw hm1).1
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with him | rfl
      · exact (ih him (Nat.le_of_succ_le hjN)).trans hstep
      · exact hstep

/-- Exact value `|epochStateInitPath a w (k + 1)| = 2 ^ k` whenever epoch `k + 1` occurs along a
continuous driving path `w`. -/
theorem abs_epochStateInitPath_succ (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) {k : ℕ}
    (hfin : epochStartPath a w (k + 1) < ⊤) :
    |epochStateInitPath a w (k + 1)| = (2 : ℝ) ^ k := by
  obtain ⟨_, u, d, hu, hv, _, hexit, hinit, _⟩ := epochStartPath_strict_step a hw hfin
  rw [hinit, hexit]

/-- Exact recursive gain formula for `epochGainPath a w (k + 1)` when `k ≥ 1` and epoch
`k + 1` occurs along a continuous driving path `w`:
`a_k = C0 * log 2 / (t_k - t_{k-1}) + C1 * a_{k-1}`. -/
theorem epochGainPath_succ_eq (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) {k : ℕ} (hk : 1 ≤ k)
    (hfin : epochStartPath a w (k + 1) < ⊤) :
    epochGainPath a w (k + 1) =
      C0 * Real.log 2 / (((WithTop.untopD (0 : ℝ≥0) (epochStartPath a w (k + 1)) : ℝ≥0) : ℝ) -
        ((WithTop.untopD (0 : ℝ≥0) (epochStartPath a w k) : ℝ≥0) : ℝ)) +
        C1 * epochGainPath a w k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨_, u, d, hu, hv, hd_pos, _⟩ := epochStartPath_strict_step a hw hfin
  have hu' : (epochStatePath a w (m + 1)).start = (u : WithTop ℝ≥0) := hu
  have hv' : (epochStep a w (m + 1) (epochStatePath a w (m + 1))).start =
      ((u + d : ℝ≥0) : WithTop ℝ≥0) := hv
  simp only [epochStep, hu'] at hv'
  cases hh : hittingAfter (fun r (_ : Unit) ↦ epochStepBranch a w (epochStatePath a w (m + 1)) r)
      {x : ℝ | (2 : ℝ) ^ (m + 1) ≤ |x|} 0 () with
  | top =>
      rw [hh] at hv'
      simp only [WithTop.coe_add] at hv'
      exact absurd hv' WithTop.top_ne_coe
  | coe d' =>
      simp only [hh] at hv'
      have hd_eq : d' = d := add_left_cancel (WithTop.coe_injective hv')
      subst hd_eq
      have hsub : ((WithTop.untopD (0 : ℝ≥0) (epochStartPath a w (m + 2)) : ℝ≥0) : ℝ) -
          ((WithTop.untopD (0 : ℝ≥0) (epochStartPath a w (m + 1)) : ℝ≥0) : ℝ) = (d' : ℝ) := by
        rw [show m + 1 + 1 = m + 2 from rfl] at hv
        rw [hu, hv]
        simp only [WithTop.untopD_coe, NNReal.coe_add]
        ring
      have hgain_eq : epochGainPath a w (m + 2) =
          (epochStep a w (m + 1) (epochStatePath a w (m + 1))).gain := rfl
      rw [show m + 1 + 1 = m + 2 from rfl, hsub, hgain_eq, epochStep]
      change (match (epochStatePath a w (m + 1)).start with
          | ⊤ => (⟨⊤, 0, 0⟩ : EpochState)
          | some u =>
              match hittingAfter (fun r (_ : Unit) ↦
                  epochStepBranch a w (epochStatePath a w (m + 1)) r)
                  {x : ℝ | (2 : ℝ) ^ (m + 1) ≤ |x|} 0 () with
              | ⊤ => ⟨⊤, 0, 0⟩
              | some d => ⟨↑(u + d), if 0 < (d : ℝ) then
                  C0 * Real.log 2 / (d : ℝ) + C1 * (epochStatePath a w (m + 1)).gain else 0,
                  epochStepBranch a w (epochStatePath a w (m + 1)) d⟩).gain = _
      rw [hu', hh]
      dsimp only
      rw [ite_eq_left (NNReal.coe_pos.mpr hd_pos)]
      rfl

/-- Strict positivity of `epochGainPath a w k` for `k ≥ 2` whenever epoch `k` occurs along a
continuous driving path `w`. -/
theorem epochGainPath_pos (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    ∀ {k : ℕ}, 2 ≤ k → epochStartPath a w k < ⊤ → 0 < epochGainPath a w k := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
      intro hk hfin
      obtain ⟨_, u, d, hu, hv, hd_pos, _⟩ := epochStartPath_strict_step a hw hfin
      have hdiff_pos : (0 : ℝ) <
          ((WithTop.untopD (0 : ℝ≥0) (epochStartPath a w (k + 1)) : ℝ≥0) : ℝ) -
          ((WithTop.untopD (0 : ℝ≥0) (epochStartPath a w k) : ℝ≥0) : ℝ) := by
        rw [hu, hv]; simp only [WithTop.untopD_coe, NNReal.coe_add]
        linarith [NNReal.coe_pos.mpr hd_pos]
      rcases eq_or_lt_of_le hk with hk2 | hk2
      · obtain rfl : k = 1 := by omega
        rw [epochGainPath_succ_eq a hw le_rfl hfin, epochGainPath_one, mul_zero, add_zero]
        exact div_pos (mul_pos C0_pos (Real.log_pos (by norm_num))) hdiff_pos
      · rw [epochGainPath_succ_eq a hw (by omega : 1 ≤ k) hfin]
        have hterm1 := div_pos (mul_pos C0_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))) hdiff_pos
        have hfin_k := (epochStartPath_mono a w (Nat.le_succ _)).trans_lt hfin
        linarith [mul_pos C1_pos (ih (by omega : 2 ≤ k) hfin_k)]

/-- Lower bound `epochGainPath a w k ≥ C1 ^ (k - 2) * (C0 * Real.log 2 / T)` for `k ≥ 2` when
`epochStartPath a w k ≤ T` and `0 < T`. -/
theorem epochGainPath_ge_pow (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) {T : ℝ≥0} :
    ∀ {k : ℕ}, 2 ≤ k → epochStartPath a w k ≤ (T : WithTop ℝ≥0) →
      C1 ^ (k - 2) * (C0 * Real.log 2 / (T : ℝ)) ≤ epochGainPath a w k := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
      intro hk hle
      have hfin : epochStartPath a w (k + 1) < ⊤ := hle.trans_lt (WithTop.coe_lt_top T)
      obtain ⟨_, u, d, hu, hv, hd_pos, _⟩ := epochStartPath_strict_step a hw hfin
      have hdiff_pos : (0 : ℝ) <
          ((WithTop.untopD (0 : ℝ≥0) (epochStartPath a w (k + 1)) : ℝ≥0) : ℝ) -
          ((WithTop.untopD (0 : ℝ≥0) (epochStartPath a w k) : ℝ≥0) : ℝ) := by
        rw [hu, hv]; simp only [WithTop.untopD_coe, NNReal.coe_add]
        linarith [NNReal.coe_pos.mpr hd_pos]
      rcases eq_or_lt_of_le hk with hk2 | hk2
      · obtain rfl : k = 1 := by omega
        rw [epochGainPath_succ_eq a hw le_rfl hfin, epochGainPath_one, mul_zero, add_zero]
        simp only [Nat.sub_self, pow_zero, one_mul]
        have hdiff_le : ((WithTop.untopD (0 : ℝ≥0) (epochStartPath a w 2) : ℝ≥0) : ℝ) -
            ((WithTop.untopD (0 : ℝ≥0) (epochStartPath a w 1) : ℝ≥0) : ℝ) ≤ T := by
          have hv_le : (u : ℝ) + d ≤ T := by
            rw [hv] at hle; exact NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp hle)
          rw [hv, hu]; simp only [WithTop.untopD_coe, NNReal.coe_add]; linarith [u.coe_nonneg]
        exact div_le_div_of_nonneg_left (mul_pos C0_pos (Real.log_pos (by norm_num))).le
          hdiff_pos hdiff_le
      · have ih_k := ih (by omega : 2 ≤ k) ((epochStartPath_mono a w (Nat.le_succ _)).trans hle)
        rw [epochGainPath_succ_eq a hw (by omega : 1 ≤ k) hfin]
        have hterm1 := (div_pos (mul_pos C0_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
          hdiff_pos).le
        rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ', mul_assoc]
        linarith [mul_le_mul_of_nonneg_left ih_k C1_pos.le]

/-- Deterministic finite-epoch termination: for every linear drift `a`, every continuous
driving path `w : ℝ≥0 → ℝ`, and every horizon `T : ℝ≥0`, only finitely many epochs start at or
before `T`. -/
theorem exists_lt_epochStartPath (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (T : ℝ≥0) :
    ∃ N : ℕ, (T : WithTop ℝ≥0) < epochStartPath a w N := by
  by_contra hno
  push Not at hno
  have hT_pos : 0 < T := by
    have hfin1 : epochStartPath a w 1 < ⊤ := (hno 1).trans_lt (WithTop.coe_lt_top T)
    have h1_pos : ((0 : ℝ≥0) : WithTop ℝ≥0) < epochStartPath a w 1 :=
      (epochStartPath_zero a w) ▸ (epochStartPath_strict_step a hw hfin1).1
    exact WithTop.coe_lt_coe.mp (h1_pos.trans_le (hno 1))
  let M : ℝ := sSup ((fun s ↦ |w s|) '' Icc 0 T)
  have hM_bdd : ∀ s ≤ T, |w s| ≤ M := fun s hs ↦
    le_csSup (isCompact_Icc.image hw.abs).bddAbove ⟨s, ⟨zero_le, hs⟩, rfl⟩
  have hC1_gt_one : 1 < C1 := by rw [C1_def, ellSharp_def]; norm_num
  obtain ⟨K₁, hK₁⟩ := pow_unbounded_of_one_lt
    (max 0 ((a + 1) / (2 * (C0 * Real.log 2 / (T : ℝ))))) hC1_gt_one
  obtain ⟨K₂, hK₂⟩ := pow_unbounded_of_one_lt (4 * M) (by norm_num : (1 : ℝ) < 2)
  let k : ℕ := max K₁ K₂
  let n : ℕ := k + 2
  have hfin_n1 : epochStartPath a w (n + 1) < ⊤ := (hno (n + 1)).trans_lt (WithTop.coe_lt_top T)
  have hgain_n : C1 ^ k * (C0 * Real.log 2 / (T : ℝ)) ≤ epochGainPath a w n := by
    simpa only [n, Nat.add_sub_cancel] using epochGainPath_ge_pow a hw (by omega) (hno n)
  have hpow_C1 : (a + 1) / (2 * (C0 * Real.log 2 / (T : ℝ))) < C1 ^ k :=
    (le_max_right _ _).trans_lt (hK₁.trans_le (pow_le_pow_right₀ hC1_gt_one.le (le_max_left _ _)))
  have hdrift_neg : a - 2 * epochGainPath a w n < 0 := by
    have h2pos : 0 < 2 * (C0 * Real.log 2 / (T : ℝ)) :=
      mul_pos two_pos (div_pos (mul_pos C0_pos (Real.log_pos (by norm_num)))
        (NNReal.coe_pos.mpr hT_pos))
    have hmul : a + 1 < 2 * (C1 ^ k * (C0 * Real.log 2 / (T : ℝ))) := by
      calc a + 1 = ((a + 1) / (2 * (C0 * Real.log 2 / (T : ℝ)))) *
            (2 * (C0 * Real.log 2 / (T : ℝ))) := (div_mul_cancel₀ _ h2pos.ne').symm
        _ < C1 ^ k * (2 * (C0 * Real.log 2 / (T : ℝ))) := mul_lt_mul_of_pos_right hpow_C1 h2pos
        _ = 2 * (C1 ^ k * (C0 * Real.log 2 / (T : ℝ))) := by ring
    linarith
  obtain ⟨_, u, d, hu, hv, _, hexit, _, _⟩ := epochStartPath_strict_step a hw hfin_n1
  have hud_le : u + d ≤ T := WithTop.coe_le_coe.mp (hv ▸ hno (n + 1))
  have hδw_bdd : ∀ r ≤ d, |w (u + r) - w u| ≤ 2 * M := fun r hr ↦ by
    calc |w (u + r) - w u| ≤ |w (u + r)| + |w u| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM_bdd (u + r) ((add_le_add_right hr u).trans hud_le))
          (hM_bdd u (le_self_add.trans hud_le))
      _ = 2 * M := by ring
  have hlin_bdd : |epochBranchPath a w n d| ≤ |epochStateInitPath a w n| + 2 * (2 * M) := by
    rw [epochBranchPath_def, epochStepBranch,
      show (epochStatePath a w n).start.untopD 0 = u by
        rw [← epochStartPath_def, hu, WithTop.untopD_coe]]
    have hM_nonneg : 0 ≤ M := (abs_nonneg (w 0)).trans (hM_bdd 0 zero_le)
    exact abs_linSol_le_of_neg hdrift_neg (by positivity)
      ((hw.comp (continuous_const.add continuous_id')).sub continuous_const) hδw_bdd
  have hinit_eq : |epochStateInitPath a w n| = (2 : ℝ) ^ (k + 1) := by
    simpa [n] using abs_epochStateInitPath_succ a hw (k := k + 1)
      ((epochStartPath_mono a w (Nat.le_succ n)).trans_lt hfin_n1)
  have hpow_2 : 4 * M < (2 : ℝ) ^ (k + 1) :=
    hK₂.trans_le (pow_le_pow_right₀ (by norm_num) ((le_max_right K₁ K₂).trans (Nat.le_succ k)))
  have hpow_eq : (2 : ℝ) ^ n = (2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ (k + 1) := by
    rw [show n = (k + 1) + 1 from rfl, pow_succ]; ring
  rw [hexit, hinit_eq] at hlin_bdd
  linarith [hlin_bdd, hpow_2, hpow_eq]

end PathwiseEpochs

/-! ### 2. Causal Strategy $\sigma_*$ and Global Pathwise Well-Posedness -/

section CausalStrategyAndPathwiseSolution

/-- Inductive threshold hitting sequence `τ_k = inf {t ≥ τ_{k-1} : |q(t)| ≥ 2^k}` on a raw
trajectory `q : ℝ≥0 → ℝ`. -/
def pathHitSeq (q : ℝ≥0 → ℝ) : ℕ → WithTop ℝ≥0
  | 0 => hittingAfter (fun r (_ : Unit) ↦ q r) {x : ℝ | (1 : ℝ) ≤ |x|} 0 ()
  | k + 1 =>
      match pathHitSeq q k with
      | ⊤ => ⊤
      | some u => hittingAfter (fun r (_ : Unit) ↦ q r) {x : ℝ | (2 : ℝ) ^ (k + 1) ≤ |x|} u ()

/-- Extended epoch start sequence `pathEpochStart q 0 = 0` and
`pathEpochStart q (k + 1) = pathHitSeq q k`. -/
def pathEpochStart (q : ℝ≥0 → ℝ) : ℕ → WithTop ℝ≥0
  | 0 => (0 : ℝ≥0)
  | k + 1 => pathHitSeq q k

/-- Inductive adaptive gain sequence computed purely from the threshold hitting times of `q`. -/
def pathGainSeq (q : ℝ≥0 → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | k + 2 =>
      match pathEpochStart q (k + 1), pathEpochStart q (k + 2) with
      | some u, some v =>
          if (0 : ℝ) < (v : ℝ) - (u : ℝ) then
            C0 * Real.log 2 / ((v : ℝ) - (u : ℝ)) + C1 * pathGainSeq q (k + 1)
          else 0
      | _, _ => 0

/-- Active epoch index `k : ℕ` at time `t : ℝ≥0` along trajectory `q : ℝ≥0 → ℝ`: the least `k`
such that `¬ (pathHitSeq qT k ≤ t)` where `qT s = q (min s t)` (returning `0` by `Nat.sInf` if
no such `k` exists). -/
def activeEpochIndex (t : ℝ≥0) (q : ℝ≥0 → ℝ) : ℕ :=
  sInf {k : ℕ | ¬ (pathHitSeq (fun s ↦ q (min s t)) k ≤ (t : WithTop ℝ≥0))}

/-- Adaptive causal feedback strategy $\sigma_*$ (`sigmaStar`): applies `0` during the Prologue and
Epoch `0` (`k = 0, 1`), and `-2 * a_{k-1} * q(t)` during Epoch `k - 1` (`k ≥ 2`). -/
def sigmaStar : CausalStrategy where
  control t q :=
    -2 * pathGainSeq (fun s ↦ q (min s t)) (activeEpochIndex t q) * q t
  causal t q₁ q₂ h := by
    have htrunc : (fun s ↦ q₁ (min s t)) = (fun s ↦ q₂ (min s t)) := by
      ext s
      exact h (min s t) (min_le_right _ _)
    have hqt : q₁ t = q₂ t := h t le_rfl
    have hidx : activeEpochIndex t q₁ = activeEpochIndex t q₂ := by
      simp only [activeEpochIndex, htrunc]
    rw [hidx, htrunc, hqt]

/-- Definitional unfolding of `sigmaStar.control`. -/
theorem sigmaStar_control (t : ℝ≥0) (q : ℝ≥0 → ℝ) :
    sigmaStar.control t q = -2 * pathGainSeq (fun s ↦ q (min s t)) (activeEpochIndex t q) * q t :=
  rfl

/-- Active pathwise epoch index `k : ℕ` at time `t : ℝ≥0` along driving path `w` with linear
drift `a`: the unique `k` such that `epochStartPath a w k ≤ t < epochStartPath a w (k + 1)`
(defaulting to `0` if `epochStartPath a w` never exceeds `t`). -/
def starEpochIndex (a : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℕ :=
  sInf {k : ℕ | (t : WithTop ℝ≥0) < epochStartPath a w (k + 1)}

/-- Glued pathwise state trajectory `q_*(t)` under strategy `sigmaStar` driven by `w`. -/
def starStatePath (a : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  let k := starEpochIndex a w t
  epochBranchPath a w k (t - (epochStartPath a w k).untopD 0)

/-- Glued pathwise control trajectory `u_*(t)` under strategy `sigmaStar` driven by `w`. -/
def starCtrlPath (a : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  -2 * epochGainPath a w (starEpochIndex a w t) * starStatePath a w t

/-- Definitional unfolding of `starStatePath`. -/
theorem starStatePath_def (a : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) :
    starStatePath a w t =
      epochBranchPath a w (starEpochIndex a w t)
        (t - (epochStartPath a w (starEpochIndex a w t)).untopD 0) := rfl

/-- Definitional unfolding of `starCtrlPath`. -/
theorem starCtrlPath_def (a : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) :
    starCtrlPath a w t =
      -2 * epochGainPath a w (starEpochIndex a w t) * starStatePath a w t := rfl

/-- Characterization of `starEpochIndex a w t` when `w` is continuous. -/
theorem starEpochIndex_spec (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (t : ℝ≥0) :
    epochStartPath a w (starEpochIndex a w t) ≤ (t : WithTop ℝ≥0) ∧
      (t : WithTop ℝ≥0) < epochStartPath a w (starEpochIndex a w t + 1) := by
  have hex : {k : ℕ | (t : WithTop ℝ≥0) < epochStartPath a w (k + 1)}.Nonempty := by
    obtain ⟨N, hN⟩ := exists_lt_epochStartPath a hw t
    cases N with
    | zero =>
        simp only [epochStartPath_zero] at hN
        exact absurd hN (not_lt_of_ge (WithTop.coe_le_coe.mpr zero_le))
    | succ k => exact ⟨k, hN⟩
  refine ⟨?_, Nat.sInf_mem hex⟩
  cases hk : starEpochIndex a w t with
  | zero =>
      rw [epochStartPath_zero]
      exact WithTop.coe_le_coe.mpr zero_le
  | succ m =>
      have hm : m ∉ {k : ℕ | (t : WithTop ℝ≥0) < epochStartPath a w (k + 1)} := by
        intro hmem
        have hle := Nat.sInf_le hmem
        change starEpochIndex a w t ≤ m at hle
        rw [hk] at hle
        exact (Nat.lt_succ_self m).not_ge hle
      exact le_of_not_gt hm

/-- Uniqueness of the epoch index `k` with `epochStartPath a w k ≤ t < epochStartPath a w (k+1)`. -/
theorem starEpochIndex_eq_of_mem {a : ℝ} {w : ℝ≥0 → ℝ} (hw : Continuous w) {t : ℝ≥0} {k : ℕ}
    (hle : epochStartPath a w k ≤ (t : WithTop ℝ≥0))
    (hlt : (t : WithTop ℝ≥0) < epochStartPath a w (k + 1)) :
    starEpochIndex a w t = k := by
  obtain ⟨hle', hlt'⟩ := starEpochIndex_spec a hw t
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h2
  · have hmono := epochStartPath_mono a w (Nat.succ_le_of_lt h1)
    exact (hlt'.trans_le (hmono.trans hle)).false
  · have hmono := epochStartPath_mono a w (Nat.succ_le_of_lt h2)
    exact (hlt.trans_le (hmono.trans hle')).false

/-- Value of `starStatePath` on `[epochStartPath a w k, epochStartPath a w (k + 1))`. -/
theorem starStatePath_eq_branch (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) {k : ℕ} {t u : ℝ≥0}
    (hu : epochStartPath a w k = (u : WithTop ℝ≥0))
    (hut : u ≤ t) (htk1 : (t : WithTop ℝ≥0) < epochStartPath a w (k + 1)) :
    starStatePath a w t = epochBranchPath a w k (t - u) := by
  have hk : starEpochIndex a w t = k :=
    starEpochIndex_eq_of_mem hw (hu ▸ WithTop.coe_le_coe.mpr hut) htk1
  rw [starStatePath_def, hk, hu, WithTop.untopD_coe]

/-- Value of `starStatePath` at `epochStartPath a w k = u` equals `epochStateInitPath a w k`. -/
theorem starStatePath_at_epochStart (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) {k : ℕ} {u : ℝ≥0}
    (hu : epochStartPath a w k = (u : WithTop ℝ≥0)) :
    starStatePath a w u = epochStateInitPath a w k := by
  have hlt : (u : WithTop ℝ≥0) < epochStartPath a w (k + 1) := by
    by_contra hge
    have hle : epochStartPath a w (k + 1) ≤ (u : WithTop ℝ≥0) := le_of_not_gt hge
    have hfin : epochStartPath a w (k + 1) < ⊤ := hle.trans_lt (WithTop.coe_lt_top u)
    have hstep := (epochStartPath_strict_step a hw hfin).1
    rw [hu] at hstep
    exact hstep.not_ge hle
  rw [starStatePath_eq_branch a hw hu le_rfl hlt, tsub_self, epochBranchPath_zero]

/-- Initial value `starStatePath a w 0 = 0` for any continuous driving path `w`. -/
@[simp, grind =]
theorem starStatePath_zero (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    starStatePath a w 0 = 0 := by
  simpa using starStatePath_at_epochStart a hw (epochStartPath_zero a w)

/-- Strict upper bound `|starStatePath a w t| < 2 ^ k` whenever `t < epochStartPath a w (k + 1)`
and `w` is continuous. -/
theorem abs_starStatePath_lt_pow (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) {k : ℕ} {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) < epochStartPath a w (k + 1)) :
    |starStatePath a w t| < (2 : ℝ) ^ k := by
  obtain ⟨hlow, hhigh⟩ := starEpochIndex_spec a hw t
  set j := starEpochIndex a w t
  have hj_le : j ≤ k := by
    by_contra hgt
    have hk1_le : k + 1 ≤ j := Nat.succ_le_of_lt (not_le.mp hgt)
    have hmono := epochStartPath_mono a w hk1_le
    exact (ht.trans_le (hmono.trans hlow)).false
  have hj_fin : epochStartPath a w j < ⊤ :=
    hlow.trans_lt (WithTop.coe_lt_top t)
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hj_fin.ne
  have hut : u ≤ t := WithTop.coe_le_coe.mp (hu.symm ▸ hlow)
  rw [starStatePath_eq_branch a hw hu.symm hut hhigh]
  have hbranch_lt : |epochBranchPath a w j (t - u)| < (2 : ℝ) ^ j := by
    cases hnext : epochStartPath a w (j + 1) with
    | top =>
        have hstep_top : hittingAfter (fun r (_ : Unit) ↦ epochBranchPath a w j r)
            {x : ℝ | (2 : ℝ) ^ j ≤ |x|} 0 () = ⊤ := by
          have h1 : (epochStep a w j (epochStatePath a w j)).start = ⊤ := hnext
          simp only [epochStep, show (epochStatePath a w j).start = (u : WithTop ℝ≥0) from hu.symm]
            at h1
          cases hh : hittingAfter (fun r (_ : Unit) ↦
              epochStepBranch a w (epochStatePath a w j) r) {x : ℝ | (2 : ℝ) ^ j ≤ |x|} 0 () with
          | top => exact hh
          | coe d =>
              rw [hh] at h1
              simp only [WithTop.coe_add] at h1
              exact absurd h1 WithTop.coe_ne_top
        have hnot := hittingAfter_eq_top_iff.mp hstep_top (t - u) bot_le
        exact lt_of_not_ge hnot
    | coe v =>
        have hfin1 : epochStartPath a w (j + 1) < ⊤ := by rw [hnext]; exact WithTop.coe_lt_top v
        obtain ⟨_, u', d, hu', hv', _, _, _, hlt_d⟩ := epochStartPath_strict_step a hw hfin1
        have hu_eq : u' = u := WithTop.coe_injective (hu'.symm.trans hu.symm)
        subst hu_eq
        have htv : t < u' + d := WithTop.coe_lt_coe.mp (hv'.symm ▸ hhigh)
        exact hlt_d (t - u') ((tsub_lt_iff_left hut).mpr htv)
  have hpow_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj_le
  exact hbranch_lt.trans_le hpow_le

/-- Closed-interval bound `|starStatePath a w t| ≤ 2 ^ k` for `t ≤ epochStartPath a w (k + 1)`. -/
theorem abs_starStatePath_le_pow (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) {k : ℕ} {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ epochStartPath a w (k + 1)) :
    |starStatePath a w t| ≤ (2 : ℝ) ^ k := by
  rcases eq_or_lt_of_le ht with heq | hlt
  · have hfin : epochStartPath a w (k + 1) < ⊤ := heq ▸ WithTop.coe_lt_top t
    have hpow := abs_epochStateInitPath_succ a hw hfin
    rw [← starStatePath_at_epochStart a hw heq.symm] at hpow
    exact hpow.le
  · exact (abs_starStatePath_lt_pow a hw hlt).le

/-- Value of `starStatePath a w t` on the closed epoch when `epochStartPath a w k = u` and
`t ≤ epochStartPath a w (k + 1)`. -/
theorem starStatePath_eq_branch_of_le (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) {k : ℕ} {t u : ℝ≥0}
    (hu : epochStartPath a w k = (u : WithTop ℝ≥0))
    (hut : u ≤ t) (htk1 : (t : WithTop ℝ≥0) ≤ epochStartPath a w (k + 1)) :
    starStatePath a w t = epochBranchPath a w k (t - u) := by
  rcases lt_or_eq_of_le htk1 with hlt | heq
  · exact starStatePath_eq_branch a hw hu hut hlt
  · have hfin : epochStartPath a w (k + 1) < ⊤ := heq ▸ WithTop.coe_lt_top t
    obtain ⟨_, u', d, hu', hv', _, _, hinit, _⟩ := epochStartPath_strict_step a hw hfin
    have hu_eq : u' = u := WithTop.coe_injective (hu'.symm.trans hu)
    subst hu_eq
    have htd : t = u' + d := WithTop.coe_injective (heq.trans hv')
    rw [starStatePath_at_epochStart a hw heq.symm, hinit, htd, add_tsub_cancel_left]

/-- Gluing continuity across epochs: `starStatePath a w` is continuous on `[0, ∞)` whenever
`w` is continuous. -/
theorem continuous_starStatePath (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    Continuous (starStatePath a w) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let k₀ := starEpochIndex a w (t₀ + 1)
  have hspec := starEpochIndex_spec a hw (t₀ + 1)
  have hfin_k0 : epochStartPath a w k₀ < ⊤ := hspec.1.trans_lt (WithTop.coe_lt_top (t₀ + 1))
  have hcont_on : ∀ k ≤ k₀ + 1, ContinuousOn (starStatePath a w)
      {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤
        min (epochStartPath a w k) ((t₀ + 1 : ℝ≥0) : WithTop ℝ≥0)} := by
    intro k hk
    induction k with
    | zero =>
        have hsub : {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤
            min (epochStartPath a w 0) ((t₀ + 1 : ℝ≥0) : WithTop ℝ≥0)} = {0} := by
          ext t
          rw [mem_ofPred_eq, mem_singleton_iff, epochStartPath_zero,
            min_eq_left (WithTop.coe_le_coe.mpr (zero_le : 0 ≤ t₀ + 1)),
            WithTop.coe_le_coe, le_zero_iff]
        rw [hsub]; exact continuousOn_singleton (starStatePath a w) 0
    | succ m ih =>
        have hm_le : m ≤ k₀ := by omega
        have ih_m := ih (by omega)
        obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp
          ((epochStartPath_mono a w hm_le).trans_lt hfin_k0).ne
        have hu_le : u ≤ t₀ + 1 := WithTop.coe_le_coe.mp
          ((hu.symm ▸ epochStartPath_mono a w hm_le).trans hspec.1)
        have hm_min_eq : min (epochStartPath a w m) ((t₀ + 1 : ℝ≥0) : WithTop ℝ≥0) = u := by
          rw [← hu]; exact min_eq_left (WithTop.coe_le_coe.mpr hu_le)
        let v := min (WithTop.untopD (t₀ + 1) (epochStartPath a w (m + 1))) (t₀ + 1)
        have hm1_min_eq : min (epochStartPath a w (m + 1)) ((t₀ + 1 : ℝ≥0) : WithTop ℝ≥0) =
            (v : WithTop ℝ≥0) := by
          cases hnext : epochStartPath a w (m + 1) with
          | top => simp [v, hnext]
          | coe w1 => simp only [v, hnext, WithTop.untopD_coe]; rfl
        have huv : u ≤ v := by
          rw [← WithTop.coe_le_coe, ← hm1_min_eq]
          exact le_min (hu.symm ▸ epochStartPath_mono a w (Nat.le_succ m))
            (WithTop.coe_le_coe.mpr hu_le)
        have hIcc_m : {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤
            min (epochStartPath a w m) ((t₀ + 1 : ℝ≥0) : WithTop ℝ≥0)} = Icc 0 u := by
          ext t
          simp only [hm_min_eq, mem_ofPred_eq, mem_Icc, WithTop.coe_le_coe, zero_le, true_and]
        have hIcc_m1 : {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤
            min (epochStartPath a w (m + 1)) ((t₀ + 1 : ℝ≥0) : WithTop ℝ≥0)} = Icc 0 v := by
          ext t
          simp only [hm1_min_eq, mem_ofPred_eq, mem_Icc, WithTop.coe_le_coe, zero_le, true_and]
        rw [hIcc_m] at ih_m; rw [hIcc_m1]
        have hright_cont : ContinuousOn (starStatePath a w) (Icc u v) :=
          (((continuous_epochBranchPath a hw m).comp
            (continuous_id'.sub continuous_const)).continuousOn).congr fun t ht ↦
            starStatePath_eq_branch_of_le a hw hu.symm ht.1
              ((WithTop.coe_le_coe.mpr ht.2).trans (hm1_min_eq ▸ min_le_left _ _))
        rw [← Icc_union_Icc_eq_Icc zero_le huv]
        exact ih_m.union_of_isClosed hright_cont isClosed_Icc isClosed_Icc
  have hsub : Icc 0 (t₀ + 1) ⊆ {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤
      min (epochStartPath a w (k₀ + 1)) ((t₀ + 1 : ℝ≥0) : WithTop ℝ≥0)} := fun _ ht ↦
    le_min ((WithTop.coe_le_coe.mpr ht.2).trans hspec.2.le) (WithTop.coe_le_coe.mpr ht.2)
  exact ((hcont_on (k₀ + 1) le_rfl).mono hsub).continuousAt
    (mem_of_superset (Iio_mem_nhds (lt_add_one t₀)) fun _ ht ↦ ⟨zero_le, ht.le⟩)

private lemma starCtrlPath_eq_on_epoch (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) {k : ℕ} {t : ℝ≥0}
    (hle : epochStartPath a w k ≤ (t : WithTop ℝ≥0))
    (hlt : (t : WithTop ℝ≥0) < epochStartPath a w (k + 1)) :
    starCtrlPath a w t = -2 * epochGainPath a w k * starStatePath a w t := by
  rw [starCtrlPath_def, starEpochIndex_eq_of_mem hw hle hlt]

private lemma nnvolume_singleton (b : ℝ≥0) : nnvolume {b} = 0 := by
  rw [nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply]
  simp only [image_singleton, Real.volume_singleton]

private lemma integrableOn_nnvolume_iff_interval {f : ℝ≥0 → ℝ} {T : ℝ≥0} :
    IntegrableOn f (Ioc 0 T) nnvolume ↔
      IntegrableOn (fun s : ℝ ↦ f s.toNNReal) (Ioc (0 : ℝ) T) volume := by
  have heq : (fun s : ℝ ↦ f s.toNNReal) ∘ ((↑) : ℝ≥0 → ℝ) = f := by ext x; simp [Real.toNNReal_coe]
  rw [IntegrableOn, IntegrableOn, nnvolume_def, ← NNReal.comap_volume_restrict_Ioc]
  have h1 : Integrable (fun s : ℝ ↦ f s.toNNReal)
      (((volume.restrict (Ioc (0 : ℝ) T)).comap ((↑) : ℝ≥0 → ℝ)).map ((↑) : ℝ≥0 → ℝ)) ↔
      Integrable f ((volume.restrict (Ioc (0 : ℝ) T)).comap ((↑) : ℝ≥0 → ℝ)) := by
    rw [NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff, heq]
  rw [← h1, NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
    Measure.restrict_eq_self_of_ae_mem]
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
    ⟨s.toNNReal, Real.coe_toNNReal s hs.1.le⟩

private lemma integral_Ioc_nnvolume_eq_interval {f : ℝ≥0 → ℝ} {a b : ℝ≥0} (hab : a ≤ b) :
    (∫ s in Ioc a b, f s ∂nnvolume) = ∫ s in (a : ℝ)..(b : ℝ), f s.toNNReal := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab)]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (a : ℝ) (b : ℝ) = Ioc a b := by
    ext x; simp only [mem_preimage, mem_Ioc, NNReal.coe_lt_coe, NNReal.coe_le_coe]
  have hres : nnvolume.restrict (Ioc a b) =
      (volume.restrict (Ioc (a : ℝ) (b : ℝ))).comap ((↑) : ℝ≥0 → ℝ) := by
    rw [nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_restrict, hpre]
  have h1 : ∫ s, f s ∂((volume.restrict (Ioc (a : ℝ) (b : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) =
      ∫ s, f s.toNNReal ∂(((volume.restrict (Ioc (a : ℝ) (b : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).map
        ((↑) : ℝ≥0 → ℝ)) := by
    rw [NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
    simp only [Real.toNNReal_coe]
  have hmap : ((volume.restrict (Ioc (a : ℝ) (b : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (a : ℝ) (b : ℝ)) := by
    rw [NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
      Measure.restrict_eq_self_of_ae_mem]
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
      ⟨s.toNNReal, Real.coe_toNNReal s (a.coe_nonneg.trans hs.1.le)⟩
  rw [hres, h1, hmap]

private lemma integrableOn_starStatePath_and_ctrl (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w)
    (T : ℝ≥0) :
    IntegrableOn (fun s ↦ a * starStatePath a w s + starCtrlPath a w s) (Ioc 0 T) nnvolume ∧
      IntegrableOn (starCtrlPath a w) (Ioc 0 T) nnvolume := by
  let k₀ := starEpochIndex a w T
  have hspec := starEpochIndex_spec a hw T
  have hq_cont := continuous_starStatePath a hw
  have hq_int : IntegrableOn (starStatePath a w) (Ioc 0 T) nnvolume := by
    rw [integrableOn_nnvolume_iff_interval]
    exact (hq_cont.comp continuous_real_toNNReal).integrableOn_Ioc
  have hgain_bdd : ∀ s ∈ Ioc 0 T, |starCtrlPath a w s| ≤
      (2 * ∑ j ∈ Finset.range (k₀ + 1), |epochGainPath a w j|) * |starStatePath a w s| := by
    intro s hs
    have hj_le : starEpochIndex a w s ≤ k₀ := by
      by_contra hgt
      exact (((WithTop.coe_le_coe.mpr hs.2).trans_lt hspec.2).trans_le
        ((epochStartPath_mono a w (Nat.succ_le_of_lt (not_le.mp hgt))).trans
          (starEpochIndex_spec a hw s).1)).false
    rw [starCtrlPath_def, abs_mul, abs_mul, abs_neg, abs_two]
    have hsum_ge := Finset.single_le_sum (f := fun j ↦ |epochGainPath a w j|)
      (fun j _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le))
    nlinarith [abs_nonneg (starStatePath a w s)]
  have hu_meas : AEStronglyMeasurable (starCtrlPath a w) (nnvolume.restrict (Ioc 0 T)) := by
    have idx_mono : Monotone (starEpochIndex a w) := fun s₁ s₂ hs ↦ by
      by_contra hgt
      exact (((starEpochIndex_spec a hw s₂).2.trans_le
        ((epochStartPath_mono a w (Nat.succ_le_of_lt (not_le.mp hgt))).trans
          (starEpochIndex_spec a hw s₁).1)).trans_le (WithTop.coe_le_coe.mpr hs)).false
    exact ((measurable_const.mul ((measurable_from_top (f := epochGainPath a w)).comp
      idx_mono.measurable)).mul hq_cont.measurable).aestronglyMeasurable.restrict
  have hu_int : IntegrableOn (starCtrlPath a w) (Ioc 0 T) nnvolume := by
    refine (hq_int.abs.const_mul
      (2 * ∑ j ∈ Finset.range (k₀ + 1), |epochGainPath a w j|)).mono' hu_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simpa [Real.norm_eq_abs, norm_mul] using hgain_bdd s hs
  exact ⟨(hq_int.const_mul a).add hu_int, hu_int⟩

private lemma integral_Ioc_nnvolume_add {f : ℝ≥0 → ℝ} {b c : ℝ≥0}
    (hbc : b ≤ c) (hf : IntegrableOn f (Ioc 0 c) nnvolume) :
    (∫ s in Ioc 0 b, f s ∂nnvolume) + ∫ s in Ioc b c, f s ∂nnvolume =
      ∫ s in Ioc 0 c, f s ∂nnvolume := by
  rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl b)) measurableSet_Ioc
    (hf.mono_set (Ioc_subset_Ioc_right hbc)) (hf.mono_set (Ioc_subset_Ioc_left zero_le)),
    Ioc_union_Ioc_eq_Ioc zero_le hbc]

private lemma integral_Ioc_nnvolume_shift {f : ℝ≥0 → ℝ} (u τ : ℝ≥0) :
    (∫ s in Ioc u (u + τ), f s ∂nnvolume) = ∫ r in Ioc 0 τ, f (u + r) ∂nnvolume := by
  rw [integral_Ioc_nnvolume_eq_interval le_self_add, integral_Ioc_nnvolume_eq_interval zero_le]
  have hshift := intervalIntegral.integral_comp_add_left (fun s : ℝ ↦ f s.toNNReal) (u : ℝ)
    (a := (0 : ℝ)) (b := (τ : ℝ))
  simp only [NNReal.coe_add, add_zero] at hshift ⊢
  rw [← hshift]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le τ.coe_nonneg] at hr
  rw [show (u : ℝ) + r = ((u + r.toNNReal : ℝ≥0) : ℝ) by
    rw [NNReal.coe_add, Real.coe_toNNReal r hr.1], Real.toNNReal_coe]

private lemma setIntegral_Ioc_congr_Ioo {f g : ℝ≥0 → ℝ} {a b : ℝ≥0} (h : EqOn f g (Ioo a b)) :
    (∫ s in Ioc a b, f s ∂nnvolume) = ∫ s in Ioc a b, g s ∂nnvolume := by
  have hIoo : (Ioo a b : Set ℝ≥0) =ᵐ[nnvolume] (Ioc a b : Set ℝ≥0) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun x hx ↦ absurd ⟨hx.1.1, hx.1.2.le⟩ hx.2) (nnvolume_singleton b),
      measure_mono_null (fun x hx ↦ by
        by_contra hxb; exact hx.2 ⟨hx.1.1, lt_of_le_of_ne hx.1.2 hxb⟩) (nnvolume_singleton b)⟩
  rw [← setIntegral_congr_set hIoo]
  exact (setIntegral_congr_fun measurableSet_Ioo h).trans (setIntegral_congr_set hIoo)

private lemma epochBranchPath_integral_eq (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (k : ℕ)
    {u : ℝ≥0} (hu : epochStartPath a w k = (u : WithTop ℝ≥0)) {τ : ℝ≥0} :
    epochBranchPath a w k τ = epochStateInitPath a w k +
      (∫ r in Ioc 0 τ, (a - 2 * epochGainPath a w k) * epochBranchPath a w k r ∂nnvolume) +
      (w (u + τ) - w u) := by
  have hu_untop : (epochStatePath a w k).start.untopD 0 = u := by
    rw [← epochStartPath_def, hu, WithTop.untopD_coe]
  have hbranch_eq : epochBranchPath a w k =
      linSol (a - 2 * epochGainPath a w k) (epochStateInitPath a w k)
        (fun r ↦ w (u + r) - w u) := by
    ext r; simp only [epochBranchPath_def, epochStepBranch, epochGainPath_def,
      epochStateInitPath_def, hu_untop]
  have hint_eq := linSol_integral_eq (a - 2 * epochGainPath a w k) (epochStateInitPath a w k)
    (δw := fun r : ℝ≥0 ↦ w (u + r) - w u)
    ((hw.comp (continuous_const.add continuous_id')).sub continuous_const) τ
  rw [← hbranch_eq] at hint_eq
  have hint_nn := integral_Ioc_nnvolume_eq_interval
    (f := fun r ↦ (a - 2 * epochGainPath a w k) * epochBranchPath a w k r) zero_le (b := τ)
  simp only [NNReal.coe_zero] at hint_nn
  rwa [← hint_nn] at hint_eq

/-- Pathwise SDE solvability for `(starStatePath a w, starCtrlPath a w)` along any continuous
driving path `w` with `w 0 = 0`. -/
theorem starStatePath_solvesPathwiseLinearControlSDE (a : ℝ) {w : ℝ≥0 → ℝ}
    (hw : Continuous w) (hw0 : w 0 = 0) :
    SolvesPathwiseLinearControlSDE a (starCtrlPath a w) w (starStatePath a w) := by
  rw [solvesPathwiseLinearControlSDE_iff]
  refine ⟨continuous_starStatePath a hw, starStatePath_zero a hw, fun T ↦
    (integrableOn_starStatePath_and_ctrl a hw T).1, fun T ↦ ?_⟩
  let k₀ := starEpochIndex a w T
  have hspec := starEpochIndex_spec a hw T
  have hfin_k0 : epochStartPath a w k₀ < ⊤ := hspec.1.trans_lt (WithTop.coe_lt_top T)
  have hint_T := (integrableOn_starStatePath_and_ctrl a hw T).1
  have hind : ∀ k ≤ k₀, ∀ t : ℝ≥0, t ≤ T → (t : WithTop ℝ≥0) ≤ epochStartPath a w (k + 1) →
      starStatePath a w t =
        (∫ s in Ioc 0 t, (a * starStatePath a w s + starCtrlPath a w s) ∂nnvolume) + w t := by
    intro k
    induction k with
    | zero =>
        intro _ t _ htk1
        have hbr := starStatePath_eq_branch_of_le a hw (epochStartPath_zero a w) zero_le htk1
        rw [tsub_zero] at hbr
        have heq_on : EqOn (fun s ↦ a * starStatePath a w s + starCtrlPath a w s)
            (fun s ↦ (a - 2 * epochGainPath a w 0) * epochBranchPath a w 0 s) (Ioo 0 t) := by
          intro s hs
          have hs_lt := (WithTop.coe_lt_coe.mpr hs.2).trans_le htk1
          have hs_ge : epochStartPath a w 0 ≤ (s : WithTop ℝ≥0) := by
            rw [epochStartPath_zero]; exact WithTop.coe_le_coe.mpr zero_le
          dsimp only
          rw [starCtrlPath_eq_on_epoch a hw hs_ge hs_lt,
            starStatePath_eq_branch a hw (epochStartPath_zero a w) zero_le hs_lt, tsub_zero]
          ring
        have hint_eq := setIntegral_Ioc_congr_Ioo heq_on
        have hbr_int := epochBranchPath_integral_eq a hw 0 (epochStartPath_zero a w) (τ := t)
        simp only [epochStateInitPath_zero, zero_add, sub_zero, hw0] at hbr_int
        exact hbr.trans (hbr_int.trans (by rw [← hint_eq]))
    | succ m ih =>
        intro hm_le t ht_T htk1
        have hm_le' : m ≤ k₀ := Nat.le_of_succ_le hm_le
        obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp
          ((epochStartPath_mono a w hm_le).trans_lt hfin_k0).ne
        have hu_le_T : u ≤ T := WithTop.coe_le_coe.mp
          ((hu.symm ▸ epochStartPath_mono a w hm_le).trans hspec.1)
        rcases le_or_gt t u with htu | hut
        · exact ih hm_le' t ht_T (hu.symm ▸ WithTop.coe_le_coe.mpr htu)
        · have ih_u := ih hm_le' u hu_le_T (hu.symm ▸ le_rfl)
          have hbr := starStatePath_eq_branch_of_le a hw hu.symm hut.le htk1
          have hbr_int := epochBranchPath_integral_eq a hw (m + 1) hu.symm (τ := t - u)
          have hinit_eq : epochStateInitPath a w (m + 1) = starStatePath a w u :=
            (starStatePath_at_epochStart a hw hu.symm).symm
          have hsplit := integral_Ioc_nnvolume_add hut.le
            (hint_T.mono_set (Ioc_subset_Ioc_right ht_T))
          have heq_on : EqOn (fun s ↦ a * starStatePath a w s + starCtrlPath a w s)
              (fun s ↦ (a - 2 * epochGainPath a w (m + 1)) *
                epochBranchPath a w (m + 1) (s - u))
              (Ioo u t) := fun s hs ↦ by
            have hs_ge : epochStartPath a w (m + 1) ≤ (s : WithTop ℝ≥0) :=
              hu.symm ▸ WithTop.coe_le_coe.mpr hs.1.le
            have hs_lt := (WithTop.coe_lt_coe.mpr hs.2).trans_le htk1
            dsimp only; rw [starCtrlPath_eq_on_epoch a hw hs_ge hs_lt,
              starStatePath_eq_branch a hw hu.symm hs.1.le hs_lt]; ring
          have hint_eq : (∫ s in Ioc u t,
              (a * starStatePath a w s + starCtrlPath a w s) ∂nnvolume) =
              ∫ r in Ioc 0 (t - u),
                (a - 2 * epochGainPath a w (m + 1)) * epochBranchPath a w (m + 1) r ∂nnvolume := by
            rw [setIntegral_Ioc_congr_Ioo heq_on]
            calc (∫ s in Ioc u t, (a - 2 * epochGainPath a w (m + 1)) *
                    epochBranchPath a w (m + 1) (s - u) ∂nnvolume)
                = ∫ s in Ioc u (u + (t - u)), (a - 2 * epochGainPath a w (m + 1)) *
                    epochBranchPath a w (m + 1) (s - u) ∂nnvolume := by
                  rw [add_tsub_cancel_of_le hut.le]
              _ = ∫ r in Ioc 0 (t - u), (a - 2 * epochGainPath a w (m + 1)) *
                    epochBranchPath a w (m + 1) r ∂nnvolume := by
                  rw [integral_Ioc_nnvolume_shift u (t - u)]; simp only [add_tsub_cancel_left]
          rw [hbr, hbr_int, hinit_eq, ih_u, add_tsub_cancel_of_le hut.le, ← hint_eq]
          linarith [hsplit]
  exact hind k₀ le_rfl T le_rfl hspec.2.le

private lemma hittingAfter_eq_top_of_lt_epochStartPath (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w)
    {k : ℕ} {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) < epochStartPath a w (k + 1)) (u : ℝ≥0) :
    hittingAfter (fun r (_ : Unit) ↦ starStatePath a w (min r t))
      {x : ℝ | (2 : ℝ) ^ k ≤ |x|} u () = ⊤ :=
  hittingAfter_eq_top_iff.mpr fun s _ ↦ not_le.mpr <|
    abs_starStatePath_lt_pow a hw ((WithTop.coe_le_coe.mpr (min_le_right s t)).trans_lt ht)

private lemma hittingAfter_eq_of_lt {f : ℝ≥0 → ℝ} {S : Set ℝ} {a b : ℝ≥0}
    (hab : a ≤ b) (hfb : f b ∈ S) (hlt : ∀ r, a ≤ r → r < b → f r ∉ S) :
    hittingAfter (fun r (_ : Unit) ↦ f r) S a () = (b : WithTop ℝ≥0) := by
  refine le_antisymm (hittingAfter_le_of_mem hab hfb) (le_of_not_gt fun h ↦ ?_)
  obtain ⟨r, ⟨har, hrb⟩, hmem⟩ := hittingAfter_lt_iff.mp h
  exact hlt r har hrb hmem

private lemma hittingAfter_eq_of_agree_le {f g : ℝ≥0 → ℝ} {S : Set ℝ} {a b : ℝ≥0}
    (hab : a ≤ b) (hfg : ∀ r, a ≤ r → r ≤ b → f r = g r)
    (hg : hittingAfter (fun r (_ : Unit) ↦ g r) S a () = (b : WithTop ℝ≥0)) (hfb : f b ∈ S) :
    hittingAfter (fun r (_ : Unit) ↦ f r) S a () = (b : WithTop ℝ≥0) :=
  hittingAfter_eq_of_lt hab hfb fun r har hrb hmem ↦
    notMem_of_lt_hittingAfter (hg ▸ WithTop.coe_lt_coe.mpr hrb) har (hfg r har hrb.le ▸ hmem)

private lemma pathHitSeq_eq_epochStartPath_succ (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w)
    {t : ℝ≥0} :
    ∀ k : ℕ,
      ((t : WithTop ℝ≥0) < epochStartPath a w (k + 1) →
        pathHitSeq (fun s ↦ starStatePath a w (min s t)) k = ⊤) ∧
      (epochStartPath a w (k + 1) ≤ (t : WithTop ℝ≥0) →
        pathHitSeq (fun s ↦ starStatePath a w (min s t)) k = epochStartPath a w (k + 1)) := by
  intro k
  let qT : ℝ≥0 → ℝ := fun s ↦ starStatePath a w (min s t)
  induction k with
  | zero =>
      refine ⟨fun ht1 ↦ ?_, fun hle ↦ ?_⟩
      · simpa only [pathHitSeq, pow_zero] using
          hittingAfter_eq_top_of_lt_epochStartPath a hw ht1 0
      · have hfin : epochStartPath a w 1 < ⊤ := hle.trans_lt (WithTop.coe_lt_top t)
        obtain ⟨_, u0, d, hu, hv, _, hexit, _, hlt_d⟩ := epochStartPath_strict_step a hw hfin
        obtain rfl : u0 = 0 := WithTop.coe_injective (hu.symm.trans (epochStartPath_zero a w))
        simp only [zero_add] at hv
        have hd_le_t : d ≤ t := WithTop.coe_le_coe.mp (hv ▸ hle)
        have hqT_d : qT d ∈ {x : ℝ | (1 : ℝ) ≤ |x|} := by
          have h1 : starStatePath a w d = epochBranchPath a w 0 d := by
            rw [starStatePath_eq_branch_of_le a hw (epochStartPath_zero a w) zero_le hv.symm.le,
              tsub_zero]
          simp only [mem_ofPred_eq, qT, min_eq_left hd_le_t, h1, hexit, pow_zero, le_refl]
        have hqT_lt : ∀ r, 0 ≤ r → r < d → qT r ∉ {x : ℝ | (1 : ℝ) ≤ |x|} := fun s _ hs ↦ by
          have h1 : starStatePath a w s = epochBranchPath a w 0 s := by
            rw [starStatePath_eq_branch a hw (epochStartPath_zero a w) zero_le
              (hv ▸ WithTop.coe_lt_coe.mpr hs), tsub_zero]
          simp only [mem_ofPred_eq, qT, min_eq_left (hs.le.trans hd_le_t), h1, not_le]
          simpa only [pow_zero] using hlt_d s hs
        change hittingAfter (fun r (_ : Unit) ↦ qT r) {x : ℝ | (1 : ℝ) ≤ |x|} 0 () =
          epochStartPath a w 1
        rw [hv]; exact hittingAfter_eq_of_lt zero_le hqT_d hqT_lt
  | succ m ih =>
      refine ⟨fun htk ↦ ?_, fun hle ↦ ?_⟩
      · by_cases htm : (t : WithTop ℝ≥0) < epochStartPath a w (m + 1)
        · change (match pathHitSeq qT m with
            | ⊤ => ⊤
            | some u => hittingAfter (fun r (_ : Unit) ↦ qT r)
                {x : ℝ | (2 : ℝ) ^ (m + 1) ≤ |x|} u ()) = ⊤
          rw [ih.1 htm]
        · have hm_le : epochStartPath a w (m + 1) ≤ (t : WithTop ℝ≥0) := le_of_not_gt htm
          obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (hm_le.trans_lt (WithTop.coe_lt_top t)).ne
          change (match pathHitSeq qT m with
            | ⊤ => ⊤
            | some u => hittingAfter (fun r (_ : Unit) ↦ qT r)
                {x : ℝ | (2 : ℝ) ^ (m + 1) ≤ |x|} u ()) = ⊤
          rw [ih.2 hm_le, hu.symm]; exact hittingAfter_eq_top_of_lt_epochStartPath a hw htk u
      · have hm_le : epochStartPath a w (m + 1) ≤ (t : WithTop ℝ≥0) :=
          (epochStartPath_mono a w (Nat.le_succ _)).trans hle
        have hfin : epochStartPath a w (m + 2) < ⊤ := hle.trans_lt (WithTop.coe_lt_top t)
        obtain ⟨_, u, d, hu, hv, _, hexit, _, hlt_d⟩ := epochStartPath_strict_step a hw hfin
        have hud_le_t : u + d ≤ t := WithTop.coe_le_coe.mp (hv ▸ hle)
        have hqT_ud : qT (u + d) ∈ {x : ℝ | (2 : ℝ) ^ (m + 1) ≤ |x|} := by
          have h1 : starStatePath a w (u + d) = epochBranchPath a w (m + 1) d := by
            rw [starStatePath_eq_branch_of_le a hw hu le_self_add hv.symm.le,
              add_tsub_cancel_left]
          simp only [mem_ofPred_eq, qT, min_eq_left hud_le_t, h1, hexit, le_refl]
        have hqT_lt : ∀ s : ℝ≥0, u ≤ s → s < u + d →
            qT s ∉ {x : ℝ | (2 : ℝ) ^ (m + 1) ≤ |x|} := fun s hus hsd ↦ by
          have h1 : starStatePath a w s = epochBranchPath a w (m + 1) (s - u) :=
            starStatePath_eq_branch a hw hu hus (hv ▸ WithTop.coe_lt_coe.mpr hsd)
          simp only [mem_ofPred_eq, qT, min_eq_left (hsd.le.trans hud_le_t), h1, not_le]
          exact hlt_d (s - u) ((tsub_lt_iff_left hus).mpr hsd)
        change (match pathHitSeq qT m with
          | ⊤ => ⊤
          | some u' => hittingAfter (fun r (_ : Unit) ↦ qT r)
              {x : ℝ | (2 : ℝ) ^ (m + 1) ≤ |x|} u' ()) = epochStartPath a w (m + 2)
        rw [ih.2 hm_le, hu, hv]; exact hittingAfter_eq_of_lt le_self_add hqT_ud hqT_lt

private lemma pathEpochStart_eq_epochStartPath (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w)
    {t : ℝ≥0} {k : ℕ} (hle : epochStartPath a w k ≤ (t : WithTop ℝ≥0)) :
    pathEpochStart (fun s ↦ starStatePath a w (min s t)) k = epochStartPath a w k := by
  cases k with
  | zero => exact (epochStartPath_zero a w).symm
  | succ m => exact (pathHitSeq_eq_epochStartPath_succ a hw m).2 hle

private lemma pathGainSeq_eq_epochGainPath (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) {t : ℝ≥0} :
    ∀ {k : ℕ}, epochStartPath a w k ≤ (t : WithTop ℝ≥0) →
      pathGainSeq (fun s ↦ starStatePath a w (min s t)) k = epochGainPath a w k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hle
      match k with
      | 0 => simp [pathGainSeq, epochGainPath_zero]
      | 1 => simp [pathGainSeq, epochGainPath_one]
      | m + 2 =>
          have hfin : epochStartPath a w (m + 2) < ⊤ := hle.trans_lt (WithTop.coe_lt_top t)
          have hle1 : epochStartPath a w (m + 1) ≤ (t : WithTop ℝ≥0) :=
            (epochStartPath_mono a w (Nat.le_succ _)).trans hle
          obtain ⟨_, u, d, hu, hv, hd_pos, _⟩ := epochStartPath_strict_step a hw hfin
          rw [epochGainPath_succ_eq a hw (k := m + 1) (by omega) hfin]
          simp only [pathGainSeq, pathEpochStart_eq_epochStartPath a hw hle1,
            pathEpochStart_eq_epochStartPath a hw hle, hu, hv]
          have hdiff : ((u + d : ℝ≥0) : ℝ) - (u : ℝ) = (d : ℝ) := by rw [NNReal.coe_add]; ring
          rw [ite_eq_left (hdiff ▸ NNReal.coe_pos.mpr hd_pos)]
          simp only [WithTop.untopD_coe, hdiff, ih (m + 1) (Nat.lt_succ_self _) hle1]

private lemma activeEpochIndex_eq_starEpochIndex (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w)
    (t : ℝ≥0) :
    activeEpochIndex t (starStatePath a w) = starEpochIndex a w t := by
  let qT : ℝ≥0 → ℝ := fun s ↦ starStatePath a w (min s t)
  have hiff : ∀ k : ℕ, (¬ (pathHitSeq qT k ≤ (t : WithTop ℝ≥0))) ↔
      ((t : WithTop ℝ≥0) < epochStartPath a w (k + 1)) := fun k ↦ by
    by_cases h : (t : WithTop ℝ≥0) < epochStartPath a w (k + 1)
    · rw [(pathHitSeq_eq_epochStartPath_succ a hw k).1 h]
      exact ⟨fun _ ↦ h, fun _ hle ↦ (WithTop.coe_lt_top t).not_ge hle⟩
    · have hle : epochStartPath a w (k + 1) ≤ (t : WithTop ℝ≥0) := le_of_not_gt h
      rw [(pathHitSeq_eq_epochStartPath_succ a hw k).2 hle]
      exact ⟨fun hnot ↦ absurd hle hnot, fun hlt ↦ absurd hlt h⟩
  simp only [activeEpochIndex, starEpochIndex]; congr 1; ext k; exact hiff k

/-- Pathwise causal consistency: `starCtrlPath a w t = sigmaStar.control t (starStatePath a w)`
for every continuous driving path `w` and every `t : ℝ≥0`. -/
theorem starCtrlPath_eq_sigmaStar (a : ℝ) {w : ℝ≥0 → ℝ} (hw : Continuous w) (t : ℝ≥0) :
    starCtrlPath a w t = sigmaStar.control t (starStatePath a w) := by
  rw [starCtrlPath_def, sigmaStar_control, activeEpochIndex_eq_starEpochIndex a hw t]
  exact pathGainSeq_eq_epochGainPath a hw (starEpochIndex_spec a hw t).1 ▸ rfl

/-- Process-level causal consistency: `(starStateProcess a W, starCtrlProcess a W)` implements
`sigmaStar` pathwise whenever `W` has continuous paths. -/
theorem starCtrlPath_implementsCausalStrategy {Ω : Type*} (a : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (hW : ∀ ω, Continuous (fun t ↦ W t ω)) :
    ImplementsCausalStrategy sigmaStar (fun t ω ↦ starStatePath a (fun s ↦ W s ω) t)
      (fun t ω ↦ starCtrlPath a (fun s ↦ W s ω) t) :=
  fun t ω ↦ starCtrlPath_eq_sigmaStar a (hW ω) t

private lemma pathHitSeq_eq_of_agree_lt (a : ℝ) {w q : ℝ≥0 → ℝ} (hw : Continuous w)
    {k : ℕ} {u s T : ℝ≥0} (hu : epochStartPath a w k = (u : WithTop ℝ≥0))
    (hs_mem : s ∈ Icc u T) (hs_lt : (s : WithTop ℝ≥0) < epochStartPath a w (k + 1))
    (h_agree_u : ∀ r ≤ u, q r = starStatePath a w r)
    (h_small : ∀ r, u ≤ r → r ≤ T → |q r| < (2 : ℝ) ^ k) :
    ∀ j : ℕ,
      (j < k → pathHitSeq (fun r ↦ q (min r s)) j = epochStartPath a w (j + 1)) ∧
      (k ≤ j → pathHitSeq (fun r ↦ q (min r s)) j = ⊤) := by
  let qS : ℝ≥0 → ℝ := fun r ↦ q (min r s)
  let qU : ℝ≥0 → ℝ := fun r ↦ starStatePath a w (min r u)
  have hfg : ∀ r ≤ u, qS r = qU r := fun r hr ↦ by
    simp only [qS, qU, min_eq_left (hr.trans hs_mem.1), min_eq_left hr, h_agree_u r hr]
  have hqS_lt : ∀ j < k, pathHitSeq qS j = epochStartPath a w (j + 1) := fun j hj ↦ by
    induction j with
    | zero =>
        have h1_le_u : epochStartPath a w 1 ≤ (u : WithTop ℝ≥0) :=
          hu ▸ epochStartPath_mono a w (Nat.succ_le_of_lt hj)
        have hfin : epochStartPath a w 1 < ⊤ := h1_le_u.trans_lt (WithTop.coe_lt_top u)
        obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
        have hbu : b ≤ u := WithTop.coe_le_coe.mp (hb ▸ h1_le_u)
        have hU := (pathHitSeq_eq_epochStartPath_succ a hw (t := u) 0).2 h1_le_u
        rw [← hb] at hU ⊢
        have hmem_S : qS b ∈ {x : ℝ | (1 : ℝ) ≤ |x|} := by
          rw [mem_ofPred_eq, hfg b hbu,
            show qU b = starStatePath a w b by simp [qU, min_eq_left hbu],
            starStatePath_at_epochStart a hw hb.symm]
          simpa using (abs_epochStateInitPath_succ a hw hfin).ge
        exact hittingAfter_eq_of_agree_le zero_le (fun r _ hr ↦ hfg r (hr.trans hbu)) hU hmem_S
    | succ m ih =>
        have hm1_le_u : epochStartPath a w (m + 1) ≤ (u : WithTop ℝ≥0) :=
          hu ▸ epochStartPath_mono a w hj.le
        have hm2_le_u : epochStartPath a w (m + 2) ≤ (u : WithTop ℝ≥0) :=
          hu ▸ epochStartPath_mono a w (Nat.succ_le_of_lt hj)
        obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp (hm1_le_u.trans_lt (WithTop.coe_lt_top u)).ne
        obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp (hm2_le_u.trans_lt (WithTop.coe_lt_top u)).ne
        have hvb : v ≤ b :=
          WithTop.coe_le_coe.mp (hv ▸ hb ▸ epochStartPath_mono a w (Nat.le_succ _))
        have hbu : b ≤ u := WithTop.coe_le_coe.mp (hb ▸ hm2_le_u)
        have hU1 := (pathHitSeq_eq_epochStartPath_succ a hw (t := u) m).2 hm1_le_u
        have hU2 := (pathHitSeq_eq_epochStartPath_succ a hw (t := u) (m + 1)).2 hm2_le_u
        have hU2' : hittingAfter (fun r (_ : Unit) ↦ qU r)
            {x : ℝ | (2 : ℝ) ^ (m + 1) ≤ |x|} v () = (b : WithTop ℝ≥0) := by
          change (match pathHitSeq qU m with
            | ⊤ => ⊤
            | some v' => hittingAfter (fun r (_ : Unit) ↦ qU r)
                {x : ℝ | (2 : ℝ) ^ (m + 1) ≤ |x|} v' ()) = epochStartPath a w (m + 2) at hU2
          rw [hU1, ← hv, ← hb] at hU2; exact hU2
        have hmem_S : qS b ∈ {x : ℝ | (2 : ℝ) ^ (m + 1) ≤ |x|} := by
          rw [mem_ofPred_eq, hfg b hbu,
            show qU b = starStatePath a w b by simp [qU, min_eq_left hbu],
            starStatePath_at_epochStart a hw hb.symm]
          exact (abs_epochStateInitPath_succ a hw (hm2_le_u.trans_lt (WithTop.coe_lt_top u))).ge
        change (match pathHitSeq qS m with
          | ⊤ => ⊤
          | some v' => hittingAfter (fun r (_ : Unit) ↦ qS r)
              {x : ℝ | (2 : ℝ) ^ (m + 1) ≤ |x|} v' ()) = epochStartPath a w (m + 2)
        rw [ih (Nat.lt_of_succ_lt hj), ← hv, ← hb]
        exact hittingAfter_eq_of_agree_le hvb (fun r _ hr ↦ hfg r (hr.trans hbu)) hU2' hmem_S
  refine fun j ↦ ⟨hqS_lt j, fun hkj ↦ ?_⟩
  induction j with
  | zero =>
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkj
      obtain rfl : u = 0 := WithTop.coe_injective (hu.symm.trans (epochStartPath_zero a w))
      have hnot : ∀ r : ℝ≥0, ¬ ((1 : ℝ) ≤ |qS r|) := fun r ↦ by
        simpa only [qS, pow_zero, not_le] using
          h_small (min r s) zero_le ((min_le_right r s).trans hs_mem.2)
      simpa only [pathHitSeq] using hittingAfter_eq_top_iff.mpr fun r _ ↦ hnot r
  | succ m ih =>
      change (match pathHitSeq qS m with
        | ⊤ => ⊤
        | some v' => hittingAfter (fun r (_ : Unit) ↦ qS r)
            {x : ℝ | (2 : ℝ) ^ (m + 1) ≤ |x|} v' ()) = ⊤
      rcases lt_or_eq_of_le hkj with hlt_k | rfl
      · rw [ih (Nat.le_of_lt_succ hlt_k)]
      · rw [hqS_lt m (Nat.lt_succ_self m), hu]; dsimp only
        refine hittingAfter_eq_top_iff.mpr fun r _ ↦ ?_
        rcases le_or_gt (min r s) u with hle_u | hgt_u
        · rw [mem_ofPred_eq, show qS r = starStatePath a w (min r s) by
            simp [qS, h_agree_u (min r s) hle_u]]
          exact not_le.mpr (abs_starStatePath_lt_pow a hw
            ((WithTop.coe_le_coe.mpr (min_le_right r s)).trans_lt hs_lt))
        · exact not_le.mpr (h_small (min r s) hgt_u.le ((min_le_right r s).trans hs_mem.2))

private lemma control_eq_of_agree_lt (a : ℝ) {w q : ℝ≥0 → ℝ} (hw : Continuous w)
    {k : ℕ} {u T : ℝ≥0} (hu : epochStartPath a w k = (u : WithTop ℝ≥0))
    (hT : (T : WithTop ℝ≥0) < epochStartPath a w (k + 1))
    (h_agree_u : ∀ s ≤ u, q s = starStatePath a w s)
    (h_small : ∀ s, u ≤ s → s ≤ T → |q s| < (2 : ℝ) ^ k) :
    ∀ s ∈ Icc u T, sigmaStar.control s q = -2 * epochGainPath a w k * q s := by
  intro s hs
  have hs_lt : (s : WithTop ℝ≥0) < epochStartPath a w (k + 1) :=
    (WithTop.coe_le_coe.mpr hs.2).trans_lt hT
  have hseq := pathHitSeq_eq_of_agree_lt a hw hu hs hs_lt h_agree_u h_small
  let qS : ℝ≥0 → ℝ := fun r ↦ q (min r s)
  have hidx_eq : activeEpochIndex s q = k := by
    have hfind : {j : ℕ | ¬ (pathHitSeq qS j ≤ (s : WithTop ℝ≥0))} = {j : ℕ | k ≤ j} := by
      ext j
      rw [mem_ofPred_eq, mem_ofPred_eq]
      by_cases hjk : j < k
      · rw [show pathHitSeq qS j = epochStartPath a w (j + 1) from (hseq j).1 hjk]
        have hle_s : epochStartPath a w (j + 1) ≤ (s : WithTop ℝ≥0) :=
          (epochStartPath_mono a w (Nat.succ_le_of_lt hjk)).trans (hu ▸ WithTop.coe_le_coe.mpr hs.1)
        exact iff_of_false (not_not.mpr hle_s) hjk.not_ge
      · have hkj : k ≤ j := not_lt.mp hjk
        rw [show pathHitSeq qS j = ⊤ from (hseq j).2 hkj]
        exact iff_of_true (fun hle ↦ (WithTop.coe_lt_top s).not_ge hle) hkj
    rw [activeEpochIndex, show (fun r ↦ q (min r s)) = qS by rfl, hfind]
    exact le_antisymm (Nat.sInf_le (mem_ofPred_eq.mpr le_rfl))
      (le_csInf ⟨k, mem_ofPred_eq.mpr le_rfl⟩ fun _ h ↦ h)
  have hgain_eq : pathGainSeq qS k = epochGainPath a w k := by
    have hpath_eq : ∀ j ≤ k,
        pathEpochStart qS j = pathEpochStart (fun r ↦ starStatePath a w (min r u)) j := by
      intro j hj
      cases j with
      | zero => rfl
      | succ m =>
          have hm1 : epochStartPath a w (m + 1) ≤ (u : WithTop ℝ≥0) :=
            hu ▸ epochStartPath_mono a w hj
          exact ((hseq m).1 hj).trans
            ((pathHitSeq_eq_epochStartPath_succ a hw (t := u) m).2 hm1).symm
    have hind : ∀ j ≤ k,
        pathGainSeq qS j = pathGainSeq (fun r ↦ starStatePath a w (min r u)) j := by
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ih =>
          intro hj
          match j with
          | 0 => rfl
          | 1 => rfl
          | m + 2 =>
              simp only [pathGainSeq, hpath_eq (m + 1) (by omega), hpath_eq (m + 2) hj,
                ih (m + 1) (Nat.lt_succ_self _) (by omega)]
    rw [hind k le_rfl, pathGainSeq_eq_epochGainPath a hw (hu ▸ le_rfl)]
  rw [sigmaStar_control, hidx_eq, hgain_eq]

private lemma eq_starStatePath_on_subepoch (a : ℝ) {w q : ℝ≥0 → ℝ} (hw : Continuous w)
    (hq_cont : Continuous q)
    (hint : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ a * q s + sigmaStar.control s q) (Ioc 0 T) nnvolume)
    (heq : ∀ T : ℝ≥0, q T = (∫ s in Ioc 0 T, (a * q s + sigmaStar.control s q) ∂nnvolume) + w T)
    {k : ℕ} {u T : ℝ≥0} (hu : epochStartPath a w k = (u : WithTop ℝ≥0))
    (hT : (T : WithTop ℝ≥0) < epochStartPath a w (k + 1)) (huT : u ≤ T)
    (h_agree_u : ∀ s ≤ u, q s = starStatePath a w s) :
    ∀ s ≤ T, q s = starStatePath a w s := by
  let rHit := hittingAfter (fun r (_ : Unit) ↦ q r) {x : ℝ | (2 : ℝ) ^ k ≤ |x|} u ()
  let R : ℝ≥0 := match rHit with | ⊤ => T | some r => min r T
  have huR : u ≤ R := by
    dsimp only [R]; cases hr : rHit with
    | top => exact huT
    | coe r => exact le_min (WithTop.coe_le_coe.mp (hr ▸ le_hittingAfter ())) huT
  have hRT : R ≤ T := by dsimp only [R]; cases hr : rHit <;> [exact le_rfl; exact min_le_right _ T]
  have hsmall : ∀ s, u ≤ s → s < R → |q s| < (2 : ℝ) ^ k := fun s hus hsR ↦ by
    have hs_lt_hit : (s : WithTop ℝ≥0) < rHit := by
      dsimp only [R] at hsR
      cases hr : rHit with
      | top => exact WithTop.coe_lt_top s
      | coe r =>
          simp only [hr] at hsR
          exact WithTop.coe_lt_coe.mpr (hsR.trans_le (min_le_left _ _))
    exact lt_of_not_ge (notMem_of_lt_hittingAfter hs_lt_hit hus)
  have hagree_R : ∀ s ≤ R, q s = starStatePath a w s := by
    intro s hsR
    rcases le_or_gt s u with hsu | hus
    · exact h_agree_u s hsu
    · have hagree_lt : ∀ R' < R, ∀ y ≤ R', q y = starStatePath a w y := fun R' hR' ↦ by
        rcases le_or_gt R' u with hRu | huR'
        · exact fun y hy ↦ h_agree_u y (hy.trans hRu)
        · have hR'_lt_k1 : (R' : WithTop ℝ≥0) < epochStartPath a w (k + 1) :=
            (WithTop.coe_le_coe.mpr (hR'.le.trans hRT)).trans_lt hT
          have hctrl := control_eq_of_agree_lt a hw hu hR'_lt_k1 h_agree_u
            (fun y huy hyR' ↦ hsmall y huy (hyR'.trans_lt hR'))
          let z : ℝ≥0 → ℝ := fun τ ↦ q (u + τ)
          have hz_eq : ∀ τ ≤ R' - u, z τ = epochStateInitPath a w k +
              (∫ r in (0 : ℝ)..(τ : ℝ), (a - 2 * epochGainPath a w k) * z r.toNNReal) +
              (w (u + τ) - w u) := fun τ hτ ↦ by
            have hτR' : u + τ ≤ R' :=
              (add_le_add_right hτ u).trans_eq (add_tsub_cancel_of_le huR'.le)
            have hsplit' := integral_Ioc_nnvolume_add le_self_add (hint (u + τ))
            have hcongr : (∫ s in Ioc u (u + τ), (a * q s + sigmaStar.control s q) ∂nnvolume) =
                ∫ r in Ioc 0 τ, (a - 2 * epochGainPath a w k) * z r ∂nnvolume := by
              have heq_on : EqOn (fun s ↦ a * q s + sigmaStar.control s q)
                  (fun s ↦ (a - 2 * epochGainPath a w k) * q s) (Ioc u (u + τ)) := fun y hy ↦ by
                dsimp only; rw [hctrl y ⟨hy.1.le, hy.2.trans hτR'⟩]; ring
              rw [setIntegral_congr_fun measurableSet_Ioc heq_on, integral_Ioc_nnvolume_shift u τ]
            have hqu : q u = epochStateInitPath a w k := by
              rw [h_agree_u u le_rfl, starStatePath_at_epochStart a hw hu]
            have hint_eq' := integral_Ioc_nnvolume_eq_interval
              (f := fun r ↦ (a - 2 * epochGainPath a w k) * z r) (a := (0 : ℝ≥0)) (b := τ) zero_le
            rw [NNReal.coe_zero] at hint_eq'; rw [← hint_eq', ← hcongr]; dsimp only [z]
            linarith [heq u, heq (u + τ), hsplit', hqu]
          have hlin := eq_linSol_of_integral_eq (δw := fun r : ℝ≥0 ↦ w (u + r) - w u)
            ((hw.comp (continuous_const.add continuous_id')).sub continuous_const)
            (hq_cont.comp (continuous_const.add continuous_id')) hz_eq
          intro y hy; rcases le_or_gt y u with hyu | huy
          · exact h_agree_u y hyu
          · have hzy := hlin (y - u) (tsub_le_tsub_right hy u)
            rw [show (q ∘ ((fun _ ↦ u) + fun x ↦ x)) (y - u) = q y by
              simp [add_tsub_cancel_of_le huy.le]] at hzy
            have hu_untop : (epochStatePath a w k).start.untopD 0 = u := by
              rw [← epochStartPath_def, hu, WithTop.untopD_coe]
            have hbranch_eq : epochBranchPath a w k (y - u) =
                linSol (a - 2 * epochGainPath a w k) (epochStateInitPath a w k)
                  (fun r ↦ w (u + r) - w u) (y - u) := by
              simp only [epochBranchPath_def, epochStepBranch, epochGainPath_def,
                epochStateInitPath_def, hu_untop]
            rw [hzy, ← hbranch_eq, starStatePath_eq_branch_of_le a hw hu huy.le
              ((WithTop.coe_le_coe.mpr hy).trans hR'_lt_k1.le)]
      have hlim : Tendsto (fun x : ℝ≥0 ↦ q x - starStatePath a w x) (𝓝[<] R)
          (𝓝 (q R - starStatePath a w R)) :=
        ((hq_cont.continuousAt.sub (continuous_starStatePath a hw).continuousAt).tendsto).mono_left
          nhdsWithin_le_nhds
      have : (𝓝[<] R).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, (zero_le.trans_lt hus).trans_le hsR⟩
      have hzero : q R - starStatePath a w R = 0 :=
        tendsto_nhds_unique hlim (tendsto_const_nhds.congr' <|
          eventually_nhdsWithin_of_forall fun x hx ↦ by simp [hagree_lt x hx x le_rfl])
      rcases eq_or_lt_of_le hsR with rfl | hsR_lt
      · exact sub_eq_zero.mp hzero
      · exact hagree_lt s hsR_lt s le_rfl
  have hR_eq_T : R = T := by
    by_contra hne
    have hR_lt_T : R < T := lt_of_le_of_ne hRT hne
    cases hr : rHit with
    | top => dsimp only [R] at hR_lt_T; simp only [hr] at hR_lt_T; exact lt_irrefl T hR_lt_T
    | coe r =>
        have hr_lt_T : r < T := by
          dsimp only [R] at hR_lt_T; simp only [hr] at hR_lt_T
          by_cases hrt : r ≤ T
          · rwa [min_eq_left hrt] at hR_lt_T
          · exfalso; exact hR_lt_T.ne (min_eq_right (le_of_not_ge hrt))
        have hR_eq_r : R = r := by dsimp only [R]; simp only [hr]; exact min_eq_left hr_lt_T.le
        have hne_top : hittingAfter (fun x (_ : Unit) ↦ q x) {x : ℝ | (2 : ℝ) ^ k ≤ |x|} u () ≠
            ⊤ := by change rHit ≠ ⊤; rw [hr]; exact WithTop.coe_ne_top
        obtain ⟨r', hr', _, hmem⟩ := (isClosed_abs_ge ((2 : ℝ) ^ k)).exists_hittingAfter_eq
          (X := fun x (_ : Unit) ↦ q x) hq_cont hne_top
        obtain rfl : r' = r := WithTop.coe_injective (hr'.symm.trans hr)
        exact (abs_starStatePath_lt_pow a hw (k := k)
          ((WithTop.coe_lt_coe.mpr hr_lt_T).trans hT)).not_ge
          ((hagree_R r' (hR_eq_r ▸ le_rfl)) ▸ hmem)
  intro s hsT; exact hagree_R s (hR_eq_T ▸ hsT)

private lemma eq_starStatePath_on_epoch_closed (a : ℝ) {w q : ℝ≥0 → ℝ} (hw : Continuous w)
    (hq_cont : Continuous q)
    (hint : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ a * q s + sigmaStar.control s q) (Ioc 0 T) nnvolume)
    (heq : ∀ T : ℝ≥0, q T = (∫ s in Ioc 0 T, (a * q s + sigmaStar.control s q) ∂nnvolume) + w T)
    {k : ℕ} {u s : ℝ≥0} (hu : epochStartPath a w k = (u : WithTop ℝ≥0))
    (hus : u < s) (hsk1 : (s : WithTop ℝ≥0) ≤ epochStartPath a w (k + 1))
    (h_agree_u : ∀ y ≤ u, q y = starStatePath a w y) :
    q s = starStatePath a w s := by
  rcases lt_or_eq_of_le hsk1 with hlt | heq_s
  · exact eq_starStatePath_on_subepoch a hw hq_cont hint heq hu hlt hus.le h_agree_u s le_rfl
  · have hagree_lt : ∀ y < s, q y = starStatePath a w y := fun y hy ↦ by
      rcases le_or_gt y u with hyu | huy
      · exact h_agree_u y hyu
      · exact eq_starStatePath_on_subepoch a hw hq_cont hint heq hu
          (heq_s ▸ WithTop.coe_lt_coe.mpr hy) huy.le h_agree_u y le_rfl
    have hlim : Tendsto (fun x : ℝ≥0 ↦ q x - starStatePath a w x) (𝓝[<] s)
        (𝓝 (q s - starStatePath a w s)) :=
      ((hq_cont.continuousAt.sub
        (continuous_starStatePath a hw).continuousAt).tendsto).mono_left nhdsWithin_le_nhds
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_le.trans_lt hus⟩
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim (tendsto_const_nhds.congr' <|
      eventually_nhdsWithin_of_forall fun x hx ↦ by simp [hagree_lt x hx]))

/-- Global pathwise uniqueness for the closed-loop SDE under `sigmaStar`: any continuous path `q`
starting at `0` that solves `q(t) = ∫_0^t (a q(s) + sigmaStar.control s q) ds + w(t)` on
`[0, ∞)` coincides everywhere with `starStatePath a w`. -/
theorem eq_starStatePath_of_solves (a : ℝ) {w q : ℝ≥0 → ℝ}
    (hw : Continuous w) (_hw0 : w 0 = 0)
    (hsol : SolvesPathwiseLinearControlSDE a (fun t ↦ sigmaStar.control t q) w q)
    (t : ℝ≥0) : q t = starStatePath a w t := by
  rw [solvesPathwiseLinearControlSDE_iff] at hsol
  obtain ⟨hq_cont, hq0, hint, heq⟩ := hsol
  let k₀ := starEpochIndex a w t
  have hspec := starEpochIndex_spec a hw t
  have hfin_k0 : epochStartPath a w k₀ < ⊤ := hspec.1.trans_lt (WithTop.coe_lt_top t)
  have hind : ∀ k ≤ k₀, ∀ s : ℝ≥0, s ≤ t →
      (s : WithTop ℝ≥0) ≤ epochStartPath a w (k + 1) → q s = starStatePath a w s := by
    intro k
    induction k with
    | zero =>
        intro _ s _ hsk1
        have hagree_0 : ∀ y ≤ (0 : ℝ≥0), q y = starStatePath a w y := fun y hy ↦ by
          obtain rfl : y = 0 := le_antisymm hy zero_le; rw [hq0, starStatePath_zero a hw]
        rcases eq_or_lt_of_le (zero_le : 0 ≤ s) with rfl | hs_pos
        · exact hagree_0 0 le_rfl
        · exact eq_starStatePath_on_epoch_closed a hw hq_cont hint heq (epochStartPath_zero a w)
            hs_pos hsk1 hagree_0
    | succ m ih =>
        intro hm_le s _ hsk1
        obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp
          ((epochStartPath_mono a w hm_le).trans_lt hfin_k0).ne
        have hu_le_t : u ≤ t := WithTop.coe_le_coe.mp
          ((hu.symm ▸ epochStartPath_mono a w hm_le).trans hspec.1)
        have hagree_u : ∀ y ≤ u, q y = starStatePath a w y := fun y hy ↦
          ih (Nat.le_of_succ_le hm_le) y (hy.trans hu_le_t) (hu.symm ▸ WithTop.coe_le_coe.mpr hy)
        rcases le_or_gt s u with hsu | hus
        · exact hagree_u s hsu
        · exact eq_starStatePath_on_epoch_closed a hw hq_cont hint heq hu.symm hus hsk1 hagree_u
  exact hind k₀ le_rfl t le_rfl hspec.2.le

end CausalStrategyAndPathwiseSolution

end Papers.arxiv_2109_06350

end
