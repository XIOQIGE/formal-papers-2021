module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paritosh Garg, Linus Jordan, Ola Svensson,
   "Semi-Streaming Algorithms for Submodular Matroid Intersection", arXiv:2102.04348,
   https://arxiv.org/abs/2102.04348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Papers.arxiv_2102_04348.SemiStreaming

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Randomized Submodular Local-Ratio Algorithm (`\ref{submodular_alg}`) and Black-Box Lemmas

Formalizes Algorithm `\ref{submodular_alg}` (`submodular_extension.tex:26–49`) via coin-flip product
mass functions `Papers.arxiv_2102_04348.submodularCoinPMF` (`Fin L.length → Bool`) and
stream-prefix state/weight tracking `Papers.arxiv_2102_04348.runSubmodularPrefix`:

- Coin-flip PMF `Papers.arxiv_2102_04348.coinDist`, `Papers.arxiv_2102_04348.coinPMF`,
  `Papers.arxiv_2102_04348.submodularCoinPMF` (reusing `ProbabilityTheory.prodPMF` and
  `ProbabilityTheory.IsProbDist.toPMF`).
- Stream execution `Papers.arxiv_2102_04348.submodularStep`,
  `Papers.arxiv_2102_04348.runSubmodularPrefix`, `Papers.arxiv_2102_04348.submodularState`,
  `Papers.arxiv_2102_04348.submodularWeight`, `Papers.arxiv_2102_04348.submodularZeroWeight`,
  `Papers.arxiv_2102_04348.bestCommonIndep`, prefix coin-independence, and deterministic
  black-box simulation `Papers.arxiv_2102_04348.runLocalRatioTwo_submodularZeroWeight_prefix_eq`.
- Deterministic and realization-wise reductions:
  - Lemma `\ref{submodular_lem1}` (`Papers.arxiv_2102_04348.submodular_lem1`);
  - Repaired Lemma `\ref{submodular_lem3}` (`Papers.arxiv_2102_04348.submodular_lem3`) + Note 3
    counterexample (`Papers.arxiv_2102_04348.erratum3_submodular_lem3_counterexample`);
  - Repaired Lemma `\ref{submodular_lem4}` (`Papers.arxiv_2102_04348.submodular_lem4`) + Note 4
    deletion and memory counterexamples
    (`Papers.arxiv_2102_04348.erratum4_submodular_lem4_deletion_counterexample`,
    `Papers.arxiv_2102_04348.erratum4_submodular_lem4_memory_counterexample`);
  - Lemma `\ref{submodular_lem5}` (`Papers.arxiv_2102_04348.submodular_lem5`) together with
    `f ∅ + g(S_f) ≤ f T`.

## Source correspondence

- `submodular_extension.tex`: Algorithm `\ref{submodular_alg}`
  (lines 26–49), Lemma `\ref{submodular_lem1}` (70–75), Lemma `\ref{submodular_lem3}` (103–109),
  Lemma `\ref{submodular_lem4}` (114–119), and Lemma `\ref{submodular_lem5}` (133–138).

## Formalization notes

- **Note 3 (`submodular_extension.tex:103–109`)**: Lemma `\ref{submodular_lem3}` states
  `g(S'_f) ≥ (1 - 1/α) f(S'_f)` without assuming `f ∅ = 0`; the positive monotone submodular
  function `f S = if 0 ∈ S then 3 else 2` refutes this
  (`Papers.arxiv_2102_04348.erratum3_submodular_lem3_counterexample`), and the exact repaired
  bound is `g(S'_f) ≥ (1 - 1/α) * (f S'_f - f ∅)`.
- **Note 4 (`submodular_extension.tex:114–119`)**: Same `1 + 1/(α - 1)` vs `1/(α - 1)` ratio
  and `+ 1` / non-positivity stack-bound discrepancies as in Lemma `\ref{streaming}`
  (`Papers.arxiv_2102_04348.submodular_lem4`,
  `Papers.arxiv_2102_04348.erratum4_submodular_lem4_deletion_counterexample`,
  `Papers.arxiv_2102_04348.erratum4_submodular_lem4_memory_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2102_04348

open scoped BigOperators ENNReal
open Set Matroid

/-! ### 1. Submodular Set-Function Marginal Helpers -/

section SubmodularHelpers

variable {α : Type*} [DecidableEq α]

/-- Submodularity gives nonincreasing single-element marginal gains `f (insert e B) - f B ≤
f (insert e A) - f A` whenever `A ⊆ B` and `e ∉ B`. -/
lemma isSubmodular_marginal_le_of_subset {f : Finset α → ℝ} (hf : TauCeti.IsSubmodular f)
    {A B : Finset α} (hAB : A ⊆ B) {e : α} (heB : e ∉ B) :
    f (insert e B) - f B ≤ f (insert e A) - f A := by
  have heA : e ∉ A := fun h ↦ heB (hAB h)
  have hsub := hf.apply (insert e A) B
  change f ((insert e A) ∪ B) + f ((insert e A) ∩ B) ≤ f (insert e A) + f B at hsub
  have hsup : (insert e A) ∪ B = insert e B := by
    rw [Finset.insert_union, Finset.union_eq_right.mpr hAB]
  have hinf : (insert e A) ∩ B = A := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨hx, hxB⟩ ↦ hx.elim (fun h ↦ False.elim (heB (h ▸ hxB))) id,
      fun hx ↦ ⟨Or.inr hx, hAB hx⟩⟩
  rw [hsup, hinf] at hsub
  linarith

/-- Union marginal subadditivity: for any submodular `f : Finset α → ℝ` and finite sets `I, S`,
`f (I ∪ S) - f S ≤ ∑ e ∈ I, (f (insert e S) - f S)`. -/
lemma isSubmodular_union_sub_le_sum {f : Finset α → ℝ} (hf : TauCeti.IsSubmodular f)
    (I S : Finset α) :
    f (I ∪ S) - f S ≤ ∑ e ∈ I, (f (insert e S) - f S) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert e I heI ih =>
    rw [Finset.insert_union, Finset.sum_insert heI]
    have hm : f (insert e (I ∪ S)) - f (I ∪ S) ≤ f (insert e S) - f S := by
      by_cases heS : e ∈ S
      · have heIS : e ∈ I ∪ S := Finset.mem_union_right I heS
        rw [Finset.insert_eq_of_mem heIS, Finset.insert_eq_of_mem heS, sub_self, sub_self]
      · have heIS : e ∉ I ∪ S := fun h ↦ (Finset.mem_union.mp h).elim heI heS
        exact isSubmodular_marginal_le_of_subset hf Finset.subset_union_right heIS
    linarith

end SubmodularHelpers

/-! ### 2. Coin-Flip Product Distributions -/

section CoinPMF

/-- Two-point real probability mass function on `Bool`: `true ↦ q`, `false ↦ 1 - q`. -/
def coinDist (q : ℝ) (b : Bool) : ℝ :=
  if b then q else 1 - q

/-- Unfolding formula for `Papers.arxiv_2102_04348.coinDist`. -/
lemma coinDist_def (q : ℝ) :
    coinDist q = fun b ↦ if b then q else 1 - q :=
  rfl

/-- Evaluation of `Papers.arxiv_2102_04348.coinDist q` at `true`. -/
@[simp, grind =]
lemma coinDist_true (q : ℝ) : coinDist q true = q := rfl

/-- Evaluation of `Papers.arxiv_2102_04348.coinDist q` at `false`. -/
@[simp, grind =]
lemma coinDist_false (q : ℝ) : coinDist q false = 1 - q := rfl

/-- `coinDist q` is a probability distribution on `Bool` iff `0 ≤ q ≤ 1`. -/
lemma isProbDist_coinDist_iff {q : ℝ} :
    ProbabilityTheory.IsProbDist (coinDist q) ↔ 0 ≤ q ∧ q ≤ 1 := by
  rw [ProbabilityTheory.isProbDist_iff]
  simp [Bool.forall_bool, coinDist_true, coinDist_false, sub_nonneg, and_comm]

/-- `coinDist q` is a probability distribution whenever `0 ≤ q ≤ 1`. -/
lemma isProbDist_coinDist {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ProbabilityTheory.IsProbDist (coinDist q) :=
  isProbDist_coinDist_iff.mpr ⟨hq0, hq1⟩

/-- Independent coin-flip `PMF Bool` with acceptance probability `q ∈ [0, 1]`. -/
noncomputable def coinPMF {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF Bool :=
  (isProbDist_coinDist hq0 hq1).toPMF

/-- Definitional formula for `Papers.arxiv_2102_04348.coinPMF`. -/
lemma coinPMF_def {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    coinPMF hq0 hq1 = (isProbDist_coinDist hq0 hq1).toPMF := rfl

/-- Real mass of `coinPMF hq0 hq1` at `true` is `q`. -/
@[simp]
lemma toReal_coinPMF_true {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (coinPMF hq0 hq1 true).toReal = q :=
  (isProbDist_coinDist hq0 hq1).toReal_toPMF_apply true

/-- Real mass of `coinPMF hq0 hq1` at `false` is `1 - q`. -/
@[simp]
lemma toReal_coinPMF_false {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (coinPMF hq0 hq1 false).toReal = 1 - q :=
  (isProbDist_coinDist hq0 hq1).toReal_toPMF_apply false

/-- Product `PMF` of independent `Bool` coin flips indexed by stream position `Fin L.length`. -/
noncomputable def submodularCoinPMF {α : Type*} (L : List α) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    PMF (Fin L.length → Bool) :=
  ProbabilityTheory.prodPMF fun _ : Fin L.length ↦ coinPMF hq0 hq1

/-- Definitional formula for `Papers.arxiv_2102_04348.submodularCoinPMF`. -/
lemma submodularCoinPMF_def {α : Type*} (L : List α) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    submodularCoinPMF L hq0 hq1 =
      ProbabilityTheory.prodPMF fun _ : Fin L.length ↦ coinPMF hq0 hq1 := rfl

/-- Nonnegativity of real probabilities under `submodularCoinPMF`. -/
lemma toReal_submodularCoinPMF_nonneg {α : Type*} (L : List α) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ω : Fin L.length → Bool) :
    0 ≤ (submodularCoinPMF L hq0 hq1 ω).toReal :=
  ENNReal.toReal_nonneg

/-- Total real probability mass of `submodularCoinPMF` is `1`. -/
lemma sum_toReal_submodularCoinPMF {α : Type*} (L : List α) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∑ ω : Fin L.length → Bool, (submodularCoinPMF L hq0 hq1 ω).toReal = 1 := by
  simpa only [PMF.toProbDist_apply] using
    (PMF.isProbDist_toProbDist (submodularCoinPMF L hq0 hq1)).sum_eq_one

/-- Coordinate-splitting factorization of `submodularCoinPMF` at stream index `k`. -/
lemma toReal_submodularCoinPMF_extendProfile {α : Type*} (L : List α) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : Fin L.length) (b : Bool)
    (ω₀ : ProbabilityTheory.OtherTypes (fun _ : Fin L.length ↦ Bool) k) :
    (submodularCoinPMF L hq0 hq1 (ProbabilityTheory.extendProfile k b ω₀)).toReal =
      coinDist q b *
        ProbabilityTheory.otherTypeDist
          (fun _ ↦ (coinPMF hq0 hq1).toProbDist) k ω₀ := by
  have h1 := congr_fun
    (ProbabilityTheory.toProbDist_prodPMF (fun _ : Fin L.length ↦ coinPMF hq0 hq1))
    (ProbabilityTheory.extendProfile k b ω₀)
  rw [PMF.toProbDist_apply, ProbabilityTheory.prodTypeDist_extendProfile] at h1
  rw [submodularCoinPMF_def, h1, PMF.toProbDist_apply]
  cases b
  · rw [toReal_coinPMF_false, coinDist_false]
  · rw [toReal_coinPMF_true, coinDist_true]

/-- Nonnegativity of the complementary coordinate-product distribution at index `k`. -/
lemma otherTypeDist_coinPMF_nonneg {α : Type*} (L : List α) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (k : Fin L.length) (ω₀ : ProbabilityTheory.OtherTypes (fun _ : Fin L.length ↦ Bool) k) :
    0 ≤ ProbabilityTheory.otherTypeDist (fun _ ↦ (coinPMF hq0 hq1).toProbDist) k ω₀ :=
  ProbabilityTheory.otherTypeDist_nonneg (fun _ _ ↦ PMF.toProbDist_nonneg _ _) k ω₀

end CoinPMF

/-! ### 3. Algorithm `\ref{submodular_alg}` Execution and Black-Box Reduction -/

section SubmodularAlgDef

variable {α : Type*}

/-- Pointwise weight congruence for `localRatioStep`: modifying `w` away from `e` leaves
`localRatioStep M w α_thr y st e` unchanged. -/
lemma localRatioStep_w_congr [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) {w₁ w₂ : α → ℝ}
    (α_thr : ℝ) (y : WithTop ℝ) (st : LocalRatioState k α) {e : α} (hwe : w₁ e = w₂ e) :
    localRatioStep M w₁ α_thr y st e = localRatioStep M w₂ α_thr y st e := by
  have hacc_iff : LocalRatioAccepts M w₁ α_thr st e ↔ LocalRatioAccepts M w₂ α_thr st e := by
    rw [localRatioAccepts_iff, localRatioAccepts_iff, hwe]
  by_cases hacc : LocalRatioAccepts M w₁ α_thr st e
  · have hacc2 : LocalRatioAccepts M w₂ α_thr st e := hacc_iff.mp hacc
    rw [localRatioStep_of_accept hacc, localRatioStep_of_accept hacc2, hwe]
  · have hacc2 : ¬ LocalRatioAccepts M w₂ α_thr st e := mt hacc_iff.mpr hacc
    rw [localRatioStep_of_not_accept hacc, localRatioStep_of_not_accept hacc2]

/-- Single streaming step of the randomized submodular local-ratio procedure, updating `(st, wObs)`
on `(e, b)`: evaluates `w(e) := f(insert e st.mem) - f st.mem`, feeds `w(e)` into `localRatioStep`
when `b = true` and `0` when skipped (`b = false`), and records `w(e)` in `wObs`. -/
noncomputable def submodularStep [DecidableEq α] (M₁ M₂ : Matroid α) (f : Finset α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (acc : LocalRatioState 2 α × (α → ℝ)) (eb : α × Bool) :
    LocalRatioState 2 α × (α → ℝ) :=
  let w_e : ℝ := f (insert eb.1 acc.1.mem) - f acc.1.mem
  let w_eff : α → ℝ := fun _ ↦ if eb.2 then w_e else 0
  (localRatioStep (twoMatroids M₁ M₂) w_eff α_thr y acc.1 eb.1,
    Function.update acc.2 eb.1 w_e)

/-- Definitional formula for `Papers.arxiv_2102_04348.submodularStep`. -/
lemma submodularStep_def [DecidableEq α] (M₁ M₂ : Matroid α) (f : Finset α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (acc : LocalRatioState 2 α × (α → ℝ)) (eb : α × Bool) :
    submodularStep M₁ M₂ f α_thr y acc eb =
      (localRatioStep (twoMatroids M₁ M₂)
        (fun _ ↦ if eb.2 then f (insert eb.1 acc.1.mem) - f acc.1.mem else 0) α_thr y acc.1 eb.1,
        Function.update acc.2 eb.1 (f (insert eb.1 acc.1.mem) - f acc.1.mem)) := rfl

/-- Second projection of `Papers.arxiv_2102_04348.submodularStep`. -/
@[simp]
lemma submodularStep_snd [DecidableEq α] (M₁ M₂ : Matroid α) (f : Finset α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (acc : LocalRatioState 2 α × (α → ℝ)) (eb : α × Bool) :
    (submodularStep M₁ M₂ f α_thr y acc eb).2 =
      Function.update acc.2 eb.1 (f (insert eb.1 acc.1.mem) - f acc.1.mem) := rfl

/-- Prefix execution of `submodularStep` over the first `m` elements of `L` with coin realizations
`ω : Fin L.length → Bool`. -/
noncomputable def runSubmodularPrefix [DecidableEq α] (M₁ M₂ : Matroid α) (f : Finset α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (L : List α) (ω : Fin L.length → Bool) :
    ℕ → LocalRatioState 2 α × (α → ℝ)
  | 0 => (LocalRatioState.empty 2 α, fun _ ↦ 0)
  | m + 1 =>
    let prev := runSubmodularPrefix M₁ M₂ f α_thr y L ω m
    if hm : m < L.length then
      submodularStep M₁ M₂ f α_thr y prev (L[m], ω ⟨m, hm⟩)
    else prev

/-- Base case (`0`) of `Papers.arxiv_2102_04348.runSubmodularPrefix`. -/
@[simp]
lemma runSubmodularPrefix_zero [DecidableEq α] (M₁ M₂ : Matroid α) (f : Finset α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (L : List α) (ω : Fin L.length → Bool) :
    runSubmodularPrefix M₁ M₂ f α_thr y L ω 0 = (LocalRatioState.empty 2 α, fun _ ↦ 0) := rfl

/-- Step recurrence of `Papers.arxiv_2102_04348.runSubmodularPrefix` when `m < L.length`. -/
lemma runSubmodularPrefix_succ_of_lt [DecidableEq α] (M₁ M₂ : Matroid α) (f : Finset α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (L : List α) (ω : Fin L.length → Bool)
    {m : ℕ} (hm : m < L.length) :
    runSubmodularPrefix M₁ M₂ f α_thr y L ω (m + 1) =
      submodularStep M₁ M₂ f α_thr y (runSubmodularPrefix M₁ M₂ f α_thr y L ω m)
        (L[m], ω ⟨m, hm⟩) := by
  simp [runSubmodularPrefix, hm]

/-- Coin-prefix independence: `runSubmodularPrefix ... m` depends only on coin flips at indices
`j < m`. -/
lemma runSubmodularPrefix_congr [DecidableEq α] (M₁ M₂ : Matroid α) (f : Finset α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (L : List α) {ω₁ ω₂ : Fin L.length → Bool} {m : ℕ}
    (hω : ∀ j : Fin L.length, j.1 < m → ω₁ j = ω₂ j) :
    runSubmodularPrefix M₁ M₂ f α_thr y L ω₁ m = runSubmodularPrefix M₁ M₂ f α_thr y L ω₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases hm : m < L.length
    · rw [runSubmodularPrefix_succ_of_lt _ _ _ _ _ _ _ hm,
        runSubmodularPrefix_succ_of_lt _ _ _ _ _ _ _ hm,
        ih fun j hj ↦ hω j (Nat.lt_succ_of_lt hj), hω ⟨m, hm⟩ (Nat.lt_succ_self m)]
    · simp only [runSubmodularPrefix, hm, ↓reduceDIte]
      exact ih fun j hj ↦ hω j (Nat.lt_succ_of_lt hj)

/-- Full-stream state generated by the randomized submodular local-ratio procedure under coin flips
`ω`. -/
noncomputable def submodularState [DecidableEq α] (M₁ M₂ : Matroid α) (f : Finset α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (L : List α) (ω : Fin L.length → Bool) : LocalRatioState 2 α :=
  (runSubmodularPrefix M₁ M₂ f α_thr y L ω L.length).1

/-- Definitional formula for `Papers.arxiv_2102_04348.submodularState`. -/
lemma submodularState_def [DecidableEq α] (M₁ M₂ : Matroid α) (f : Finset α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (L : List α) (ω : Fin L.length → Bool) :
    submodularState M₁ M₂ f α_thr y L ω =
      (runSubmodularPrefix M₁ M₂ f α_thr y L ω L.length).1 := rfl

/-- Observed arrival-time marginal weight function `w(e) = f(insert e S) - f S` under coin flips
`ω`. -/
noncomputable def submodularWeight [DecidableEq α] (M₁ M₂ : Matroid α) (f : Finset α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (L : List α) (ω : Fin L.length → Bool) : α → ℝ :=
  (runSubmodularPrefix M₁ M₂ f α_thr y L ω L.length).2

/-- Definitional formula for `Papers.arxiv_2102_04348.submodularWeight`. -/
lemma submodularWeight_def [DecidableEq α] (M₁ M₂ : Matroid α) (f : Finset α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (L : List α) (ω : Fin L.length → Bool) :
    submodularWeight M₁ M₂ f α_thr y L ω =
      (runSubmodularPrefix M₁ M₂ f α_thr y L ω L.length).2 := rfl

/-- Zero-on-rejected auxiliary weight function equal to `submodularWeight` on `st.accepted` and `0`
elsewhere. -/
noncomputable def submodularZeroWeight [DecidableEq α] (M₁ M₂ : Matroid α) (f : Finset α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (L : List α) (ω : Fin L.length → Bool) (e : α) : ℝ :=
  if e ∈ (submodularState M₁ M₂ f α_thr y L ω).accepted then
    submodularWeight M₁ M₂ f α_thr y L ω e
  else 0

/-- Definitional formula for `Papers.arxiv_2102_04348.submodularZeroWeight`. -/
lemma submodularZeroWeight_def [DecidableEq α] (M₁ M₂ : Matroid α) (f : Finset α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (L : List α) (ω : Fin L.length → Bool) :
    submodularZeroWeight M₁ M₂ f α_thr y L ω = fun e ↦
      if e ∈ (submodularState M₁ M₂ f α_thr y L ω).accepted then
        submodularWeight M₁ M₂ f α_thr y L ω e
      else 0 := rfl

/-- Maximum-`f` common-independent subset of `S` for matroids `M₁, M₂`, always nonempty since
`∅ ⊆ S` is common-independent. -/
noncomputable def bestCommonIndep (M₁ M₂ : Matroid α)
    (f : Finset α → ℝ) (S : Finset α) : Finset α :=
  let _ := Classical.propDecidable
  let cands : Finset (Finset α) :=
    S.powerset.filter fun T ↦ M₁.Indep (T : Set α) ∧ M₂.Indep (T : Set α)
  have hne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.empty_mem_powerset S, by simp [M₁.empty_indep], by simp [M₂.empty_indep]⟩⟩
  Classical.choose (cands.exists_max_image f hne)

private lemma bestCommonIndep_mem_filter (M₁ M₂ : Matroid α)
    (f : Finset α → ℝ) (S : Finset α) :
    bestCommonIndep M₁ M₂ f S ⊆ S ∧
      M₁.Indep (bestCommonIndep M₁ M₂ f S : Set α) ∧
      M₂.Indep (bestCommonIndep M₁ M₂ f S : Set α) := by
  dsimp only [bestCommonIndep]
  let _ := Classical.propDecidable
  let cands : Finset (Finset α) :=
    S.powerset.filter fun T ↦ M₁.Indep (T : Set α) ∧ M₂.Indep (T : Set α)
  have hne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.empty_mem_powerset S, by simp [M₁.empty_indep], by simp [M₂.empty_indep]⟩⟩
  have hmem := Finset.mem_filter.mp (Classical.choose_spec (cands.exists_max_image f hne)).1
  exact ⟨Finset.mem_powerset.mp hmem.1, hmem.2.1, hmem.2.2⟩

/-- `Papers.arxiv_2102_04348.bestCommonIndep M₁ M₂ f S` is a subset of `S`. -/
lemma bestCommonIndep_subset (M₁ M₂ : Matroid α)
    (f : Finset α → ℝ) (S : Finset α) :
    bestCommonIndep M₁ M₂ f S ⊆ S :=
  (bestCommonIndep_mem_filter M₁ M₂ f S).1

/-- `Papers.arxiv_2102_04348.bestCommonIndep M₁ M₂ f S` is independent in the first matroid
`M₁`. -/
lemma bestCommonIndep_indep_left (M₁ M₂ : Matroid α)
    (f : Finset α → ℝ) (S : Finset α) :
    M₁.Indep (bestCommonIndep M₁ M₂ f S : Set α) :=
  (bestCommonIndep_mem_filter M₁ M₂ f S).2.1

/-- `Papers.arxiv_2102_04348.bestCommonIndep M₁ M₂ f S` is independent in the second matroid
`M₂`. -/
lemma bestCommonIndep_indep_right (M₁ M₂ : Matroid α)
    (f : Finset α → ℝ) (S : Finset α) :
    M₂.Indep (bestCommonIndep M₁ M₂ f S : Set α) :=
  (bestCommonIndep_mem_filter M₁ M₂ f S).2.2

/-- Every common-independent subset `T ⊆ S` has `f T ≤ f (bestCommonIndep M₁ M₂ f S)`. -/
lemma le_bestCommonIndep {M₁ M₂ : Matroid α} {f : Finset α → ℝ}
    {S T : Finset α} (hTS : T ⊆ S) (hT₁ : M₁.Indep (T : Set α)) (hT₂ : M₂.Indep (T : Set α)) :
    f T ≤ f (bestCommonIndep M₁ M₂ f S) := by
  dsimp only [bestCommonIndep]
  let _ := Classical.propDecidable
  let cands : Finset (Finset α) :=
    S.powerset.filter fun U ↦ M₁.Indep (U : Set α) ∧ M₂.Indep (U : Set α)
  have hne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.empty_mem_powerset S, by simp [M₁.empty_indep], by simp [M₂.empty_indep]⟩⟩
  exact (Classical.choose_spec (cands.exists_max_image f hne)).2 T
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTS, hT₁, hT₂⟩)

end SubmodularAlgDef

/-! ### 4. Prefix Structure and Black-Box Local-Ratio Simulation -/

section PrefixBookkeeping

variable {α : Type*}

private lemma take_succ_toFinset [DecidableEq α] {L : List α} {m : ℕ} (hm : m < L.length) :
    (L.take (m + 1)).toFinset = insert L[m] (L.take m).toFinset := by
  rw [List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some, List.toFinset_append,
    List.toFinset_cons, List.toFinset_nil]
  ext x; simp [or_comm]

private lemma mem_take_of_le {L : List α} {m r : ℕ} (hmr : m ≤ r) {x : α} (hx : x ∈ L.take m) :
    x ∈ L.take r := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hj_min : j < min m L.length := by simpa [List.length_take] using hj
  have hj_take : j < (L.take r).length := by simp [List.length_take]; omega
  refine List.mem_iff_getElem.mpr ⟨j, hj_take, ?_⟩
  simp [List.getElem_take]

/-- The seen set after `m ≤ L.length` steps of `runSubmodularPrefix` is `(L.take m).toFinset`. -/
lemma runSubmodularPrefix_seen [DecidableEq α] (M₁ M₂ : Matroid α) (f : Finset α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (L : List α) (ω : Fin L.length → Bool) :
    ∀ m ≤ L.length,
      (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1.seen = (L.take m).toFinset := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < L.length := Nat.lt_of_succ_le hm
    rw [runSubmodularPrefix_succ_of_lt _ _ _ _ _ _ _ hm_lt, submodularStep_def,
      take_succ_toFinset hm_lt, localRatioStep_seen, ih (Nat.le_of_succ_le hm)]

/-- At every prefix step `m`, accepted elements are contained in `seen`. -/
lemma runSubmodularPrefix_accepted_subset_seen [DecidableEq α] (M₁ M₂ : Matroid α)
    (f : Finset α → ℝ) (α_thr : ℝ) (y : WithTop ℝ) (L : List α) (ω : Fin L.length → Bool) :
    ∀ m, (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1.accepted ⊆
      (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1.seen := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm : m < L.length
    · rw [runSubmodularPrefix_succ_of_lt _ _ _ _ _ _ _ hm, submodularStep_def, localRatioStep_seen]
      by_cases hacc : LocalRatioAccepts (twoMatroids M₁ M₂)
          (fun _ ↦ if ω ⟨m, hm⟩ then f (insert L[m]
            (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1.mem) -
            f (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1.mem else 0)
          α_thr (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1 L[m]
      · rw [localRatioStep_accepted_of_accept hacc]
        exact Finset.insert_subset_insert L[m] ih
      · rw [localRatioStep_accepted_of_not_accept hacc]
        exact ih.trans (Finset.subset_insert _ _)
    · simp only [runSubmodularPrefix, hm, ↓reduceDIte]; exact ih

/-- At every prefix step `m`, stack elements `mem` are contained in `accepted`. -/
lemma runSubmodularPrefix_mem_subset_accepted [DecidableEq α] (M₁ M₂ : Matroid α)
    (f : Finset α → ℝ) (α_thr : ℝ) (y : WithTop ℝ) (L : List α) (ω : Fin L.length → Bool) :
    ∀ m, (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1.mem ⊆
      (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1.accepted := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm : m < L.length
    · rw [runSubmodularPrefix_succ_of_lt _ _ _ _ _ _ _ hm, submodularStep_def]
      set st := (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1
      set w_eff : α → ℝ := fun _ ↦
        if ω ⟨m, hm⟩ then f (insert L[m] st.mem) - f st.mem else 0
      by_cases hacc : LocalRatioAccepts (twoMatroids M₁ M₂) w_eff α_thr st L[m]
      · rw [localRatioStep_accepted_of_accept hacc]
        exact (localRatioStep_mem_subset_insert _ _ _ _ _ _).trans
          (Finset.insert_subset_insert L[m] ih)
      · rw [localRatioStep_accepted_of_not_accept hacc, localRatioStep_mem_of_not_accept hacc]
        exact ih
    · simp only [runSubmodularPrefix, hm, ↓reduceDIte]; exact ih

/-- Monotonicity of `accepted` across stream prefixes `m₁ ≤ m₂`. -/
lemma runSubmodularPrefix_accepted_mono [DecidableEq α] (M₁ M₂ : Matroid α)
    (f : Finset α → ℝ) (α_thr : ℝ) (y : WithTop ℝ) (L : List α) (ω : Fin L.length → Bool)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    (runSubmodularPrefix M₁ M₂ f α_thr y L ω m₁).1.accepted ⊆
      (runSubmodularPrefix M₁ M₂ f α_thr y L ω m₂).1.accepted := by
  induction m₂ with
  | zero => obtain rfl : m₁ = 0 := Nat.eq_zero_of_le_zero hm; exact Finset.Subset.refl _
  | succ m₂ ih =>
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · exact Finset.Subset.refl _
    · have hm' : m₁ ≤ m₂ := Nat.lt_succ_iff.mp hlt
      by_cases hltL : m₂ < L.length
      · rw [runSubmodularPrefix_succ_of_lt _ _ _ _ _ _ _ hltL, submodularStep_def]
        exact (ih hm').trans (localRatioStep_accepted_subset _ _ _ _ _ _)
      · simp only [runSubmodularPrefix, hltL, ↓reduceDIte]; exact ih hm'

private lemma list_getElem_notMem_take {L : List α} (hNodup : L.Nodup) {k : ℕ} (hk : k < L.length) :
    L[k] ∉ L.take k := by
  intro hmem
  obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hmem
  have hj_min : j < min k L.length := by simpa [List.length_take] using hj_lt
  have hjL : j < L.length := lt_of_lt_of_le hj_min (min_le_right _ _)
  have hj_get : L[j] = L[k] := by simpa [List.getElem_take] using hj_eq
  have hjk : j = k := (hNodup.getElem_inj_iff).mp hj_get
  omega

private lemma list_getElem_ne_of_lt {L : List α} (hNodup : L.Nodup) {m r : ℕ}
    (hmr : m < r) (hr : r < L.length) :
    L[m] ≠ L[r] := by
  intro h
  have := (hNodup.getElem_inj_iff).mp h
  omega

/-- Once processed at step `m`, `L[m]`'s membership in `accepted` and its `wMat`, `gain`, and
observed marginal weights remain unchanged through all later steps `r ≥ m + 1`. -/
lemma runSubmodularPrefix_step_future_stable [DecidableEq α] (M₁ M₂ : Matroid α)
    (f : Finset α → ℝ) (α_thr : ℝ) (y : WithTop ℝ) {L : List α} (hNodup : L.Nodup)
    (ω : Fin L.length → Bool) {m r : ℕ} (hmr : m + 1 ≤ r) (hr : r ≤ L.length) :
    (L[m]'(Nat.lt_of_succ_le (hmr.trans hr)) ∈
        (runSubmodularPrefix M₁ M₂ f α_thr y L ω r).1.accepted ↔
      L[m]'(Nat.lt_of_succ_le (hmr.trans hr)) ∈
        (runSubmodularPrefix M₁ M₂ f α_thr y L ω (m + 1)).1.accepted) ∧
    (∀ i, (runSubmodularPrefix M₁ M₂ f α_thr y L ω r).1.wMat i
        (L[m]'(Nat.lt_of_succ_le (hmr.trans hr))) =
      (runSubmodularPrefix M₁ M₂ f α_thr y L ω (m + 1)).1.wMat i
        (L[m]'(Nat.lt_of_succ_le (hmr.trans hr)))) ∧
    (runSubmodularPrefix M₁ M₂ f α_thr y L ω r).1.gain
        (L[m]'(Nat.lt_of_succ_le (hmr.trans hr))) =
      (runSubmodularPrefix M₁ M₂ f α_thr y L ω (m + 1)).1.gain
        (L[m]'(Nat.lt_of_succ_le (hmr.trans hr))) ∧
    (runSubmodularPrefix M₁ M₂ f α_thr y L ω r).2
        (L[m]'(Nat.lt_of_succ_le (hmr.trans hr))) =
      (runSubmodularPrefix M₁ M₂ f α_thr y L ω (m + 1)).2
        (L[m]'(Nat.lt_of_succ_le (hmr.trans hr))) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hmr) with rfl | hlt
    · exact ⟨Iff.rfl, fun _ ↦ rfl, rfl, rfl⟩
    · have hr_lt : r < L.length := Nat.lt_of_succ_le hr
      obtain ⟨ih_acc, ih_w, ih_g, ih_obs⟩ := ih (Nat.succ_le_of_lt hlt) hr_lt.le
      have hne : L[m]'(Nat.lt_of_succ_le (hmr.trans hr)) ≠ L[r] :=
        list_getElem_ne_of_lt hNodup hlt hr_lt
      rw [runSubmodularPrefix_succ_of_lt _ _ _ _ _ _ _ hr_lt, submodularStep_def]
      dsimp only
      refine ⟨?_, fun i ↦ ?_, ?_, ?_⟩
      · by_cases hacc : LocalRatioAccepts (twoMatroids M₁ M₂)
            (fun _ ↦ if ω ⟨r, hr_lt⟩ then f (insert L[r]
              (runSubmodularPrefix M₁ M₂ f α_thr y L ω r).1.mem) -
              f (runSubmodularPrefix M₁ M₂ f α_thr y L ω r).1.mem else 0)
            α_thr (runSubmodularPrefix M₁ M₂ f α_thr y L ω r).1 L[r]
        · rw [localRatioStep_accepted_of_accept hacc, Finset.mem_insert,
            or_iff_right hne, ih_acc]
        · rw [localRatioStep_accepted_of_not_accept hacc, ih_acc]
      · rw [localRatioStep_wMat_of_ne _ _ _ _ _ hne, ih_w i]
      · rw [localRatioStep_gain_of_ne _ _ _ _ _ hne, ih_g]
      · rw [Function.update_of_ne hne, ih_obs]

/-- Arrival-time observed weight of stream element `L[m]` (`m < L.length`): equals
`f (insert L[m] st_m.mem) - f st_m.mem`, where `st_m` is the prefix state before step `m`. -/
lemma submodularWeight_getElem [DecidableEq α] (M₁ M₂ : Matroid α) (f : Finset α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) {L : List α} (hNodup : L.Nodup) (ω : Fin L.length → Bool)
    {m : ℕ} (hm : m < L.length) :
    submodularWeight M₁ M₂ f α_thr y L ω L[m] =
      f (insert L[m] (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1.mem) -
        f (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1.mem := by
  rw [submodularWeight_def,
    (runSubmodularPrefix_step_future_stable M₁ M₂ f α_thr y hNodup ω
      (Nat.succ_le_of_lt hm) le_rfl).2.2.2,
    runSubmodularPrefix_succ_of_lt _ _ _ _ _ _ _ hm, submodularStep_snd, Function.update_self]

/-- Any prefix element still in the stack at step `r ≥ m` was already in the stack at step `m`. -/
lemma runSubmodularPrefix_mem_backward [DecidableEq α] (M₁ M₂ : Matroid α)
    (f : Finset α → ℝ) (α_thr : ℝ) (y : WithTop ℝ) {L : List α} (hNodup : L.Nodup)
    (ω : Fin L.length → Bool) {m r : ℕ} (hmr : m ≤ r) (hr : r ≤ L.length)
    {x : α} (hx_mem : x ∈ (runSubmodularPrefix M₁ M₂ f α_thr y L ω r).1.mem)
    (hx_take : x ∈ (L.take m).toFinset) :
    x ∈ (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1.mem := by
  induction r with
  | zero => obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmr; exact hx_mem
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le hmr with rfl | hlt
    · exact hx_mem
    · have hr_lt : r < L.length := Nat.lt_of_succ_le hr
      have hm_le_r : m ≤ r := Nat.lt_succ_iff.mp hlt
      rw [runSubmodularPrefix_succ_of_lt _ _ _ _ _ _ _ hr_lt, submodularStep_def] at hx_mem
      have hx_ins := localRatioStep_mem_subset_insert _ _ _ _ _ _ hx_mem
      have hne : x ≠ L[r] := by
        intro hxe
        have hx_take_r : x ∈ L.take r := mem_take_of_le hm_le_r (List.mem_toFinset.mp hx_take)
        exact list_getElem_notMem_take hNodup hr_lt (hxe ▸ hx_take_r)
      exact ih hm_le_r hr_lt.le ((Finset.mem_insert.mp hx_ins).resolve_left hne)

/-- If `L[k.1]` is accepted into `submodularState`, then its coin flip `ω k` must be `true`. -/
lemma mem_submodularState_accepted_imp_coin_true [DecidableEq α] (M₁ M₂ : Matroid α)
    (f : Finset α → ℝ) {α_thr : ℝ} (hα : 0 ≤ α_thr) (y : WithTop ℝ)
    {L : List α} (hNodup : L.Nodup) (ω : Fin L.length → Bool) {k : Fin L.length}
    (hk : L[k.1] ∈ (submodularState M₁ M₂ f α_thr y L ω).accepted) :
    ω k = true := by
  rw [submodularState_def] at hk
  have hk_step := (runSubmodularPrefix_step_future_stable M₁ M₂ f α_thr y hNodup ω
    (Nat.succ_le_of_lt k.2) le_rfl).1.mp hk
  rw [runSubmodularPrefix_succ_of_lt _ _ _ _ _ _ _ k.2, submodularStep_def] at hk_step
  by_contra hfalse
  have hbf : ω k = false := Bool.eq_false_iff.mpr hfalse
  set st := (runSubmodularPrefix M₁ M₂ f α_thr y L ω k.1).1
  have hnot_acc : ¬ LocalRatioAccepts (twoMatroids M₁ M₂)
      (fun _ ↦ if ω k then f (insert L[k.1] st.mem) - f st.mem else 0) α_thr st L[k.1] := by
    rw [localRatioAccepts_iff, hbf]; simp only [Bool.false_eq_true, ↓reduceIte, not_and, not_lt]
    intro _
    exact mul_nonneg hα (Finset.sum_nonneg fun _ _ ↦ realThreshold_nonneg _ _ _ _)
  rw [localRatioStep_accepted_of_not_accept hnot_acc] at hk_step
  have hk_seen := runSubmodularPrefix_accepted_subset_seen M₁ M₂ f α_thr y L ω k.1 hk_step
  rw [runSubmodularPrefix_seen M₁ M₂ f α_thr y L ω k.1 k.2.le, List.mem_toFinset] at hk_seen
  exact list_getElem_notMem_take hNodup k.2 hk_seen

/-- **Black-box simulation on every prefix (`w'` = zero on rejected)**: running deterministic
`runLocalRatioTwo M₁ M₂ (submodularZeroWeight ...) α_thr y (L.take m)` reproduces the
exact prefix state `(runSubmodularPrefix ... m).1` for every `m ≤ L.length`. -/
theorem runLocalRatioTwo_submodularZeroWeight_prefix_eq [DecidableEq α] (M₁ M₂ : Matroid α)
    (f : Finset α → ℝ) {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ)
    {L : List α} (hNodup : L.Nodup) (ω : Fin L.length → Bool) :
    ∀ m ≤ L.length,
      runLocalRatioTwo M₁ M₂ (submodularZeroWeight M₁ M₂ f α_thr y L ω) α_thr y (L.take m) =
        (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1 := by
  intro m hm
  set w' := submodularZeroWeight M₁ M₂ f α_thr y L ω
  induction m with
  | zero => simp [runLocalRatioTwo_def]
  | succ m ih =>
    have hm_lt : m < L.length := Nat.lt_of_succ_le hm
    have hih := ih (Nat.le_of_succ_le hm)
    rw [List.take_add_one, List.getElem?_eq_getElem hm_lt, Option.toList_some,
      runLocalRatioTwo_def, runLocalRatio_snoc, ← runLocalRatioTwo_def, hih,
      runSubmodularPrefix_succ_of_lt _ _ _ _ _ _ _ hm_lt, submodularStep_def]
    set st_m := (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1
    set w_e : ℝ := f (insert L[m] st_m.mem) - f st_m.mem
    set w_eff : α → ℝ := fun _ ↦ if ω ⟨m, hm_lt⟩ then w_e else 0
    by_cases hacc : LocalRatioAccepts (twoMatroids M₁ M₂) w_eff α_thr st_m L[m]
    · have hb : ω ⟨m, hm_lt⟩ = true := by
        by_contra hfalse
        have hbf : ω ⟨m, hm_lt⟩ = false := Bool.eq_false_iff.mpr hfalse
        rw [localRatioAccepts_iff] at hacc
        have hsum_nn : 0 ≤ α_thr *
            ∑ i, realThreshold (twoMatroids M₁ M₂ i) st_m.mem (st_m.wMat i) L[m] :=
          mul_nonneg (zero_le_one.trans hα)
            (Finset.sum_nonneg fun _ _ ↦ realThreshold_nonneg _ _ _ _)
        dsimp only [w_eff] at hacc
        rw [hbf] at hacc
        simp only [Bool.false_eq_true, ↓reduceIte] at hacc
        linarith [hacc.2]
      have hw_eff_eq : w_eff L[m] = w_e := by simp [w_eff, hb]
      have h_in_succ : L[m] ∈
          (runSubmodularPrefix M₁ M₂ f α_thr y L ω (m + 1)).1.accepted := by
        rw [runSubmodularPrefix_succ_of_lt _ _ _ _ _ _ _ hm_lt, submodularStep_def,
          localRatioStep_accepted_of_accept hacc]
        exact Finset.mem_insert_self _ _
      have h_in_final : L[m] ∈ (submodularState M₁ M₂ f α_thr y L ω).accepted :=
        (runSubmodularPrefix_step_future_stable M₁ M₂ f α_thr y hNodup ω
          (Nat.succ_le_of_lt hm_lt) le_rfl).1.mpr h_in_succ
      have hw_final : submodularWeight M₁ M₂ f α_thr y L ω L[m] = w_e :=
        submodularWeight_getElem M₁ M₂ f α_thr y hNodup ω hm_lt
      have hw'e : w' L[m] = w_eff L[m] := by
        dsimp only [w', submodularZeroWeight]
        simp only [h_in_final, ↓reduceIte]
        exact hw_final.trans hw_eff_eq.symm
      exact localRatioStep_w_congr (twoMatroids M₁ M₂) α_thr y st_m hw'e
    · have hnot_succ : L[m] ∉
          (runSubmodularPrefix M₁ M₂ f α_thr y L ω (m + 1)).1.accepted := by
        rw [runSubmodularPrefix_succ_of_lt _ _ _ _ _ _ _ hm_lt, submodularStep_def,
          localRatioStep_accepted_of_not_accept hacc]
        intro hmem
        have hseen := runSubmodularPrefix_accepted_subset_seen M₁ M₂ f α_thr y L ω m hmem
        rw [runSubmodularPrefix_seen M₁ M₂ f α_thr y L ω m hm_lt.le, List.mem_toFinset] at hseen
        exact list_getElem_notMem_take hNodup hm_lt hseen
      have hnot_final : L[m] ∉ (submodularState M₁ M₂ f α_thr y L ω).accepted := by
        rw [submodularState_def,
          (runSubmodularPrefix_step_future_stable M₁ M₂ f α_thr y hNodup ω
            (Nat.succ_le_of_lt hm_lt) le_rfl).1]
        exact hnot_succ
      have hw'e : w' L[m] = 0 := by
        dsimp only [w', submodularZeroWeight]
        simp only [hnot_final, ↓reduceIte]
      have hnot_acc' : ¬ LocalRatioAccepts (twoMatroids M₁ M₂) w' α_thr st_m L[m] := by
        rw [localRatioAccepts_iff, hw'e, not_and, not_lt]
        intro _
        exact mul_nonneg (zero_le_one.trans hα)
          (Finset.sum_nonneg fun _ _ ↦ realThreshold_nonneg _ _ _ _)
      rw [localRatioStep_of_not_accept hnot_acc', localRatioStep_of_not_accept hacc]

/-- **Full-stream black-box simulation (`w'`)**: `runLocalRatioTwo M₁ M₂ (submodularZeroWeight ...)
α_thr y L = submodularState M₁ M₂ f α_thr y L ω`. -/
theorem runLocalRatioTwo_submodularZeroWeight_eq [DecidableEq α] (M₁ M₂ : Matroid α)
    (f : Finset α → ℝ) {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ)
    {L : List α} (hNodup : L.Nodup) (ω : Fin L.length → Bool) :
    runLocalRatioTwo M₁ M₂ (submodularZeroWeight M₁ M₂ f α_thr y L ω) α_thr y L =
      submodularState M₁ M₂ f α_thr y L ω := by
  simpa only [List.take_length, submodularState_def] using
    runLocalRatioTwo_submodularZeroWeight_prefix_eq M₁ M₂ f hα y hNodup ω L.length le_rfl

/-- **Deterministic all-true simulation (`q = 1`)**: when `∀ j, ω j = true`, running
`runLocalRatioTwo M₁ M₂ (submodularWeight ...) α_thr y L` directly reproduces `submodularState`. -/
theorem runLocalRatioTwo_submodularWeight_eq_of_all_true [DecidableEq α] (M₁ M₂ : Matroid α)
    (f : Finset α → ℝ) (α_thr : ℝ) (y : WithTop ℝ)
    {L : List α} (hNodup : L.Nodup) {ω : Fin L.length → Bool} (hω : ∀ j, ω j = true) :
    runLocalRatioTwo M₁ M₂ (submodularWeight M₁ M₂ f α_thr y L ω) α_thr y L =
      submodularState M₁ M₂ f α_thr y L ω := by
  have hpref : ∀ m ≤ L.length,
      runLocalRatioTwo M₁ M₂ (submodularWeight M₁ M₂ f α_thr y L ω) α_thr y (L.take m) =
        (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1 := by
    intro m hm
    induction m with
    | zero => simp [runLocalRatioTwo_def]
    | succ m ih =>
      have hm_lt : m < L.length := Nat.lt_of_succ_le hm
      rw [List.take_add_one, List.getElem?_eq_getElem hm_lt, Option.toList_some,
        runLocalRatioTwo_def, runLocalRatio_snoc, ← runLocalRatioTwo_def,
        ih (Nat.le_of_succ_le hm), runSubmodularPrefix_succ_of_lt _ _ _ _ _ _ _ hm_lt,
        submodularStep_def]
      have hw_eq : submodularWeight M₁ M₂ f α_thr y L ω L[m] =
          (fun _ ↦ if ω ⟨m, hm_lt⟩ then
            f (insert L[m] (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1.mem) -
              f (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1.mem else 0) L[m] := by
        simp only [hω ⟨m, hm_lt⟩, ↓reduceIte]
        exact submodularWeight_getElem M₁ M₂ f α_thr y hNodup ω hm_lt
      exact localRatioStep_w_congr (twoMatroids M₁ M₂) α_thr y _ hw_eq
  simpa only [List.take_length, submodularState_def] using hpref L.length le_rfl

end PrefixBookkeeping

/-! ### 5. Black-Box Reduction Lemmas (`\ref{submodular_lem1}`, `3`, `4`, `5`) -/

section SubmodularAlgLemmas

variable {α : Type*}

/-- **Threshold-basis invariance and gain equality for submodular execution**: for each matroid
`M i` (`i : Fin 2`), `T_i := st.protectedSet i ⊆ st.accepted` is `(M i)`-independent, has
`wMat i`-weight equal to `∑ x ∈ st.accepted, st.gain x`, and maximizes `st.wMat i` over all
`(M i)`-independent subsets `I ⊆ L`. -/
theorem submodular_lem1 [DecidableEq α] (M₁ M₂ : Matroid α) (f : Finset α → ℝ)
    {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ) {L : List α} (hNodup : L.Nodup)
    (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) (ω : Fin L.length → Bool) (i : Fin 2) :
    let st := submodularState M₁ M₂ f α_thr y L ω
    let M := twoMatroids M₁ M₂
    st.protectedSet i ⊆ st.accepted ∧
      (M i).Indep (st.protectedSet i : Set α) ∧
      ∑ x ∈ st.protectedSet i, st.wMat i x = ∑ x ∈ st.accepted, st.gain x ∧
      ∀ I : Finset α, (∀ e ∈ I, e ∈ L) → (M i).Indep (I : Set α) →
        ∑ e ∈ I, st.wMat i e ≤ ∑ x ∈ st.protectedSet i, st.wMat i x := by
  let M := twoMatroids M₁ M₂
  have hLE' : ∀ j : Fin 2, ∀ e ∈ L, e ∈ (M j).E := fun j e he ↦ by
    fin_cases j
    · exact (hLE e he).1
    · exact (hLE e he).2
  set w' := submodularZeroWeight M₁ M₂ f α_thr y L ω
  have hsim := runLocalRatioTwo_submodularZeroWeight_eq M₁ M₂ f hα y hNodup ω
  have hinv := runLocalRatio_invariant M w' hα y hNodup hLE'
  have heq := goodsubset_eq M w' hα y hNodup hLE' i
  have hopt : ∀ I : Finset α, (∀ e ∈ I, e ∈ L) → (M i).Indep (I : Set α) →
      ∑ e ∈ I, (runLocalRatio M w' α_thr y L).wMat i e ≤
        ∑ x ∈ (runLocalRatio M w' α_thr y L).protectedSet i,
          (runLocalRatio M w' α_thr y L).wMat i x :=
    fun I hIL hI ↦ goodsubset_global_opt M w' hα y hNodup hLE' i hI hIL
  rw [← runLocalRatioTwo_def, hsim] at hinv heq hopt
  exact ⟨(hinv.basis_accepted i).subset, (hinv.basis_accepted i).indep, heq, hopt⟩

private lemma submodular_f_accepted_sub_empty_le_sum_weight [DecidableEq α]
    (M₁ M₂ : Matroid α) {f : Finset α → ℝ} (hf : TauCeti.IsSubmodular f)
    (α_thr : ℝ) (y : WithTop ℝ) {L : List α} (hNodup : L.Nodup) (ω : Fin L.length → Bool) :
    f (submodularState M₁ M₂ f α_thr y L ω).accepted - f ∅ ≤
      ∑ x ∈ (submodularState M₁ M₂ f α_thr y L ω).accepted,
        submodularWeight M₁ M₂ f α_thr y L ω x := by
  have hpref : ∀ m ≤ L.length,
      f (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1.accepted - f ∅ ≤
        ∑ x ∈ (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1.accepted,
          (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).2 x := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < L.length := Nat.lt_of_succ_le hm
      have hih := ih (Nat.le_of_succ_le hm)
      set st_m := (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1
      set wObs_m := (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).2
      have he_not_seen : L[m] ∉ st_m.seen := by
        rw [runSubmodularPrefix_seen M₁ M₂ f α_thr y L ω m hm_lt.le, List.mem_toFinset]
        exact list_getElem_notMem_take hNodup hm_lt
      have he_not_acc : L[m] ∉ st_m.accepted := fun h ↦
        he_not_seen (runSubmodularPrefix_accepted_subset_seen M₁ M₂ f α_thr y L ω m h)
      rw [runSubmodularPrefix_succ_of_lt _ _ _ _ _ _ _ hm_lt, submodularStep_def]
      dsimp only
      set w_eff : α → ℝ := fun _ ↦
        if ω ⟨m, hm_lt⟩ then f (insert L[m] st_m.mem) - f st_m.mem else 0
      have hw_congr : ∑ x ∈ st_m.accepted, Function.update wObs_m L[m]
            (f (insert L[m] st_m.mem) - f st_m.mem) x =
          ∑ x ∈ st_m.accepted, wObs_m x :=
        Finset.sum_congr rfl fun x hx ↦
          Function.update_of_ne (by rintro rfl; exact he_not_acc hx) _ _
      by_cases hacc : LocalRatioAccepts (twoMatroids M₁ M₂) w_eff α_thr st_m L[m]
      · rw [localRatioStep_accepted_of_accept hacc, Finset.sum_insert he_not_acc,
          Function.update_self, hw_congr]
        have hmarg := isSubmodular_marginal_le_of_subset hf
          (runSubmodularPrefix_mem_subset_accepted M₁ M₂ f α_thr y L ω m) he_not_acc
        linarith
      · rw [localRatioStep_accepted_of_not_accept hacc, hw_congr]
        exact hih
  simpa only [submodularState_def, submodularWeight_def] using hpref L.length le_rfl

private lemma submodular_accepted_gain_ge [DecidableEq α] (M₁ M₂ : Matroid α)
    (f : Finset α → ℝ) {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ)
    {L : List α} (hNodup : L.Nodup) (ω : Fin L.length → Bool) :
    ∀ x ∈ (submodularState M₁ M₂ f α_thr y L ω).accepted,
      (1 - 1 / α_thr) * submodularWeight M₁ M₂ f α_thr y L ω x ≤
        (submodularState M₁ M₂ f α_thr y L ω).gain x := by
  have hpref : ∀ m ≤ L.length,
      ∀ x ∈ (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1.accepted,
        (1 - 1 / α_thr) * (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).2 x ≤
          (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1.gain x := by
    intro m hm
    induction m with
    | zero => intro x hx; simp at hx
    | succ m ih =>
      have hm_lt : m < L.length := Nat.lt_of_succ_le hm
      have hih := ih (Nat.le_of_succ_le hm)
      set st_m := (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1
      set wObs_m := (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).2
      have he_not_seen : L[m] ∉ st_m.seen := by
        rw [runSubmodularPrefix_seen M₁ M₂ f α_thr y L ω m hm_lt.le, List.mem_toFinset]
        exact list_getElem_notMem_take hNodup hm_lt
      have he_not_acc : L[m] ∉ st_m.accepted := fun h ↦
        he_not_seen (runSubmodularPrefix_accepted_subset_seen M₁ M₂ f α_thr y L ω m h)
      rw [runSubmodularPrefix_succ_of_lt _ _ _ _ _ _ _ hm_lt, submodularStep_def]
      dsimp only
      set w_e : ℝ := f (insert L[m] st_m.mem) - f st_m.mem
      set w_eff : α → ℝ := fun _ ↦ if ω ⟨m, hm_lt⟩ then w_e else 0
      by_cases hacc : LocalRatioAccepts (twoMatroids M₁ M₂) w_eff α_thr st_m L[m]
      · have hb : ω ⟨m, hm_lt⟩ = true := by
          by_contra hfalse
          have hbf : ω ⟨m, hm_lt⟩ = false := Bool.eq_false_iff.mpr hfalse
          rw [localRatioAccepts_iff] at hacc
          have hsum_nn : 0 ≤ α_thr *
              ∑ i, realThreshold (twoMatroids M₁ M₂ i) st_m.mem (st_m.wMat i) L[m] :=
            mul_nonneg (zero_le_one.trans hα)
              (Finset.sum_nonneg fun _ _ ↦ realThreshold_nonneg _ _ _ _)
          dsimp only [w_eff] at hacc
          rw [hbf] at hacc
          simp only [Bool.false_eq_true, ↓reduceIte] at hacc
          linarith [hacc.2]
        rw [localRatioStep_accepted_of_accept hacc]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxm
        · rw [Function.update_self, localRatioStep_gain_self_of_accept hacc]
          have hlt := (localRatioAccepts_iff.mp hacc).2
          have hw_eff_eq : w_eff L[m] = w_e := by simp [w_eff, hb, w_e]
          rw [hw_eff_eq] at hlt ⊢
          have hα_pos : 0 < α_thr := zero_lt_one.trans_le hα
          have h1 : α_thr * ((1 - 1 / α_thr) * w_e) ≤
              α_thr *
                (w_e - ∑ i, realThreshold (twoMatroids M₁ M₂ i) st_m.mem (st_m.wMat i) L[m]) := by
            have hmul : α_thr * (1 - 1 / α_thr) = α_thr - 1 := by field_simp
            rw [← mul_assoc, hmul]
            linarith
          exact le_of_mul_le_mul_left h1 hα_pos
        · have hne : x ≠ L[m] := by rintro rfl; exact he_not_acc hxm
          rw [Function.update_of_ne hne, localRatioStep_gain_of_ne _ _ _ _ _ hne]
          exact hih x hxm
      · rw [localRatioStep_accepted_of_not_accept hacc, localRatioStep_gain_of_not_accept hacc]
        intro x hx
        have hne : x ≠ L[m] := by rintro rfl; exact he_not_acc hx
        rw [Function.update_of_ne hne]
        exact hih x hx
  simpa only [submodularState_def, submodularWeight_def] using hpref L.length le_rfl

/-- **Accepted-gain lower bound for submodular execution**: for any submodular `f : Finset α → ℝ`
(without requiring `f ∅ = 0`) and `1 ≤ α_thr`,
`(1 - 1 / α_thr) * (f st.accepted - f ∅) ≤ ∑ x ∈ st.accepted, st.gain x`. -/
theorem submodular_lem3 [DecidableEq α] (M₁ M₂ : Matroid α) {f : Finset α → ℝ}
    (hf : TauCeti.IsSubmodular f) {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ)
    {L : List α} (hNodup : L.Nodup) (ω : Fin L.length → Bool) :
    let st := submodularState M₁ M₂ f α_thr y L ω
    (1 - 1 / α_thr) * (f st.accepted - f ∅) ≤ ∑ x ∈ st.accepted, st.gain x := by
  have h1 := submodular_f_accepted_sub_empty_le_sum_weight M₁ M₂ hf α_thr y hNodup ω
  have hcoef : 0 ≤ 1 - 1 / α_thr := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hα)).mpr hα)
  calc
    (1 - 1 / α_thr) * (f (submodularState M₁ M₂ f α_thr y L ω).accepted - f ∅)
      ≤ (1 - 1 / α_thr) * ∑ x ∈ (submodularState M₁ M₂ f α_thr y L ω).accepted,
          submodularWeight M₁ M₂ f α_thr y L ω x :=
        mul_le_mul_of_nonneg_left h1 hcoef
    _ = ∑ x ∈ (submodularState M₁ M₂ f α_thr y L ω).accepted,
          (1 - 1 / α_thr) * submodularWeight M₁ M₂ f α_thr y L ω x := Finset.mul_sum _ _ _
    _ ≤ ∑ x ∈ (submodularState M₁ M₂ f α_thr y L ω).accepted,
          (submodularState M₁ M₂ f α_thr y L ω).gain x :=
        Finset.sum_le_sum fun x hx ↦ submodular_accepted_gain_ge M₁ M₂ f hα y hNodup ω x hx

/-- **Deletion-loss and prefix memory bounds for submodular execution**: for `1 < α_thr`,
`0 < δ ≤ α_thr - 1`, and `y₀ := min r₁ r₂ / δ²`, `submodularState` satisfies
`g(S'_f) ≤ (1 + (α_thr / (α_thr - 1)) * δ²) g(S_f) ≤ (1 + α_thr * δ) g(S_f)` and the
guarded prefix memory bound on every prefix `0 ≤ m ≤ L.length`. -/
theorem submodular_lem4 [DecidableEq α] (M₁ M₂ : Matroid α) (f : Finset α → ℝ)
    {α_thr δ : ℝ} (hα : 1 < α_thr) (hδ0 : 0 < δ) (hδα : δ ≤ α_thr - 1)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E)
    (ω : Fin L.length → Bool) :
    let r₁ := M₁.rk {e | e ∈ L}
    let r₂ := M₂.rk {e | e ∈ L}
    let y₀ : ℝ := (min r₁ r₂ : ℝ) / δ ^ 2
    let st := submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω
    (∑ x ∈ st.accepted, st.gain x ≤
        (1 + (α_thr / (α_thr - 1)) * δ ^ 2) * ∑ x ∈ st.mem, st.gain x) ∧
      (∑ x ∈ st.accepted, st.gain x ≤ (1 + α_thr * δ) * ∑ x ∈ st.mem, st.gain x) ∧
      (∀ m ≤ L.length,
        ((runSubmodularPrefix M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω m).1.mem.card : ℝ) ≤
          (r₁ : ℝ) + r₂ +
            if min r₁ r₂ = 0 then 0 else
              (min r₁ r₂ : ℝ) * max 0 (1 + Real.log (y₀ / (α_thr - 1)) / Real.log α_thr)) := by
  intro r₁ r₂ y₀ st
  set w' := submodularZeroWeight M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω
  have hsim := runLocalRatioTwo_submodularZeroWeight_eq M₁ M₂ f hα.le (y₀ : WithTop ℝ) hNodup ω
  have hdel := semiStreaming_two_deletion_bound M₁ M₂ w' hα hδ0 hδα hNodup hLE
  dsimp only at hdel
  change (runLocalRatioTwo M₁ M₂ w' α_thr (y₀ : WithTop ℝ) L) = st at hsim
  rw [hsim] at hdel
  refine ⟨hdel.1, hdel.2, fun m hm ↦ ?_⟩
  rw [← runLocalRatioTwo_submodularZeroWeight_prefix_eq M₁ M₂ f hα.le (y₀ : WithTop ℝ) hNodup ω m
    hm]
  by_cases hr0 : min r₁ r₂ = 0
  · simp only [hr0, ↓reduceIte, add_zero]
    have hy_le : y₀ ≤ α_thr - 1 := by
      dsimp only [y₀]; rw [← Nat.cast_min, hr0, Nat.cast_zero, zero_div]; linarith
    exact_mod_cast semiStreaming_two_mem_card_le_prefix_of_le M₁ M₂ w' hα hy_le
      (List.take_prefix m L) hNodup hLE
  · simp only [hr0, ↓reduceIte]
    have hy_pos : 0 < y₀ := by
      have hpos : 0 < min r₁ r₂ := Nat.pos_of_ne_zero hr0
      dsimp only [y₀]; rw [← Nat.cast_min]
      exact div_pos (by exact_mod_cast hpos) (sq_pos_of_pos hδ0)
    exact semiStreaming_two_mem_card_le_prefix M₁ M₂ w' hα hy_pos
      (List.take_prefix m L) hNodup hLE

/-- Telescoping lower bound along the stream: for any `T ⊆ (submodularState ...).mem`,
`f ∅ + ∑ x ∈ T, submodularWeight ... x ≤ f T`. -/
lemma f_empty_add_sum_submodularWeight_le [DecidableEq α] (M₁ M₂ : Matroid α)
    {f : Finset α → ℝ} (hf : TauCeti.IsSubmodular f) (α_thr : ℝ) (y : WithTop ℝ)
    {L : List α} (hNodup : L.Nodup) (ω : Fin L.length → Bool)
    {T : Finset α} (hT : T ⊆ (submodularState M₁ M₂ f α_thr y L ω).mem) :
    f ∅ + ∑ x ∈ T, submodularWeight M₁ M₂ f α_thr y L ω x ≤ f T := by
  have hT_seen : T ⊆ L.toFinset := by
    have h1 := hT.trans (runSubmodularPrefix_mem_subset_accepted M₁ M₂ f α_thr y L ω L.length)
    have h2 := h1.trans (runSubmodularPrefix_accepted_subset_seen M₁ M₂ f α_thr y L ω L.length)
    rwa [runSubmodularPrefix_seen M₁ M₂ f α_thr y L ω L.length le_rfl, List.take_length] at h2
  have hpref : ∀ m ≤ L.length,
      ∑ x ∈ T ∩ (L.take m).toFinset, submodularWeight M₁ M₂ f α_thr y L ω x ≤
        f (T ∩ (L.take m).toFinset) - f ∅ := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < L.length := Nat.lt_of_succ_le hm
      have hih := ih (Nat.le_of_succ_le hm)
      have htake_succ : (L.take (m + 1)).toFinset = insert L[m] (L.take m).toFinset :=
        take_succ_toFinset hm_lt
      have he_not_take : L[m] ∉ (L.take m).toFinset := by
        rw [List.mem_toFinset]; exact list_getElem_notMem_take hNodup hm_lt
      by_cases heT : L[m] ∈ T
      · have hinter : T ∩ (L.take (m + 1)).toFinset = insert L[m] (T ∩ (L.take m).toFinset) := by
          rw [htake_succ]
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hxT, rfl | hx⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxT, hx⟩
          · rintro (rfl | ⟨hxT, hx⟩)
            · exact ⟨heT, Or.inl rfl⟩
            · exact ⟨hxT, Or.inr hx⟩
        have he_not_Tm : L[m] ∉ T ∩ (L.take m).toFinset := fun h ↦
          he_not_take (Finset.mem_inter.mp h).2
        rw [hinter, Finset.sum_insert he_not_Tm]
        set st_m := (runSubmodularPrefix M₁ M₂ f α_thr y L ω m).1
        have hTm_sub : T ∩ (L.take m).toFinset ⊆ st_m.mem := fun x hx ↦
          runSubmodularPrefix_mem_backward M₁ M₂ f α_thr y hNodup ω hm_lt.le le_rfl
            (hT (Finset.mem_inter.mp hx).1) (Finset.mem_inter.mp hx).2
        have he_not_mem : L[m] ∉ st_m.mem := fun h ↦ by
          have hs := runSubmodularPrefix_accepted_subset_seen M₁ M₂ f α_thr y L ω m
            (runSubmodularPrefix_mem_subset_accepted M₁ M₂ f α_thr y L ω m h)
          rw [runSubmodularPrefix_seen M₁ M₂ f α_thr y L ω m hm_lt.le] at hs
          exact he_not_take hs
        have hw_e : submodularWeight M₁ M₂ f α_thr y L ω L[m] =
            f (insert L[m] st_m.mem) - f st_m.mem :=
          submodularWeight_getElem M₁ M₂ f α_thr y hNodup ω hm_lt
        have hmarg := isSubmodular_marginal_le_of_subset hf hTm_sub he_not_mem
        linarith
      · have hinter : T ∩ (L.take (m + 1)).toFinset = T ∩ (L.take m).toFinset := by
          rw [htake_succ]
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hxT, rfl | hx⟩
            · exact False.elim (heT hxT)
            · exact ⟨hxT, hx⟩
          · rintro ⟨hxT, hx⟩
            exact ⟨hxT, Or.inr hx⟩
        rw [hinter]; exact hih
  have hfull := hpref L.length le_rfl
  rw [List.take_length, Finset.inter_eq_left.mpr hT_seen] at hfull
  linarith

/-- **Common-independent value recovery on retained elements**: there exists a common-independent
`T ⊆ st.mem` satisfying `∑ x ∈ st.mem, st.gain x ≤ ∑ x ∈ T, w(x)` and
`f ∅ + ∑ x ∈ st.mem, st.gain x ≤ f T ≤ f (bestCommonIndep M₁ M₂ f st.mem)`. -/
theorem submodular_lem5 [DecidableEq α] (M₁ M₂ : Matroid α) {f : Finset α → ℝ}
    (hf : TauCeti.IsSubmodular f) {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E)
    (ω : Fin L.length → Bool) :
    let st := submodularState M₁ M₂ f α_thr y L ω
    let w := submodularWeight M₁ M₂ f α_thr y L ω
    ∃ T ⊆ st.mem, M₁.Indep (T : Set α) ∧ M₂.Indep (T : Set α) ∧
      ∑ x ∈ st.mem, st.gain x ≤ ∑ x ∈ T, w x ∧
      f ∅ + ∑ x ∈ st.mem, st.gain x ≤ f T ∧
      f ∅ + ∑ x ∈ st.mem, st.gain x ≤ f (bestCommonIndep M₁ M₂ f st.mem) := by
  set w' := submodularZeroWeight M₁ M₂ f α_thr y L ω
  have hsim := runLocalRatioTwo_submodularZeroWeight_eq M₁ M₂ f hα y hNodup ω
  have hmem_sub : (runLocalRatioTwo M₁ M₂ w' α_thr y L).mem ⊆
      (runLocalRatioTwo M₁ M₂ w' α_thr y L).accepted := by
    rw [hsim, submodularState_def]
    exact runSubmodularPrefix_mem_subset_accepted M₁ M₂ f α_thr y L ω L.length
  obtain ⟨T, hT_sub, hT₁, hT₂, hgain⟩ := atleastgain_subset M₁ M₂ w' hα y hNodup hLE hmem_sub
  rw [hsim] at hT_sub hgain
  have hacc_sub : T ⊆ (submodularState M₁ M₂ f α_thr y L ω).accepted :=
    hT_sub.trans (by
      rw [submodularState_def]
      exact runSubmodularPrefix_mem_subset_accepted M₁ M₂ f α_thr y L ω L.length)
  have hw_eq : ∑ x ∈ T, w' x = ∑ x ∈ T, submodularWeight M₁ M₂ f α_thr y L ω x :=
    Finset.sum_congr rfl fun x hx ↦ by
      dsimp only [w', submodularZeroWeight]; simp only [hacc_sub hx, ↓reduceIte]
  rw [hw_eq] at hgain
  have hfT := f_empty_add_sum_submodularWeight_le M₁ M₂ hf α_thr y hNodup ω hT_sub
  exact ⟨T, hT_sub, hT₁, hT₂, hgain, by linarith,
    (by linarith : f ∅ + ∑ x ∈ (submodularState M₁ M₂ f α_thr y L ω).mem,
      (submodularState M₁ M₂ f α_thr y L ω).gain x ≤ f T).trans
      (le_bestCommonIndep hT_sub hT₁ hT₂)⟩

end SubmodularAlgLemmas

/-! ### 6. Notes 3 and 4 Counterexamples (`\ref{submodular_lem3}`, `\ref{submodular_lem4}`) -/

section NotesThreeAndFour

private lemma unif_one_three_notMem_closure_empty_sub (e : Fin 3) :
    e ∉ (unif 1 3).closure ∅ := by
  intro hcl
  have hind : (unif 1 3).Indep ({e} : Set (Fin 3)) := by
    rw [unif_indep_iff, encard_singleton]; decide
  exact ((unif 1 3).empty_indep.notMem_closure_iff_of_notMem (notMem_empty e)
    (unif_ground 1 3 ▸ mem_univ e)).mpr (by simp) hcl

/-- **Counterexample showing necessity of `- f ∅` in accepted-gain lower bound**: omitting
`- f ∅` from `(1 - 1 / α_thr) * (f st.accepted - f ∅) ≤ ∑ x ∈ st.accepted, st.gain x` fails
when `f ∅ > 0`. On `M₁ = M₂ = unif 1 3` with positive monotone submodular function
`f S := if 0 ∈ S then 3 else 2` (`f ∅ = 2`), `α_thr = 2`, `ω ≡ true`, and stream `[0]`,
`st.accepted = {0}` has `g(S'_f) = 1 < (1 - 1 / 2) * 3 = 3 / 2`. -/
theorem erratum3_submodular_lem3_counterexample (y : WithTop ℝ) :
    let M₁ : Matroid (Fin 3) := unif 1 3
    let M₂ : Matroid (Fin 3) := unif 1 3
    let f : Finset (Fin 3) → ℝ := fun S ↦ if (0 : Fin 3) ∈ S then 3 else 2
    let st := submodularState M₁ M₂ f 2 y [0] (fun _ ↦ true)
    TauCeti.IsSubmodular f ∧ Monotone f ∧ (∀ S, 0 < f S) ∧
      st.accepted = {0} ∧
      ∑ x ∈ st.accepted, st.gain x < (1 - 1 / (2 : ℝ)) * f st.accepted := by
  intro M₁ M₂ f st
  have hf_sub : TauCeti.IsSubmodular f := by
    rw [TauCeti.isSubmodular_def]
    intro A B
    dsimp only [f]
    by_cases hA : (0 : Fin 3) ∈ A <;> by_cases hB : (0 : Fin 3) ∈ B <;>
      simp [Finset.mem_union, Finset.mem_inter, hA, hB]; norm_num
  have hf_mono : Monotone f := by
    intro A B hAB
    dsimp only [f]
    split_ifs with hA hB hB
    · exact le_rfl
    · exact False.elim (hB (hAB hA))
    · norm_num
    · exact le_rfl
  have hf_pos : ∀ S, 0 < f S := fun S ↦ by dsimp only [f]; split_ifs <;> norm_num
  have hacc0 : LocalRatioAccepts (twoMatroids M₁ M₂) (fun _ ↦ f {0} - f ∅) 2
      (LocalRatioState.empty 2 (Fin 3)) 0 := by
    rw [localRatioAccepts_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact unif_one_three_notMem_closure_empty_sub 0
      · exact unif_one_three_notMem_closure_empty_sub 0
    · simp only [LocalRatioState.empty_mem, realThreshold_empty, Finset.sum_const_zero, mul_zero]
      dsimp only [f]
      simp only [Finset.mem_singleton, ↓reduceIte, Finset.notMem_empty]
      norm_num
  have hst_eq : st =
      localRatioStep (twoMatroids M₁ M₂) (fun _ ↦ f {0} - f ∅) 2 y
        (LocalRatioState.empty 2 (Fin 3)) 0 := by
    dsimp only [st]
    rw [submodularState_def]
    change (runSubmodularPrefix M₁ M₂ f 2 y [0] (fun _ ↦ true) 1).1 = _
    rw [runSubmodularPrefix_succ_of_lt _ _ _ _ _ _ _ (by simp : 0 < ([0] : List (Fin 3)).length),
      submodularStep_def]
    simp
  have hst_acc : st.accepted = {0} := by
    rw [hst_eq, localRatioStep_accepted_of_accept hacc0]; rfl
  have hst_g0 : st.gain 0 = 1 := by
    rw [hst_eq, localRatioStep_gain_self_of_accept hacc0]
    simp only [LocalRatioState.empty_mem, realThreshold_empty, Finset.sum_const_zero, sub_zero]
    dsimp only [f]
    simp only [Finset.mem_singleton, ↓reduceIte, Finset.notMem_empty]
    norm_num
  refine ⟨hf_sub, hf_mono, hf_pos, hst_acc, ?_⟩
  rw [hst_acc, Finset.sum_singleton, hst_g0]
  dsimp only [f]
  simp only [Finset.mem_singleton, ↓reduceIte]
  norm_num

/-- **Counterexample refuting a `δ` deletion-loss bound without the `α / (α - 1)` factor**:
with modular nonnegative submodular function `f S := ∑ i ∈ S, ![1, 321 / 100, 39 / 5] i`,
`M₁ = M₂ = unif 1 3`, `α_thr = 8 / 5`, `δ = 3 / 5 = α_thr - 1`, `y₀ = 25 / 9 = min r₁ r₂ / δ²`,
`L = [0, 1, 2]`, and `ω ≡ true`, `g(S'_f) - g(S_f) > δ g(S_f)`. -/
theorem erratum4_submodular_lem4_deletion_counterexample :
    let M₁ : Matroid (Fin 3) := unif 1 3
    let M₂ : Matroid (Fin 3) := unif 1 3
    let w : Fin 3 → ℝ := ![1, 321 / 100, 39 / 5]
    let f : Finset (Fin 3) → ℝ := fun S ↦ ∑ i ∈ S, w i
    let α_thr : ℝ := 8 / 5
    let δ : ℝ := α_thr - 1
    let y₀ : ℝ := (min (M₁.rk {e | e ∈ ([0, 1, 2] : List (Fin 3))})
      (M₂.rk {e | e ∈ ([0, 1, 2] : List (Fin 3))}) : ℝ) / δ ^ 2
    let st := submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) [0, 1, 2] (fun _ ↦ true)
    TauCeti.IsSubmodular f ∧ f ∅ = 0 ∧ (∀ S, 0 ≤ f S) ∧
      δ * ∑ x ∈ st.mem, st.gain x < ∑ x ∈ st.accepted \ st.mem, st.gain x := by
  intro M₁ M₂ w f α_thr δ y₀ st
  have hf_sub : TauCeti.IsSubmodular f := TauCeti.isSubmodular_finsetSum w
  have hw_nn : ∀ i : Fin 3, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hf_nn : ∀ S, 0 ≤ f S := fun S ↦ Finset.sum_nonneg fun i _ ↦ hw_nn i
  have hobs : ∀ x, submodularWeight M₁ M₂ f α_thr (y₀ : WithTop ℝ) [0, 1, 2] (fun _ ↦ true) x =
      if x ∈ ({0, 1, 2} : Finset (Fin 3)) then w x else 0 := by
    have hstep1 : ∀ m ≤ ([0, 1, 2] : List (Fin 3)).length, ∀ x,
        (runSubmodularPrefix M₁ M₂ f α_thr (y₀ : WithTop ℝ) [0, 1, 2] (fun _ ↦ true) m).2 x =
          if x ∈ (([0, 1, 2] : List (Fin 3)).take m).toFinset then w x else 0 := by
      intro m hm x
      induction m with
      | zero => simp
      | succ m ih =>
        have hm_lt : m < ([0, 1, 2] : List (Fin 3)).length := Nat.lt_of_succ_le hm
        set st_m := (runSubmodularPrefix M₁ M₂ f α_thr (y₀ : WithTop ℝ)
          [0, 1, 2] (fun _ ↦ true) m).1
        have he_not_mem : ([0, 1, 2] : List (Fin 3))[m] ∉ st_m.mem := fun h ↦ by
          have hs := runSubmodularPrefix_accepted_subset_seen M₁ M₂ f α_thr (y₀ : WithTop ℝ)
            [0, 1, 2] (fun _ ↦ true) m (runSubmodularPrefix_mem_subset_accepted _ _ _ _ _ _ _ m h)
          rw [runSubmodularPrefix_seen _ _ _ _ _ _ _ m hm_lt.le, List.mem_toFinset] at hs
          exact list_getElem_notMem_take (by decide) hm_lt hs
        have hmarg : f (insert ([0, 1, 2] : List (Fin 3))[m] st_m.mem) - f st_m.mem =
            w ([0, 1, 2] : List (Fin 3))[m] := by
          dsimp only [f]; rw [Finset.sum_insert he_not_mem]; ring
        rw [runSubmodularPrefix_succ_of_lt _ _ _ _ _ _ _ hm_lt, submodularStep_snd, hmarg,
          take_succ_toFinset hm_lt]
        by_cases hx : x = ([0, 1, 2] : List (Fin 3))[m]
        · subst hx; simp
        · rw [Function.update_of_ne hx, ih (Nat.le_of_succ_le hm)]
          simp [hx]
    intro x
    simpa [submodularWeight_def, List.take_length] using hstep1 3 (by simp) x
  have hrk : M₁.rk {e | e ∈ ([0, 1, 2] : List (Fin 3))} = 1 := by
    have hset : ({e | e ∈ ([0, 1, 2] : List (Fin 3))} : Set (Fin 3)) = Set.univ := by
      ext x; fin_cases x <;> simp
    rw [show M₁ = unif 1 3 from rfl, hset, unif_rk_eq, Set.ncard_univ, Nat.card_fin]
    decide
  have hy0 : y₀ = 25 / 9 := by
    dsimp only [y₀, δ, α_thr]
    rw [show M₂ = M₁ from rfl, min_self, hrk]
    norm_num
  have hsim := (runLocalRatioTwo_submodularWeight_eq_of_all_true M₁ M₂ f α_thr
    ((25 / 9 : ℝ) : WithTop ℝ) (L := [0, 1, 2]) (by decide) (fun _ ↦ rfl)).symm
  have hcongr : runLocalRatioTwo M₁ M₂
      (submodularWeight M₁ M₂ f α_thr ((25 / 9 : ℝ) : WithTop ℝ) [0, 1, 2] (fun _ ↦ true))
      α_thr ((25 / 9 : ℝ) : WithTop ℝ) [0, 1, 2] =
      runLocalRatioTwo M₁ M₂ w α_thr ((25 / 9 : ℝ) : WithTop ℝ) [0, 1, 2] := by
    rw [runLocalRatioTwo_def, runLocalRatioTwo_def]
    have hobs' : ∀ x ∈ ([0, 1, 2] : List (Fin 3)),
        submodularWeight M₁ M₂ f α_thr ((25 / 9 : ℝ) : WithTop ℝ) [0, 1, 2]
          (fun _ ↦ true) x = w x := fun x hx ↦ by
      have hx2 : x ∈ ({0, 1, 2} : Finset (Fin 3)) := by
        simpa [List.toFinset_cons, List.toFinset_nil] using List.mem_toFinset.mpr hx
      have heq := hobs x
      rw [hy0] at heq
      rw [heq]
      simp only [hx2, ↓reduceIte]
    exact runLocalRatio_sim_of_spec (twoMatroids M₁ M₂)
      (w := w) (w' := submodularWeight M₁ M₂ f α_thr ((25 / 9 : ℝ) : WithTop ℝ)
        [0, 1, 2] (fun _ ↦ true)) (by norm_num [α_thr]) le_rfl
      ((25 / 9 : ℝ) : WithTop ℝ) (by decide)
      (fun j e _ ↦ by fin_cases j <;> simp [M₁, M₂, unif_ground])
      (fun e he ↦ by
        have hseen := (runLocalRatio_invariant (twoMatroids M₁ M₂) w (α_thr := α_thr)
          (by norm_num [α_thr]) ((25 / 9 : ℝ) : WithTop ℝ) (by decide)
          (fun j e _ ↦ by fin_cases j <;> simp [M₁, M₂, unif_ground])).accepted_subset_seen he
        rw [runLocalRatio_seen, List.mem_toFinset] at hseen
        exact hobs' e hseen)
      (fun e heL he_acc he_nl ↦ by
        rw [hobs' e heL]
        have hinv := runLocalRatio_invariant (twoMatroids M₁ M₂) w (α_thr := α_thr)
          (by norm_num [α_thr]) ((25 / 9 : ℝ) : WithTop ℝ) (L := [0, 1, 2]) (by decide)
          (fun j e _ ↦ by fin_cases j <;> simp [M₁, M₂, unif_ground])
        have hseen : e ∈ (runLocalRatio (twoMatroids M₁ M₂) w α_thr
            ((25 / 9 : ℝ) : WithTop ℝ) [0, 1, 2]).seen := by
          rw [runLocalRatio_seen, List.mem_toFinset]; exact heL
        exact (hinv.rejected_spec e hseen he_acc).2.resolve_left fun ⟨j, hj⟩ ↦ he_nl j hj)
  refine ⟨hf_sub, by simp [f], hf_nn, ?_⟩
  have herr2 := erratum2_wMat_bound_counterexample.2
  dsimp only [st]
  rw [hy0, hsim, hcongr]
  exact herr2

/-- **Counterexample showing necessity of the `max 0 (1 + ...)` guard on submodular retained
cardinality**: omitting the nonnegativity guard in `r₁ + r₂ + min r₁ r₂ * log_α (y / (α - 1))`
fails when `y₀ < α - 1`: on `M₁ = M₂ = unif 1 3`, `α_thr = 3`, `y₀ = 1 / 4`, modular
`f S := ∑ i ∈ S, ![1, 0, 0] i`, `L = [0]`, and `ω ≡ true`, `st.mem = {0}` has cardinality
`1 > 2 - log 8 / log 3`. -/
theorem erratum4_submodular_lem4_memory_counterexample :
    let M₁ : Matroid (Fin 3) := unif 1 3
    let M₂ : Matroid (Fin 3) := unif 1 3
    let w : Fin 3 → ℝ := ![1, 0, 0]
    let f : Finset (Fin 3) → ℝ := fun S ↦ ∑ i ∈ S, w i
    let α_thr : ℝ := 3
    let y₀ : ℝ := 1 / 4
    let st := submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) [0] (fun _ ↦ true)
    (M₁.rank : ℝ) + M₂.rank +
        min (M₁.rank : ℝ) M₂.rank * (Real.log (y₀ / (α_thr - 1)) / Real.log α_thr) <
      (st.mem.card : ℝ) := by
  intro M₁ M₂ w f α_thr y₀ st
  have hw0 : submodularWeight M₁ M₂ f α_thr (y₀ : WithTop ℝ) [0] (fun _ ↦ true) 0 = w 0 := by
    rw [submodularWeight_def]
    change (runSubmodularPrefix M₁ M₂ f α_thr (y₀ : WithTop ℝ) [0] (fun _ ↦ true) 1).2 0 = _
    rw [runSubmodularPrefix_succ_of_lt _ _ _ _ _ _ _ (by simp : 0 < ([0] : List (Fin 3)).length),
      submodularStep_snd]
    simp [f]
  have hsim := (runLocalRatioTwo_submodularWeight_eq_of_all_true M₁ M₂ f α_thr (y₀ : WithTop ℝ)
    (L := [0]) (by decide) (fun _ ↦ rfl)).symm
  have hcongr : runLocalRatioTwo M₁ M₂
      (submodularWeight M₁ M₂ f α_thr (y₀ : WithTop ℝ) [0] (fun _ ↦ true))
      α_thr (y₀ : WithTop ℝ) [0] =
      runLocalRatioTwo M₁ M₂ w α_thr (y₀ : WithTop ℝ) [0] := by
    rw [runLocalRatioTwo_def, runLocalRatioTwo_def]
    exact runLocalRatio_sim_of_spec (twoMatroids M₁ M₂) (w := w)
      (by norm_num [α_thr]) le_rfl (y₀ : WithTop ℝ) (by decide)
      (fun j e _ ↦ by fin_cases j <;> simp [M₁, M₂, unif_ground])
      (fun e he ↦ by
        have hs := (runLocalRatio_invariant (twoMatroids M₁ M₂) w (α_thr := α_thr)
          (by norm_num [α_thr]) (y₀ : WithTop ℝ) (by decide)
          (fun j e _ ↦ by fin_cases j <;> simp [M₁, M₂, unif_ground])).accepted_subset_seen he
        rw [runLocalRatio_seen, List.mem_toFinset, List.mem_singleton] at hs
        subst hs; exact hw0)
      (fun e heL he_acc he_nl ↦ by
        rw [List.mem_singleton.mp heL, hw0]
        have hinv := runLocalRatio_invariant (twoMatroids M₁ M₂) w (α_thr := α_thr)
          (by norm_num [α_thr]) (y₀ : WithTop ℝ) (L := [0]) (by decide)
          (fun j e _ ↦ by fin_cases j <;> simp [M₁, M₂, unif_ground])
        have hs : e ∈ (runLocalRatio (twoMatroids M₁ M₂) w α_thr
            (y₀ : WithTop ℝ) [0]).seen := by
          rw [runLocalRatio_seen, List.mem_toFinset]; exact heL
        rw [List.mem_singleton.mp heL] at he_acc he_nl hs
        exact (hinv.rejected_spec 0 hs he_acc).2.resolve_left fun ⟨j, hj⟩ ↦ he_nl j hj)
  dsimp only [st]
  rw [hsim, hcongr]
  exact erratum2_memory_bound_counterexample

end NotesThreeAndFour

end Papers.arxiv_2102_04348
