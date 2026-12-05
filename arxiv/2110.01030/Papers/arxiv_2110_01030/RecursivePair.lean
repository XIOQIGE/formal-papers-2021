module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Badin de Montjoye, "A Recursive
   Algorithm for Solving Simple Stochastic Games", arXiv:2110.01030,
   https://arxiv.org/abs/2110.01030. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01030.SwitchTheory
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Algorithm 1 (`RecursivePair`) and Degree-`d` Complexity Analysis

Formalization of Section 4 (`sec:rec2`) of Xavier Badin de Montjoye, *A Recursive Algorithm for
Solving Simple Stochastic Games* (`arXiv:2110.01030`), lines `main.tex:583-641`.

## Main definitions

* `Papers.arxiv_2110_01030.AlgorithmResult`: output `(σ, v)` and exact 1-player evaluation
  and recursive-call counters of a recursive SSG algorithm.
* `Papers.arxiv_2110_01030.SSG.RecursivePairTrace`: any valid loop execution trace of
  Algorithm 1 (`alg:RP`) fixing a pair `{x, y}` of MAX vertices.
* `Papers.arxiv_2110_01030.SSG.pairBranchBound`: the branching factor
  `⌊(d + 1)² / 2⌋ - 1` (`main.tex:634`).
* `Papers.arxiv_2110_01030.SSG.recursivePair`: Algorithm 1 (`RecursivePair`, `main.tex:590-609`).

## Main results

* `Papers.arxiv_2110_01030.SSG.RecursivePairTrace.switchSet_card_ne_zero` and
  `Papers.arxiv_2110_01030.SSG.RecursivePairTrace.card_switchSet_eq_one_le`:
  Lemma `lem:d1` (`main.tex:615-617`).
* `Papers.arxiv_2110_01030.SSG.RecursivePairTrace.calls_le_pairBranchBound`:
  the `N + 1 ≤ ⌊(d + 1)² / 2⌋ - 1` bound on recursive calls (`main.tex:634`).
* `Papers.arxiv_2110_01030.SSG.recursivePair_isOptimalMax` and
  `Papers.arxiv_2110_01030.SSG.recursivePair_value_eq`: termination and correctness of
  Algorithm 1 (`main.tex:590-609`).
* `Papers.arxiv_2110_01030.SSG.recursivePair_baseEvaluations_le`,
  `Papers.arxiv_2110_01030.SSG.recursivePair_recursiveCalls_le`,
  `Papers.arxiv_2110_01030.SSG.recursivePair_binary_baseEvaluations_le`, and
  `Papers.arxiv_2110_01030.recursivePair_time_isBigO`:
  Proposition (`main.tex:625-627`) and its binary specialization (`main.tex:640`).
-/

public section

namespace Papers.arxiv_2110_01030

open Finset

/-- Output of a recursive SSG solver, recording the computed MAX strategy, its value vector, the
exact number of 1-player `v_σ` evaluations performed, and the total number of calls in the
recursion tree. -/
@[ext]
structure AlgorithmResult {V : Type*} (G : SSG V) where
  /-- Returned positional MAX strategy. -/
  strategy : MaxStrategy G
  /-- Returned value vector. -/
  value : V → ℝ
  /-- Exact count of 1-player `v_σ` evaluations performed across all calls. -/
  baseEvaluations : ℕ
  /-- Total number of recursive invocations in the call tree (including the root call). -/
  recursiveCalls : ℕ

namespace SSG

/-- The branching bound `⌊(d + 1)² / 2⌋ - 1` appearing in Section 4 (`main.tex:626,634`). -/
def pairBranchBound (d : ℕ) : ℕ :=
  (d + 1) ^ 2 / 2 - 1

theorem pairBranchBound_two : pairBranchBound 2 = 3 := by decide

theorem pairBranchBound_three : pairBranchBound 3 = 7 := by decide

theorem three_le_pairBranchBound {d : ℕ} (hd : 2 ≤ d) : 3 ≤ pairBranchBound d := by
  unfold pairBranchBound
  have hsq : 9 ≤ (d + 1) ^ 2 := by nlinarith
  omega

theorem sq_le_two_mul_pairBranchBound {d : ℕ} (hd : 2 ≤ d) :
    d ^ 2 ≤ 2 * pairBranchBound d := by
  unfold pairBranchBound
  have h1 : (d + 1) ^ 2 = d ^ 2 + 2 * d + 1 := by ring
  omega

section TraceAnalysis

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SSG V)

/-- A valid loop execution trace of Algorithm 1 (`RecursivePair`, `main.tex:590-614`) fixing two
distinct MAX vertices `x, y`. The loop executes `loopIters` times (`N` in the paper), producing
`loopIters + 1` recursive-call strategies `strategy 0, ..., strategy loopIters`. -/
structure RecursivePairTrace (x y : V) where
  /-- `x` is a MAX vertex. -/
  hxMax : G.kind x = .max
  /-- `y` is a MAX vertex. -/
  hyMax : G.kind y = .max
  /-- `x` and `y` are distinct. -/
  hxy : x ≠ y
  /-- Number of iterations `N` of the while loop (`main.tex:613`). -/
  loopIters : ℕ
  /-- Strategies `σ₁, ..., σ_{N+1}` (0-indexed as `0, ..., N`). -/
  strategy : Fin (loopIters + 1) → MaxStrategy G
  /-- Each strategy after a recursive call has switch set contained in `{x, y}` (`main.tex:613`). -/
  switchSet_subset : ∀ i, G.switchSet (strategy i) ⊆ {x, y}
  /-- Loop guard: every strategy before the final one is non-optimal (`main.tex:603`). -/
  switchSet_ne_empty : ∀ i : Fin loopIters, G.switchSet (strategy i.castSucc) ≠ ∅
  /-- Loop exit: the final strategy is optimal (`main.tex:603,607`). -/
  switchSet_last : G.switchSet (strategy (Fin.last loopIters)) = ∅
  /-- Each loop iteration switches to the total switch `σ̄` on `{x, y}` and solves the subgame
  (`main.tex:604-605`). -/
  step_agrees : ∀ i : Fin loopIters,
    G.AgreesOn {x, y} (strategy i.succ) (G.totalSwitch (strategy i.castSucc))

namespace RecursivePairTrace

variable {G} {x y : V} (tr : G.RecursivePairTrace x y)

/-- Each loop step produces a `(σ_i, {x, y})`-super-switch. -/
theorem step_isSuperSwitch (i : Fin tr.loopIters) :
    G.IsSuperSwitch (tr.strategy i.castSucc) {x, y} (tr.strategy i.succ) := by
  refine ⟨G.totalSwitch (tr.strategy i.castSucc),
    G.totalSwitch_isSwitch (Finset.nonempty_iff_ne_empty.mpr (tr.switchSet_ne_empty i)),
    ?_, tr.step_agrees i, ?_⟩
  · intro z hz hnot
    exact G.totalSwitch_choose_of_not_mem hz fun hS => hnot (tr.switchSet_subset i.castSucc hS)
  · exact (G.isOptimalMax_fixVertices_iff (tr.step_agrees i)).mpr (tr.switchSet_subset i.succ)

/-- Value vectors strictly increase along the loop trace. -/
theorem maxValue_step_lt (i : Fin tr.loopIters) :
    G.maxValue (tr.strategy i.castSucc) < G.maxValue (tr.strategy i.succ) :=
  G.maxValue_lt_of_isSuperSwitch (tr.step_isSuperSwitch i)

theorem strictMono_maxValue : StrictMono fun i => G.maxValue (tr.strategy i) :=
  Fin.strictMono_iff_lt_succ.mpr fun i => tr.maxValue_step_lt i

/-- **Lemma `lem:d1`, part 1 (`main.tex:615-617`)**: Every strategy before the final one has
nonempty switch set (`|S_{σ_i}| ≠ 0`). -/
theorem switchSet_card_ne_zero (i : Fin tr.loopIters) :
    (G.switchSet (tr.strategy i.castSucc)).card ≠ 0 := by
  rw [Finset.card_ne_zero]
  exact Finset.nonempty_iff_ne_empty.mpr (tr.switchSet_ne_empty i)

/-- Helper bounding the number of trace indices whose switch set is a given singleton `{z}`. -/
private theorem card_switchSet_eq_singleton_le {z : V} (hz : G.kind z = .max) {d : ℕ}
    (hd : G.HasDegreeLe d) :
    (Finset.univ.filter fun i : Fin (tr.loopIters + 1) =>
      G.switchSet (tr.strategy i) = {z}).card ≤ d - 1 := by
  obtain ⟨σOpt, hopt⟩ := G.exists_optimalMax
  let I := Finset.univ.filter fun i : Fin (tr.loopIters + 1) => G.switchSet (tr.strategy i) = {z}
  let f : Fin (tr.loopIters + 1) → V := fun i => (tr.strategy i).choose z hz
  have hmaps : ∀ i ∈ I, f i ∈ (G.outNbrs z).erase (σOpt.choose z hz) := by
    intro i hi
    have hSi : G.switchSet (tr.strategy i) = {z} := (Finset.mem_filter.mp hi).2
    refine Finset.mem_erase.mpr ⟨?_, (tr.strategy i).mem_outNbrs z hz⟩
    intro heq
    have hagree : G.AgreesOn {z} σOpt (tr.strategy i) := by
      intro w hw hwk
      obtain rfl := Finset.mem_singleton.mp hw
      exact heq.symm
    have hopt_i := G.isOptimalMax_fixVertices_switchSet (tr.strategy i)
    rw [hSi] at hopt_i
    have hle1 : G.maxValue σOpt ≤ G.maxValue (tr.strategy i) :=
      G.maxValue_le_of_isOptimalMax_fixVertices (fun _ _ _ => rfl) hagree hopt_i
    have hle2 : G.maxValue (tr.strategy i) ≤ G.maxValue σOpt :=
      G.maxValue_le_of_isOptimalMax hopt (tr.strategy i)
    have hSeq : G.switchSet (tr.strategy i) = G.switchSet σOpt :=
      G.switchSet_eq_of_maxValue_eq (le_antisymm hle2 hle1)
    rw [hSi, (G.isOptimalMax_iff_switchSet_eq_empty σOpt).mp hopt] at hSeq
    exact Finset.singleton_ne_empty z hSeq
  have hinj : Set.InjOn f (I : Set (Fin (tr.loopIters + 1))) := by
    intro i hi j hj heq
    have hSi : G.switchSet (tr.strategy i) = {z} := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
    have hSj : G.switchSet (tr.strategy j) = {z} := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
    have hagree : G.AgreesOn {z} (tr.strategy j) (tr.strategy i) := by
      intro w hw hwk
      obtain rfl := Finset.mem_singleton.mp hw
      exact heq.symm
    have hopt_i := G.isOptimalMax_fixVertices_switchSet (tr.strategy i)
    have hopt_j := G.isOptimalMax_fixVertices_switchSet (tr.strategy j)
    rw [hSi] at hopt_i
    rw [hSj] at hopt_j
    have hle1 : G.maxValue (tr.strategy j) ≤ G.maxValue (tr.strategy i) :=
      G.maxValue_le_of_isOptimalMax_fixVertices (fun _ _ _ => rfl) hagree hopt_i
    have hle2 : G.maxValue (tr.strategy i) ≤ G.maxValue (tr.strategy j) :=
      G.maxValue_le_of_isOptimalMax_fixVertices (fun _ _ _ => rfl)
        (fun w hw hwk => (hagree w hw hwk).symm) hopt_j
    exact tr.strictMono_maxValue.injective (le_antisymm hle2 hle1)
  have hcard_le : I.card ≤ ((G.outNbrs z).erase (σOpt.choose z hz)).card :=
    Finset.card_le_card_of_injOn f hmaps hinj
  have herase : ((G.outNbrs z).erase (σOpt.choose z hz)).card = (G.outNbrs z).card - 1 :=
    Finset.card_erase_of_mem (σOpt.mem_outNbrs z hz)
  have hdeg : (G.outNbrs z).card ≤ d := hd z hz
  change I.card ≤ d - 1
  omega

/-- **Lemma `lem:d1`, part 2 (`main.tex:615-617`)**: At most `2(d - 1)` indices `k` satisfy
`|S_{σ_k}| = 1`. -/
theorem card_switchSet_eq_one_le {d : ℕ} (hd : G.HasDegreeLe d) :
    (Finset.univ.filter fun i : Fin (tr.loopIters + 1) =>
      (G.switchSet (tr.strategy i)).card = 1).card ≤ 2 * (d - 1) := by
  let I₁ := Finset.univ.filter fun i : Fin (tr.loopIters + 1) =>
    (G.switchSet (tr.strategy i)).card = 1
  let Ix := Finset.univ.filter fun i : Fin (tr.loopIters + 1) =>
    G.switchSet (tr.strategy i) = {x}
  let Iy := Finset.univ.filter fun i : Fin (tr.loopIters + 1) =>
    G.switchSet (tr.strategy i) = {y}
  have hsub : I₁ ⊆ Ix ∪ Iy := by
    intro i hi
    have hcard : (G.switchSet (tr.strategy i)).card = 1 := (Finset.mem_filter.mp hi).2
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
    have hzxy : z ∈ ({x, y} : Finset V) := tr.switchSet_subset i (hz ▸ Finset.mem_singleton_self z)
    rw [Finset.mem_union]
    rcases Finset.mem_insert.mp hzxy with rfl | hzy
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz⟩
    · right
      rw [Finset.mem_singleton.mp hzy] at hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz⟩
  calc I₁.card ≤ (Ix ∪ Iy).card := Finset.card_le_card hsub
    _ ≤ Ix.card + Iy.card := Finset.card_union_le Ix Iy
    _ ≤ (d - 1) + (d - 1) := add_le_add (tr.card_switchSet_eq_singleton_le tr.hxMax hd)
        (tr.card_switchSet_eq_singleton_le tr.hyMax hd)
    _ = 2 * (d - 1) := by ring

/-- Counting bound `n₀ + n₁ + 2n₂ = (N + 1) + n₂ ≤ d²` (`main.tex:630`), proved via the repaired
Theorem `thm:tripathi_super_switch` (whose hypothesis `S_{σ_i} ⊆ {x, y}` holds on every loop
strategy). -/
theorem calls_add_card_switchSet_eq_two_le_sq {d : ℕ} (hd : G.HasDegreeLe d) :
    (tr.loopIters + 1) +
      (Finset.univ.filter fun i : Fin (tr.loopIters + 1) =>
        (G.switchSet (tr.strategy i)).card = 2).card ≤ d ^ 2 := by
  let I₂ : Finset (Fin tr.loopIters) := Finset.univ.filter fun i : Fin tr.loopIters =>
    (G.switchSet (tr.strategy i.castSucc)).card = 2
  have hI₂_card : (Finset.univ.filter fun i : Fin (tr.loopIters + 1) =>
      (G.switchSet (tr.strategy i)).card = 2).card = I₂.card := by
    refine Finset.card_bij (fun i hi =>
      ⟨i.1, by
        have hcard : (G.switchSet (tr.strategy i)).card = 2 := (Finset.mem_filter.mp hi).2
        have hne : i ≠ Fin.last tr.loopIters := by
          intro hlast
          rw [hlast, tr.switchSet_last, Finset.card_empty] at hcard
          omega
        exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h => hne (Fin.ext h))⟩)
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun a _ b _ h => Fin.ext (congrArg (fun k : Fin tr.loopIters => k.1) h))
      (fun b hb => ⟨b.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hb).2⟩, by ext; rfl⟩)
  rw [hI₂_card]
  -- For each i ∈ I₂, obtain a distinct intermediate super-switch ρ i via thm:tripathi_super_switch.
  have hex_mid : ∀ i : Fin tr.loopIters, (G.switchSet (tr.strategy i.castSucc)).card = 2 →
      ∃ ρ : MaxStrategy G,
        G.switchSet ρ ⊆ {x, y} ∧
        ¬ G.AgreesOn {x, y} ρ (tr.strategy i.succ) ∧
        G.maxValue (tr.strategy i.castSucc) < G.maxValue ρ ∧
        G.maxValue ρ ≤ G.maxValue (tr.strategy i.succ) := by
    intro i hcard2
    have hSeq : G.switchSet (tr.strategy i.castSucc) = {x, y} :=
      Finset.eq_of_subset_of_card_le (tr.switchSet_subset i.castSucc)
        (by rw [Finset.card_pair tr.hxy, hcard2])
    have hss := tr.step_isSuperSwitch i
    have hD_eq : G.switchedSet (tr.strategy i.castSucc) (tr.strategy i.succ) {x, y} = {x, y} := by
      refine Finset.Subset.antisymm (G.switchedSet_subset _ _ _) ?_
      intro z hz
      have hzk : G.kind z = .max := by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact tr.hxMax
        · rw [Finset.mem_singleton.mp hz']; exact tr.hyMax
      refine G.mem_switchedSet.mpr ⟨hz, hzk, ?_⟩
      rw [tr.step_agrees i z hz hzk]
      exact (G.totalSwitch_choose_ne_of_mem hzk (hSeq ▸ hz)).symm
    obtain ⟨𝒮, h𝒮card, h𝒮⟩ :=
      G.exists_superSwitches_of_switchSet_subset (tr.switchSet_subset i.castSucc) hss
    have h𝒮ne : 𝒮.Nonempty := by
      rw [hD_eq, Finset.card_pair tr.hxy] at h𝒮card
      exact Finset.card_pos.mp (by omega)
    obtain ⟨ρ, hρ⟩ := h𝒮ne
    obtain ⟨hρss, hρdis, _, hρlt, hρle⟩ := h𝒮 ρ hρ
    exact ⟨ρ, (G.isSuperSwitch_iff.mp hρss).2.2, hρdis, hρlt, hρle⟩
  let pairOf : MaxStrategy G → V × V := fun s => (s.choose x tr.hxMax, s.choose y tr.hyMax)
  have hpair_mem : ∀ s : MaxStrategy G, pairOf s ∈ G.outNbrs x ×ˢ G.outNbrs y := fun s =>
    Finset.mem_product.mpr ⟨s.mem_outNbrs x tr.hxMax, s.mem_outNbrs y tr.hyMax⟩
  have hpair_eq_imp_val : ∀ s₁ s₂ : MaxStrategy G,
      G.switchSet s₁ ⊆ {x, y} → G.switchSet s₂ ⊆ {x, y} →
      pairOf s₁ = pairOf s₂ → G.maxValue s₁ = G.maxValue s₂ := by
    intro s₁ s₂ hS₁ hS₂ hp
    have hxEq : s₁.choose x tr.hxMax = s₂.choose x tr.hxMax := congrArg Prod.fst hp
    have hyEq : s₁.choose y tr.hyMax = s₂.choose y tr.hyMax := congrArg Prod.snd hp
    have hagree : G.AgreesOn {x, y} s₁ s₂ := by
      intro z hz hzk
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hxEq
      · obtain rfl := Finset.mem_singleton.mp hz'; exact hyEq
    have hopt₁ := (G.isOptimalMax_fixVertices_iff (fun _ _ _ => rfl)).mpr hS₁
    have hopt₂ := (G.isOptimalMax_fixVertices_iff (fun _ _ _ => rfl)).mpr hS₂
    exact le_antisymm
      (G.maxValue_le_of_isOptimalMax_fixVertices (fun _ _ _ => rfl) hagree hopt₂)
      (G.maxValue_le_of_isOptimalMax_fixVertices (fun _ _ _ => rfl)
        (fun z hz hzk => (hagree z hz hzk).symm) hopt₁)
  let P₁ : Finset (V × V) := Finset.univ.image fun i : Fin (tr.loopIters + 1) =>
    pairOf (tr.strategy i)
  have hP₁_card : P₁.card = tr.loopIters + 1 := by
    rw [Finset.card_image_of_injective _ fun i j heq =>
      tr.strictMono_maxValue.injective (hpair_eq_imp_val _ _ (tr.switchSet_subset i)
        (tr.switchSet_subset j) heq), Finset.card_fin]
  let ρFn : Fin tr.loopIters → MaxStrategy G := fun i =>
    if h : (G.switchSet (tr.strategy i.castSucc)).card = 2 then (hex_mid i h).choose
    else tr.strategy i.castSucc
  let P₂ : Finset (V × V) := I₂.image fun i => pairOf (ρFn i)
  have hρ_spec : ∀ i ∈ I₂,
      G.switchSet (ρFn i) ⊆ {x, y} ∧
      ¬ G.AgreesOn {x, y} (ρFn i) (tr.strategy i.succ) ∧
      G.maxValue (tr.strategy i.castSucc) < G.maxValue (ρFn i) ∧
      G.maxValue (ρFn i) ≤ G.maxValue (tr.strategy i.succ) := by
    intro i hi
    have h2 : (G.switchSet (tr.strategy i.castSucc)).card = 2 := (Finset.mem_filter.mp hi).2
    dsimp only [ρFn]
    rw [dite_eq_left h2]
    exact (hex_mid i h2).choose_spec
  have hP₂_card : P₂.card = I₂.card := by
    refine Finset.card_image_of_injOn fun i hi j hj heq => ?_
    have hi' := Finset.mem_coe.mp hi
    have hj' := Finset.mem_coe.mp hj
    have hv : G.maxValue (ρFn i) = G.maxValue (ρFn j) :=
      hpair_eq_imp_val _ _ (hρ_spec i hi').1 (hρ_spec j hj').1 heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hij
      have h1 := (hρ_spec i hi').2.2.2
      have h2 := tr.strictMono_maxValue.monotone hle
      have h3 := (hρ_spec j hj').2.2.1
      exact lt_irrefl _ (lt_of_le_of_lt (h1.trans h2) (hv ▸ h3))
    · have hle : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hji
      have h1 := (hρ_spec j hj').2.2.2
      have h2 := tr.strictMono_maxValue.monotone hle
      have h3 := (hρ_spec i hi').2.2.1
      exact lt_irrefl _ (lt_of_le_of_lt (h1.trans h2) (hv.symm ▸ h3))
  have hdisj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨i, hi, heq⟩
    have hspec := hρ_spec i hi
    have hv : G.maxValue (ρFn i) = G.maxValue (tr.strategy j) :=
      hpair_eq_imp_val _ _ hspec.1 (tr.switchSet_subset j) heq
    rcases lt_trichotomy j i.succ with hlt | rfl | hgt
    · have hle : j ≤ i.castSucc := Fin.le_castSucc_iff.mpr hlt
      have h1 := tr.strictMono_maxValue.monotone hle
      exact not_lt_of_ge h1 (hv ▸ hspec.2.2.1)
    · apply hspec.2.1
      intro z hz hzk
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact congrArg Prod.fst heq
      · obtain rfl := Finset.mem_singleton.mp hz'
        exact congrArg Prod.snd heq
    · have h1 := tr.strictMono_maxValue hgt
      exact not_lt_of_ge hspec.2.2.2 (hv ▸ h1)
  have hsub : P₁ ∪ P₂ ⊆ G.outNbrs x ×ˢ G.outNbrs y := by
    refine Finset.union_subset ?_ ?_
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
      exact hpair_mem _
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact hpair_mem _
  calc (tr.loopIters + 1) + I₂.card
      = P₁.card + P₂.card := by rw [hP₁_card, hP₂_card]
    _ = (P₁ ∪ P₂).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (G.outNbrs x ×ˢ G.outNbrs y).card := Finset.card_le_card hsub
    _ = (G.outNbrs x).card * (G.outNbrs y).card := Finset.card_product _ _
    _ ≤ d * d := Nat.mul_le_mul (hd x tr.hxMax) (hd y tr.hyMax)
    _ = d ^ 2 := (sq d).symm

/-- **Main iteration bound of Section 4 (`main.tex:634`)**:
`N + 1 ≤ ⌊(d + 1)² / 2⌋ - 1` for every degree-`d` SSG. -/
theorem calls_le_pairBranchBound {d : ℕ} (hd : G.HasDegreeLe d) :
    tr.loopIters + 1 ≤ pairBranchBound d := by
  let I₀ := Finset.univ.filter fun i : Fin (tr.loopIters + 1) =>
    (G.switchSet (tr.strategy i)).card = 0
  let I₁ := Finset.univ.filter fun i : Fin (tr.loopIters + 1) =>
    (G.switchSet (tr.strategy i)).card = 1
  let I₂ := Finset.univ.filter fun i : Fin (tr.loopIters + 1) =>
    (G.switchSet (tr.strategy i)).card = 2
  have hI₀_eq : I₀ = {Fin.last tr.loopIters} := by
    ext i
    simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.card_eq_zero]
    constructor
    · intro hemp
      by_contra hne
      have hlt : i.1 < tr.loopIters :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h => hne (Fin.ext h))
      exact tr.switchSet_ne_empty ⟨i.1, hlt⟩ (by simpa using hemp)
    · rintro rfl
      exact tr.switchSet_last
  have hI₀_card : I₀.card = 1 := by rw [hI₀_eq, Finset.card_singleton]
  have hpart : (tr.loopIters + 1) = I₀.card + I₁.card + I₂.card := by
    have hunion : (Finset.univ : Finset (Fin (tr.loopIters + 1))) = (I₀ ∪ I₁) ∪ I₂ := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, I₀, I₁, I₂, Finset.mem_filter, true_and,
        true_iff]
      have hle2 : (G.switchSet (tr.strategy i)).card ≤ 2 := by
        calc (G.switchSet (tr.strategy i)).card
            ≤ ({x, y} : Finset V).card := Finset.card_le_card (tr.switchSet_subset i)
          _ = 2 := Finset.card_pair tr.hxy
      omega
    have hd01 : Disjoint I₀ I₁ := Finset.disjoint_left.mpr fun i h0 h1 => by
      have c0 := (Finset.mem_filter.mp h0).2
      have c1 := (Finset.mem_filter.mp h1).2
      omega
    have hd012 : Disjoint (I₀ ∪ I₁) I₂ := Finset.disjoint_left.mpr fun i h01 h2 => by
      have c2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have c0 := (Finset.mem_filter.mp h0).2; omega
      · have c1 := (Finset.mem_filter.mp h1).2; omega
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_fin, Finset.card_union_of_disjoint hd012,
      Finset.card_union_of_disjoint hd01] at hcard
    exact hcard
  have hI₁_le : I₁.card ≤ 2 * (d - 1) := tr.card_switchSet_eq_one_le hd
  have hsum2 : (tr.loopIters + 1) + I₂.card ≤ d ^ 2 :=
    tr.calls_add_card_switchSet_eq_two_le_sq hd
  have hd2 : 2 ≤ d := (G.two_le_card_max x tr.hxMax).trans (hd x tr.hxMax)
  have h2N : 2 * (tr.loopIters + 1) ≤ (d + 1) ^ 2 - 2 := by
    have hsq : (d + 1) ^ 2 = d ^ 2 + 2 * d + 1 := by ring
    omega
  unfold pairBranchBound
  omega

end RecursivePairTrace

end TraceAnalysis

/-! ### Algorithm 1 (`RecursivePair`) implementation and complexity bounds -/

section Algorithm1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of MAX strategies strictly better than `σ` (termination measure for strategy
improvement loops). -/
private noncomputable def remainingBetter (G : SSG V) (σ : MaxStrategy G) : ℕ :=
  by
    classical
    exact (Finset.univ.filter fun s : MaxStrategy G => G.maxValue σ < G.maxValue s).card

omit [DecidableEq V] in
private theorem remainingBetter_lt_of_maxValue_lt {G : SSG V} {σ σ' : MaxStrategy G}
    (hlt : G.maxValue σ < G.maxValue σ') :
    remainingBetter G σ' < remainingBetter G σ := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact lt_trans hlt hs
  · intro heq
    have hmem : σ' ∈ Finset.univ.filter fun s : MaxStrategy G => G.maxValue σ < G.maxValue s :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ σ', hlt⟩
    rw [← heq] at hmem
    exact lt_irrefl _ (Finset.mem_filter.mp hmem).2

/-- Inner while-loop of Algorithm 1 (`main.tex:603-606`), returning the final optimal strategy,
accumulated extra evaluations/calls, and exact loop trace. -/
private noncomputable def recursivePairLoop (G : SSG V) (x y : V)
    (hx : G.kind x = .max) (hy : G.kind y = .max) (hxy : x ≠ y)
    (solveSub : ∀ σfix : MaxStrategy G,
      { r : AlgorithmResult (G.fixVertices {x, y} σfix) //
        (G.fixVertices {x, y} σfix).IsOptimalMax r.strategy ∧
        r.value = (G.fixVertices {x, y} σfix).maxValue r.strategy })
    (σ : MaxStrategy G) (hS : G.switchSet σ ⊆ {x, y}) :
    { out : AlgorithmResult G × (Σ N : ℕ, Fin (N + 1) → MaxStrategy G) //
      out.1.strategy = out.2.2 (Fin.last out.2.1) ∧
      out.1.value = G.maxValue out.1.strategy ∧
      out.2.2 0 = σ ∧
      (∀ i, G.switchSet (out.2.2 i) ⊆ {x, y}) ∧
      (∀ i : Fin out.2.1, G.switchSet (out.2.2 i.castSucc) ≠ ∅) ∧
      G.switchSet (out.2.2 (Fin.last out.2.1)) = ∅ ∧
      (∀ i : Fin out.2.1,
        G.AgreesOn {x, y} (out.2.2 i.succ) (G.totalSwitch (out.2.2 i.castSucc))) ∧
      (∀ M : ℕ, (∀ s, (solveSub s).1.baseEvaluations ≤ M) →
        out.1.baseEvaluations ≤ out.2.1 * M) ∧
      (∀ C : ℕ, (∀ s, (solveSub s).1.recursiveCalls ≤ C) →
        out.1.recursiveCalls ≤ out.2.1 * C) } :=
  if hemp : G.switchSet σ = ∅ then
    ⟨(⟨σ, G.maxValue σ, 0, 0⟩, ⟨0, fun _ => σ⟩),
      rfl, rfl, rfl, fun _ => hS, fun i => Fin.elim0 i, hemp, fun i => Fin.elim0 i,
      fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  else
    let σsw := G.totalSwitch σ
    let sub := solveSub σsw
    let σnext := G.extendMaxStrategy {x, y} σsw sub.1.strategy
    have hagree : G.AgreesOn {x, y} σnext σsw := G.extendMaxStrategy_agreesOn {x, y} σsw _
    have hopt_sub : (G.fixVertices {x, y} σsw).IsOptimalMax
        (G.restrictMaxStrategy {x, y} σsw σnext) := by
      rw [G.restrict_extendMaxStrategy]
      exact sub.2.1
    have hSnext : G.switchSet σnext ⊆ {x, y} :=
      (G.isOptimalMax_fixVertices_iff hagree).mp hopt_sub
    have hss : G.IsSuperSwitch σ {x, y} σnext :=
      ⟨σsw, G.totalSwitch_isSwitch (Finset.nonempty_iff_ne_empty.mpr hemp),
        fun z hz hnot => G.totalSwitch_choose_of_not_mem hz fun hSz => hnot (hS hSz),
        hagree, hopt_sub⟩
    have _hdec : remainingBetter G σnext < remainingBetter G σ :=
      remainingBetter_lt_of_maxValue_lt (G.maxValue_lt_of_isSuperSwitch hss)
    let rest := recursivePairLoop G x y hx hy hxy solveSub σnext hSnext
    ⟨(⟨rest.1.1.strategy, rest.1.1.value,
        sub.1.baseEvaluations + rest.1.1.baseEvaluations,
        sub.1.recursiveCalls + rest.1.1.recursiveCalls⟩,
      ⟨rest.1.2.1 + 1, Fin.cons σ rest.1.2.2⟩),
      by
        change rest.1.1.strategy =
          Fin.cons (α := fun _ => MaxStrategy G) σ rest.1.2.2 (Fin.last (rest.1.2.1 + 1))
        rw [← Fin.succ_last, Fin.cons_succ]
        exact rest.2.1,
      rest.2.2.1,
      rfl,
      fun i => Fin.cases hS rest.2.2.2.2.1 i,
      fun i => Fin.cases hemp rest.2.2.2.2.2.1 i,
      by
        change G.switchSet
          (Fin.cons (α := fun _ => MaxStrategy G) σ rest.1.2.2 (Fin.last (rest.1.2.1 + 1))) = ∅
        rw [← Fin.succ_last, Fin.cons_succ]
        exact rest.2.2.2.2.2.2.1,
      fun i => Fin.cases
        (by simpa [rest.2.2.2.1] using hagree)
        rest.2.2.2.2.2.2.2.1 i,
      fun M hM => by
        have h1 : sub.1.baseEvaluations ≤ M := hM σsw
        have h2 : rest.1.1.baseEvaluations ≤ rest.1.2.1 * M := rest.2.2.2.2.2.2.2.2.1 M hM
        calc sub.1.baseEvaluations + rest.1.1.baseEvaluations
            ≤ M + rest.1.2.1 * M := add_le_add h1 h2
          _ = (rest.1.2.1 + 1) * M := by ring,
      fun C hC => by
        have h1 : sub.1.recursiveCalls ≤ C := hC σsw
        have h2 : rest.1.1.recursiveCalls ≤ rest.1.2.1 * C := rest.2.2.2.2.2.2.2.2.2 C hC
        calc sub.1.recursiveCalls + rest.1.1.recursiveCalls
            ≤ C + rest.1.2.1 * C := add_le_add h1 h2
          _ = (rest.1.2.1 + 1) * C := by ring⟩
termination_by remainingBetter G σ

/-- Core certified execution of **Algorithm 1 (`RecursivePair`, `main.tex:590-609`)**, returning
the `AlgorithmResult G` together with its optimality, exact value, and recursive evaluation/call
bounds for every degree `d`. -/
private noncomputable def recursivePairCore (G : SSG V) :
    { r : AlgorithmResult G //
      G.IsOptimalMax r.strategy ∧
      r.value = G.maxValue r.strategy ∧
      (∀ d : ℕ, G.HasDegreeLe d →
        (r.baseEvaluations : ℝ) ≤
          Real.sqrt 2 * ((pairBranchBound d : ℝ)) ^ ((G.numMaxVertices : ℝ) / 2)) ∧
      (∀ d : ℕ, G.HasDegreeLe d →
        (r.recursiveCalls : ℝ) ≤
          2 * ((pairBranchBound d : ℝ)) ^ ((G.numMaxVertices : ℝ) / 2) - 1) } :=
  if hle1 : G.numMaxVertices ≤ 1 then
    let σOpt := G.exists_optimalMax.choose
    have hopt : G.IsOptimalMax σOpt := G.exists_optimalMax.choose_spec
    ⟨⟨σOpt, G.maxValue σOpt, Fintype.card (MaxStrategy G), 1⟩, hopt, rfl,
      fun d hd => by
        by_cases h0 : G.numMaxVertices = 0
        · rw [h0, MaxStrategy.card_eq_one_of_numMaxVertices_eq_zero h0]
          simp only [Nat.cast_one, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
          exact Real.one_le_sqrt.mpr (by norm_num)
        · have h1 : G.numMaxVertices = 1 := by omega
          have hd2 : 2 ≤ d := G.two_le_of_hasDegreeLe hd (by omega)
          have hcard : Fintype.card (MaxStrategy G) ≤ d :=
            MaxStrategy.card_le_of_numMaxVertices_eq_one hd h1
          rw [h1]
          simp only [Nat.cast_one]
          have hsq_nat : d ^ 2 ≤ 2 * pairBranchBound d := sq_le_two_mul_pairBranchBound hd2
          have hsq : (d : ℝ) ^ 2 ≤ 2 * (pairBranchBound d : ℝ) := by exact_mod_cast hsq_nat
          have hrhs : Real.sqrt 2 * (pairBranchBound d : ℝ) ^ ((1 : ℝ) / 2) =
              Real.sqrt (2 * (pairBranchBound d : ℝ)) := by
            rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
          rw [hrhs]
          calc (Fintype.card (MaxStrategy G) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hcard
            _ = Real.sqrt ((d : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg d)).symm
            _ ≤ Real.sqrt (2 * (pairBranchBound d : ℝ)) := Real.sqrt_le_sqrt hsq,
      fun d hd => by
        simp only [Nat.cast_one]
        by_cases h0 : G.numMaxVertices = 0
        · rw [h0]
          simp
          norm_num
        · have h1 : G.numMaxVertices = 1 := by omega
          have hd2 : 2 ≤ d := G.two_le_of_hasDegreeLe hd (by omega)
          have hB1 : (1 : ℝ) ≤ pairBranchBound d := by
            have := three_le_pairBranchBound hd2
            exact_mod_cast (by omega : 1 ≤ pairBranchBound d)
          rw [h1]
          have hrpow : (1 : ℝ) ≤ (pairBranchBound d : ℝ) ^ ((1 : ℝ) / 2) :=
            Real.one_le_rpow hB1 (by norm_num)
          linarith⟩
  else
    have hge2 : 1 < G.maxVertices.card := by
      rw [G.numMaxVertices_eq_card] at hle1; omega
    have hexPair := Finset.one_lt_card.mp hge2
    let x := hexPair.choose
    have hx_spec := hexPair.choose_spec
    let y := hx_spec.2.choose
    have hy_spec := hx_spec.2.choose_spec
    have hxMax : G.kind x = .max := G.mem_maxVertices.mp hx_spec.1
    have hyMax : G.kind y = .max := G.mem_maxVertices.mp hy_spec.1
    have hxy : x ≠ y := hy_spec.2
    have hpairSub : ({x, y} : Finset V) ⊆ G.maxVertices := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hx_spec.1
      · rw [Finset.mem_singleton.mp hz']; exact hy_spec.1
    have hnumSub : ∀ σfix : MaxStrategy G,
        (G.fixVertices {x, y} σfix).numMaxVertices = G.numMaxVertices - 2 := fun σfix => by
      rw [G.fixVertices_numMaxVertices hpairSub σfix, Finset.card_pair hxy]
    have hltSub : ∀ σfix : MaxStrategy G,
        (G.fixVertices {x, y} σfix).numMaxVertices < G.numMaxVertices := fun σfix => by
      rw [hnumSub σfix, G.numMaxVertices_eq_card]; omega
    let solveSub : ∀ σfix : MaxStrategy G,
        { r : AlgorithmResult (G.fixVertices {x, y} σfix) //
          (G.fixVertices {x, y} σfix).IsOptimalMax r.strategy ∧
          r.value = (G.fixVertices {x, y} σfix).maxValue r.strategy } := fun σfix =>
      let c := recursivePairCore (G.fixVertices {x, y} σfix)
      ⟨c.1, c.2.1, c.2.2.1⟩
    let σ₀ : MaxStrategy G := Classical.arbitrary (MaxStrategy G)
    let r₀ := solveSub σ₀
    let σ₁ := G.extendMaxStrategy {x, y} σ₀ r₀.1.strategy
    have hagree₁ : G.AgreesOn {x, y} σ₁ σ₀ := G.extendMaxStrategy_agreesOn {x, y} σ₀ _
    have hopt₁ : (G.fixVertices {x, y} σ₀).IsOptimalMax (G.restrictMaxStrategy {x, y} σ₀ σ₁) := by
      rw [G.restrict_extendMaxStrategy]; exact r₀.2.1
    have hS₁ : G.switchSet σ₁ ⊆ {x, y} := (G.isOptimalMax_fixVertices_iff hagree₁).mp hopt₁
    let loop := recursivePairLoop G x y hxMax hyMax hxy solveSub σ₁ hS₁
    let res : AlgorithmResult G :=
      ⟨loop.1.1.strategy, loop.1.1.value,
        r₀.1.baseEvaluations + loop.1.1.baseEvaluations,
        1 + r₀.1.recursiveCalls + loop.1.1.recursiveCalls⟩
    let tr : G.RecursivePairTrace x y :=
      ⟨hxMax, hyMax, hxy, loop.1.2.1, loop.1.2.2,
        loop.2.2.2.2.1, loop.2.2.2.2.2.1, loop.2.2.2.2.2.2.1, loop.2.2.2.2.2.2.2.1⟩
    have hopt_res : G.IsOptimalMax res.strategy := by
      rw [G.isOptimalMax_iff_switchSet_eq_empty]
      change G.switchSet loop.1.1.strategy = ∅
      rw [loop.2.1]
      exact loop.2.2.2.2.2.2.1
    have hval_res : res.value = G.maxValue res.strategy := loop.2.2.1
    have hsub_eval_bound : ∀ d : ℕ, G.HasDegreeLe d → ∀ σfix : MaxStrategy G,
        ((solveSub σfix).1.baseEvaluations : ℝ) ≤
          Real.sqrt 2 * (pairBranchBound d : ℝ) ^ (((G.numMaxVertices - 2 : ℕ) : ℝ) / 2) := by
      intro d hd σfix
      have hc := (recursivePairCore (G.fixVertices {x, y} σfix)).2.2.2.1 d
        (hd.fixVertices G {x, y} σfix)
      exact hc.trans (le_of_eq (by rw [hnumSub σfix]))
    have hsub_call_bound : ∀ d : ℕ, G.HasDegreeLe d → ∀ σfix : MaxStrategy G,
        ((solveSub σfix).1.recursiveCalls : ℝ) ≤
          2 * (pairBranchBound d : ℝ) ^ (((G.numMaxVertices - 2 : ℕ) : ℝ) / 2) - 1 := by
      intro d hd σfix
      have hc := (recursivePairCore (G.fixVertices {x, y} σfix)).2.2.2.2 d
        (hd.fixVertices G {x, y} σfix)
      exact hc.trans (le_of_eq (by rw [hnumSub σfix]))
    ⟨res, hopt_res, hval_res,
      fun d hd => by
        have hd2 : 2 ≤ d := G.two_le_of_hasDegreeLe hd (by omega)
        have hBpos : (0 : ℝ) < pairBranchBound d := by
          have := three_le_pairBranchBound hd2; exact_mod_cast (by omega : 0 < pairBranchBound d)
        let M : ℕ := Finset.univ.sup' ⟨σ₀, Finset.mem_univ σ₀⟩ fun s : MaxStrategy G =>
          (solveSub s).1.baseEvaluations
        have hM_le : ∀ s, (solveSub s).1.baseEvaluations ≤ M := fun s =>
          Finset.le_sup' (f := fun s : MaxStrategy G => (solveSub s).1.baseEvaluations)
            (Finset.mem_univ s)
        have hM_real : (M : ℝ) ≤
            Real.sqrt 2 * (pairBranchBound d : ℝ) ^ (((G.numMaxVertices - 2 : ℕ) : ℝ) / 2) := by
          obtain ⟨sM, _, hsM⟩ := Finset.exists_mem_eq_sup'
            ⟨σ₀, Finset.mem_univ σ₀⟩ (fun s : MaxStrategy G => (solveSub s).1.baseEvaluations)
          have hMeq : M = (solveSub sM).1.baseEvaluations := hsM
          rw [hMeq]
          exact hsub_eval_bound d hd sM
        have hloop_eval : res.baseEvaluations ≤ (tr.loopIters + 1) * M := by
          have h1 : r₀.1.baseEvaluations ≤ M := hM_le σ₀
          have h2 : loop.1.1.baseEvaluations ≤ loop.1.2.1 * M :=
            loop.2.2.2.2.2.2.2.2.1 M hM_le
          change r₀.1.baseEvaluations + loop.1.1.baseEvaluations ≤ (loop.1.2.1 + 1) * M
          calc r₀.1.baseEvaluations + loop.1.1.baseEvaluations
              ≤ M + loop.1.2.1 * M := add_le_add h1 h2
            _ = (loop.1.2.1 + 1) * M := by ring
        have hN_le : tr.loopIters + 1 ≤ pairBranchBound d := tr.calls_le_pairBranchBound hd
        have hexp : (((G.numMaxVertices - 2 : ℕ) : ℝ) / 2) + 1 = (G.numMaxVertices : ℝ) / 2 := by
          have h2le : 2 ≤ G.numMaxVertices := by rw [G.numMaxVertices_eq_card]; omega
          rw [Nat.cast_sub h2le]
          push_cast
          ring
        calc (res.baseEvaluations : ℝ)
            ≤ ((tr.loopIters + 1 : ℕ) : ℝ) * (M : ℝ) := by exact_mod_cast hloop_eval
          _ ≤ (pairBranchBound d : ℝ) *
              (Real.sqrt 2 * (pairBranchBound d : ℝ) ^ (((G.numMaxVertices - 2 : ℕ) : ℝ) / 2)) :=
            mul_le_mul (by exact_mod_cast hN_le) hM_real (Nat.cast_nonneg M) (le_of_lt hBpos)
          _ = Real.sqrt 2 *
              ((pairBranchBound d : ℝ) ^ (((G.numMaxVertices - 2 : ℕ) : ℝ) / 2) *
                (pairBranchBound d : ℝ) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
          _ = Real.sqrt 2 * (pairBranchBound d : ℝ) ^ ((G.numMaxVertices : ℝ) / 2) := by
            rw [← Real.rpow_add hBpos, hexp],
      fun d hd => by
        have hd2 : 2 ≤ d := G.two_le_of_hasDegreeLe hd (by omega)
        have hB3 : 3 ≤ pairBranchBound d := three_le_pairBranchBound hd2
        have hBpos : (0 : ℝ) < pairBranchBound d := by
          exact_mod_cast (by omega : 0 < pairBranchBound d)
        let C : ℕ := Finset.univ.sup' ⟨σ₀, Finset.mem_univ σ₀⟩ fun s : MaxStrategy G =>
          (solveSub s).1.recursiveCalls
        have hC_le : ∀ s, (solveSub s).1.recursiveCalls ≤ C := fun s =>
          Finset.le_sup' (f := fun s : MaxStrategy G => (solveSub s).1.recursiveCalls)
            (Finset.mem_univ s)
        have hC_real : (C : ℝ) ≤
            2 * (pairBranchBound d : ℝ) ^ (((G.numMaxVertices - 2 : ℕ) : ℝ) / 2) - 1 := by
          obtain ⟨sC, _, hsC⟩ := Finset.exists_mem_eq_sup'
            ⟨σ₀, Finset.mem_univ σ₀⟩ (fun s : MaxStrategy G => (solveSub s).1.recursiveCalls)
          have hCeq : C = (solveSub sC).1.recursiveCalls := hsC
          rw [hCeq]
          exact hsub_call_bound d hd sC
        have hloop_call : res.recursiveCalls ≤ 1 + (tr.loopIters + 1) * C := by
          have h1 : r₀.1.recursiveCalls ≤ C := hC_le σ₀
          have h2 : loop.1.1.recursiveCalls ≤ loop.1.2.1 * C :=
            loop.2.2.2.2.2.2.2.2.2 C hC_le
          change 1 + r₀.1.recursiveCalls + loop.1.1.recursiveCalls ≤ 1 + (loop.1.2.1 + 1) * C
          calc 1 + r₀.1.recursiveCalls + loop.1.1.recursiveCalls
              ≤ 1 + C + loop.1.2.1 * C := by omega
            _ = 1 + (loop.1.2.1 + 1) * C := by ring
        have hN_le : tr.loopIters + 1 ≤ pairBranchBound d := tr.calls_le_pairBranchBound hd
        have hexp : (((G.numMaxVertices - 2 : ℕ) : ℝ) / 2) + 1 = (G.numMaxVertices : ℝ) / 2 := by
          have h2le : 2 ≤ G.numMaxVertices := by rw [G.numMaxVertices_eq_card]; omega
          rw [Nat.cast_sub h2le]
          push_cast
          ring
        have hB3r : (3 : ℝ) ≤ pairBranchBound d := by exact_mod_cast hB3
        have hpow : (pairBranchBound d : ℝ) *
            (pairBranchBound d : ℝ) ^ (((G.numMaxVertices - 2 : ℕ) : ℝ) / 2) =
            (pairBranchBound d : ℝ) ^ ((G.numMaxVertices : ℝ) / 2) := by
          calc (pairBranchBound d : ℝ) *
                (pairBranchBound d : ℝ) ^ (((G.numMaxVertices - 2 : ℕ) : ℝ) / 2)
              = (pairBranchBound d : ℝ) ^ (((G.numMaxVertices - 2 : ℕ) : ℝ) / 2) *
                  (pairBranchBound d : ℝ) ^ (1 : ℝ) := by
                rw [Real.rpow_one, mul_comm]
            _ = (pairBranchBound d : ℝ) ^ ((G.numMaxVertices : ℝ) / 2) := by
                rw [← Real.rpow_add hBpos, hexp]
        calc (res.recursiveCalls : ℝ)
            ≤ 1 + ((tr.loopIters + 1 : ℕ) : ℝ) * (C : ℝ) := by exact_mod_cast hloop_call
          _ ≤ 1 + (pairBranchBound d : ℝ) *
              (2 * (pairBranchBound d : ℝ) ^ (((G.numMaxVertices - 2 : ℕ) : ℝ) / 2) - 1) := by
            gcongr
          _ = 2 * ((pairBranchBound d : ℝ) *
              (pairBranchBound d : ℝ) ^ (((G.numMaxVertices - 2 : ℕ) : ℝ) / 2)) +
              (1 - (pairBranchBound d : ℝ)) := by ring
          _ = 2 * (pairBranchBound d : ℝ) ^ ((G.numMaxVertices : ℝ) / 2) +
              (1 - (pairBranchBound d : ℝ)) := by rw [hpow]
          _ ≤ 2 * (pairBranchBound d : ℝ) ^ ((G.numMaxVertices : ℝ) / 2) - 1 := by linarith⟩
termination_by G.numMaxVertices
decreasing_by
  all_goals exact hltSub _

/-- **Algorithm 1 (`RecursivePair`, `main.tex:590-609`)**: Recursively solves an SSG `G` by
fixing two MAX vertices and iterating total switches until optimality. -/
noncomputable def recursivePair (G : SSG V) : AlgorithmResult G :=
  (recursivePairCore G).1

/-- Algorithm 1 (`RecursivePair`) returns an optimal MAX strategy (`main.tex:594`). -/
theorem recursivePair_isOptimalMax (G : SSG V) :
    G.IsOptimalMax (G.recursivePair).strategy :=
  (recursivePairCore G).2.1

/-- Algorithm 1 (`RecursivePair`) returns the exact optimal value vector (`main.tex:594`). -/
theorem recursivePair_value_eq (G : SSG V) :
    (G.recursivePair).value = G.maxValue (G.recursivePair).strategy :=
  (recursivePairCore G).2.2.1

/-- **Proposition (`main.tex:625-627`), exact evaluation bound**:
On any degree-`d` SSG with `n = |V_MAX|` MAX vertices, Algorithm 1 performs at most
`√2 · (⌊(d + 1)² / 2⌋ - 1)^(n / 2)` 1-player `v_σ` evaluations. -/
theorem recursivePair_baseEvaluations_le (G : SSG V) {d : ℕ} (hd : G.HasDegreeLe d) :
    ((G.recursivePair).baseEvaluations : ℝ) ≤
      Real.sqrt 2 * (pairBranchBound d : ℝ) ^ ((G.numMaxVertices : ℝ) / 2) :=
  (recursivePairCore G).2.2.2.1 d hd

/-- **Proposition (`main.tex:625-627`), exact recursive-call bound**:
On any degree-`d` SSG with `n = |V_MAX|` MAX vertices, Algorithm 1 makes at most
`2 · (⌊(d + 1)² / 2⌋ - 1)^(n / 2)` recursive calls in total. -/
theorem recursivePair_recursiveCalls_le (G : SSG V) {d : ℕ} (hd : G.HasDegreeLe d) :
    ((G.recursivePair).recursiveCalls : ℝ) ≤
      2 * (pairBranchBound d : ℝ) ^ ((G.numMaxVertices : ℝ) / 2) := by
  have h := (recursivePairCore G).2.2.2.2 d hd
  change ((recursivePairCore G).1.recursiveCalls : ℝ) ≤ _
  linarith

/-- **Binary specialization of Algorithm 1 (`main.tex:640`)**:
On any binary SSG with `n = |V_MAX|` MAX vertices, Algorithm 1 performs at most
`√2 · (√3)^n` 1-player evaluations. -/
theorem recursivePair_binary_baseEvaluations_le (G : SSG V) (hbin : G.IsBinary) :
    ((G.recursivePair).baseEvaluations : ℝ) ≤
      Real.sqrt 2 * (Real.sqrt 3) ^ G.numMaxVertices := by
  have h := G.recursivePair_baseEvaluations_le hbin.hasDegreeLe_two
  rw [pairBranchBound_two] at h
  have hrhs : ((3 : ℕ) : ℝ) ^ ((G.numMaxVertices : ℝ) / 2) = (Real.sqrt 3) ^ G.numMaxVertices := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  simpa only [hrhs] using h

end Algorithm1

end SSG

/-- **Proposition (`main.tex:625-627`), asymptotic complexity bound**:
Given any nonnegative polynomial cost bound `polyCost` for solving a 1-player SSG and per-call
overhead, the worst-case running time `√2 · B(d)^(n/2) · polyCost + 2 · B(d)^(n/2) · polyCost`
of Algorithm 1 is `O((⌊(d + 1)² / 2⌋ - 1)^(n / 2) · polyCost)` as `n → ∞`. -/
theorem recursivePair_time_isBigO (d : ℕ) (polyCost : ℝ) (hpoly : 0 ≤ polyCost) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ =>
        (Real.sqrt 2 * (SSG.pairBranchBound d : ℝ) ^ ((n : ℝ) / 2)) * polyCost +
          (2 * (SSG.pairBranchBound d : ℝ) ^ ((n : ℝ) / 2)) * polyCost)
      (fun n : ℕ => (SSG.pairBranchBound d : ℝ) ^ ((n : ℝ) / 2) * polyCost) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.sqrt 2 + 2, Filter.Eventually.of_forall fun n => ?_⟩
  have hpow : 0 ≤ (SSG.pairBranchBound d : ℝ) ^ ((n : ℝ) / 2) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hterm : 0 ≤ (SSG.pairBranchBound d : ℝ) ^ ((n : ℝ) / 2) * polyCost :=
    mul_nonneg hpow hpoly
  have hsq : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hlhs : 0 ≤ (Real.sqrt 2 * (SSG.pairBranchBound d : ℝ) ^ ((n : ℝ) / 2)) * polyCost +
      (2 * (SSG.pairBranchBound d : ℝ) ^ ((n : ℝ) / 2)) * polyCost := by
    nlinarith
  rw [Real.norm_of_nonneg hlhs, Real.norm_of_nonneg hterm]
  linarith

end Papers.arxiv_2110_01030
