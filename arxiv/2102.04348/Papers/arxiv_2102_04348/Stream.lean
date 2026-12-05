module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paritosh Garg, Linus Jordan, Ola Svensson,
   "Semi-Streaming Algorithms for Submodular Matroid Intersection", arXiv:2102.04348 (v1),
   https://arxiv.org/abs/2102.04348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04348.ThresholdBasis

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Streaming Local-Ratio Kernel, Invariants, Weight Perturbations, and `goodsubset`

Formalizes the deterministic `k`-matroid streaming local-ratio algorithm
(`Papers.arxiv_2102_04348.runLocalRatio`, `Papers.arxiv_2102_04348.runLocalRatioTwo`),
Algorithms `\ref{mlr2}`, `\ref{ssmlr}`, `\ref{ssmlrk}`, the deletion-invariant state predicate
`Papers.arxiv_2102_04348.LocalRatioInvariant`, `y = ⊤` and weight-perturbation reductions,
Lemma ``, nontrivial witnesses, and the `Fin 2` counterexample for Note 1.

## Main declarations

- `Papers.arxiv_2102_04348.twoMatroids`, `Papers.arxiv_2102_04348.LocalRatioState`,
  `Papers.arxiv_2102_04348.LocalRatioState.empty`,
  `Papers.arxiv_2102_04348.LocalRatioAccepts`, `Papers.arxiv_2102_04348.localRatioStep`,
  `Papers.arxiv_2102_04348.runLocalRatioFrom`, `Papers.arxiv_2102_04348.runLocalRatio`,
  `Papers.arxiv_2102_04348.runLocalRatioTwo`: deterministic streaming local-ratio kernel.
- `Papers.arxiv_2102_04348.LocalRatioInvariant`,
  `Papers.arxiv_2102_04348.LocalRatioInvariant.protectedSet_isMaxWeightIndep`,
  `Papers.arxiv_2102_04348.runLocalRatio_invariant`: stream invariant (`IsThresholdBasis` on
  `mem` and `accepted`, nonnegativity, `wMat` sum, sharp `(α_thr - 1) * w_i(x) < α_thr * g(x)`,
  `thresholdWeight` bounds, deletion thresholds, and `M i`-optimality of `protectedSet i` on `mem`).
- `Papers.arxiv_2102_04348.runLocalRatio_eq_y_top`,
  `Papers.arxiv_2102_04348.runLocalRatio_sim_of_spec`,
  `Papers.arxiv_2102_04348.runLocalRatio_scale_rejected_one`,
  `Papers.arxiv_2102_04348.runLocalRatio_zero_rejected`: deletion-free and perturbation lemmas.
- `Papers.arxiv_2102_04348.goodsubset_subset`, `Papers.arxiv_2102_04348.goodsubset_eq`,
  `Papers.arxiv_2102_04348.goodsubset_global_opt`: Lemma `` and global
  `M i`-optimality over independent stream subsets.
- `Papers.arxiv_2102_04348.exists_localRatioAccepts_nontrivial`,
  `Papers.arxiv_2102_04348.exists_not_localRatioAccepts_nontrivial`,
  `Papers.arxiv_2102_04348.exists_localRatioInvariant_nontrivial`,
  `Papers.arxiv_2102_04348.exists_not_localRatioInvariant_nontrivial`,
  `Papers.arxiv_2102_04348.erratum1_loop_counterexample`: nontrivial witnesses and Note 1.

## Source correspondence (`arxiv.tex`)

- Algorithms `\ref{mlr2}` (lines 378–399), `\ref{ssmlr}` (lines 746–768), `\ref{ssmlrk}`
  (lines 959–982): `Papers.arxiv_2102_04348.localRatioStep`,
  `Papers.arxiv_2102_04348.runLocalRatio`, `Papers.arxiv_2102_04348.runLocalRatioTwo`,
  `Papers.arxiv_2102_04348.LocalRatioInvariant.protectedSet_isMaxWeightIndep`.
- Lemma `\ref{goodsubset}` (lines 513–534): `Papers.arxiv_2102_04348.goodsubset_subset`,
  `Papers.arxiv_2102_04348.goodsubset_eq`, `Papers.arxiv_2102_04348.goodsubset_global_opt`.
- Lemmas `\ref{nfty}`, `\ref{submodular_lem1}`, `\ref{submodular_lem2}`, `\ref{submodular_lem4}`,
  `\ref{submodular_lem5}`: `Papers.arxiv_2102_04348.runLocalRatio_eq_y_top`,
  `Papers.arxiv_2102_04348.runLocalRatio_scale_rejected_one`,
  `Papers.arxiv_2102_04348.runLocalRatio_zero_rejected`.

## Formalization notes

- **Note 1 (`arxiv.tex`, lines 386, 514, 755, 969)**: loop guard `thresholdWeight M i ... e ≠ ⊤`
  prevents unbounded thresholds (`Papers.arxiv_2102_04348.erratum1_loop_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2102_04348

open scoped BigOperators
open Set Matroid

/-! ### 1. Local-Ratio Stream State and Step Transitions -/

section StreamDef

variable {α : Type*}

/-- Two-element matroid family `(M₁, M₂)` indexed by `Fin 2`. -/
def twoMatroids (M₁ M₂ : Matroid α) : Fin 2 → Matroid α
  | ⟨0, _⟩ => M₁
  | ⟨1, _⟩ => M₂

/-- Index `0` evaluation of `Papers.arxiv_2102_04348.twoMatroids`. -/
@[simp]
lemma twoMatroids_zero (M₁ M₂ : Matroid α) : twoMatroids M₁ M₂ 0 = M₁ := rfl

/-- Index `1` evaluation of `Papers.arxiv_2102_04348.twoMatroids`. -/
@[simp]
lemma twoMatroids_one (M₁ M₂ : Matroid α) : twoMatroids M₁ M₂ 1 = M₂ := rfl

/-- State of the deterministic `k`-matroid streaming local-ratio algorithm. -/
@[ext]
structure LocalRatioState (k : ℕ) (α : Type*) where
  /-- Stream elements processed so far. -/
  seen : Finset α
  /-- All elements ever accepted (including elements deleted later, denoted `S'`). -/
  accepted : Finset α
  /-- Elements currently retained in memory (denoted `S`). -/
  mem : Finset α
  /-- Threshold basis `T_i ⊆ mem` for each matroid `M i`. -/
  protectedSet : Fin k → Finset α
  /-- Extended local-ratio weights `w_i : α → ℝ`. -/
  wMat : Fin k → α → ℝ
  /-- Local-ratio gain function `g : α → ℝ`. -/
  gain : α → ℝ

/-- Initial empty state of `Papers.arxiv_2102_04348.runLocalRatio`. -/
def LocalRatioState.empty (k : ℕ) (α : Type*) : LocalRatioState k α where
  seen := ∅
  accepted := ∅
  mem := ∅
  protectedSet _ := ∅
  wMat _ _ := 0
  gain _ := 0

@[simp] lemma LocalRatioState.empty_seen (k : ℕ) (α : Type*) :
    (LocalRatioState.empty k α).seen = ∅ := rfl

@[simp] lemma LocalRatioState.empty_accepted (k : ℕ) (α : Type*) :
    (LocalRatioState.empty k α).accepted = ∅ := rfl

@[simp] lemma LocalRatioState.empty_mem (k : ℕ) (α : Type*) :
    (LocalRatioState.empty k α).mem = ∅ := rfl

@[simp] lemma LocalRatioState.empty_protectedSet (k : ℕ) (α : Type*) (i : Fin k) :
    (LocalRatioState.empty k α).protectedSet i = ∅ := rfl

@[simp] lemma LocalRatioState.empty_wMat (k : ℕ) (α : Type*) (i : Fin k) (x : α) :
    (LocalRatioState.empty k α).wMat i x = 0 := rfl

@[simp] lemma LocalRatioState.empty_gain (k : ℕ) (α : Type*) (x : α) :
    (LocalRatioState.empty k α).gain x = 0 := rfl

/-- Acceptance condition for element `e` at state `st`: `e` is a non-loop in every matroid `M i`
and `w e` strictly exceeds `α_thr * ∑ i, realThreshold (M i) st.mem (st.wMat i) e`. -/
def LocalRatioAccepts {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ) (α_thr : ℝ)
    (st : LocalRatioState k α) (e : α) : Prop :=
  (∀ i, thresholdWeight (M i) st.mem (st.wMat i) e ≠ ⊤) ∧
    α_thr * ∑ i, realThreshold (M i) st.mem (st.wMat i) e < w e

/-- Equivalence characterization of `Papers.arxiv_2102_04348.LocalRatioAccepts`. -/
@[simp, grind =]
lemma localRatioAccepts_iff {k : ℕ} {M : Fin k → Matroid α} {w : α → ℝ} {α_thr : ℝ}
    {st : LocalRatioState k α} {e : α} :
    LocalRatioAccepts M w α_thr st e ↔
      (∀ i, e ∉ (M i).closure ∅) ∧
        α_thr * ∑ i, realThreshold (M i) st.mem (st.wMat i) e < w e := by
  simp [LocalRatioAccepts, thresholdWeight_eq_top_iff]

/-- Retained-memory pruning operator for an accepted stream element `e`: when `y = ⊤`, returns
`insert e mem`; when `y = (y₀ : ℝ)`, retains elements in `insert e mem` belonging to some
`prot' i` or satisfying `gmax ≤ y₀ * g' x`. -/
noncomputable def localRatioMemNext [DecidableEq α] {k : ℕ} (y : WithTop ℝ)
    (e : α) (mem : Finset α) (prot' : Fin k → Finset α) (g' : α → ℝ) : Finset α :=
  match y with
  | ⊤ => insert e mem
  | (y₀ : ℝ) =>
    let insMem : Finset α := insert e mem
    have hne : (insMem.image g').Nonempty :=
      Finset.image_nonempty.mpr (Finset.insert_nonempty e mem)
    let gmax : ℝ := (insMem.image g').max' hne
    @Finset.filter α (fun x ↦ (∃ i, x ∈ prot' i) ∨ gmax ≤ y₀ * g' x)
      (Classical.decPred _) insMem

@[simp]
lemma localRatioMemNext_top [DecidableEq α] {k : ℕ} (e : α) (mem : Finset α)
    (prot' : Fin k → Finset α) (g' : α → ℝ) :
    localRatioMemNext ⊤ e mem prot' g' = insert e mem := rfl

lemma mem_localRatioMemNext_coe_iff [DecidableEq α] {k : ℕ} (y₀ : ℝ) (e : α) (mem : Finset α)
    (prot' : Fin k → Finset α) (g' : α → ℝ) {x : α} :
    x ∈ localRatioMemNext (y₀ : WithTop ℝ) e mem prot' g' ↔
      x ∈ insert e mem ∧ ((∃ i, x ∈ prot' i) ∨ ∀ z ∈ insert e mem, g' z ≤ y₀ * g' x) := by
  dsimp only [localRatioMemNext]
  rw [@Finset.mem_filter]
  refine and_congr_right fun _ ↦ or_congr_right ?_
  rw [Finset.max'_le_iff]
  constructor
  · intro h z hz
    exact h (g' z) (Finset.mem_image_of_mem g' hz)
  · intro h r hr
    rcases Finset.mem_image.mp hr with ⟨z, hz, rfl⟩
    exact h z hz

private lemma localRatioMemNext_subset_insert [DecidableEq α] {k : ℕ} (y : WithTop ℝ) (e : α)
    (mem : Finset α) (prot' : Fin k → Finset α) (g' : α → ℝ) :
    localRatioMemNext y e mem prot' g' ⊆ insert e mem := by
  cases y with
  | top => exact Finset.Subset.refl _
  | coe y₀ => intro x hx; exact (mem_localRatioMemNext_coe_iff y₀ e mem prot' g' |>.mp hx).1

private lemma prot_subset_localRatioMemNext [DecidableEq α] {k : ℕ} (y : WithTop ℝ) (e : α)
    (mem : Finset α) {prot' : Fin k → Finset α} (hsub : ∀ i, prot' i ⊆ insert e mem)
    (g' : α → ℝ) (i : Fin k) :
    prot' i ⊆ localRatioMemNext y e mem prot' g' := by
  cases y with
  | top => exact hsub i
  | coe y₀ =>
    intro x hx
    exact (mem_localRatioMemNext_coe_iff y₀ e mem prot' g').mpr ⟨hsub i hx, Or.inl ⟨i, hx⟩⟩

/-- Single streaming step of the `k`-matroid local-ratio algorithm on element `e`. On acceptance,
weights/gains update at `e`, threshold bases update via `updateThresholdBasis`, and elements outside
`⋃ i, protectedSet i` with `y₀ * g(x) < gmax` are evicted when `y = (y₀ : ℝ)`. On rejection,
non-loop threshold weights `wMat i e` record `realThreshold` (`0` for loops of `M i`). -/
noncomputable def localRatioStep [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (st : LocalRatioState k α) (e : α) : LocalRatioState k α :=
  let _ := Classical.propDecidable (LocalRatioAccepts M w α_thr st e)
  let thr : Fin k → ℝ := fun i ↦ realThreshold (M i) st.mem (st.wMat i) e
  if LocalRatioAccepts M w α_thr st e then
    let g_e : ℝ := w e - ∑ i, thr i
    let w' : Fin k → α → ℝ := fun i x ↦ if x = e then thr i + g_e else st.wMat i x
    let g' : α → ℝ := fun x ↦ if x = e then g_e else st.gain x
    let prot' : Fin k → Finset α := fun i ↦
      updateThresholdBasis (M i) (st.protectedSet i) (st.wMat i) e
    ⟨insert e st.seen, insert e st.accepted,
      localRatioMemNext y e st.mem prot' g', prot', w', g'⟩
  else
    let w' : Fin k → α → ℝ := fun i x ↦
      if x = e then @ite _ (e ∈ (M i).closure ∅) (Classical.propDecidable _) 0 (thr i)
      else st.wMat i x
    ⟨insert e st.seen, st.accepted, st.mem, st.protectedSet, w', st.gain⟩

/-- Execute `localRatioStep` sequentially from an arbitrary starting state `st`. -/
noncomputable def runLocalRatioFrom [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (st : LocalRatioState k α) (L : List α) : LocalRatioState k α :=
  L.foldl (localRatioStep M w α_thr y) st

/-- Execute the deterministic `k`-matroid local-ratio algorithm on stream `L`. -/
noncomputable def runLocalRatio [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (L : List α) : LocalRatioState k α :=
  runLocalRatioFrom M w α_thr y (LocalRatioState.empty k α) L

/-- Execute the deterministic `2`-matroid local-ratio algorithm on matroids `(M₁, M₂)` and
stream `L`. -/
noncomputable def runLocalRatioTwo [DecidableEq α] (M₁ M₂ : Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (L : List α) : LocalRatioState 2 α :=
  runLocalRatio (twoMatroids M₁ M₂) w α_thr y L

/-- Unfolding lemma for `Papers.arxiv_2102_04348.runLocalRatioTwo`. -/
lemma runLocalRatioTwo_def [DecidableEq α] (M₁ M₂ : Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (L : List α) :
    runLocalRatioTwo M₁ M₂ w α_thr y L = runLocalRatio (twoMatroids M₁ M₂) w α_thr y L := rfl

@[simp] lemma runLocalRatioFrom_nil [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (st : LocalRatioState k α) :
    runLocalRatioFrom M w α_thr y st [] = st := rfl

@[simp] lemma runLocalRatioFrom_cons [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (st : LocalRatioState k α) (e : α) (L : List α) :
    runLocalRatioFrom M w α_thr y st (e :: L) =
      runLocalRatioFrom M w α_thr y (localRatioStep M w α_thr y st e) L := rfl

lemma runLocalRatioFrom_append [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (st : LocalRatioState k α) (L₁ L₂ : List α) :
    runLocalRatioFrom M w α_thr y st (L₁ ++ L₂) =
      runLocalRatioFrom M w α_thr y (runLocalRatioFrom M w α_thr y st L₁) L₂ :=
  List.foldl_append

@[simp] lemma runLocalRatio_nil [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) :
    runLocalRatio M w α_thr y [] = LocalRatioState.empty k α := rfl

lemma runLocalRatio_append [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (L₁ L₂ : List α) :
    runLocalRatio M w α_thr y (L₁ ++ L₂) =
      runLocalRatioFrom M w α_thr y (runLocalRatio M w α_thr y L₁) L₂ :=
  runLocalRatioFrom_append M w α_thr y (LocalRatioState.empty k α) L₁ L₂

lemma runLocalRatio_snoc [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (L : List α) (e : α) :
    runLocalRatio M w α_thr y (L ++ [e]) =
      localRatioStep M w α_thr y (runLocalRatio M w α_thr y L) e := by
  rw [runLocalRatio_append, runLocalRatioFrom_cons, runLocalRatioFrom_nil]

lemma localRatioStep_of_accept [DecidableEq α] {k : ℕ} {M : Fin k → Matroid α} {w : α → ℝ}
    {α_thr : ℝ} {y : WithTop ℝ} {st : LocalRatioState k α} {e : α}
    (h : LocalRatioAccepts M w α_thr st e) :
    let thr : Fin k → ℝ := fun i ↦ realThreshold (M i) st.mem (st.wMat i) e
    let g_e : ℝ := w e - ∑ i, thr i
    let w' : Fin k → α → ℝ := fun i x ↦ if x = e then thr i + g_e else st.wMat i x
    let g' : α → ℝ := fun x ↦ if x = e then g_e else st.gain x
    let prot' : Fin k → Finset α := fun i ↦
      updateThresholdBasis (M i) (st.protectedSet i) (st.wMat i) e
    localRatioStep M w α_thr y st e =
      ⟨insert e st.seen, insert e st.accepted,
        localRatioMemNext y e st.mem prot' g', prot', w', g'⟩ := by
  dsimp only [localRatioStep]; split_ifs; rfl

lemma localRatioStep_of_not_accept [DecidableEq α] {k : ℕ} {M : Fin k → Matroid α} {w : α → ℝ}
    {α_thr : ℝ} {y : WithTop ℝ} {st : LocalRatioState k α} {e : α}
    (h : ¬ LocalRatioAccepts M w α_thr st e) :
    let thr : Fin k → ℝ := fun i ↦ realThreshold (M i) st.mem (st.wMat i) e
    localRatioStep M w α_thr y st e =
      ⟨insert e st.seen, st.accepted, st.mem, st.protectedSet,
        (fun i x ↦
          if x = e then @ite _ (e ∈ (M i).closure ∅) (Classical.propDecidable _) 0 (thr i)
          else st.wMat i x),
        st.gain⟩ := by
  dsimp only [localRatioStep]; split_ifs; rfl

@[simp] lemma localRatioStep_seen [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (st : LocalRatioState k α) (e : α) :
    (localRatioStep M w α_thr y st e).seen = insert e st.seen := by
  by_cases h : LocalRatioAccepts M w α_thr st e
  · rw [localRatioStep_of_accept h]
  · rw [localRatioStep_of_not_accept h]

lemma runLocalRatioFrom_seen [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (st : LocalRatioState k α) (L : List α) :
    (runLocalRatioFrom M w α_thr y st L).seen = st.seen ∪ L.toFinset := by
  induction L generalizing st with
  | nil => simp
  | cons a L ih =>
    rw [runLocalRatioFrom_cons, ih, localRatioStep_seen, List.toFinset_cons]
    ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto

lemma runLocalRatio_seen [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (L : List α) :
    (runLocalRatio M w α_thr y L).seen = L.toFinset := by
  rw [runLocalRatio, runLocalRatioFrom_seen, LocalRatioState.empty_seen, Finset.empty_union]

lemma localRatioStep_mem_top_of_accept [DecidableEq α] {k : ℕ} {M : Fin k → Matroid α}
    {w : α → ℝ} {α_thr : ℝ} {st : LocalRatioState k α} {e : α}
    (h : LocalRatioAccepts M w α_thr st e) :
    (localRatioStep M w α_thr ⊤ st e).mem = insert e st.mem := by
  rw [localRatioStep_of_accept h, localRatioMemNext_top]

lemma localRatioStep_mem_coe_iff_of_accept [DecidableEq α] {k : ℕ} {M : Fin k → Matroid α}
    {w : α → ℝ} {α_thr y₀ : ℝ} {st : LocalRatioState k α} {e x : α}
    (h : LocalRatioAccepts M w α_thr st e) :
    x ∈ (localRatioStep M w α_thr (y₀ : WithTop ℝ) st e).mem ↔
      x ∈ insert e st.mem ∧
        ((∃ i, x ∈ (localRatioStep M w α_thr (y₀ : WithTop ℝ) st e).protectedSet i) ∨
          ∀ z ∈ insert e st.mem,
            (localRatioStep M w α_thr (y₀ : WithTop ℝ) st e).gain z ≤
              y₀ * (localRatioStep M w α_thr (y₀ : WithTop ℝ) st e).gain x) := by
  rw [localRatioStep_of_accept h]
  exact mem_localRatioMemNext_coe_iff y₀ e st.mem _ _

lemma localRatioStep_accepted_of_accept [DecidableEq α] {k : ℕ} {M : Fin k → Matroid α}
    {w : α → ℝ} {α_thr : ℝ} {y : WithTop ℝ} {st : LocalRatioState k α} {e : α}
    (h : LocalRatioAccepts M w α_thr st e) :
    (localRatioStep M w α_thr y st e).accepted = insert e st.accepted := by
  rw [localRatioStep_of_accept h]

lemma localRatioStep_accepted_of_not_accept [DecidableEq α] {k : ℕ} {M : Fin k → Matroid α}
    {w : α → ℝ} {α_thr : ℝ} {y : WithTop ℝ} {st : LocalRatioState k α} {e : α}
    (h : ¬ LocalRatioAccepts M w α_thr st e) :
    (localRatioStep M w α_thr y st e).accepted = st.accepted := by
  rw [localRatioStep_of_not_accept h]

lemma localRatioStep_mem_of_not_accept [DecidableEq α] {k : ℕ} {M : Fin k → Matroid α}
    {w : α → ℝ} {α_thr : ℝ} {y : WithTop ℝ} {st : LocalRatioState k α} {e : α}
    (h : ¬ LocalRatioAccepts M w α_thr st e) :
    (localRatioStep M w α_thr y st e).mem = st.mem := by
  rw [localRatioStep_of_not_accept h]

lemma localRatioStep_protectedSet_of_accept [DecidableEq α] {k : ℕ} {M : Fin k → Matroid α}
    {w : α → ℝ} {α_thr : ℝ} {y : WithTop ℝ} {st : LocalRatioState k α} {e : α}
    (h : LocalRatioAccepts M w α_thr st e) (i : Fin k) :
    (localRatioStep M w α_thr y st e).protectedSet i =
      updateThresholdBasis (M i) (st.protectedSet i) (st.wMat i) e := by
  rw [localRatioStep_of_accept h]

lemma localRatioStep_protectedSet_of_not_accept [DecidableEq α] {k : ℕ} {M : Fin k → Matroid α}
    {w : α → ℝ} {α_thr : ℝ} {y : WithTop ℝ} {st : LocalRatioState k α} {e : α}
    (h : ¬ LocalRatioAccepts M w α_thr st e) (i : Fin k) :
    (localRatioStep M w α_thr y st e).protectedSet i = st.protectedSet i := by
  rw [localRatioStep_of_not_accept h]

lemma localRatioStep_wMat_self_of_accept [DecidableEq α] {k : ℕ} {M : Fin k → Matroid α}
    {w : α → ℝ} {α_thr : ℝ} {y : WithTop ℝ} {st : LocalRatioState k α} {e : α}
    (h : LocalRatioAccepts M w α_thr st e) (i : Fin k) :
    (localRatioStep M w α_thr y st e).wMat i e =
      realThreshold (M i) st.mem (st.wMat i) e +
        (w e - ∑ j, realThreshold (M j) st.mem (st.wMat j) e) := by
  rw [localRatioStep_of_accept h]
  simp

lemma localRatioStep_wMat_self_of_not_accept_of_mem_closure_empty [DecidableEq α] {k : ℕ}
    {M : Fin k → Matroid α} {w : α → ℝ} {α_thr : ℝ} {y : WithTop ℝ} {st : LocalRatioState k α}
    {e : α} (h : ¬ LocalRatioAccepts M w α_thr st e) {i : Fin k} (he : e ∈ (M i).closure ∅) :
    (localRatioStep M w α_thr y st e).wMat i e = 0 := by
  rw [localRatioStep_of_not_accept h]
  simp [he]

lemma localRatioStep_wMat_self_of_not_accept_of_notMem_closure_empty [DecidableEq α] {k : ℕ}
    {M : Fin k → Matroid α} {w : α → ℝ} {α_thr : ℝ} {y : WithTop ℝ} {st : LocalRatioState k α}
    {e : α} (h : ¬ LocalRatioAccepts M w α_thr st e) {i : Fin k} (he : e ∉ (M i).closure ∅) :
    (localRatioStep M w α_thr y st e).wMat i e =
      realThreshold (M i) st.mem (st.wMat i) e := by
  rw [localRatioStep_of_not_accept h]
  simp [he]

lemma localRatioStep_wMat_of_ne [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (st : LocalRatioState k α) {e x : α} (hxe : x ≠ e) (i : Fin k) :
    (localRatioStep M w α_thr y st e).wMat i x = st.wMat i x := by
  by_cases h : LocalRatioAccepts M w α_thr st e
  · rw [localRatioStep_of_accept h]; simp [hxe]
  · rw [localRatioStep_of_not_accept h]; simp [hxe]

lemma localRatioStep_gain_self_of_accept [DecidableEq α] {k : ℕ} {M : Fin k → Matroid α}
    {w : α → ℝ} {α_thr : ℝ} {y : WithTop ℝ} {st : LocalRatioState k α} {e : α}
    (h : LocalRatioAccepts M w α_thr st e) :
    (localRatioStep M w α_thr y st e).gain e =
      w e - ∑ j, realThreshold (M j) st.mem (st.wMat j) e := by
  rw [localRatioStep_of_accept h]
  simp

lemma localRatioStep_gain_of_ne [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (st : LocalRatioState k α) {e x : α} (hxe : x ≠ e) :
    (localRatioStep M w α_thr y st e).gain x = st.gain x := by
  by_cases h : LocalRatioAccepts M w α_thr st e
  · rw [localRatioStep_of_accept h]; simp [hxe]
  · rw [localRatioStep_of_not_accept h]

lemma localRatioStep_gain_of_not_accept [DecidableEq α] {k : ℕ} {M : Fin k → Matroid α}
    {w : α → ℝ} {α_thr : ℝ} {y : WithTop ℝ} {st : LocalRatioState k α} {e : α}
    (h : ¬ LocalRatioAccepts M w α_thr st e) :
    (localRatioStep M w α_thr y st e).gain = st.gain := by
  rw [localRatioStep_of_not_accept h]

lemma localRatioStep_accepted_subset [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (st : LocalRatioState k α) (e : α) :
    st.accepted ⊆ (localRatioStep M w α_thr y st e).accepted := by
  by_cases h : LocalRatioAccepts M w α_thr st e
  · rw [localRatioStep_accepted_of_accept h]; exact Finset.subset_insert e st.accepted
  · rw [localRatioStep_accepted_of_not_accept h]

lemma localRatioStep_mem_subset_insert [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) (st : LocalRatioState k α) (e : α) :
    (localRatioStep M w α_thr y st e).mem ⊆ insert e st.mem := by
  by_cases h : LocalRatioAccepts M w α_thr st e
  · rw [localRatioStep_of_accept h]; exact localRatioMemNext_subset_insert y e st.mem _ _
  · rw [localRatioStep_mem_of_not_accept h]; exact Finset.subset_insert e st.mem

end StreamDef

/-! ### 2. Loop-Safe Streaming Invariant (`LocalRatioInvariant`) -/

section Invariant

variable {α : Type*}

/-- Core inductive invariant satisfied throughout
`Papers.arxiv_2102_04348.runLocalRatio M w α_thr y L` whenever `1 ≤ α_thr` and elements arrive
from the common ground set without duplicates. -/
structure LocalRatioInvariant {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ) (α_thr : ℝ)
    (y : WithTop ℝ) (st : LocalRatioState k α) : Prop where
  /-- All accepted elements have been seen. -/
  accepted_subset_seen : st.accepted ⊆ st.seen
  /-- Every retained element in `mem` was accepted. -/
  mem_subset_accepted : st.mem ⊆ st.accepted
  /-- Every seen element lies in the ground set of each matroid. -/
  seen_subset_ground : ∀ i, (st.seen : Set α) ⊆ (M i).E
  /-- `protectedSet i` is a threshold basis of `(mem, wMat i)` in `M i`. -/
  basis_mem : ∀ i, IsThresholdBasis (M i) st.mem (st.wMat i) (st.protectedSet i)
  /-- `protectedSet i` is also a threshold basis of `(accepted, wMat i)` in `M i`. -/
  basis_accepted : ∀ i, IsThresholdBasis (M i) st.accepted (st.wMat i) (st.protectedSet i)
  /-- Every accepted element has strictly positive gain. -/
  gain_pos : ∀ x ∈ st.accepted, 0 < st.gain x
  /-- Non-accepted elements have zero gain. -/
  gain_eq_zero : ∀ x, x ∉ st.accepted → st.gain x = 0
  /-- Extended weights `wMat i` are everywhere nonnegative. -/
  wMat_nonneg : ∀ i x, 0 ≤ st.wMat i x
  /-- Unseen elements have zero `wMat i`. -/
  wMat_eq_zero : ∀ i x, x ∉ st.seen → st.wMat i x = 0
  /-- On accepted elements, `∑ i, wMat i x = w x + (k - 1) * gain x`. -/
  sum_wMat_accepted : ∀ x ∈ st.accepted, ∑ i, st.wMat i x = w x + ((k : ℝ) - 1) * st.gain x
  /-- Sharp local-ratio bound `(α_thr - 1) * wMat i x < α_thr * gain x` on accepted elements. -/
  mul_wMat_lt_gain : ∀ x ∈ st.accepted, ∀ i, (α_thr - 1) * st.wMat i x < α_thr * st.gain x
  /-- Accepted elements always satisfy `(wMat i x : WithTop ℝ) ≤ thresholdWeight M_i mem`. -/
  accepted_le_thresholdWeight : ∀ x ∈ st.accepted, ∀ i,
    (st.wMat i x : WithTop ℝ) ≤ thresholdWeight (M i) st.mem (st.wMat i) x
  /-- On every rejected seen element, non-loop coordinates satisfy `(wMat i x : WithTop ℝ) ≤
  thresholdWeight M_i mem`, and either some matroid makes `x` a loop or `w x ≤ α_thr * ∑ w_i`. -/
  rejected_spec : ∀ x ∈ st.seen, x ∉ st.accepted →
    (∀ i, x ∉ (M i).closure ∅ →
      (st.wMat i x : WithTop ℝ) ≤ thresholdWeight (M i) st.mem (st.wMat i) x) ∧
    ((∃ i, x ∈ (M i).closure ∅) ∨ w x ≤ α_thr * ∑ i, st.wMat i x)
  /-- When `y = (y₀ : ℝ)`, every retained element outside `⋃ i, protectedSet i` has gain within a
  factor `y₀` of every retained element's gain. -/
  mem_deletion_bound : ∀ y₀ : ℝ, y = (y₀ : WithTop ℝ) → ∀ x ∈ st.mem,
    (∃ i, x ∈ st.protectedSet i) ∨ ∀ z ∈ st.mem, st.gain z ≤ y₀ * st.gain x

/-- For any state satisfying `LocalRatioInvariant`, `thresholdWeight` on `mem` equals
`thresholdWeight` on `accepted`. -/
lemma LocalRatioInvariant.thresholdWeight_mem_eq_accepted {k : ℕ} {M : Fin k → Matroid α}
    {w : α → ℝ} {α_thr : ℝ} {y : WithTop ℝ} {st : LocalRatioState k α}
    (hinv : LocalRatioInvariant M w α_thr y st) (i : Fin k) (x : α) :
    thresholdWeight (M i) st.mem (st.wMat i) x =
      thresholdWeight (M i) st.accepted (st.wMat i) x :=
  (hinv.basis_mem i).thresholdWeight_eq x |>.trans
    ((hinv.basis_accepted i).thresholdWeight_eq x).symm

/-- Real version of `thresholdWeight_mem_eq_accepted`. -/
lemma LocalRatioInvariant.realThreshold_mem_eq_accepted {k : ℕ} {M : Fin k → Matroid α}
    {w : α → ℝ} {α_thr : ℝ} {y : WithTop ℝ} {st : LocalRatioState k α}
    (hinv : LocalRatioInvariant M w α_thr y st) {i : Fin k} {x : α} (hx : x ∉ (M i).closure ∅) :
    realThreshold (M i) st.mem (st.wMat i) x =
      realThreshold (M i) st.accepted (st.wMat i) x := by
  have htw := hinv.thresholdWeight_mem_eq_accepted i x
  rwa [thresholdWeight_of_notMem_closure_empty _ _ hx,
    thresholdWeight_of_notMem_closure_empty _ _ hx, WithTop.coe_inj] at htw

/-- On `LocalRatioInvariant` with `k ≠ 0`, `w x ≤ α_thr * ∑ i, st.wMat i x` whenever
`x ∈ st.seen` and `∀ i, x ∉ (M i).closure ∅` (combining accepted and rejected cases). -/
lemma LocalRatioInvariant.w_le_alpha_mul_sum_wMat {k : ℕ} [NeZero k] {M : Fin k → Matroid α}
    {w : α → ℝ} {α_thr : ℝ} {y : WithTop ℝ} {st : LocalRatioState k α}
    (hinv : LocalRatioInvariant M w α_thr y st) (hα : 1 ≤ α_thr)
    {x : α} (hx_seen : x ∈ st.seen) (hx_nl : ∀ i, x ∉ (M i).closure ∅) :
    w x ≤ α_thr * ∑ i, st.wMat i x := by
  by_cases hx_acc : x ∈ st.accepted
  · have hsum := hinv.sum_wMat_accepted x hx_acc
    have hg : 0 < st.gain x := hinv.gain_pos x hx_acc
    have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos k)
      linarith
    have hw_sum : w x ≤ ∑ i, st.wMat i x := by nlinarith
    have hnn : 0 ≤ ∑ i, st.wMat i x := Finset.sum_nonneg fun i _ ↦ hinv.wMat_nonneg i x
    exact hw_sum.trans (le_mul_of_one_le_left hnn hα)
  · rcases (hinv.rejected_spec x hx_seen hx_acc).2 with ⟨i, hi⟩ | hle
    · exact False.elim (hx_nl i hi)
    · exact hle

/-- On `LocalRatioInvariant`, every seen element `x` that is not a loop in `M i` satisfies
`(st.wMat i x : WithTop ℝ) ≤ thresholdWeight (M i) st.mem (st.wMat i) x`. -/
lemma LocalRatioInvariant.wMat_le_thresholdWeight {k : ℕ} {M : Fin k → Matroid α}
    {w : α → ℝ} {α_thr : ℝ} {y : WithTop ℝ} {st : LocalRatioState k α}
    (hinv : LocalRatioInvariant M w α_thr y st)
    (i : Fin k) {x : α} (hx_seen : x ∈ st.seen) (hx_nl : x ∉ (M i).closure ∅) :
    (st.wMat i x : WithTop ℝ) ≤ thresholdWeight (M i) st.mem (st.wMat i) x := by
  by_cases hx_acc : x ∈ st.accepted
  · exact hinv.accepted_le_thresholdWeight x hx_acc i
  · exact (hinv.rejected_spec x hx_seen hx_acc).1 i hx_nl

/-- Under `LocalRatioInvariant`, `st.protectedSet i` (`T_i`) is a maximum-`w_i`-weight independent
set of `M i` on `st.mem` (`S`), witnessing the maintained invariant of Algorithm `\ref{ssmlr}`. -/
theorem LocalRatioInvariant.protectedSet_isMaxWeightIndep {k : ℕ} {M : Fin k → Matroid α}
    {w : α → ℝ} {α_thr : ℝ} {y : WithTop ℝ} {st : LocalRatioState k α}
    (hinv : LocalRatioInvariant M w α_thr y st) (i : Fin k) {I : Finset α}
    (hI_sub : I ⊆ st.mem) (hI_ind : (M i).Indep (I : Set α)) :
    ∑ x ∈ I, st.wMat i x ≤ ∑ x ∈ st.protectedSet i, st.wMat i x :=
  (hinv.basis_mem i).sum_le_sum_of_subset_indep (fun _ _ ↦ hinv.wMat_nonneg i _) hI_sub hI_ind

/-- Initial empty state satisfies `LocalRatioInvariant`. -/
lemma LocalRatioInvariant.empty (k : ℕ) (M : Fin k → Matroid α) (w : α → ℝ)
    (α_thr : ℝ) (y : WithTop ℝ) :
    LocalRatioInvariant M w α_thr y (LocalRatioState.empty k α) where
  accepted_subset_seen := Finset.Subset.refl _
  mem_subset_accepted := Finset.Subset.refl _
  seen_subset_ground _ _ hx := False.elim (Finset.notMem_empty _ hx)
  basis_mem i := isThresholdBasis_empty (M i) _
  basis_accepted i := isThresholdBasis_empty (M i) _
  gain_pos _ hx := False.elim (Finset.notMem_empty _ hx)
  gain_eq_zero _ _ := rfl
  wMat_nonneg _ _ := le_rfl
  wMat_eq_zero _ _ _ := rfl
  sum_wMat_accepted _ hx := False.elim (Finset.notMem_empty _ hx)
  mul_wMat_lt_gain _ hx := False.elim (Finset.notMem_empty _ hx)
  accepted_le_thresholdWeight _ hx := False.elim (Finset.notMem_empty _ hx)
  rejected_spec _ hx := False.elim (Finset.notMem_empty _ hx)
  mem_deletion_bound _ _ _ hx := False.elim (Finset.notMem_empty _ hx)

private lemma thresholdWeight_step_mono [DecidableEq α] {k : ℕ} {M : Fin k → Matroid α}
    {w : α → ℝ} {α_thr : ℝ} {y : WithTop ℝ} {st : LocalRatioState k α} {e : α}
    (hinv : LocalRatioInvariant M w α_thr y st)
    (hbasis_acc' : ∀ i, IsThresholdBasis (M i)
      (localRatioStep M w α_thr y st e).accepted
      ((localRatioStep M w α_thr y st e).wMat i)
      ((localRatioStep M w α_thr y st e).protectedSet i))
    (hbasis_mem' : ∀ i, IsThresholdBasis (M i)
      (localRatioStep M w α_thr y st e).mem
      ((localRatioStep M w α_thr y st e).wMat i)
      ((localRatioStep M w α_thr y st e).protectedSet i))
    (he_seen : e ∉ st.seen) (i : Fin k) (x : α) :
    thresholdWeight (M i) st.mem (st.wMat i) x ≤
      thresholdWeight (M i)
        (localRatioStep M w α_thr y st e).mem
        ((localRatioStep M w α_thr y st e).wMat i) x := by
  have he_acc : e ∉ st.accepted := fun h ↦ he_seen (hinv.accepted_subset_seen h)
  calc
    thresholdWeight (M i) st.mem (st.wMat i) x
      = thresholdWeight (M i) st.accepted (st.wMat i) x :=
          hinv.thresholdWeight_mem_eq_accepted i x
    _ ≤ thresholdWeight (M i) (localRatioStep M w α_thr y st e).accepted
          ((localRatioStep M w α_thr y st e).wMat i) x := by
          refine thresholdWeight_mono_congr (localRatioStep_accepted_subset M w α_thr y st e)
            (fun f hf ↦ ?_) x
          exact (localRatioStep_wMat_of_ne M w α_thr y st
            (by rintro rfl; exact he_acc hf) i).symm
    _ = thresholdWeight (M i) (localRatioStep M w α_thr y st e).mem
          ((localRatioStep M w α_thr y st e).wMat i) x :=
          ((hbasis_acc' i).thresholdWeight_eq x).trans ((hbasis_mem' i).thresholdWeight_eq x).symm

private lemma localRatioInvariant_step_of_accept [DecidableEq α] {k : ℕ} {M : Fin k → Matroid α}
    {w : α → ℝ} {α_thr : ℝ} {y : WithTop ℝ} {st : LocalRatioState k α}
    (hinv : LocalRatioInvariant M w α_thr y st) (hα : 1 ≤ α_thr)
    {e : α} (he_seen : e ∉ st.seen) (heE : ∀ i, e ∈ (M i).E)
    (hacc : LocalRatioAccepts M w α_thr st e) :
    LocalRatioInvariant M w α_thr y (localRatioStep M w α_thr y st e) := by
  have he_acc : e ∉ st.accepted := fun h ↦ he_seen (hinv.accepted_subset_seen h)
  rcases localRatioAccepts_iff.mp hacc with ⟨he_nl, hlt⟩
  set thr : Fin k → ℝ := fun i ↦ realThreshold (M i) st.mem (st.wMat i) e
  set g_e : ℝ := w e - ∑ i, thr i
  have hthr_nn : ∀ i, 0 ≤ thr i := fun i ↦ realThreshold_nonneg (M i) st.mem (st.wMat i) e
  have hsum_nn : 0 ≤ ∑ i, thr i := Finset.sum_nonneg fun i _ ↦ hthr_nn i
  have hge_pos : 0 < g_e := by
    have : ∑ i, thr i ≤ α_thr * ∑ i, thr i := le_mul_of_one_le_left hsum_nn hα
    linarith
  have hmul_thr : ∀ i, (α_thr - 1) * thr i < g_e := fun i ↦ by
    have hi_le : thr i ≤ ∑ j, thr j :=
      Finset.single_le_sum (fun j _ ↦ hthr_nn j) (Finset.mem_univ i)
    have h1 : (α_thr - 1) * thr i ≤ (α_thr - 1) * ∑ j, thr j :=
      mul_le_mul_of_nonneg_left hi_le (sub_nonneg.mpr hα)
    linarith
  have hacc_eq : (localRatioStep M w α_thr y st e).accepted = insert e st.accepted :=
    localRatioStep_accepted_of_accept hacc
  have hseen_eq : (localRatioStep M w α_thr y st e).seen = insert e st.seen :=
    localRatioStep_seen M w α_thr y st e
  have hmem_sub : (localRatioStep M w α_thr y st e).mem ⊆ insert e st.accepted :=
    (localRatioStep_mem_subset_insert M w α_thr y st e).trans
      (Finset.insert_subset_insert e hinv.mem_subset_accepted)
  have hprot_sub_mem : ∀ i,
      (localRatioStep M w α_thr y st e).protectedSet i ⊆
        (localRatioStep M w α_thr y st e).mem := by
    intro i
    rw [localRatioStep_of_accept hacc]
    exact prot_subset_localRatioMemNext y e st.mem
      (fun j ↦ (updateThresholdBasis_subset_insert (M j) (st.protectedSet j) (st.wMat j) e).trans
        (Finset.insert_subset_insert e (hinv.basis_mem j).subset)) _ i
  have hbasis_acc' : ∀ i, IsThresholdBasis (M i)
      (localRatioStep M w α_thr y st e).accepted
      ((localRatioStep M w α_thr y st e).wMat i)
      ((localRatioStep M w α_thr y st e).protectedSet i) := by
    intro i
    rw [hacc_eq, localRatioStep_protectedSet_of_accept hacc i]
    refine (hinv.basis_accepted i).update_insert (fun f _ ↦ hinv.wMat_nonneg i f) (heE i)
      (he_nl i) he_acc
      (fun f hf ↦ localRatioStep_wMat_of_ne M w α_thr y st (by rintro rfl; exact he_acc hf) i) ?_
    rw [localRatioStep_wMat_self_of_accept hacc i, ← hinv.realThreshold_mem_eq_accepted (he_nl i)]
    linarith
  have hbasis_mem' : ∀ i, IsThresholdBasis (M i)
      (localRatioStep M w α_thr y st e).mem
      ((localRatioStep M w α_thr y st e).wMat i)
      ((localRatioStep M w α_thr y st e).protectedSet i) := fun i ↦
    (hbasis_acc' i).of_subset (hprot_sub_mem i) (hacc_eq ▸ hmem_sub)
  have hmono := fun i x ↦ thresholdWeight_step_mono hinv hbasis_acc' hbasis_mem' he_seen i x
  refine ⟨?_, ?_, ?_, hbasis_mem', hbasis_acc', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hacc_eq, hseen_eq]; exact Finset.insert_subset_insert e hinv.accepted_subset_seen
  · rw [hacc_eq]; exact hmem_sub
  · intro i x hx
    rw [hseen_eq, Finset.mem_coe, Finset.mem_insert] at hx
    exact hx.elim (fun hxe ↦ hxe ▸ heE i) fun hxs ↦ hinv.seen_subset_ground i hxs
  · intro x hx
    rw [hacc_eq, Finset.mem_insert] at hx
    rcases hx with rfl | hxa
    · rw [localRatioStep_gain_self_of_accept hacc]; exact hge_pos
    · have hne : x ≠ e := by rintro rfl; exact he_acc hxa
      rw [localRatioStep_gain_of_ne M w α_thr y st hne]; exact hinv.gain_pos x hxa
  · intro x hx
    rw [hacc_eq, Finset.mem_insert, not_or] at hx
    rw [localRatioStep_gain_of_ne M w α_thr y st hx.1]; exact hinv.gain_eq_zero x hx.2
  · intro i x
    by_cases hxe : x = e
    · subst hxe; rw [localRatioStep_wMat_self_of_accept hacc i]
      exact add_nonneg (hthr_nn i) hge_pos.le
    · rw [localRatioStep_wMat_of_ne M w α_thr y st hxe i]; exact hinv.wMat_nonneg i x
  · intro i x hx
    rw [hseen_eq, Finset.mem_insert, not_or] at hx
    rw [localRatioStep_wMat_of_ne M w α_thr y st hx.1 i]; exact hinv.wMat_eq_zero i x hx.2
  · intro x hx
    rw [hacc_eq, Finset.mem_insert] at hx
    rcases hx with rfl | hxa
    · rw [localRatioStep_gain_self_of_accept hacc]
      simp_rw [localRatioStep_wMat_self_of_accept hacc]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      change (∑ i, thr i) + (k : ℝ) * g_e = w x + ((k : ℝ) - 1) * g_e
      simp only [g_e]; ring
    · have hne : x ≠ e := by rintro rfl; exact he_acc hxa
      simp_rw [localRatioStep_wMat_of_ne M w α_thr y st hne]
      rw [localRatioStep_gain_of_ne M w α_thr y st hne]
      exact hinv.sum_wMat_accepted x hxa
  · intro x hx i
    rw [hacc_eq, Finset.mem_insert] at hx
    rcases hx with rfl | hxa
    · rw [localRatioStep_wMat_self_of_accept hacc i, localRatioStep_gain_self_of_accept hacc]
      change (α_thr - 1) * (thr i + g_e) < α_thr * g_e
      linarith [hmul_thr i]
    · have hne : x ≠ e := by rintro rfl; exact he_acc hxa
      rw [localRatioStep_wMat_of_ne M w α_thr y st hne i,
        localRatioStep_gain_of_ne M w α_thr y st hne]
      exact hinv.mul_wMat_lt_gain x hxa i
  · intro x hx i
    rw [hacc_eq, Finset.mem_insert] at hx
    rcases hx with rfl | hxa
    · rw [coe_le_thresholdWeight_iff (he_nl i)]
      have hx_mem : x ∈ (localRatioStep M w α_thr y st x).mem :=
        hprot_sub_mem i ((localRatioStep_protectedSet_of_accept hacc i).symm ▸
          mem_updateThresholdBasis_self _ _ _ _)
      refine Or.inr ((M i).mem_closure_of_mem' ?_ (heE i))
      simp only [Finset.mem_coe, Finset.mem_filter]
      exact ⟨hx_mem, le_rfl⟩
    · have hne : x ≠ e := by rintro rfl; exact he_acc hxa
      rw [localRatioStep_wMat_of_ne M w α_thr y st hne i]
      exact (hinv.accepted_le_thresholdWeight x hxa i).trans (hmono i x)
  · intro x hxs hxa
    rw [hseen_eq, Finset.mem_insert] at hxs
    rw [hacc_eq, Finset.mem_insert, not_or] at hxa
    have hxs' : x ∈ st.seen := hxs.resolve_left hxa.1
    have hrej := hinv.rejected_spec x hxs' hxa.2
    refine ⟨fun i hi ↦ ?_, hrej.2.imp_right fun hle ↦ ?_⟩
    · rw [localRatioStep_wMat_of_ne M w α_thr y st hxa.1 i]
      exact (hrej.1 i hi).trans (hmono i x)
    · simp_rw [localRatioStep_wMat_of_ne M w α_thr y st hxa.1]; exact hle
  · intro y₀ hy x hx
    subst hy
    rw [localRatioStep_mem_coe_iff_of_accept hacc] at hx
    refine hx.2.imp_right fun hall z hz ↦ ?_
    rw [localRatioStep_mem_coe_iff_of_accept hacc] at hz
    exact hall z hz.1

private lemma localRatioInvariant_step_of_not_accept [DecidableEq α] {k : ℕ}
    {M : Fin k → Matroid α} {w : α → ℝ} {α_thr : ℝ} {y : WithTop ℝ} {st : LocalRatioState k α}
    (hinv : LocalRatioInvariant M w α_thr y st)
    {e : α} (he_seen : e ∉ st.seen) (heE : ∀ i, e ∈ (M i).E)
    (hnot : ¬ LocalRatioAccepts M w α_thr st e) :
    LocalRatioInvariant M w α_thr y (localRatioStep M w α_thr y st e) := by
  have he_acc : e ∉ st.accepted := fun h ↦ he_seen (hinv.accepted_subset_seen h)
  have he_mem : e ∉ st.mem := fun h ↦ he_acc (hinv.mem_subset_accepted h)
  have hacc_eq : (localRatioStep M w α_thr y st e).accepted = st.accepted :=
    localRatioStep_accepted_of_not_accept hnot
  have hmem_eq : (localRatioStep M w α_thr y st e).mem = st.mem :=
    localRatioStep_mem_of_not_accept hnot
  have hseen_eq : (localRatioStep M w α_thr y st e).seen = insert e st.seen :=
    localRatioStep_seen M w α_thr y st e
  have hprot_eq : ∀ i, (localRatioStep M w α_thr y st e).protectedSet i = st.protectedSet i :=
    localRatioStep_protectedSet_of_not_accept hnot
  have hgain_eq : (localRatioStep M w α_thr y st e).gain = st.gain :=
    localRatioStep_gain_of_not_accept hnot
  have hw_eq_mem : ∀ i, ∀ f ∈ st.mem,
      st.wMat i f = (localRatioStep M w α_thr y st e).wMat i f := fun i f hf ↦
    (localRatioStep_wMat_of_ne M w α_thr y st (by rintro rfl; exact he_mem hf) i).symm
  have hw_eq_acc : ∀ i, ∀ f ∈ st.accepted,
      st.wMat i f = (localRatioStep M w α_thr y st e).wMat i f := fun i f hf ↦
    (localRatioStep_wMat_of_ne M w α_thr y st (by rintro rfl; exact he_acc hf) i).symm
  have hbasis_mem' : ∀ i, IsThresholdBasis (M i)
      (localRatioStep M w α_thr y st e).mem
      ((localRatioStep M w α_thr y st e).wMat i)
      ((localRatioStep M w α_thr y st e).protectedSet i) := fun i ↦ by
    rw [hmem_eq, hprot_eq i]
    exact (hinv.basis_mem i).congr_weights (hw_eq_mem i)
  have hbasis_acc' : ∀ i, IsThresholdBasis (M i)
      (localRatioStep M w α_thr y st e).accepted
      ((localRatioStep M w α_thr y st e).wMat i)
      ((localRatioStep M w α_thr y st e).protectedSet i) := fun i ↦ by
    rw [hacc_eq, hprot_eq i]
    exact (hinv.basis_accepted i).congr_weights (hw_eq_acc i)
  have htw_eq : ∀ i x,
      thresholdWeight (M i) st.mem (st.wMat i) x =
        thresholdWeight (M i) (localRatioStep M w α_thr y st e).mem
          ((localRatioStep M w α_thr y st e).wMat i) x := by
    intro i x
    rw [hmem_eq]
    exact thresholdWeight_congr (hw_eq_mem i) x
  refine ⟨?_, ?_, ?_, hbasis_mem', hbasis_acc', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hacc_eq, hseen_eq]; exact hinv.accepted_subset_seen.trans (Finset.subset_insert e st.seen)
  · rw [hacc_eq, hmem_eq]; exact hinv.mem_subset_accepted
  · intro i x hx
    rw [hseen_eq, Finset.mem_coe, Finset.mem_insert] at hx
    exact hx.elim (fun hxe ↦ hxe ▸ heE i) fun hxs ↦ hinv.seen_subset_ground i hxs
  · intro x hx; rw [hacc_eq] at hx; rw [hgain_eq]; exact hinv.gain_pos x hx
  · intro x hx; rw [hacc_eq] at hx; rw [hgain_eq]; exact hinv.gain_eq_zero x hx
  · intro i x
    by_cases hxe : x = e
    · subst hxe
      by_cases hloop : x ∈ (M i).closure ∅
      · rw [localRatioStep_wMat_self_of_not_accept_of_mem_closure_empty hnot hloop]
      · rw [localRatioStep_wMat_self_of_not_accept_of_notMem_closure_empty hnot hloop]
        exact realThreshold_nonneg _ _ _ _
    · rw [localRatioStep_wMat_of_ne M w α_thr y st hxe i]; exact hinv.wMat_nonneg i x
  · intro i x hx
    rw [hseen_eq, Finset.mem_insert, not_or] at hx
    rw [localRatioStep_wMat_of_ne M w α_thr y st hx.1 i]; exact hinv.wMat_eq_zero i x hx.2
  · intro x hx
    rw [hacc_eq] at hx
    have hne : x ≠ e := by rintro rfl; exact he_acc hx
    simp_rw [localRatioStep_wMat_of_ne M w α_thr y st hne]
    rw [hgain_eq]; exact hinv.sum_wMat_accepted x hx
  · intro x hx i
    rw [hacc_eq] at hx
    have hne : x ≠ e := by rintro rfl; exact he_acc hx
    rw [localRatioStep_wMat_of_ne M w α_thr y st hne i, hgain_eq]
    exact hinv.mul_wMat_lt_gain x hx i
  · intro x hx i
    rw [hacc_eq] at hx
    have hne : x ≠ e := by rintro rfl; exact he_acc hx
    rw [localRatioStep_wMat_of_ne M w α_thr y st hne i, ← htw_eq i x]
    exact hinv.accepted_le_thresholdWeight x hx i
  · intro x hxs hxa
    rw [hseen_eq, Finset.mem_insert] at hxs
    rw [hacc_eq] at hxa
    rcases hxs with rfl | hxs'
    · refine ⟨fun i hi ↦ ?_, ?_⟩
      · rw [localRatioStep_wMat_self_of_not_accept_of_notMem_closure_empty hnot hi,
          ← htw_eq i x, thresholdWeight_of_notMem_closure_empty _ _ hi]
      · by_cases hloop : ∃ i, x ∈ (M i).closure ∅
        · exact Or.inl hloop
        · push Not at hloop
          have hnot' := hnot
          rw [localRatioAccepts_iff, not_and, not_lt] at hnot'
          refine Or.inr ?_
          simp_rw [localRatioStep_wMat_self_of_not_accept_of_notMem_closure_empty hnot (hloop _)]
          exact hnot' hloop
    · have hne : x ≠ e := by rintro rfl; exact he_seen hxs'
      have hrej := hinv.rejected_spec x hxs' hxa
      refine ⟨fun i hi ↦ ?_, hrej.2.imp_right fun hle ↦ ?_⟩
      · rw [localRatioStep_wMat_of_ne M w α_thr y st hne i, ← htw_eq i x]
        exact hrej.1 i hi
      · simp_rw [localRatioStep_wMat_of_ne M w α_thr y st hne]; exact hle
  · intro y₀ hy x hx
    rw [hmem_eq] at hx ⊢
    simp_rw [hprot_eq, hgain_eq]
    exact hinv.mem_deletion_bound y₀ hy x hx

/-- Single-step preservation of `LocalRatioInvariant` for any `1 ≤ α_thr` and `y : WithTop ℝ`. -/
theorem LocalRatioInvariant.step [DecidableEq α] {k : ℕ} {M : Fin k → Matroid α}
    {w : α → ℝ} {α_thr : ℝ} {y : WithTop ℝ} {st : LocalRatioState k α}
    (hinv : LocalRatioInvariant M w α_thr y st) (hα : 1 ≤ α_thr)
    {e : α} (he_seen : e ∉ st.seen) (heE : ∀ i, e ∈ (M i).E) :
    LocalRatioInvariant M w α_thr y (localRatioStep M w α_thr y st e) := by
  by_cases hacc : LocalRatioAccepts M w α_thr st e
  · exact localRatioInvariant_step_of_accept hinv hα he_seen heE hacc
  · exact localRatioInvariant_step_of_not_accept hinv he_seen heE hacc

/-- Stream execution preserves `LocalRatioInvariant` whenever `L` is duplicate-free on the
common ground set and `1 ≤ α_thr`. -/
theorem runLocalRatioFrom_invariant [DecidableEq α] {k : ℕ} {M : Fin k → Matroid α}
    {w : α → ℝ} {α_thr : ℝ} {y : WithTop ℝ} {st : LocalRatioState k α}
    (hinv : LocalRatioInvariant M w α_thr y st) (hα : 1 ≤ α_thr)
    {L : List α} (hNodup : L.Nodup) (hdisj : ∀ e ∈ L, e ∉ st.seen)
    (hLE : ∀ i, ∀ e ∈ L, e ∈ (M i).E) :
    LocalRatioInvariant M w α_thr y (runLocalRatioFrom M w α_thr y st L) := by
  induction L generalizing st with
  | nil => exact hinv
  | cons e L ih =>
    rw [List.nodup_cons] at hNodup
    rw [runLocalRatioFrom_cons]
    refine ih (hinv.step hα (hdisj e (by simp)) (fun i ↦ hLE i e (by simp)))
      hNodup.2 (fun x hx ↦ ?_) (fun i x hx ↦ hLE i x (by simp [hx]))
    rw [localRatioStep_seen, Finset.mem_insert, not_or]
    exact ⟨fun hxe ↦ hNodup.1 (hxe ▸ hx), hdisj x (by simp [hx])⟩

/-- `Papers.arxiv_2102_04348.runLocalRatio` satisfies `LocalRatioInvariant` whenever `L.Nodup`,
`(L : Set α)` lies in every `(M i).E`, and `1 ≤ α_thr`. -/
theorem runLocalRatio_invariant [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ i, ∀ e ∈ L, e ∈ (M i).E) :
    LocalRatioInvariant M w α_thr y (runLocalRatio M w α_thr y L) :=
  runLocalRatioFrom_invariant (LocalRatioInvariant.empty k M w α_thr y) hα hNodup
    (fun _ _ ↦ Finset.notMem_empty _) hLE

end Invariant

/-! ### 3. Deletion-Free (`y = ⊤`) Equivalence and Weight Perturbations -/

section Perturbations

variable {α : Type*}

private lemma runLocalRatio_snoc_context [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α)
    (w : α → ℝ) {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ) {L : List α} {e : α}
    (hNodup : (L ++ [e]).Nodup) (hLE : ∀ i, ∀ x ∈ L ++ [e], x ∈ (M i).E) :
    L.Nodup ∧ (∀ j, ∀ x ∈ L, x ∈ (M j).E) ∧ e ∉ L ∧
      e ∉ (runLocalRatio M w α_thr y L).seen ∧
      e ∉ (runLocalRatio M w α_thr y L).accepted ∧
      LocalRatioInvariant M w α_thr y (runLocalRatio M w α_thr y L) := by
  obtain ⟨hL_nodup, _, hdisj⟩ := List.nodup_append.mp hNodup
  have heL : e ∉ L := fun he ↦ hdisj e he e (by simp) rfl
  have hLE_L : ∀ j, ∀ x ∈ L, x ∈ (M j).E := fun j x hx ↦ hLE j x (by simp [hx])
  have hinv := runLocalRatio_invariant M w hα y hL_nodup hLE_L
  have he_seen : e ∉ (runLocalRatio M w α_thr y L).seen := by
    rw [runLocalRatio_seen, List.mem_toFinset]
    exact heL
  have he_acc : e ∉ (runLocalRatio M w α_thr y L).accepted :=
    fun h ↦ he_seen (hinv.accepted_subset_seen h)
  exact ⟨hL_nodup, hLE_L, heL, he_seen, he_acc, hinv⟩

/-- Running `runLocalRatio` with deletion threshold `y : WithTop ℝ` vs `⊤` yields identical
`seen`, `accepted`, `protectedSet`, `wMat`, and `gain` (`mem = accepted` at `y = ⊤`). -/
theorem runLocalRatio_eq_y_top [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ i, ∀ e ∈ L, e ∈ (M i).E) :
    let st := runLocalRatio M w α_thr y L
    let st_top := runLocalRatio M w α_thr ⊤ L
    st.seen = st_top.seen ∧
      st.accepted = st_top.accepted ∧
      st_top.mem = st_top.accepted ∧
      st.protectedSet = st_top.protectedSet ∧
      st.wMat = st_top.wMat ∧
      st.gain = st_top.gain := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L e ih =>
    obtain ⟨hL_nodup, hLE_L, _, _, _, hinv⟩ := runLocalRatio_snoc_context M w hα y hNodup hLE
    obtain ⟨hseen, hacc, hmem_top, hprot, hw, hgain⟩ := ih hL_nodup hLE_L
    set st := runLocalRatio M w α_thr y L
    set st_top := runLocalRatio M w α_thr ⊤ L
    have htw_eq : ∀ i, thresholdWeight (M i) st.mem (st.wMat i) e =
        thresholdWeight (M i) st_top.mem (st_top.wMat i) e := fun i ↦ by
      rw [hinv.thresholdWeight_mem_eq_accepted, hacc, ← hmem_top, hw]
    have hrt_eq : ∀ i, e ∉ (M i).closure ∅ →
        realThreshold (M i) st.mem (st.wMat i) e =
          realThreshold (M i) st_top.mem (st_top.wMat i) e := fun i he_nl ↦ by
      have h := htw_eq i
      rwa [thresholdWeight_of_notMem_closure_empty _ _ he_nl,
        thresholdWeight_of_notMem_closure_empty _ _ he_nl, WithTop.coe_inj] at h
    have haccept_iff : LocalRatioAccepts M w α_thr st e ↔ LocalRatioAccepts M w α_thr st_top e := by
      rw [localRatioAccepts_iff, localRatioAccepts_iff]
      refine and_congr_right fun hnl ↦ ?_
      have hsum : ∑ i, realThreshold (M i) st.mem (st.wMat i) e =
          ∑ i, realThreshold (M i) st_top.mem (st_top.wMat i) e :=
        Finset.sum_congr rfl fun i _ ↦ hrt_eq i (hnl i)
      rw [hsum]
    dsimp only
    rw [runLocalRatio_snoc, runLocalRatio_snoc]
    by_cases hacc_e : LocalRatioAccepts M w α_thr st e
    · have hacc_top : LocalRatioAccepts M w α_thr st_top e := haccept_iff.mp hacc_e
      have hnl : ∀ i, e ∉ (M i).closure ∅ := (localRatioAccepts_iff.mp hacc_e).1
      have hthr_i : ∀ j, realThreshold (M j) st.mem (st.wMat j) e =
          realThreshold (M j) st_top.mem (st_top.wMat j) e := fun j ↦ hrt_eq j (hnl j)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [localRatioStep_seen, localRatioStep_seen, hseen]
      · rw [localRatioStep_accepted_of_accept hacc_e,
          localRatioStep_accepted_of_accept hacc_top, hacc]
      · rw [localRatioStep_mem_top_of_accept hacc_top,
          localRatioStep_accepted_of_accept hacc_top, hmem_top]
      · funext i
        rw [localRatioStep_protectedSet_of_accept hacc_e,
          localRatioStep_protectedSet_of_accept hacc_top, hprot, hw]
      · funext i x
        by_cases hxe : x = e
        · subst hxe
          rw [localRatioStep_wMat_self_of_accept hacc_e,
            localRatioStep_wMat_self_of_accept hacc_top]
          simp_rw [hthr_i]
        · rw [localRatioStep_wMat_of_ne _ _ _ _ _ hxe,
            localRatioStep_wMat_of_ne _ _ _ _ _ hxe, hw]
      · funext x
        by_cases hxe : x = e
        · subst hxe
          rw [localRatioStep_gain_self_of_accept hacc_e,
            localRatioStep_gain_self_of_accept hacc_top]
          simp_rw [hthr_i]
        · rw [localRatioStep_gain_of_ne _ _ _ _ _ hxe,
            localRatioStep_gain_of_ne _ _ _ _ _ hxe, hgain]
    · have hacc_top : ¬ LocalRatioAccepts M w α_thr st_top e := mt haccept_iff.mpr hacc_e
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [localRatioStep_seen, localRatioStep_seen, hseen]
      · rw [localRatioStep_accepted_of_not_accept hacc_e,
          localRatioStep_accepted_of_not_accept hacc_top, hacc]
      · rw [localRatioStep_mem_of_not_accept hacc_top,
          localRatioStep_accepted_of_not_accept hacc_top, hmem_top]
      · funext i
        rw [localRatioStep_protectedSet_of_not_accept hacc_e,
          localRatioStep_protectedSet_of_not_accept hacc_top, congrFun hprot i]
      · funext i x
        by_cases hxe : x = e
        · subst hxe
          by_cases hloop : x ∈ (M i).closure ∅
          · rw [localRatioStep_wMat_self_of_not_accept_of_mem_closure_empty hacc_e hloop,
              localRatioStep_wMat_self_of_not_accept_of_mem_closure_empty hacc_top hloop]
          · rw [localRatioStep_wMat_self_of_not_accept_of_notMem_closure_empty hacc_e hloop,
              localRatioStep_wMat_self_of_not_accept_of_notMem_closure_empty hacc_top hloop,
              hrt_eq i hloop]
        · rw [localRatioStep_wMat_of_ne _ _ _ _ _ hxe,
            localRatioStep_wMat_of_ne _ _ _ _ _ hxe, hw]
      · rw [localRatioStep_gain_of_not_accept hacc_e,
          localRatioStep_gain_of_not_accept hacc_top, hgain]

/-- **Unified weight-perturbation congruence**: if `α' ≤ α_thr`, `w'` matches `w` on
accepted elements of `st := runLocalRatio M w α_thr y L`, and every non-loop rejected stream
element satisfies `w' e ≤ α' * ∑ i, st.wMat i e`, then running `(w', α', y)` reproduces the
entire state `st` identically. -/
theorem runLocalRatio_sim_of_spec [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α)
    {w w' : α → ℝ} {α_thr α' : ℝ} (hα : 1 ≤ α_thr) (hα'_le : α' ≤ α_thr)
    (y : WithTop ℝ) {L : List α} (hNodup : L.Nodup) (hLE : ∀ i, ∀ e ∈ L, e ∈ (M i).E)
    (hw_acc : ∀ e ∈ (runLocalRatio M w α_thr y L).accepted, w' e = w e)
    (hw_rej : ∀ e ∈ L, e ∉ (runLocalRatio M w α_thr y L).accepted →
      (∀ i, e ∉ (M i).closure ∅) →
      w' e ≤ α' * ∑ i, (runLocalRatio M w α_thr y L).wMat i e) :
    runLocalRatio M w' α' y L = runLocalRatio M w α_thr y L := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L e ih =>
    obtain ⟨hL_nodup, hLE_L, heL, _, he_acc, _⟩ :=
      runLocalRatio_snoc_context M w hα y hNodup hLE
    set st₁ := runLocalRatio M w α_thr y L
    set st := runLocalRatio M w α_thr y (L ++ [e])
    have hst_eq : st = localRatioStep M w α_thr y st₁ e := runLocalRatio_snoc M w α_thr y L e
    have hih : runLocalRatio M w' α' y L = st₁ := by
      refine ih hL_nodup hLE_L ?_ ?_
      · intro x hx
        exact hw_acc x (hst_eq ▸ localRatioStep_accepted_subset M w α_thr y st₁ e hx)
      · intro x hxL hx_acc hx_nl
        have hne : x ≠ e := by rintro rfl; exact heL hxL
        have hx_not_acc' : x ∉ st.accepted := by
          rw [hst_eq]
          by_cases hacc : LocalRatioAccepts M w α_thr st₁ e
          · rw [localRatioStep_accepted_of_accept hacc, Finset.mem_insert, not_or]
            exact ⟨hne, hx_acc⟩
          · rwa [localRatioStep_accepted_of_not_accept hacc]
        have hle := hw_rej x (by simp [hxL]) hx_not_acc' hx_nl
        simpa [hst_eq, localRatioStep_wMat_of_ne M w α_thr y st₁ hne] using hle
    rw [runLocalRatio_snoc, hih, hst_eq]
    by_cases hacc : LocalRatioAccepts M w α_thr st₁ e
    · have he_in : e ∈ st.accepted := by
        rw [hst_eq, localRatioStep_accepted_of_accept hacc]; exact Finset.mem_insert_self e _
      have hwe : w' e = w e := hw_acc e he_in
      rcases localRatioAccepts_iff.mp hacc with ⟨he_nl, hlt⟩
      have hsum_nn : 0 ≤ ∑ i, realThreshold (M i) st₁.mem (st₁.wMat i) e :=
        Finset.sum_nonneg fun i _ ↦ realThreshold_nonneg _ _ _ _
      have hacc' : LocalRatioAccepts M w' α' st₁ e := by
        rw [localRatioAccepts_iff]
        refine ⟨he_nl, ?_⟩
        calc
          α' * ∑ i, realThreshold (M i) st₁.mem (st₁.wMat i) e
            ≤ α_thr * ∑ i, realThreshold (M i) st₁.mem (st₁.wMat i) e :=
              mul_le_mul_of_nonneg_right hα'_le hsum_nn
          _ < w e := hlt
          _ = w' e := hwe.symm
      rw [localRatioStep_of_accept hacc', localRatioStep_of_accept hacc, hwe]
    · have he_not : e ∉ st.accepted := by
        rw [hst_eq, localRatioStep_accepted_of_not_accept hacc]; exact he_acc
      have hacc' : ¬ LocalRatioAccepts M w' α' st₁ e := by
        rw [localRatioAccepts_iff, not_and, not_lt]
        intro he_nl
        have hle := hw_rej e (by simp) he_not he_nl
        have hw_eq : ∀ i, st.wMat i e = realThreshold (M i) st₁.mem (st₁.wMat i) e := fun i ↦ by
          rw [hst_eq]
          exact localRatioStep_wMat_self_of_not_accept_of_notMem_closure_empty hacc (he_nl i)
        simpa [hw_eq] using hle
      refine LocalRatioState.ext ?_ ?_ ?_ ?_ ?_ ?_
      · rw [localRatioStep_seen, localRatioStep_seen]
      · rw [localRatioStep_accepted_of_not_accept hacc', localRatioStep_accepted_of_not_accept hacc]
      · rw [localRatioStep_mem_of_not_accept hacc', localRatioStep_mem_of_not_accept hacc]
      · funext i
        rw [localRatioStep_protectedSet_of_not_accept hacc',
          localRatioStep_protectedSet_of_not_accept hacc]
      · funext i x
        by_cases hxe : x = e
        · subst hxe
          by_cases hloop : x ∈ (M i).closure ∅
          · rw [localRatioStep_wMat_self_of_not_accept_of_mem_closure_empty hacc' hloop,
              localRatioStep_wMat_self_of_not_accept_of_mem_closure_empty hacc hloop]
          · rw [localRatioStep_wMat_self_of_not_accept_of_notMem_closure_empty hacc' hloop,
              localRatioStep_wMat_self_of_not_accept_of_notMem_closure_empty hacc hloop]
        · rw [localRatioStep_wMat_of_ne _ _ _ _ _ hxe, localRatioStep_wMat_of_ne _ _ _ _ _ hxe]
      · rw [localRatioStep_gain_of_not_accept hacc', localRatioStep_gain_of_not_accept hacc]

/-- **Rejection-scaling equivalence (`α_thr` → `1`, `y` → `⊤`)**: replacing `w e` by `w e / α_thr`
on rejected elements and setting `(α', y') = (1, ⊤)` yields the exact same `seen`, `accepted`,
`protectedSet`, `wMat`, and `gain` (`mem = accepted`). -/
theorem runLocalRatio_scale_rejected_one [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α)
    (w : α → ℝ) {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ i, ∀ e ∈ L, e ∈ (M i).E) :
    let st := runLocalRatio M w α_thr y L
    let w_scaled : α → ℝ := fun e ↦ if e ∈ st.accepted then w e else w e / α_thr
    let st_one := runLocalRatio M w_scaled 1 ⊤ L
    st_one.seen = st.seen ∧
      st_one.accepted = st.accepted ∧
      st_one.mem = st.accepted ∧
      st_one.protectedSet = st.protectedSet ∧
      st_one.wMat = st.wMat ∧
      st_one.gain = st.gain := by
  dsimp only
  set st := runLocalRatio M w α_thr y L
  set w_scaled : α → ℝ := fun e ↦ if e ∈ st.accepted then w e else w e / α_thr
  have hinv := runLocalRatio_invariant M w hα y hNodup hLE
  have hsim : runLocalRatio M w_scaled 1 y L = st := by
    refine runLocalRatio_sim_of_spec M hα hα y hNodup hLE
      (fun e he ↦ by dsimp only [w_scaled, st]; split_ifs; rfl) (fun e heL he_acc he_nl ↦ ?_)
    have he_seen : e ∈ st.seen := by
      change e ∈ (runLocalRatio M w α_thr y L).seen
      rw [runLocalRatio_seen, List.mem_toFinset]
      exact heL
    change (if e ∈ (runLocalRatio M w α_thr y L).accepted then w e else w e / α_thr) ≤
      1 * ∑ i, (runLocalRatio M w α_thr y L).wMat i e
    split_ifs
    rw [one_mul]
    rcases (hinv.rejected_spec e he_seen he_acc).2 with ⟨i, hi⟩ | hle
    · exact False.elim (he_nl i hi)
    · exact (div_le_iff₀ (zero_lt_one.trans_le hα)).mpr (hle.trans_eq (mul_comm _ _))
  have htop := runLocalRatio_eq_y_top M w_scaled le_rfl y hNodup hLE
  dsimp only at htop
  change _ = _ at hsim
  rw [hsim] at htop
  exact ⟨htop.1.symm, htop.2.1.symm, htop.2.2.1.trans htop.2.1.symm,
    htop.2.2.2.1.symm, htop.2.2.2.2.1.symm, htop.2.2.2.2.2.symm⟩

/-- **Zeroing rejected elements**: replacing `w e` by `0` on rejected elements leaves
`runLocalRatio M w' α' y L` equal to `runLocalRatio M w α_thr y L` for any `1 ≤ α' ≤ α_thr`. -/
theorem runLocalRatio_zero_rejected [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α)
    (w : α → ℝ) {α_thr α' : ℝ} (hα : 1 ≤ α_thr) (hα'_ge : 1 ≤ α') (hα'_le : α' ≤ α_thr)
    (y : WithTop ℝ) {L : List α} (hNodup : L.Nodup) (hLE : ∀ i, ∀ e ∈ L, e ∈ (M i).E) :
    let st := runLocalRatio M w α_thr y L
    let w_zero : α → ℝ := fun e ↦ if e ∈ st.accepted then w e else 0
    runLocalRatio M w_zero α' y L = st := by
  dsimp only
  set st := runLocalRatio M w α_thr y L
  set w_zero : α → ℝ := fun e ↦ if e ∈ st.accepted then w e else 0
  have hinv := runLocalRatio_invariant M w hα y hNodup hLE
  refine runLocalRatio_sim_of_spec M hα hα'_le y hNodup hLE
    (fun e he ↦ by dsimp only [w_zero, st]; split_ifs; rfl) (fun e _ he_acc _ ↦ ?_)
  change (if e ∈ (runLocalRatio M w α_thr y L).accepted then w e else 0) ≤
    α' * ∑ i, (runLocalRatio M w α_thr y L).wMat i e
  split_ifs
  exact mul_nonneg (zero_le_one.trans hα'_ge)
    (Finset.sum_nonneg fun i _ ↦ hinv.wMat_nonneg i e)

end Perturbations

/-! ### 4. Lemma `` and Note 1 Counterexample -/

section GoodSubset

variable {α : Type*}

private lemma runLocalRatio_snoc_accepted_congr [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α)
    (w : α → ℝ) (α_thr : ℝ) (y : WithTop ℝ) (st₁ : LocalRatioState k α) (e : α) (i : Fin k)
    (he_acc : e ∉ st₁.accepted) {A : Finset α} (hA : A ⊆ st₁.accepted) :
    (∀ x ∈ A, (localRatioStep M w α_thr y st₁ e).wMat i x = st₁.wMat i x) ∧
      (∀ x ∈ A, (localRatioStep M w α_thr y st₁ e).gain x = st₁.gain x) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact localRatioStep_wMat_of_ne M w α_thr y st₁ (by rintro rfl; exact he_acc (hA hx)) i
  · exact localRatioStep_gain_of_ne M w α_thr y st₁ (by rintro rfl; exact he_acc (hA hx))

/-- **Threshold-basis weight-domination property (arbitrary subset form)**: for any subset
`S' ⊆ st.accepted` and any matroid `M i`, there exists `T' ⊆ S'` forming a threshold basis of
`(S', st.wMat i)` in `M i` (in particular `(M i).Indep (T' : Set α)`) such that
`∑ x ∈ S', st.gain x ≤ ∑ x ∈ T', st.wMat i x`. Holds uniformly for all `y : WithTop ℝ` and
`1 ≤ α_thr`. -/
theorem goodsubset_subset [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ i, ∀ e ∈ L, e ∈ (M i).E)
    (i : Fin k) {S' : Finset α}
    (hS' : S' ⊆ (runLocalRatio M w α_thr y L).accepted) :
    ∃ T' ⊆ S', IsThresholdBasis (M i) S' ((runLocalRatio M w α_thr y L).wMat i) T' ∧
      ∑ x ∈ S', (runLocalRatio M w α_thr y L).gain x ≤
        ∑ x ∈ T', (runLocalRatio M w α_thr y L).wMat i x := by
  induction L using List.reverseRecOn generalizing S' with
  | nil =>
    rw [runLocalRatio_nil, LocalRatioState.empty_accepted] at hS'
    obtain rfl : S' = ∅ := Finset.subset_empty.mp hS'
    exact ⟨∅, Finset.Subset.refl _, isThresholdBasis_empty (M i) _, le_rfl⟩
  | append_singleton L e ih =>
    obtain ⟨hL_nodup, hLE_L, _, he_seen, he_acc, hinv₁⟩ :=
      runLocalRatio_snoc_context M w hα y hNodup hLE
    set st₁ := runLocalRatio M w α_thr y L
    set st := runLocalRatio M w α_thr y (L ++ [e])
    have hst_eq : st = localRatioStep M w α_thr y st₁ e := runLocalRatio_snoc M w α_thr y L e
    by_cases hacc : LocalRatioAccepts M w α_thr st₁ e
    · have hS'_sub : S' ⊆ insert e st₁.accepted := by
        simpa [hst_eq, localRatioStep_accepted_of_accept hacc] using hS'
      let S₀ : Finset α := S'.erase e
      have hS₀_acc : S₀ ⊆ st₁.accepted := fun x hx ↦
        (Finset.mem_insert.mp (hS'_sub (Finset.mem_of_mem_erase hx))).resolve_left
          (Finset.ne_of_mem_erase hx)
      have heS₀ : e ∉ S₀ := Finset.notMem_erase e S'
      obtain ⟨hw_S₀, hg_S₀⟩ :=
        hst_eq ▸ runLocalRatio_snoc_accepted_congr M w α_thr y st₁ e i he_acc hS₀_acc
      obtain ⟨T₀, hT₀S₀, hT₀_bas, hT₀_sum⟩ := ih hL_nodup hLE_L hS₀_acc
      by_cases heS' : e ∈ S'
      · have hS'_eq : S' = insert e S₀ := (Finset.insert_erase heS').symm
        have he_nl : e ∉ (M i).closure ∅ := (localRatioAccepts_iff.mp hacc).1 i
        have heE : e ∈ (M i).E := hLE i e (by simp)
        have hthr_le : realThreshold (M i) S₀ (st₁.wMat i) e ≤
            realThreshold (M i) st₁.mem (st₁.wMat i) e := by
          have h1 := realThreshold_mono hS₀_acc (st₁.wMat i) he_nl
          rwa [← hinv₁.realThreshold_mem_eq_accepted he_nl] at h1
        have hw_e : st.wMat i e =
            realThreshold (M i) st₁.mem (st₁.wMat i) e + st.gain e := by
          rw [hst_eq, localRatioStep_wMat_self_of_accept hacc i,
            localRatioStep_gain_self_of_accept hacc]
        let T' : Finset α := updateThresholdBasis (M i) T₀ (st₁.wMat i) e
        have hT'_sub_S' : T' ⊆ S' := by
          rw [hS'_eq]
          exact (updateThresholdBasis_subset_insert (M i) T₀ (st₁.wMat i) e).trans
            (Finset.insert_subset_insert e hT₀S₀)
        have hT'_bas : IsThresholdBasis (M i) S' (st.wMat i) T' := by
          rw [hS'_eq]
          refine hT₀_bas.update_insert (fun f _ ↦ hinv₁.wMat_nonneg i f) heE he_nl heS₀
            hw_S₀ (hthr_le.trans ?_)
          have hg_nonneg : 0 ≤ st.gain e := by
            rw [hst_eq]
            refine (hinv₁.step hα he_seen (fun j ↦ hLE j e (by simp))).gain_pos e ?_ |>.le
            rw [localRatioStep_accepted_of_accept hacc]; exact Finset.mem_insert_self e _
          linarith
        refine ⟨T', hT'_sub_S', hT'_bas, ?_⟩
        rw [hS'_eq, Finset.sum_insert heS₀, Finset.sum_congr rfl hg_S₀]
        have heT₀ : e ∉ T₀ := fun h ↦ heS₀ (hT₀S₀ h)
        have hT₀_rt : realThreshold (M i) S₀ (st₁.wMat i) e =
            realThreshold (M i) T₀ (st₁.wMat i) e := by
          have htw := hT₀_bas.thresholdWeight_eq e
          rwa [thresholdWeight_of_notMem_closure_empty _ _ he_nl,
            thresholdWeight_of_notMem_closure_empty _ _ he_nl, WithTop.coe_inj] at htw
        cases hrep : replacedElem? (M i) T₀ (st₁.wMat i) e with
        | none =>
          rw [show T' = insert e T₀ from updateThresholdBasis_eq_insert_of_none hrep,
            Finset.sum_insert heT₀, hw_e,
            Finset.sum_congr rfl (fun x hx ↦ hw_S₀ x (hT₀S₀ hx))]
          linarith [realThreshold_nonneg (M i) st₁.mem (st₁.wMat i) e]
        | some f =>
          have hspec := replacedElem?_eq_some_spec hrep
          have hfT₀ : f ∈ T₀ := hspec.2.1
          have hwf : st₁.wMat i f = realThreshold (M i) S₀ (st₁.wMat i) e :=
            hspec.2.2.2.trans hT₀_rt.symm
          have he_er : e ∉ T₀.erase f := fun h ↦ heT₀ (Finset.mem_of_mem_erase h)
          rw [show T' = insert e (T₀.erase f) from
              updateThresholdBasis_eq_insert_erase_of_some hrep,
            Finset.sum_insert he_er,
            Finset.sum_congr rfl (fun x hx ↦ hw_S₀ x (hT₀S₀ (Finset.mem_of_mem_erase hx)))]
          have hsum_er : ∑ x ∈ T₀.erase f, st₁.wMat i x + st₁.wMat i f =
              ∑ x ∈ T₀, st₁.wMat i x := Finset.sum_erase_add T₀ _ hfT₀
          linarith
      · have hS'_eq : S' = S₀ := (Finset.erase_eq_of_notMem heS').symm
        have hT₀S' : T₀ ⊆ S' := hS'_eq.symm ▸ hT₀S₀
        have hw_S' : ∀ x ∈ S', st.wMat i x = st₁.wMat i x := hS'_eq.symm ▸ hw_S₀
        have hg_S' : ∀ x ∈ S', st.gain x = st₁.gain x := hS'_eq.symm ▸ hg_S₀
        refine ⟨T₀, hT₀S', (hS'_eq.symm ▸ hT₀_bas).congr_weights fun x hx ↦ (hw_S' x hx).symm, ?_⟩
        rw [Finset.sum_congr rfl hg_S', Finset.sum_congr rfl (fun x hx ↦ hw_S' x (hT₀S' hx))]
        exact hS'_eq.symm ▸ hT₀_sum
    · have hS'_acc : S' ⊆ st₁.accepted := by
        simpa [hst_eq, localRatioStep_accepted_of_not_accept hacc] using hS'
      obtain ⟨hw_S', hg_S'⟩ :=
        hst_eq ▸ runLocalRatio_snoc_accepted_congr M w α_thr y st₁ e i he_acc hS'_acc
      obtain ⟨T', hT'S', hT'_bas, hT'_sum⟩ := ih hL_nodup hLE_L hS'_acc
      refine ⟨T', hT'S', hT'_bas.congr_weights (fun x hx ↦ (hw_S' x hx).symm), ?_⟩
      rw [Finset.sum_congr rfl hg_S', Finset.sum_congr rfl (fun x hx ↦ hw_S' x (hT'S' hx))]
      exact hT'_sum

/-- **Threshold-basis weight-equality property on accepted elements**: for every matroid `M i`,
the protected threshold basis `st.protectedSet i` satisfies
`∑ x ∈ st.protectedSet i, st.wMat i x = ∑ x ∈ st.accepted, st.gain x`. -/
theorem goodsubset_eq [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ i, ∀ e ∈ L, e ∈ (M i).E)
    (i : Fin k) :
    ∑ x ∈ (runLocalRatio M w α_thr y L).protectedSet i,
        (runLocalRatio M w α_thr y L).wMat i x =
      ∑ x ∈ (runLocalRatio M w α_thr y L).accepted,
        (runLocalRatio M w α_thr y L).gain x := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L e ih =>
    obtain ⟨hL_nodup, hLE_L, _, _, he_acc, hinv₁⟩ :=
      runLocalRatio_snoc_context M w hα y hNodup hLE
    set st₁ := runLocalRatio M w α_thr y L
    set st := runLocalRatio M w α_thr y (L ++ [e])
    have he_prot : e ∉ st₁.protectedSet i := fun h ↦ he_acc ((hinv₁.basis_accepted i).subset h)
    have hst_eq : st = localRatioStep M w α_thr y st₁ e := runLocalRatio_snoc M w α_thr y L e
    have hih := ih hL_nodup hLE_L
    obtain ⟨hw_acc, hg_acc⟩ := hst_eq ▸
      runLocalRatio_snoc_accepted_congr M w α_thr y st₁ e i he_acc (Finset.Subset.refl _)
    change ∑ x ∈ st.protectedSet i, st.wMat i x = ∑ x ∈ st.accepted, st.gain x
    by_cases hacc : LocalRatioAccepts M w α_thr st₁ e
    · have he_nl : e ∉ (M i).closure ∅ := (localRatioAccepts_iff.mp hacc).1 i
      have hthr_eq : realThreshold (M i) st₁.mem (st₁.wMat i) e =
          realThreshold (M i) (st₁.protectedSet i) (st₁.wMat i) e := by
        have htw := (hinv₁.basis_mem i).thresholdWeight_eq e
        rwa [thresholdWeight_of_notMem_closure_empty _ _ he_nl,
          thresholdWeight_of_notMem_closure_empty _ _ he_nl, WithTop.coe_inj] at htw
      have hw_e : st.wMat i e =
          realThreshold (M i) st₁.mem (st₁.wMat i) e + st.gain e := by
        rw [hst_eq, localRatioStep_wMat_self_of_accept hacc i,
          localRatioStep_gain_self_of_accept hacc]
      have hacc_st : st.accepted = insert e st₁.accepted := by
        rw [hst_eq, localRatioStep_accepted_of_accept hacc]
      have hprot_st : st.protectedSet i =
          updateThresholdBasis (M i) (st₁.protectedSet i) (st₁.wMat i) e := by
        rw [hst_eq, localRatioStep_protectedSet_of_accept hacc i]
      rw [hacc_st, Finset.sum_insert he_acc, Finset.sum_congr rfl hg_acc, hprot_st]
      cases hrep : replacedElem? (M i) (st₁.protectedSet i) (st₁.wMat i) e with
      | none =>
        rw [updateThresholdBasis_eq_insert_of_none hrep, Finset.sum_insert he_prot,
          Finset.sum_congr rfl (fun x hx ↦ hw_acc x ((hinv₁.basis_accepted i).subset hx)), hw_e]
        have hins : (M i).Indep (insert e (st₁.protectedSet i : Set α)) := by
          by_contra hnot
          obtain ⟨f, _, hf_eq, _⟩ := replacedElem?_eq_some_of_not_insert_indep
            (hinv₁.basis_accepted i).indep (fun f _ ↦ hinv₁.wMat_nonneg i f)
            (hLE i e (by simp)) he_nl he_prot hnot
          rw [hrep] at hf_eq
          cases hf_eq
        have hthr0 : realThreshold (M i) st₁.mem (st₁.wMat i) e = 0 :=
          hthr_eq.trans (realThreshold_eq_zero_of_insert_indep he_prot hins)
        linarith
      | some f =>
        have hspec := replacedElem?_eq_some_spec hrep
        have hfP : f ∈ st₁.protectedSet i := hspec.2.1
        have hwf : st₁.wMat i f = realThreshold (M i) st₁.mem (st₁.wMat i) e :=
          hspec.2.2.2.trans hthr_eq.symm
        have he_er : e ∉ (st₁.protectedSet i).erase f := fun h ↦ he_prot (Finset.mem_of_mem_erase h)
        rw [updateThresholdBasis_eq_insert_erase_of_some hrep, Finset.sum_insert he_er,
          Finset.sum_congr rfl (fun x hx ↦ hw_acc x ((hinv₁.basis_accepted i).subset
            (Finset.mem_of_mem_erase hx))), hw_e]
        have hsum_er : ∑ x ∈ (st₁.protectedSet i).erase f, st₁.wMat i x + st₁.wMat i f =
            ∑ x ∈ st₁.protectedSet i, st₁.wMat i x :=
          Finset.sum_erase_add (st₁.protectedSet i) _ hfP
        linarith
    · have hacc_st : st.accepted = st₁.accepted := by
        rw [hst_eq, localRatioStep_accepted_of_not_accept hacc]
      have hprot_st : st.protectedSet i = st₁.protectedSet i := by
        rw [hst_eq, localRatioStep_protectedSet_of_not_accept hacc i]
      rw [hprot_st, hacc_st, Finset.sum_congr rfl hg_acc,
        Finset.sum_congr rfl (fun x hx ↦ hw_acc x ((hinv₁.basis_accepted i).subset hx))]
      exact hih

/-- **Global matroid optimality of protected threshold basis**: for any `M i`-independent set
`I ⊆ L`, its `wMat i`-weight is at most `∑ x ∈ st.protectedSet i, st.wMat i x`. -/
theorem goodsubset_global_opt [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (w : α → ℝ)
    {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ i, ∀ e ∈ L, e ∈ (M i).E)
    (i : Fin k) {I : Finset α} (hI : (M i).Indep (I : Set α)) (hIL : ∀ e ∈ I, e ∈ L) :
    ∑ e ∈ I, (runLocalRatio M w α_thr y L).wMat i e ≤
      ∑ x ∈ (runLocalRatio M w α_thr y L).protectedSet i,
        (runLocalRatio M w α_thr y L).wMat i x := by
  set st := runLocalRatio M w α_thr y L
  have hinv := runLocalRatio_invariant M w hα y hNodup hLE
  refine (hinv.basis_mem i).sum_le_sum_of_indep (fun _ _ ↦ hinv.wMat_nonneg i _) hI ?_
  intro e heI _
  have he_seen : e ∈ st.seen := by
    change e ∈ (runLocalRatio M w α_thr y L).seen
    rw [runLocalRatio_seen, List.mem_toFinset]
    exact hIL e heI
  have he_nl : e ∉ (M i).closure ∅ :=
    (M i).empty_indep.notMem_closure_iff_of_notMem (notMem_empty e) (hI.subset_ground heI) |>.mpr
      (by simpa using hI.subset (singleton_subset_iff.mpr heI))
  exact hinv.wMat_le_thresholdWeight i he_seen he_nl

/-- **Global matroid optimality against total accepted gain**: for any `M i`-independent set
`I ⊆ L`, `∑ e ∈ I, st.wMat i e ≤ ∑ x ∈ st.accepted, st.gain x`. -/
theorem goodsubset_global_sum_le_accepted_gain [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α)
    (w : α → ℝ) {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ i, ∀ e ∈ L, e ∈ (M i).E)
    (i : Fin k) {I : Finset α} (hI : (M i).Indep (I : Set α)) (hIL : ∀ e ∈ I, e ∈ L) :
    ∑ e ∈ I, (runLocalRatio M w α_thr y L).wMat i e ≤
      ∑ x ∈ (runLocalRatio M w α_thr y L).accepted,
        (runLocalRatio M w α_thr y L).gain x :=
  (goodsubset_global_opt M w hα y hNodup hLE i hI hIL).trans_eq
    (goodsubset_eq M w hα y hNodup hLE i)

/-- **Loop counterexample against unguarded real thresholds**: on `Fin 2` with `M₁ = loopyOn univ`,
`M₂ = freeOn univ`, `w ≡ 1`, and stream `[0, 1]`, the unguarded threshold set
`{θ : ℝ | 0 ∈ M₁.closure {f ∈ ∅ | w₁ f ≥ θ}}` equals `Set.univ` (unbounded above); moreover,
accepting `0` under any real-clamped rule (`w_1^*(0) = 0, w_2^*(0) = 0`, `g(0) = 1`, `w_1(0) = 1`)
violates protected-basis weight equality because every `M₁`-independent `T' ⊆ {0}` is `∅` with
`w₁(T') = 0 < 1 = g({0})`. By contrast, the loop-guarded `runLocalRatioTwo` rejects loops and
preserves `goodsubset_subset` and `goodsubset_eq`. -/
theorem erratum1_loop_counterexample :
    let M₁ : Matroid (Fin 2) := loopyOn univ
    let M₂ : Matroid (Fin 2) := freeOn univ
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let st := runLocalRatioTwo M₁ M₂ w 1 ⊤ [0, 1]
    ({θ : ℝ | (0 : Fin 2) ∈ M₁.closure {f ∈ (∅ : Finset (Fin 2)) | θ ≤ (0 : ℝ)}} = Set.univ) ∧
      (∀ T' ⊆ ({0} : Finset (Fin 2)), M₁.Indep (T' : Set (Fin 2)) →
        ∑ x ∈ T', w x < ∑ x ∈ ({0} : Finset (Fin 2)), w x) ∧
      (st.accepted = ∅ ∧ st.protectedSet 0 = ∅ ∧
        ∑ x ∈ st.protectedSet 0, st.wMat 0 x = ∑ x ∈ st.accepted, st.gain x) := by
  classical
  dsimp only
  have hloop0 : (0 : Fin 2) ∈ (loopyOn (univ : Set (Fin 2))).closure ∅ := by
    by_contra hnot
    have hind := ((loopyOn (univ : Set (Fin 2))).empty_indep.notMem_closure_iff_of_notMem
      (notMem_empty 0) (mem_univ 0)).mp hnot
    simp at hind
  have hloop1 : (1 : Fin 2) ∈ (loopyOn (univ : Set (Fin 2))).closure ∅ := by
    by_contra hnot
    have hind := ((loopyOn (univ : Set (Fin 2))).empty_indep.notMem_closure_iff_of_notMem
      (notMem_empty 1) (mem_univ 1)).mp hnot
    simp at hind
  refine ⟨?_, ?_, ?_⟩
  · ext θ
    exact ⟨fun _ ↦ trivial, fun _ ↦ (loopyOn (univ : Set (Fin 2))).closure_mono
      (empty_subset _) hloop0⟩
  · intro T' _ hT'
    rw [loopyOn_indep_iff, Finset.coe_eq_empty] at hT'
    subst hT'
    norm_num
  · set st0 := localRatioStep (twoMatroids (loopyOn (univ : Set (Fin 2))) (freeOn univ))
      (fun _ ↦ 1) 1 ⊤ (LocalRatioState.empty 2 (Fin 2)) 0
    have hnot0 : ¬ LocalRatioAccepts (twoMatroids (loopyOn (univ : Set (Fin 2))) (freeOn univ))
        (fun _ ↦ 1) 1 (LocalRatioState.empty 2 (Fin 2)) 0 := by
      rw [localRatioAccepts_iff]
      exact fun ⟨hnl, _⟩ ↦ hnl 0 hloop0
    have hacc0 : st0.accepted = ∅ := localRatioStep_accepted_of_not_accept hnot0
    have hprot0 : st0.protectedSet 0 = ∅ := localRatioStep_protectedSet_of_not_accept hnot0 0
    have hnot1 : ¬ LocalRatioAccepts (twoMatroids (loopyOn (univ : Set (Fin 2))) (freeOn univ))
        (fun _ ↦ 1) 1 st0 1 := by
      rw [localRatioAccepts_iff]
      exact fun ⟨hnl, _⟩ ↦ hnl 0 hloop1
    have hrun : runLocalRatioTwo (loopyOn (univ : Set (Fin 2))) (freeOn univ) (fun _ ↦ 1) 1 ⊤
        [0, 1] =
        localRatioStep (twoMatroids (loopyOn (univ : Set (Fin 2))) (freeOn univ))
          (fun _ ↦ 1) 1 ⊤ st0 1 := by
      rw [runLocalRatioTwo_def, runLocalRatio, runLocalRatioFrom_cons, runLocalRatioFrom_cons,
        runLocalRatioFrom_nil]
    rw [hrun, localRatioStep_accepted_of_not_accept hnot1,
      localRatioStep_protectedSet_of_not_accept hnot1 0, hacc0, hprot0]
    simp

/-- Positive non-vacuity witness for `Papers.arxiv_2102_04348.LocalRatioAccepts` on any
`[Nontrivial α]`. -/
theorem exists_localRatioAccepts_nontrivial [Nontrivial α] :
    ∃ (M : Fin 2 → Matroid α) (w : α → ℝ) (st : LocalRatioState 2 α) (e : α),
      LocalRatioAccepts M w 1 st e := by
  obtain ⟨e, _, _⟩ := exists_pair_ne α
  refine ⟨fun _ ↦ freeOn univ, fun _ ↦ 1, LocalRatioState.empty 2 α, e, ?_⟩
  rw [localRatioAccepts_iff]
  refine ⟨fun _ hcl ↦ ?_, by simp⟩
  exact ((freeOn (univ : Set α)).empty_indep.notMem_closure_iff_of_notMem
    (notMem_empty e) (mem_univ e)).mpr (by simp) hcl

/-- Negative non-tautology witness for `Papers.arxiv_2102_04348.LocalRatioAccepts` on any
`[Nontrivial α]`. -/
theorem exists_not_localRatioAccepts_nontrivial [Nontrivial α] :
    ∃ (M : Fin 2 → Matroid α) (w : α → ℝ) (st : LocalRatioState 2 α) (e : α),
      ¬ LocalRatioAccepts M w 1 st e := by
  obtain ⟨e, _, _⟩ := exists_pair_ne α
  refine ⟨fun _ ↦ freeOn univ, fun _ ↦ 0, LocalRatioState.empty 2 α, e, ?_⟩
  rw [localRatioAccepts_iff]
  simp

/-- Positive non-vacuity witness for `Papers.arxiv_2102_04348.LocalRatioInvariant` on any
`[Nontrivial α]`, producing a state with nonempty `accepted`. -/
theorem exists_localRatioInvariant_nontrivial [Nontrivial α] :
    ∃ (M : Fin 2 → Matroid α) (w : α → ℝ) (st : LocalRatioState 2 α),
      st.accepted.Nonempty ∧ LocalRatioInvariant M w 1 ⊤ st := by
  classical
  obtain ⟨e, _, _⟩ := exists_pair_ne α
  let M : Fin 2 → Matroid α := fun _ ↦ freeOn univ
  let w : α → ℝ := fun _ ↦ 1
  let st := runLocalRatio M w 1 ⊤ [e]
  have hacc0 : LocalRatioAccepts M w 1 (LocalRatioState.empty 2 α) e := by
    rw [localRatioAccepts_iff]
    refine ⟨fun _ hcl ↦ ?_, by simp [w]⟩
    exact ((freeOn (univ : Set α)).empty_indep.notMem_closure_iff_of_notMem
      (notMem_empty e) (mem_univ e)).mpr (by simp) hcl
  have hmem_acc : e ∈ st.accepted := by
    change e ∈ (runLocalRatio M w 1 ⊤ ([] ++ [e])).accepted
    rw [runLocalRatio_snoc, runLocalRatio_nil, localRatioStep_accepted_of_accept hacc0]
    exact Finset.mem_insert_self e _
  exact ⟨M, w, st, ⟨e, hmem_acc⟩,
    runLocalRatio_invariant M w le_rfl ⊤ (List.nodup_singleton e) fun _ _ _ ↦ mem_univ _⟩

/-- Negative non-tautology witness for `Papers.arxiv_2102_04348.LocalRatioInvariant` on any
`[Nontrivial α]`. -/
theorem exists_not_localRatioInvariant_nontrivial [Nontrivial α] :
    ∃ (M : Fin 2 → Matroid α) (w : α → ℝ) (st : LocalRatioState 2 α),
      ¬ LocalRatioInvariant M w 1 ⊤ st := by
  obtain ⟨e, _, _⟩ := exists_pair_ne α
  let st : LocalRatioState 2 α :=
    ⟨∅, {e}, ∅, fun _ ↦ ∅, fun _ _ ↦ 0, fun _ ↦ 0⟩
  refine ⟨fun _ ↦ freeOn univ, fun _ ↦ 1, st, fun h ↦ ?_⟩
  exact absurd (h.accepted_subset_seen (Finset.mem_singleton_self e)) (Finset.notMem_empty e)

end GoodSubset

end Papers.arxiv_2102_04348
