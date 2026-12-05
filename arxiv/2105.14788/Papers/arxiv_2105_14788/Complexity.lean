module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Zhou, Songfeng Lu, "Hash function
   based on controlled alternate quantum walks with memory", arXiv:2105.14788,
   https://arxiv.org/abs/2105.14788. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2105_14788.Recurrence
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Time and Space Complexity Analysis of QHFM

This module formalizes the operation counts and asymptotic time and space complexity analysis in
Section 5 (`\label{sec:5}`, Subsections 5.1–5.2, `main.tex:449-540`) of Qing Zhou and
Songfeng Lu, *Hash function based on controlled alternate quantum walks with memory*
(`arXiv:2105.14788`).

## Main definitions

- `Papers.arxiv_2105_14788.ArithCost`, `Papers.arxiv_2105_14788.ArithRun`: value-coupled
  arithmetic execution model recording multiplications, additions, assignments, and floor/modulo
  operations alongside the computed mathematical value.
- `Papers.arxiv_2105_14788.initRun`, `nodeStepRun`, `cycleStepRun`, `walkRun`, `nodeProbRun`,
  `nodeBlockRun`, `qhfmRun`: counted three-stage classical simulation of QHFM.
- `Papers.arxiv_2105_14788.qhfmTotalOps`, `qhfmWalkSpace`, `qhfmTotalSpace`,
  `johnsonWalkOps`: exact time/space cost functions for QHFM and the Johnson-graph baseline
  (Cao18-195, Section 5.2).

## Main results

- `Papers.arxiv_2105_14788.initRun_cost`: initial state requires `8 * n` assignments
  (`main.tex:458`).
- `Papers.arxiv_2105_14788.nodeStepRun_cost`, `nodeStepRun_val`: each node update computes the
  exact recurrence using `16` multiplications and `8` additions (`main.tex:529`).
- `Papers.arxiv_2105_14788.qhfmRun_val`, `qhfmRun_cost`: the counted classical simulator
  computes `qhfmHash n m l θ₀ θ₁ α msg` exactly using `16 M n + 9 n` multiplications,
  `8 M n + 7 n` additions, `8 (M + 1) n` assignments, and `n` floor/modulo operations.
- `Papers.arxiv_2105_14788.qhfmTime_isBigO_Mn`, `qhfmSpace_isBigO_n`,
  `qhfmTime_fixed_m_isBigO_ML`, `qhfmSpace_fixed_m_isBigO_L`: asymptotic `O(M n)` / `O(M L)`
  time and `O(n)` / `O(L)` space complexity (`main.tex:529-531`).
- `Papers.arxiv_2105_14788.qhfmTime_isLittleO_johnsonTime_fixed_M`: strict asymptotic speed
  advantage of `O(M L)` over the `O(M L²)` Johnson-graph scheme (`main.tex:536-540`).
- `Papers.arxiv_2105_14788.qhfm_end_to_end_witness`: concrete non-degenerate end-to-end
  witness on Table 1's `QHFM-195` with a 3-bit alternating message `[false, true, false]`.
-/

public section

namespace Papers.arxiv_2105_14788

/-! ### Value-coupled arithmetic operation cost model -/

/-- Operation counts for classical simulation of QHFM: real multiplications, real additions,
amplitude/scalar assignments, and floor-modulo extractions. -/
@[ext]
structure ArithCost where
  /-- Number of real multiplications performed. -/
  muls : ℕ
  /-- Number of real additions performed. -/
  adds : ℕ
  /-- Number of scalar assignments performed. -/
  assigns : ℕ
  /-- Number of floor-and-modulo digest extractions performed. -/
  mods : ℕ
  deriving DecidableEq

/-- Zero operation cost. -/
def ArithCost.zero : ArithCost := ⟨0, 0, 0, 0⟩

/-- Sequential composition of operation counts. -/
def ArithCost.add (c₁ c₂ : ArithCost) : ArithCost :=
  ⟨c₁.muls + c₂.muls, c₁.adds + c₂.adds, c₁.assigns + c₂.assigns, c₁.mods + c₂.mods⟩

/-- Number of basic arithmetic operations (`muls + adds`). -/
def ArithCost.arithOps (c : ArithCost) : ℕ := c.muls + c.adds

/-- Total counted operations (`muls + adds + assigns + mods`). -/
def ArithCost.totalOps (c : ArithCost) : ℕ := c.muls + c.adds + c.assigns + c.mods

/-- Value-coupled counted computation returning `val : α` together with its exact `ArithCost`. -/
@[ext]
structure ArithRun (α : Type*) where
  /-- Computed mathematical value. -/
  val : α
  /-- Exact operation counts incurred to produce `val`. -/
  cost : ArithCost

/-- Pure zero-cost computation. -/
def ArithRun.pure {α : Type*} (x : α) : ArithRun α := ⟨x, ArithCost.zero⟩

/-- Sequential bind accumulating operation costs. -/
def ArithRun.bind {α β : Type*} (r : ArithRun α) (f : α → ArithRun β) : ArithRun β :=
  let r' := f r.val
  ⟨r'.val, ArithCost.add r.cost r'.cost⟩

/-- Primitive real multiplication (cost: 1 multiplication). -/
def ArithRun.mul (x y : ℝ) : ArithRun ℝ := ⟨x * y, ⟨1, 0, 0, 0⟩⟩

/-- Primitive real addition (cost: 1 addition). -/
def ArithRun.add (x y : ℝ) : ArithRun ℝ := ⟨x + y, ⟨0, 1, 0, 0⟩⟩

/-- Primitive scalar assignment (cost: 1 assignment). -/
def ArithRun.assign {α : Type*} (x : α) : ArithRun α := ⟨x, ⟨0, 0, 1, 0⟩⟩

/-- Primitive floor-and-modulo digest extraction (cost: 1 modulo operation). -/
noncomputable def ArithRun.floorMod (x : ℝ) (m : ℕ) : ArithRun ℕ :=
  ⟨Nat.floor x % 2 ^ m, ⟨0, 0, 0, 1⟩⟩

/-- Counted evaluation of `c₁ * a₁ + c₂ * a₂` stored into one amplitude cell, composed from
two primitive multiplications, one primitive addition, and one primitive assignment
(`main.tex:529`). -/
def ArithRun.mulAddAssign (c₁ a₁ c₂ a₂ : ℝ) : ArithRun ℝ :=
  ArithRun.bind (ArithRun.mul c₁ a₁) fun p₁ ↦
    ArithRun.bind (ArithRun.mul c₂ a₂) fun p₂ ↦
      ArithRun.bind (ArithRun.add p₁ p₂) ArithRun.assign

/-- Counted evaluation of a list of computations, summing all operation costs. -/
def ArithRun.mapList {α β : Type*} (f : α → ArithRun β) : List α → ArithRun (List β)
  | [] => ArithRun.pure []
  | a :: l =>
    ArithRun.bind (f a) fun b ↦
      ArithRun.bind (ArithRun.mapList f l) fun bs ↦
        ArithRun.pure (b :: bs)

/-- Value of `ArithRun.mapList` equals `List.map (fun a ↦ (f a).val)`. -/
theorem ArithRun.mapList_val {α β : Type*} (f : α → ArithRun β) (l : List α) :
    (ArithRun.mapList f l).val = l.map (fun a ↦ (f a).val) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ArithRun.mapList, ArithRun.bind, ArithRun.pure, ih]

/-- Cost of `ArithRun.mapList` when every element incurs uniform cost `c`. -/
theorem ArithRun.mapList_cost_uniform {α β : Type*} (f : α → ArithRun β) (c : ArithCost)
    (hf : ∀ a, (f a).cost = c) (l : List α) :
    (ArithRun.mapList f l).cost =
      ⟨l.length * c.muls, l.length * c.adds, l.length * c.assigns, l.length * c.mods⟩ := by
  induction l with
  | nil => simp [ArithRun.mapList, ArithRun.pure, ArithCost.zero]
  | cons a l ih =>
    simp only [ArithRun.mapList, ArithRun.bind, ArithRun.pure, ArithCost.add, ArithCost.zero,
      hf a, ih, List.length_cons, add_zero]
    ext <;> ring

/-! ### Stage 1: Initialization (`8n` assignments, `main.tex:458`) -/

/-- Counted initialization of the `8n` real amplitudes `A₀^{x, j}` (`main.tex:458`). -/
noncomputable def initRun (n : ℕ) (α : ℝ) : ArithRun (ZMod n × Fin 8 → ℝ) :=
  ArithRun.bind
    (ArithRun.mapList
      (fun i : Fin n ↦
        ArithRun.mapList
          (fun j : Fin 8 ↦ ArithRun.assign (initialAmpReal n α ((i.val : ZMod n), j)))
          (List.finRange 8))
      (List.finRange n))
    fun _ ↦ ArithRun.pure (initialAmpReal n α)

/-- `initRun` outputs the exact initial amplitude table `initialAmpReal n α`. -/
theorem initRun_val (n : ℕ) (α : ℝ) :
    (initRun n α).val = initialAmpReal n α := by rfl

/-- `initRun` requires `8 * n` assignments and zero arithmetic operations (`main.tex:458`). -/
theorem initRun_cost (n : ℕ) (α : ℝ) :
    (initRun n α).cost = ⟨0, 0, 8 * n, 0⟩ := by
  unfold initRun
  simp only [ArithRun.bind, ArithRun.pure, ArithCost.add, ArithCost.zero, add_zero]
  have hinner : ∀ i : Fin n,
      (ArithRun.mapList
        (fun j : Fin 8 ↦ ArithRun.assign (initialAmpReal n α ((i.val : ZMod n), j)))
        (List.finRange 8)).cost = ⟨0, 0, 8, 0⟩ := by
    intro i
    rw [ArithRun.mapList_cost_uniform _ ⟨0, 0, 1, 0⟩ (fun _ ↦ rfl)]
    simp
  rw [ArithRun.mapList_cost_uniform _ ⟨0, 0, 8, 0⟩ hinner]
  simp [mul_comm]

/-! ### Stage 2: One-step node and cycle updates (`16` muls + `8` adds per node, `main.tex:529`) -/

/-- Counted computation of the eight updated amplitudes `{A_t^{x, j} | j ∈ Fin 8}` at a single
position `x` (`main.tex:489-529`). -/
noncomputable def nodeStepRun {n : ℕ} (θ₀ θ₁ : ℝ) (b : Bool)
    (A : ZMod n × Fin 8 → ℝ) (x : ZMod n) : ArithRun (Fin 8 → ℝ) :=
  let a := if b then Real.cos θ₁ else Real.cos θ₀
  let s := if b then Real.sin θ₁ else Real.sin θ₀
  let d := -a
  let r0 := if b then ArithRun.mulAddAssign a (A (x + 1, 2)) s (A (x + 1, 3))
            else ArithRun.mulAddAssign a (A (x + 1, 4)) s (A (x + 1, 5))
  let r1 := ArithRun.mulAddAssign s (A (x + 1, 0)) d (A (x + 1, 1))
  let r2 := ArithRun.mulAddAssign a (A (x + 1, 6)) s (A (x + 1, 7))
  let r3 := if b then ArithRun.mulAddAssign s (A (x + 1, 4)) d (A (x + 1, 5))
            else ArithRun.mulAddAssign s (A (x + 1, 2)) d (A (x + 1, 3))
  let r4 := ArithRun.mulAddAssign a (A (x - 1, 0)) s (A (x - 1, 1))
  let r5 := if b then ArithRun.mulAddAssign s (A (x - 1, 2)) d (A (x - 1, 3))
            else ArithRun.mulAddAssign s (A (x - 1, 4)) d (A (x - 1, 5))
  let r6 := if b then ArithRun.mulAddAssign a (A (x - 1, 4)) s (A (x - 1, 5))
            else ArithRun.mulAddAssign a (A (x - 1, 2)) s (A (x - 1, 3))
  let r7 := ArithRun.mulAddAssign s (A (x - 1, 6)) d (A (x - 1, 7))
  ArithRun.bind r0 fun v0 ↦
  ArithRun.bind r1 fun v1 ↦
  ArithRun.bind r2 fun v2 ↦
  ArithRun.bind r3 fun v3 ↦
  ArithRun.bind r4 fun v4 ↦
  ArithRun.bind r5 fun v5 ↦
  ArithRun.bind r6 fun v6 ↦
  ArithRun.bind r7 fun v7 ↦
  ArithRun.pure fun j : Fin 8 ↦
    match j with
    | ⟨0, _⟩ => v0
    | ⟨1, _⟩ => v1
    | ⟨2, _⟩ => v2
    | ⟨3, _⟩ => v3
    | ⟨4, _⟩ => v4
    | ⟨5, _⟩ => v5
    | ⟨6, _⟩ => v6
    | ⟨7, _⟩ => v7

/-- `nodeStepRun` computes the exact amplitudes of `classicalStepReal` at node `x`. -/
theorem nodeStepRun_val {n : ℕ} (θ₀ θ₁ : ℝ) (b : Bool)
    (A : ZMod n × Fin 8 → ℝ) (x : ZMod n) (j : Fin 8) :
    (nodeStepRun θ₀ θ₁ b A x).val j = classicalStepReal θ₀ θ₁ b A (x, j) := by
  cases b
  · rcases classicalStepReal_false_components θ₀ θ₁ A x with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    fin_cases j <;>
      simp [nodeStepRun, ArithRun.bind, ArithRun.pure, ArithRun.mulAddAssign,
        ArithRun.mul, ArithRun.add, ArithRun.assign, h0, h1, h2, h3, h4, h5, h6, h7]
  · rcases classicalStepReal_true_components θ₀ θ₁ A x with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    fin_cases j <;>
      simp [nodeStepRun, ArithRun.bind, ArithRun.pure, ArithRun.mulAddAssign,
        ArithRun.mul, ArithRun.add, ArithRun.assign, h0, h1, h2, h3, h4, h5, h6, h7]

/-- Each single-node update requires exactly `16` multiplications, `8` additions, and `8`
assignments (`main.tex:529`). -/
theorem nodeStepRun_cost {n : ℕ} (θ₀ θ₁ : ℝ) (b : Bool)
    (A : ZMod n × Fin 8 → ℝ) (x : ZMod n) :
    (nodeStepRun θ₀ θ₁ b A x).cost = ⟨16, 8, 8, 0⟩ := by
  cases b <;>
    simp [nodeStepRun, ArithRun.bind, ArithRun.pure, ArithRun.mulAddAssign,
      ArithRun.mul, ArithRun.add, ArithRun.assign, ArithCost.add, ArithCost.zero]

/-- Counted full-cycle update across all `n` nodes of `ZMod n` (`main.tex:529`). -/
noncomputable def cycleStepRun {n : ℕ} (θ₀ θ₁ : ℝ) (b : Bool)
    (A : ZMod n × Fin 8 → ℝ) : ArithRun (ZMod n × Fin 8 → ℝ) :=
  ArithRun.bind
    (ArithRun.mapList (fun i : Fin n ↦ nodeStepRun θ₀ θ₁ b A (i.val : ZMod n)) (List.finRange n))
    fun rows ↦
      ArithRun.pure fun p : ZMod n × Fin 8 ↦
        (rows.getD p.1.val (fun _ ↦ 0)) p.2

/-- `cycleStepRun` computes `classicalStepReal` exactly on every `(x, j)`. -/
theorem cycleStepRun_val {n : ℕ} [NeZero n] (θ₀ θ₁ : ℝ) (b : Bool)
    (A : ZMod n × Fin 8 → ℝ) (x : ZMod n) (j : Fin 8) :
    (cycleStepRun θ₀ θ₁ b A).val (x, j) = classicalStepReal θ₀ θ₁ b A (x, j) := by
  unfold cycleStepRun
  simp only [ArithRun.bind, ArithRun.pure, ArithRun.mapList_val]
  have hxlt : x.val < n := ZMod.val_lt x
  have hlen : ((List.finRange n).map fun i : Fin n ↦
      (nodeStepRun θ₀ θ₁ b A (i.val : ZMod n)).val).length = n := by simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, ZMod.natCast_zmod_val]
  exact nodeStepRun_val θ₀ θ₁ b A x j

/-- One full-cycle step incurs `16 * n` multiplications, `8 * n` additions, and `8 * n`
assignments (`main.tex:529`). -/
theorem cycleStepRun_cost {n : ℕ} (θ₀ θ₁ : ℝ) (b : Bool)
    (A : ZMod n × Fin 8 → ℝ) :
    (cycleStepRun θ₀ θ₁ b A).cost = ⟨16 * n, 8 * n, 8 * n, 0⟩ := by
  unfold cycleStepRun
  simp only [ArithRun.bind, ArithRun.pure, ArithCost.add, ArithCost.zero, add_zero]
  rw [ArithRun.mapList_cost_uniform _ ⟨16, 8, 8, 0⟩ (fun i ↦ nodeStepRun_cost θ₀ θ₁ b A _)]
  simp [mul_comm]

/-- Counted walk simulation over an `M`-bit binary message `msg`. -/
noncomputable def walkRun (n : ℕ) (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    ArithRun (ZMod n × Fin 8 → ℝ) :=
  msg.foldl (fun r b ↦ ArithRun.bind r fun A ↦ cycleStepRun θ₀ θ₁ b A) (initRun n α)

/-- `walkRun` outputs the exact real amplitudes of `finalState n θ₀ θ₁ α msg`. -/
theorem walkRun_val (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool)
    (x : ZMod n) (j : Fin 8) :
    (walkRun n θ₀ θ₁ α msg).val (x, j) = classicalWalkSimReal n θ₀ θ₁ α msg (x, j) := by
  induction msg using List.reverseRecOn generalizing x j with
  | nil =>
    simp [walkRun, classicalWalkSimReal_nil, initRun_val]
  | append_singleton xs b ih =>
    rw [classicalWalkSimReal_concat]
    simp only [walkRun, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (cycleStepRun θ₀ θ₁ b (walkRun n θ₀ θ₁ α xs).val).val (x, j) =
      classicalStepReal θ₀ θ₁ b (classicalWalkSimReal n θ₀ θ₁ α xs) (x, j)
    rw [cycleStepRun_val]
    have hfun : (walkRun n θ₀ θ₁ α xs).val = classicalWalkSimReal n θ₀ θ₁ α xs := by
      funext ⟨y, k⟩
      exact ih y k
    rw [hfun]

/-- Exact operation cost of `walkRun`: `16 M n` multiplications, `8 M n` additions, and
`8 (M + 1) n` assignments (`main.tex:458, 529`). -/
theorem walkRun_cost (n : ℕ) (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    (walkRun n θ₀ θ₁ α msg).cost =
      ⟨16 * msg.length * n, 8 * msg.length * n, 8 * (msg.length + 1) * n, 0⟩ := by
  induction msg using List.reverseRecOn with
  | nil =>
    simpa [walkRun] using initRun_cost n α
  | append_singleton xs b ih =>
    simp only [walkRun, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton]
    change ArithCost.add (walkRun n θ₀ θ₁ α xs).cost (cycleStepRun θ₀ θ₁ b _).cost = _
    rw [ih, cycleStepRun_cost]
    simp only [ArithCost.add]
    ext <;> ring

/-! ### Stage 3: Hash extraction and full QHFM counted execution (`main.tex:529`) -/

/-- Counted computation of `p_x = ∑_{j ∈ Fin 8} (A j)²` composed from 8 primitive multiplications
and 7 primitive additions. -/
def nodeProbRun (A : Fin 8 → ℝ) : ArithRun ℝ :=
  ArithRun.bind (ArithRun.mul (A 0) (A 0)) fun q0 ↦
  ArithRun.bind (ArithRun.mul (A 1) (A 1)) fun q1 ↦
  ArithRun.bind (ArithRun.add q0 q1) fun s1 ↦
  ArithRun.bind (ArithRun.mul (A 2) (A 2)) fun q2 ↦
  ArithRun.bind (ArithRun.add s1 q2) fun s2 ↦
  ArithRun.bind (ArithRun.mul (A 3) (A 3)) fun q3 ↦
  ArithRun.bind (ArithRun.add s2 q3) fun s3 ↦
  ArithRun.bind (ArithRun.mul (A 4) (A 4)) fun q4 ↦
  ArithRun.bind (ArithRun.add s3 q4) fun s4 ↦
  ArithRun.bind (ArithRun.mul (A 5) (A 5)) fun q5 ↦
  ArithRun.bind (ArithRun.add s4 q5) fun s5 ↦
  ArithRun.bind (ArithRun.mul (A 6) (A 6)) fun q6 ↦
  ArithRun.bind (ArithRun.add s5 q6) fun s6 ↦
  ArithRun.bind (ArithRun.mul (A 7) (A 7)) fun q7 ↦
  ArithRun.add s6 q7

/-- `nodeProbRun A` computes `∑ j : Fin 8, (A j)²`. -/
theorem nodeProbRun_val (A : Fin 8 → ℝ) :
    (nodeProbRun A).val = ∑ j : Fin 8, (A j) ^ 2 := by
  rw [Fin.sum_univ_eight]
  simp only [nodeProbRun, ArithRun.bind, ArithRun.mul, ArithRun.add]
  ring

/-- `nodeProbRun A` incurs exactly 8 multiplications and 7 additions. -/
theorem nodeProbRun_cost (A : Fin 8 → ℝ) :
    (nodeProbRun A).cost = ⟨8, 7, 0, 0⟩ := by
  simp [nodeProbRun, ArithRun.bind, ArithRun.mul, ArithRun.add, ArithCost.add]

/-- Counted computation of the `m`-bit node block `B_x` from `{A^{x, j} | j ∈ Fin 8}`:
8 squarings + 1 scaling multiplication by `10^l` (`9` muls), `7` additions, `1` floor/mod. -/
noncomputable def nodeBlockRun (m l : ℕ) (A : Fin 8 → ℝ) : ArithRun (List Bool) :=
  ArithRun.bind (nodeProbRun A) fun px ↦
    ArithRun.bind (ArithRun.mul px ((10 : ℝ) ^ l)) fun scaled ↦
      ArithRun.bind (ArithRun.floorMod scaled m) fun w ↦
        ArithRun.pure (Cslib.BitString.binaryWord m w)

/-- Full three-stage counted classical execution of QHFM (`main.tex:450, 529`). -/
noncomputable def qhfmRun (n m l : ℕ) (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    ArithRun (List Bool) :=
  ArithRun.bind (walkRun n θ₀ θ₁ α msg) fun A ↦
    ArithRun.bind
      (ArithRun.mapList
        (fun i : Fin n ↦ nodeBlockRun m l (fun j ↦ A ((i.val : ZMod n), j)))
        (List.finRange n))
      fun blocks ↦ ArithRun.pure blocks.flatten

/-- Exact correctness: the counted classical execution `qhfmRun` produces `qhfmHash` verbatim. -/
theorem qhfmRun_val (n m l : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    (qhfmRun n m l θ₀ θ₁ α msg).val = qhfmHash n m l θ₀ θ₁ α msg := by
  rw [qhfmHash_eq_flatten]
  unfold qhfmRun
  simp only [ArithRun.bind, ArithRun.pure, ArithRun.mapList_val]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  rw [nodeBlock_eq]
  simp only [nodeBlockRun, ArithRun.bind, ArithRun.pure, ArithRun.mul, ArithRun.floorMod,
    nodeProbRun_val]
  have hprob :
      ∑ j : Fin 8, (walkRun n θ₀ θ₁ α msg).val ((i.val : ZMod n), j) ^ 2 =
        nodeProb n θ₀ θ₁ α msg (i.val : ZMod n) := by
    rw [nodeProb_eq_sum_classicalWalkSimReal_sq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [walkRun_val]
  rw [hprob]

/-- Exact operation counts of `qhfmRun` for an `M`-bit message on an `n`-node cycle
(`main.tex:529`). -/
theorem qhfmRun_cost (n m l : ℕ) (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    (qhfmRun n m l θ₀ θ₁ α msg).cost =
      ⟨16 * msg.length * n + 9 * n,
       8 * msg.length * n + 7 * n,
       8 * (msg.length + 1) * n,
       n⟩ := by
  unfold qhfmRun
  simp only [ArithRun.bind, ArithRun.pure, ArithCost.add, ArithCost.zero, add_zero]
  have hblk : ∀ (A : ZMod n × Fin 8 → ℝ) (i : Fin n),
      (nodeBlockRun m l (fun j ↦ A ((i.val : ZMod n), j))).cost = ⟨9, 7, 0, 1⟩ := by
    intro A i
    simp [nodeBlockRun, nodeProbRun_cost, ArithRun.bind, ArithRun.pure, ArithRun.mul,
      ArithRun.floorMod, ArithCost.add, ArithCost.zero]
  rw [ArithRun.mapList_cost_uniform _ ⟨9, 7, 0, 1⟩ (hblk _), walkRun_cost]
  simp only [List.length_finRange]
  ext <;> ring

/-! ### Asymptotic time and space complexity (Sections 5.1 and 5.2, `main.tex:529-540`) -/

/-- Exact total operation count of `qhfmRun` as a function of message length `M` and cycle
length `n`. -/
def qhfmTotalOps (M n : ℕ) : ℕ := 32 * M * n + 25 * n

/-- Exact basic arithmetic operation count (`muls + adds`) of `qhfmRun`. -/
def qhfmArithOps (M n : ℕ) : ℕ := 24 * M * n + 16 * n

/-- `qhfmRun` incurs exact total operations `qhfmTotalOps msg.length n`. -/
theorem qhfmRun_totalOps (n m l : ℕ) (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    (qhfmRun n m l θ₀ θ₁ α msg).cost.totalOps = qhfmTotalOps msg.length n := by
  rw [qhfmRun_cost]
  unfold ArithCost.totalOps qhfmTotalOps
  ring

/-- `qhfmRun` incurs exact basic arithmetic operations `qhfmArithOps msg.length n`. -/
theorem qhfmRun_arithOps (n m l : ℕ) (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    (qhfmRun n m l θ₀ θ₁ α msg).cost.arithOps = qhfmArithOps msg.length n := by
  rw [qhfmRun_cost]
  unfold ArithCost.arithOps qhfmArithOps
  ring

/-- Working scalar memory cells during the walk stage: old `8n` amplitudes, new `8n` amplitudes,
and `8` coin entries (`main.tex:529`). -/
def qhfmWalkSpace (n : ℕ) : ℕ := 16 * n + 8

/-- Total scalar memory cells including the `n` node probability/digest slots (`main.tex:529`). -/
def qhfmTotalSpace (n : ℕ) : ℕ := 17 * n + 8

/-- Time complexity of QHFM is `O(M n)` as `(M, n) → ∞` (`main.tex:529`). -/
theorem qhfmTime_isBigO_Mn :
    (fun p : ℕ × ℕ ↦ (qhfmTotalOps p.1 p.2 : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ ↦ ((p.1 * p.2 : ℕ) : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 57 ?_
  filter_upwards [Filter.eventually_ge_atTop ((1 : ℕ), (1 : ℕ))] with p hp
  rcases p with ⟨M, n⟩
  have hM : 1 ≤ M := hp.1
  have hbound : qhfmTotalOps M n ≤ 57 * (M * n) := by
    unfold qhfmTotalOps
    have h1 : 25 * n ≤ 25 * (M * n) := by
      have := Nat.mul_le_mul_right n hM
      linarith
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hbound

/-- Space complexity of QHFM is `O(n)` as `n → ∞` (`main.tex:529`). -/
theorem qhfmSpace_isBigO_n :
    (fun n : ℕ ↦ (qhfmTotalSpace n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 25 ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hbound : qhfmTotalSpace n ≤ 25 * n := by
    unfold qhfmTotalSpace
    omega
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hbound

/-- Fixed-`m` time complexity is `O(M L)` where `L = n * m` is the digest bit length
(`main.tex:531`). -/
theorem qhfmTime_fixed_m_isBigO_ML (m : ℕ) (hm : 0 < m) :
    (fun p : ℕ × ℕ ↦ (qhfmTotalOps p.1 p.2 : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ ↦ ((p.1 * (p.2 * m) : ℕ) : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 57 ?_
  filter_upwards [Filter.eventually_ge_atTop ((1 : ℕ), (1 : ℕ))] with p hp
  rcases p with ⟨M, n⟩
  have hM : 1 ≤ M := hp.1
  have hmn : M * n ≤ M * (n * m) := by
    calc M * n = M * (n * 1) := by ring
      _ ≤ M * (n * m) := Nat.mul_le_mul_left M (Nat.mul_le_mul_left n hm)
  have hbound : qhfmTotalOps M n ≤ 57 * (M * (n * m)) := by
    unfold qhfmTotalOps
    have h1 : 25 * n ≤ 25 * (M * n) := by
      have := Nat.mul_le_mul_right n hM
      linarith
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hbound

/-- Fixed-`m` space complexity is `O(L)` where `L = n * m` (`main.tex:531`). -/
theorem qhfmSpace_fixed_m_isBigO_L (m : ℕ) (hm : 0 < m) :
    (fun n : ℕ ↦ (qhfmTotalSpace n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ ((n * m : ℕ) : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 25 ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hnm : n ≤ n * m := Nat.le_mul_of_pos_right n hm
  have hbound : qhfmTotalSpace n ≤ 25 * (n * m) := by
    unfold qhfmTotalSpace
    omega
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hbound

/-- Operation count model for the Johnson-graph `J(n, 1)` quantum walk hash scheme
(Cao18-195, `main.tex:536-540`): `O(n²)` operations per step over `M` steps plus `O(n)` digest
extraction (`M * n² + n`). -/
def johnsonWalkOps (M n : ℕ) : ℕ := M * n * n + n

/-- Comparison with Cao18-195 (`main.tex:538-540`): for any fixed message length `M ≥ 1`, QHFM's
`O(M n)` operation count is strictly `o(M n²)` relative to the Johnson-graph scheme as `n → ∞`. -/
theorem qhfmTime_isLittleO_johnsonTime_fixed_M (M : ℕ) (hM : 0 < M) :
    (fun n : ℕ ↦ (qhfmTotalOps M n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (johnsonWalkOps M n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((57 : ℝ) / c)
  filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hnN : N₀ ≤ n := le_trans (le_max_left N₀ 1) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h57 : (57 : ℝ) < c * (n : ℝ) := by
    have hlt : (57 : ℝ) / c < (n : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hnN)
    have hlt' := (div_lt_iff₀ hc).mp hlt
    linarith
  have hleft : (qhfmTotalOps M n : ℝ) ≤ 57 * ((M : ℝ) * (n : ℝ)) := by
    unfold qhfmTotalOps
    push_cast
    nlinarith
  have hright : (M : ℝ) * (n : ℝ) * (n : ℝ) ≤ (johnsonWalkOps M n : ℝ) := by
    unfold johnsonWalkOps
    push_cast
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hMn : 0 ≤ (M : ℝ) * (n : ℝ) := by positivity
  calc (qhfmTotalOps M n : ℝ)
      ≤ 57 * ((M : ℝ) * (n : ℝ)) := hleft
    _ ≤ (c * (n : ℝ)) * ((M : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_of_lt h57) hMn
    _ = c * ((M : ℝ) * (n : ℝ) * (n : ℝ)) := by ring
    _ ≤ c * (johnsonWalkOps M n : ℝ) :=
        mul_le_mul_of_nonneg_left hright (le_of_lt hc)

/-- End-to-end non-degenerate intended-domain witness on Table 1's `QHFM-195` (`n = 15, m = 13,
l = 8, θ₀ = π/4, θ₁ = π/3, α = π/4`) with alternating 3-bit message `[false, true, false]`. -/
theorem qhfm_end_to_end_witness :
    let msg : List Bool := [false, true, false]
    (qhfmRun 15 13 8 (Real.pi / 4) (Real.pi / 3) (Real.pi / 4) msg).val = qhfm195.hash msg ∧
    (qhfm195.hash msg).length = 195 ∧
    (qhfmRun 15 13 8 (Real.pi / 4) (Real.pi / 3) (Real.pi / 4) msg).cost =
      ⟨855, 465, 480, 15⟩ ∧
    ‖finalState 15 (Real.pi / 4) (Real.pi / 3) (Real.pi / 4) msg‖ = 1 ∧
    ∑ x : ZMod 15, nodeProb 15 (Real.pi / 4) (Real.pi / 3) (Real.pi / 4) msg x = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [qhfm195_hash_eq]
    exact qhfmRun_val 15 13 8 (Real.pi / 4) (Real.pi / 3) (Real.pi / 4) [false, true, false]
  · exact (table1_digest_lengths [false, true, false]).2.2.2.2.1
  · simpa using
      qhfmRun_cost 15 13 8 (Real.pi / 4) (Real.pi / 3) (Real.pi / 4) [false, true, false]
  · exact norm_finalState 15 (Real.pi / 4) (Real.pi / 3) (Real.pi / 4) [false, true, false]
  · exact sum_nodeProb 15 (Real.pi / 4) (Real.pi / 3) (Real.pi / 4) [false, true, false]

end Papers.arxiv_2105_14788
