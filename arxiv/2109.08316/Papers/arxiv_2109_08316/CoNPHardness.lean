module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhananjay Raju, Rüdiger Ehlers, Ufuk Topcu,
   "Adapting to the Behavior of Environments with Bounded Memory", arXiv:2109.08316,
   https://arxiv.org/abs/2109.08316, DOI: https://doi.org/10.4204/EPTCS.346.4. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08316.CoNPContainment
public import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card

/-!
# Theorem 4: co-NP-Hardness and co-NP-Completeness of `k`-Transducer Liveness (Section 4)

This module proves Theorem 4 (`thm:klive_hardness`, `main.tex:645-786`, Figure 3 `fig:co_np`) of
Dhananjay Raju, Rüdiger Ehlers, and Ufuk Topcu, *Adapting to the Behavior of Environments with
Bounded Memory* (`arXiv:2109.08316`): deciding whether a Büchi (or parity, or reachability) game
`G` is `k`-transducer live is **co-NP-hard**, and combined with Theorem 2 (`CoNPContainment`) is
**co-NP-complete**.

We construct the polynomial-time reduction `cnfReduce : CNF ℕ → FinGameInstance` from `UNSAT`
following Figure 3 (`main.tex:650-783`), prove `φ ∈ UNSAT ↔ cnfReduce φ ∈ KTransducerLive*`,
certify polynomial-time computability using `Cslib.Complexity.SAT.computableInPolyTime_distinctVars`
and `Cslib.Complexity.CookLevin.UNSAT_coNPComplete`, and include concrete non-degenerate witnesses.

## Main definitions

* `Papers.arxiv_2109_08316.cnfE1Fn`: `P₁` transition rule of the Figure 3 game `G_ψ`.
* `Papers.arxiv_2109_08316.cnfReduce`: polynomial-time reduction from `UNSAT` to Büchi /
  absorbing-reachability games.

## Main results

* `Papers.arxiv_2109_08316.cnfReduce_mem_iff`: `cnfReduce φ` is `k`-transducer live (for Büchi,
  parity, and reachability) iff `φ ∈ UNSAT`.
* `Papers.arxiv_2109_08316.computableInPolyTime_cnfReduce`: polynomial-time computability of
  `cnfReduce`.
* `Papers.arxiv_2109_08316.kTransducerLiveBuchi_coNPHard`,
  `Papers.arxiv_2109_08316.kTransducerLiveParity_coNPHard`, and
  `Papers.arxiv_2109_08316.kTransducerLiveReach_coNPHard`: Theorem 4 (`thm:klive_hardness`).
* `Papers.arxiv_2109_08316.kTransducerLiveBuchi_coNPComplete`,
  `Papers.arxiv_2109_08316.kTransducerLiveParity_coNPComplete`, and
  `Papers.arxiv_2109_08316.kTransducerLiveReach_coNPComplete`: co-NP-completeness combining
  Theorems 2 and 4.
-/

public section

namespace Papers.arxiv_2109_08316

open Cslib Cslib.Complexity Cslib.Logic.PL Turing Turing.MultiTapeTM

/-! ### Figure 3 (`fig:co_np`) Reduction from `UNSAT` -/

/-- Whether clause `c` contains literal `(v, pol)`. -/
@[expose]
def cnfClauseHasLit (c : Clause ℕ) (v : ℕ) (pol : Bool) : Bool :=
  c.any fun l => decide (l.1 = v) && decide (l.2 = pol)

/-- `cnfClauseHasLit c v pol = true` iff `(v, pol) ∈ c`. -/
theorem cnfClauseHasLit_eq_true_iff (c : Clause ℕ) (v : ℕ) (pol : Bool) :
    cnfClauseHasLit c v pol = true ↔ (v, pol) ∈ c := by
  simp only [cnfClauseHasLit, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, p⟩, hmem, rfl, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨(v, pol), hmem, rfl, rfl⟩

/-- `P₁` transition rule of the Figure 3 (`main.tex:650-783`) game `G_φ` over distinct variable
list `vs` of length `k > 0`. Vertices `0 .. 2kr - 1` encode `(j, i, sat)` via
`u = 2 * (j * k + i) + sat.toNat`; vertex `2kr` is `P₁`'s paradise (orange, color `1`); vertex
`2kr + 1` is `P₂`'s paradise (green, color `2`). -/
@[expose]
def cnfE1Fn (φ : CNF ℕ) (vs : List ℕ) (u a : ℕ) : ℕ :=
  let k := vs.length
  let r := φ.length
  let p1Win := 2 * k * r
  let p2Win := 2 * k * r + 1
  if u < p1Win then
    let pos := u / 2
    let sat := decide (u % 2 = 1)
    let j := pos / k
    let i := pos % k
    if a = 2 * i || a = 2 * i + 1 then
      let pol := decide (a = 2 * i + 1)
      let sat' := sat || cnfClauseHasLit (φ.getD j []) (vs.getD i 0) pol
      if i + 1 < k then
        2 * (pos + 1) + sat'.toNat
      else if !sat' then
        p2Win
      else if j + 1 < r then
        2 * ((j + 1) * k)
      else
        p1Win
    else
      p2Win
  else if u = p1Win then
    p1Win
  else
    p2Win

/-- Constant 1-vertex losing Büchi game (color `1`) for variable-free satisfiable CNF `[]`. -/
@[expose]
def trivNotLiveGame : FinGameInstance :=
  { numV₁ := 1, numV₂ := 1, numSigma := 1, numGamma := 1, init := 0
    e₁ := [[0]], e₂ := [[0]], color₁ := [1], color₂ := [1], k := 1 }

/-- Constant 1-vertex winning Büchi game (color `2`) for variable-free unsatisfiable CNF `[[]]`. -/
@[expose]
def trivLiveGame : FinGameInstance :=
  { numV₁ := 1, numV₂ := 1, numSigma := 1, numGamma := 1, init := 0
    e₁ := [[0]], e₂ := [[0]], color₁ := [2], color₂ := [2], k := 1 }

/-- Main Figure 3 (`fig:co_np`) game for a CNF formula `φ` with `vs = φ.distinctVars` nonempty. -/
def cnfMainGame (φ : CNF ℕ) (vs : List ℕ) : FinGameInstance :=
  let k := vs.length
  let r := φ.length
  let n := 2 * k * r + 2
  { numV₁ := n
    numV₂ := n
    numSigma := 2 * k
    numGamma := 1
    init := 0
    e₁ := (List.range n).map fun u => (List.range (2 * k)).map fun a => cnfE1Fn φ vs u a
    e₂ := (List.range n).map fun v => [v]
    color₁ := (List.range n).map fun u => if u = 2 * k * r + 1 then 2 else 1
    color₂ := (List.range n).map fun v => if v = 2 * k * r + 1 then 2 else 1
    k := k }

/-- The Figure 3 (`thm:klive_hardness`) reduction `φ ↦ G_φ` from `UNSAT` to `k`-transducer
liveness. -/
def cnfReduce (φ : CNF ℕ) : FinGameInstance :=
  let vs := φ.distinctVars
  if vs.length = 0 then
    if φ.length = 0 then trivNotLiveGame else trivLiveGame
  else
    cnfMainGame φ vs

/-! ### Structural Properties of `cnfMainGame` and `cnfReduce` -/

private lemma cnfMainGame_eq (φ : CNF ℕ) (vs : List ℕ) :
    cnfMainGame φ vs =
      { numV₁ := 2 * vs.length * φ.length + 2
        numV₂ := 2 * vs.length * φ.length + 2
        numSigma := 2 * vs.length
        numGamma := 1
        init := 0
        e₁ := (List.range (2 * vs.length * φ.length + 2)).map fun u =>
          (List.range (2 * vs.length)).map fun a => cnfE1Fn φ vs u a
        e₂ := (List.range (2 * vs.length * φ.length + 2)).map fun v => [v]
        color₁ := (List.range (2 * vs.length * φ.length + 2)).map fun u =>
          if u = 2 * vs.length * φ.length + 1 then 2 else 1
        color₂ := (List.range (2 * vs.length * φ.length + 2)).map fun v =>
          if v = 2 * vs.length * φ.length + 1 then 2 else 1
        k := vs.length } := rfl

private lemma trivNotLiveGame_wellFormed : trivNotLiveGame.WellFormed where
  numV₁_pos := by decide
  numV₂_pos := by decide
  numSigma_pos := by decide
  numGamma_pos := by decide
  init_lt := by decide
  e₁_length := by decide
  e₁_rows := by decide
  e₂_length := by decide
  e₂_rows := by decide
  color₁_length := by decide
  color₂_length := by decide

private lemma trivLiveGame_wellFormed : trivLiveGame.WellFormed where
  numV₁_pos := by decide
  numV₂_pos := by decide
  numSigma_pos := by decide
  numGamma_pos := by decide
  init_lt := by decide
  e₁_length := by decide
  e₁_rows := by decide
  e₂_length := by decide
  e₂_rows := by decide
  color₁_length := by decide
  color₂_length := by decide

private lemma cnfMainGame_wellFormed (φ : CNF ℕ) (vs : List ℕ) (hk : 0 < vs.length) :
    (cnfMainGame φ vs).WellFormed := by
  refine
    { numV₁_pos := by simp [cnfMainGame]
      numV₂_pos := by simp [cnfMainGame]
      numSigma_pos := by simp [cnfMainGame]; omega
      numGamma_pos := by simp [cnfMainGame]
      init_lt := by simp [cnfMainGame]
      e₁_length := by simp [cnfMainGame]
      e₁_rows := ?_
      e₂_length := by simp [cnfMainGame]
      e₂_rows := ?_
      color₁_length := by simp [cnfMainGame]
      color₂_length := by simp [cnfMainGame] }
  · intro row hrow
    simp only [cnfMainGame, List.mem_map, List.mem_range] at hrow
    obtain ⟨u, hu, rfl⟩ := hrow
    refine ⟨by simp [cnfMainGame], fun v hv => ?_⟩
    simp only [List.mem_map, List.mem_range] at hv
    obtain ⟨a, _, rfl⟩ := hv
    simp only [cnfE1Fn, cnfMainGame]
    by_cases hlt : u < 2 * vs.length * φ.length
    · simp only [hlt, ↓reduceIte]
      have hmul : 2 * vs.length * φ.length = 2 * (vs.length * φ.length) := Nat.mul_assoc 2 _ _
      have hpos_lt : u / 2 < vs.length * φ.length := by omega
      split_ifs with hleg hwrap hnsat hjnext
      · have hpos1 : u / 2 + 1 < vs.length * φ.length := by
          have hj_lt : u / 2 / vs.length < φ.length :=
            Nat.div_lt_of_lt_mul (Nat.mul_comm vs.length φ.length ▸ hpos_lt)
          have hdecomp : vs.length * (u / 2 / vs.length) + u / 2 % vs.length = u / 2 :=
            Nat.div_add_mod (u / 2) vs.length
          have hmul2 : (u / 2 / vs.length + 1) * vs.length ≤ φ.length * vs.length :=
            Nat.mul_le_mul_right vs.length hj_lt
          nlinarith
        have hbool : (decide (u % 2 = 1) ||
            cnfClauseHasLit (φ.getD (u / 2 / vs.length) [])
              (vs.getD (u / 2 % vs.length) 0) (decide (a = 2 * (u / 2 % vs.length) + 1))).toNat ≤
            1 := by
          cases decide (u % 2 = 1) ||
            cnfClauseHasLit (φ.getD (u / 2 / vs.length) [])
              (vs.getD (u / 2 % vs.length) 0) (decide (a = 2 * (u / 2 % vs.length) + 1)) <;>
            decide
        omega
      · omega
      · have hmul2 : (u / 2 / vs.length + 1) * vs.length ≤ φ.length * vs.length :=
          Nat.mul_le_mul_right vs.length hjnext.le
        have hcomm : φ.length * vs.length = vs.length * φ.length := Nat.mul_comm _ _
        omega
      · omega
      · omega
    · simp only [hlt, ↓reduceIte]
      split_ifs <;> omega
  · intro row hrow
    simp only [cnfMainGame, List.mem_map, List.mem_range] at hrow
    obtain ⟨v, hv, rfl⟩ := hrow
    refine ⟨by simp [cnfMainGame], fun w hw => ?_⟩
    simp only [List.mem_singleton] at hw
    subst hw
    exact hv

/-- `cnfReduce φ` is always well-formed. -/
theorem cnfReduce_wellFormed (φ : CNF ℕ) : (cnfReduce φ).WellFormed := by
  dsimp only [cnfReduce]
  split_ifs with h0 hr0
  · exact trivNotLiveGame_wellFormed
  · exact trivLiveGame_wellFormed
  · exact cnfMainGame_wellFormed φ φ.distinctVars (by omega)

private lemma cnfMainGame_isBuchi (φ : CNF ℕ) (vs : List ℕ) (hk : 0 < vs.length) :
    ((cnfMainGame φ vs).toParityGame (cnfMainGame_wellFormed φ vs hk)).IsBuchiGame := by
  rw [ParityGame.isBuchiGame_iff]
  constructor <;> intro u
  · rw [FinGameInstance.toParityGame_color₁]
    have hu : u.val < 2 * vs.length * φ.length + 2 := u.isLt
    simp only [cnfMainGame, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hu, Option.map_some, Option.getD_some]
    split_ifs <;> simp
  · rw [FinGameInstance.toParityGame_color₂]
    have hu : u.val < 2 * vs.length * φ.length + 2 := u.isLt
    simp only [cnfMainGame, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hu, Option.map_some, Option.getD_some]
    split_ifs <;> simp

private lemma isBuchiGame_of_eq {g₁ g₂ : FinGameInstance} {h₁ : g₁.WellFormed} {h₂ : g₂.WellFormed}
    (heq : g₁ = g₂) (hB : (g₂.toParityGame h₂).IsBuchiGame) :
    (g₁.toParityGame h₁).IsBuchiGame := by
  subst heq; exact hB

private lemma isAbsorbingTarget_of_eq {g₁ g₂ : FinGameInstance} {h₁ : g₁.WellFormed}
    {h₂ : g₂.WellFormed} (heq : g₁ = g₂) (hA : (g₂.toParityGame h₂).IsAbsorbingTarget) :
    (g₁.toParityGame h₁).IsAbsorbingTarget := by
  subst heq; exact hA

private lemma isKTransducerLiveParity_of_eq {g₁ g₂ : FinGameInstance} {h₁ : g₁.WellFormed}
    {h₂ : g₂.WellFormed} (heq : g₁ = g₂) :
    (g₁.toParityGame h₁).IsKTransducerLiveParity g₁.k ↔
      (g₂.toParityGame h₂).IsKTransducerLiveParity g₂.k := by
  subst heq; rfl

private lemma trivNotLiveGame_isBuchi :
    (trivNotLiveGame.toParityGame trivNotLiveGame_wellFormed).IsBuchiGame := by
  rw [ParityGame.isBuchiGame_iff]
  constructor <;> intro u
  · have h0 : u.val = 0 := by have := u.isLt; simp [trivNotLiveGame] at this; omega
    left; rw [FinGameInstance.toParityGame_color₁, h0]; rfl
  · have h0 : u.val = 0 := by have := u.isLt; simp [trivNotLiveGame] at this; omega
    left; rw [FinGameInstance.toParityGame_color₂, h0]; rfl

private lemma trivLiveGame_isBuchi :
    (trivLiveGame.toParityGame trivLiveGame_wellFormed).IsBuchiGame := by
  rw [ParityGame.isBuchiGame_iff]
  constructor <;> intro u
  · have h0 : u.val = 0 := by have := u.isLt; simp [trivLiveGame] at this; omega
    right; rw [FinGameInstance.toParityGame_color₁, h0]; rfl
  · have h0 : u.val = 0 := by have := u.isLt; simp [trivLiveGame] at this; omega
    right; rw [FinGameInstance.toParityGame_color₂, h0]; rfl

/-- `cnfReduce φ` is always a Büchi game (`F : V → {1, 2}`). -/
theorem cnfReduce_isBuchi (φ : CNF ℕ) :
    ((cnfReduce φ).toParityGame (cnfReduce_wellFormed φ)).IsBuchiGame := by
  by_cases h0 : φ.distinctVars.length = 0
  · by_cases hr0 : φ.length = 0
    · exact isBuchiGame_of_eq (h₂ := trivNotLiveGame_wellFormed)
        (by simp [cnfReduce, h0, hr0]) trivNotLiveGame_isBuchi
    · exact isBuchiGame_of_eq (h₂ := trivLiveGame_wellFormed)
        (by simp [cnfReduce, h0, hr0]) trivLiveGame_isBuchi
  · exact isBuchiGame_of_eq (h₂ := cnfMainGame_wellFormed φ φ.distinctVars (by omega))
      (by simp [cnfReduce, h0]) (cnfMainGame_isBuchi φ φ.distinctVars (by omega))

private lemma cnfMainGame_e₁_val (φ : CNF ℕ) (vs : List ℕ) (hk : 0 < vs.length)
    (u : Fin (cnfMainGame φ vs).numV₁) (a : Fin (cnfMainGame φ vs).numSigma) :
    (((cnfMainGame φ vs).toParityGame (cnfMainGame_wellFormed φ vs hk)).e₁ u a).val =
      cnfE1Fn φ vs u.val a.val := by
  rw [FinGameInstance.toParityGame_e₁_val]
  have hu : u.val < 2 * vs.length * φ.length + 2 := u.isLt
  have ha : a.val < 2 * vs.length := a.isLt
  simp [cnfMainGame, List.getD_eq_getElem?_getD, List.getElem?_range hu, List.getElem?_range ha]

private lemma cnfMainGame_e₂_val (φ : CNF ℕ) (vs : List ℕ) (hk : 0 < vs.length)
    (v : Fin (cnfMainGame φ vs).numV₂) (b : Fin (cnfMainGame φ vs).numGamma) :
    (((cnfMainGame φ vs).toParityGame (cnfMainGame_wellFormed φ vs hk)).e₂ v b).val = v.val := by
  rw [FinGameInstance.toParityGame_e₂_val]
  have hv : v.val < 2 * vs.length * φ.length + 2 := v.isLt
  have hb : b.val = 0 := by have := b.isLt; simp only [cnfMainGame] at this; omega
  simp [cnfMainGame, hb, List.getD_eq_getElem?_getD, List.getElem?_range hv]

private lemma cnfMainGame_color₁ (φ : CNF ℕ) (vs : List ℕ) (hk : 0 < vs.length)
    (u : Fin (cnfMainGame φ vs).numV₁) :
    ((cnfMainGame φ vs).toParityGame (cnfMainGame_wellFormed φ vs hk)).color₁ u =
      if u.val = 2 * vs.length * φ.length + 1 then 2 else 1 := by
  rw [FinGameInstance.toParityGame_color₁]
  have hu : u.val < 2 * vs.length * φ.length + 2 := u.isLt
  simp [cnfMainGame, List.getD_eq_getElem?_getD, List.getElem?_range hu]

private lemma cnfMainGame_color₂ (φ : CNF ℕ) (vs : List ℕ) (hk : 0 < vs.length)
    (v : Fin (cnfMainGame φ vs).numV₂) :
    ((cnfMainGame φ vs).toParityGame (cnfMainGame_wellFormed φ vs hk)).color₂ v =
      if v.val = 2 * vs.length * φ.length + 1 then 2 else 1 := by
  rw [FinGameInstance.toParityGame_color₂]
  have hv : v.val < 2 * vs.length * φ.length + 2 := v.isLt
  simp [cnfMainGame, List.getD_eq_getElem?_getD, List.getElem?_range hv]

private lemma cnfE1Fn_p1Win (φ : CNF ℕ) (vs : List ℕ) (a : ℕ) :
    cnfE1Fn φ vs (2 * vs.length * φ.length) a = 2 * vs.length * φ.length := by
  simp [cnfE1Fn]

private lemma cnfE1Fn_p2Win (φ : CNF ℕ) (vs : List ℕ) (a : ℕ) :
    cnfE1Fn φ vs (2 * vs.length * φ.length + 1) a = 2 * vs.length * φ.length + 1 := by
  simp only [cnfE1Fn]
  have h1 : ¬(2 * vs.length * φ.length + 1 < 2 * vs.length * φ.length) := by omega
  have h2 : 2 * vs.length * φ.length + 1 ≠ 2 * vs.length * φ.length := by omega
  simp only [h1, h2, ↓reduceIte]

private lemma cnfMainGame_isAbsorbing (φ : CNF ℕ) (vs : List ℕ) (hk : 0 < vs.length) :
    ((cnfMainGame φ vs).toParityGame (cnfMainGame_wellFormed φ vs hk)).IsAbsorbingTarget := by
  rw [ParityGame.isAbsorbingTarget_iff]
  constructor
  · intro u a hu
    rw [cnfMainGame_color₁ φ vs hk] at hu
    have hu_eq : u.val = 2 * vs.length * φ.length + 1 := by
      by_contra hne; simp [hne] at hu
    rw [cnfMainGame_color₂ φ vs hk, cnfMainGame_e₁_val φ vs hk, hu_eq, cnfE1Fn_p2Win]
    simp
  · intro v b hv
    rw [cnfMainGame_color₂ φ vs hk] at hv
    have hv_eq : v.val = 2 * vs.length * φ.length + 1 := by
      by_contra hne; simp [hne] at hv
    rw [cnfMainGame_color₁ φ vs hk, cnfMainGame_e₂_val φ vs hk, hv_eq]
    simp

private lemma trivNotLiveGame_isAbsorbing :
    (trivNotLiveGame.toParityGame trivNotLiveGame_wellFormed).IsAbsorbingTarget := by
  rw [ParityGame.isAbsorbingTarget_iff]
  constructor <;> intro u _ hu
  · have h0 : u.val = 0 := by have := u.isLt; simp [trivNotLiveGame] at this; omega
    rw [FinGameInstance.toParityGame_color₁, h0] at hu
    exact absurd hu (by decide)
  · have h0 : u.val = 0 := by have := u.isLt; simp [trivNotLiveGame] at this; omega
    rw [FinGameInstance.toParityGame_color₂, h0] at hu
    exact absurd hu (by decide)

private lemma trivLiveGame_isAbsorbing :
    (trivLiveGame.toParityGame trivLiveGame_wellFormed).IsAbsorbingTarget := by
  rw [ParityGame.isAbsorbingTarget_iff]
  constructor
  · intro u a _
    have h0 : ((trivLiveGame.toParityGame trivLiveGame_wellFormed).e₁ u a).val = 0 := by
      have hlt : ((trivLiveGame.toParityGame trivLiveGame_wellFormed).e₁ u a).val < 1 :=
        ((trivLiveGame.toParityGame trivLiveGame_wellFormed).e₁ u a).isLt
      omega
    rw [FinGameInstance.toParityGame_color₂, h0]; rfl
  · intro v b _
    have h0 : ((trivLiveGame.toParityGame trivLiveGame_wellFormed).e₂ v b).val = 0 := by
      have hlt : ((trivLiveGame.toParityGame trivLiveGame_wellFormed).e₂ v b).val < 1 :=
        ((trivLiveGame.toParityGame trivLiveGame_wellFormed).e₂ v b).isLt
      omega
    rw [FinGameInstance.toParityGame_color₁, h0]; rfl

/-- `cnfReduce φ` has an absorbing color-`2` target, so parity, Büchi, and reachability liveness
all coincide on `cnfReduce φ`. -/
theorem cnfReduce_isAbsorbing (φ : CNF ℕ) :
    ((cnfReduce φ).toParityGame (cnfReduce_wellFormed φ)).IsAbsorbingTarget := by
  by_cases h0 : φ.distinctVars.length = 0
  · by_cases hr0 : φ.length = 0
    · exact isAbsorbingTarget_of_eq (h₂ := trivNotLiveGame_wellFormed)
        (by simp [cnfReduce, h0, hr0]) trivNotLiveGame_isAbsorbing
    · exact isAbsorbingTarget_of_eq (h₂ := trivLiveGame_wellFormed)
        (by simp [cnfReduce, h0, hr0]) trivLiveGame_isAbsorbing
  · exact isAbsorbingTarget_of_eq (h₂ := cnfMainGame_wellFormed φ φ.distinctVars (by omega))
      (by simp [cnfReduce, h0]) (cnfMainGame_isAbsorbing φ φ.distinctVars (by omega))

/-! ### Correctness of the Figure 3 Reduction (`φ ∈ UNSAT ↔ cnfReduce φ` is `k`-Transducer Live) -/

private lemma cnfE1Fn_step (φ : CNF ℕ) (vs : List ℕ) {pos : ℕ}
    (hpos : pos < vs.length * φ.length) (sat : Bool) (a : ℕ) :
    cnfE1Fn φ vs (2 * pos + sat.toNat) a =
      if (decide (a = 2 * (pos % vs.length)) || decide (a = 2 * (pos % vs.length) + 1)) = true then
        if pos % vs.length + 1 < vs.length then
          2 * (pos + 1) +
            (sat || cnfClauseHasLit (φ.getD (pos / vs.length) []) (vs.getD (pos % vs.length) 0)
              (decide (a = 2 * (pos % vs.length) + 1))).toNat
        else if !(sat || cnfClauseHasLit (φ.getD (pos / vs.length) [])
            (vs.getD (pos % vs.length) 0) (decide (a = 2 * (pos % vs.length) + 1))) then
          2 * vs.length * φ.length + 1
        else if pos / vs.length + 1 < φ.length then
          2 * ((pos / vs.length + 1) * vs.length)
        else 2 * vs.length * φ.length
      else 2 * vs.length * φ.length + 1 := by
  simp only [cnfE1Fn]
  have hmul : 2 * vs.length * φ.length = 2 * (vs.length * φ.length) := Nat.mul_assoc 2 _ _
  have hsat : sat.toNat ≤ 1 := by cases sat <;> decide
  have hlt : 2 * pos + sat.toNat < 2 * vs.length * φ.length := by omega
  have hdiv : (2 * pos + sat.toNat) / 2 = pos := by cases sat <;> simp; omega
  have hmod : decide ((2 * pos + sat.toNat) % 2 = 1) = sat := by cases sat <;> simp
  simp only [hlt, ↓reduceIte, hdiv, hmod]

private lemma pos_clauses_of_pos_distinctVars (φ : CNF ℕ) (hk : 0 < φ.distinctVars.length) :
    0 < φ.length := by
  by_contra hr0
  have hnil : φ = [] := List.length_eq_zero_iff.mp (by omega)
  subst hnil
  have h0 : (CNF.distinctVars ([] : CNF ℕ)).length = 0 := by
    rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
    intro v hv
    rw [CNF.mem_distinctVars] at hv
    simp [CNF.vars] at hv
  omega

private theorem cnfMainGame_not_live_of_sat (φ : CNF ℕ) (hk : 0 < φ.distinctVars.length)
    (hsat : φ.Satisfiable) :
    ¬((cnfMainGame φ φ.distinctVars).toParityGame
      (cnfMainGame_wellFormed φ φ.distinctVars hk)).IsKTransducerLiveParity
      φ.distinctVars.length := by
  set vs := φ.distinctVars
  have hwf := cnfMainGame_wellFormed φ vs hk
  let G := (cnfMainGame φ vs).toParityGame hwf
  have hr : 0 < φ.length := pos_clauses_of_pos_distinctVars φ hk
  have : Nonempty (Fin (cnfMainGame φ vs).numGamma) := ⟨⟨0, hwf.numGamma_pos⟩⟩
  rw [isKTransducerLiveParity_iff_forall_productWinning]
  obtain ⟨σ, hσ⟩ := hsat
  let T : KTransducer (Fin (cnfMainGame φ vs).numSigma)
      (Fin (cnfMainGame φ vs).numGamma) vs.length :=
    { start := ⟨0, hk⟩
      tr m _ := ⟨(m.val + 1) % vs.length, Nat.mod_lt _ hk⟩
      label m :=
        ⟨2 * m.val + (σ (vs.getD m.val 0)).toNat, by
          simp only [cnfMainGame]
          cases σ (vs.getD m.val 0) <;> (dsimp; omega)⟩ }
  intro hlive
  have hwin := hlive T (G.init, T.start) ((productReachable_iff G T _).mpr ⟨[], rfl⟩)
  rw [productWinning_iff] at hwin
  obtain ⟨bs, hbs⟩ := hwin
  have hmtr : ∀ t : ℕ, (T.mtr T.start ((bs.take t))).val = t % vs.length := by
    intro t
    induction t with
    | zero => simp [T, Cslib.FLTS.mtr]
    | succ t ih =>
      rw [ωSequence.take_succ', Cslib.FLTS.mtr_concat_eq]
      change ((T.mtr T.start (bs.take t)).val + 1) % vs.length = (t + 1) % vs.length
      rw [ih, Nat.mod_add_mod]
  let satPrefix (j : ℕ) : ℕ → Bool :=
    Nat.rec false fun i acc =>
      acc || cnfClauseHasLit (φ.getD j []) (vs.getD i 0) (σ (vs.getD i 0))
  have hsatPrefix_k : ∀ j < φ.length, satPrefix j vs.length = true := by
    intro j hj
    have hcj : (φ[j]'hj).eval σ = true := by
      simp only [CNF.eval, List.all_eq_true] at hσ
      exact hσ _ (List.getElem_mem hj)
    simp only [Clause.eval, List.any_eq_true] at hcj
    obtain ⟨⟨v, p⟩, hlmem, hleval⟩ := hcj
    have hv_vars : v ∈ φ.vars := by
      simp only [CNF.vars, List.mem_map, List.mem_flatten]
      exact ⟨(v, p), ⟨φ[j]'hj, List.getElem_mem hj, hlmem⟩, rfl⟩
    have hv_vs : v ∈ vs := CNF.mem_distinctVars.mpr hv_vars
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hv_vs
    have hget_v : vs.getD idx 0 = v := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some, hidx_eq]
    have hget_j : φ.getD j [] = φ[j]'hj := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have hp_eq : σ v = p := by simpa [Literal.eval] using hleval
    have hmono : ∀ t, idx + 1 ≤ t → satPrefix j t = true := by
      intro t ht
      induction t with
      | zero => omega
      | succ t ih =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | hlt
        · simp only [satPrefix, Bool.or_eq_true]
          right
          rw [hget_j, hget_v, hp_eq, cnfClauseHasLit_eq_true_iff]
          exact hlmem
        · simp only [satPrefix, Bool.or_eq_true]
          left; exact ih hlt
    exact hmono vs.length hidx_lt
  have he1 : ∀ u a, (G.e₁ u a).val = cnfE1Fn φ vs u.val a.val := cnfMainGame_e₁_val φ vs hk
  have he2 : ∀ v b, (G.e₂ v b).val = v.val := cnfMainGame_e₂_val φ vs hk
  have hc1 : ∀ u, G.color₁ u = if u.val = 2 * vs.length * φ.length + 1 then 2 else 1 :=
    cnfMainGame_color₁ φ vs hk
  have hc2 : ∀ v, G.color₂ v = if v.val = 2 * vs.length * φ.length + 1 then 2 else 1 :=
    cnfMainGame_color₂ φ vs hk
  have hinit0 : G.init.val = 0 := by
    rw [FinGameInstance.toParityGame_init_val]; rfl
  have hclause_run : ∀ j ≤ φ.length,
      (productRun G T (G.init, T.start) (bs.take (j * vs.length))).1.val =
        if j < φ.length then 2 * (j * vs.length) else 2 * vs.length * φ.length := by
    intro j hj
    induction j with
    | zero =>
      simp only [Nat.zero_mul, ωSequence.take_zero, productRun_nil, hr, ↓reduceIte, hinit0]
    | succ j ih =>
      have hj_lt : j < φ.length := by omega
      have hstart_j : (productRun G T (G.init, T.start) (bs.take (j * vs.length))).1.val =
          2 * (j * vs.length) := by simpa [hj_lt] using ih (by omega)
      have hinner : ∀ i < vs.length,
          (productRun G T (G.init, T.start) (bs.take (j * vs.length + i))).1.val =
            2 * (j * vs.length + i) + (satPrefix j i).toNat := by
        intro i hi
        induction i with
        | zero => simpa [satPrefix] using hstart_j
        | succ i ihi =>
          have hi_lt : i < vs.length := by omega
          have hprev := ihi hi_lt
          rw [show j * vs.length + (i + 1) = (j * vs.length + i) + 1 by omega,
            ωSequence.take_succ', productRun_append, productRun_cons, productRun_nil]
          simp only [productStep_eq, he2, he1, hprev]
          have hm_val : (productRun G T (G.init, T.start) (bs.take (j * vs.length + i))).2.val =
              i := by
            rw [productRun_eq_pair, hmtr, Nat.add_comm, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt hi_lt]
          have hlab : (T.label (productRun G T (G.init, T.start)
              (bs.take (j * vs.length + i))).2).val =
              2 * i + (σ (vs.getD i 0)).toNat := by
            simp only [T, hm_val]
          have hpos_lt : j * vs.length + i < vs.length * φ.length := by
            have hmul : (j + 1) * vs.length ≤ φ.length * vs.length :=
              Nat.mul_le_mul_right vs.length hj_lt
            nlinarith
          rw [hlab, cnfE1Fn_step φ vs hpos_lt]
          have hmod_i : (j * vs.length + i) % vs.length = i := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi_lt]
          have hdiv_i : (j * vs.length + i) / vs.length = j := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hi_lt, Nat.zero_add]
          have hleg : (decide (2 * i + (σ (vs.getD i 0)).toNat = 2 * i) ||
              decide (2 * i + (σ (vs.getD i 0)).toNat = 2 * i + 1)) = true := by
            cases σ (vs.getD i 0) <;> simp
          have hpol : decide (2 * i + (σ (vs.getD i 0)).toNat = 2 * i + 1) =
              σ (vs.getD i 0) := by
            cases σ (vs.getD i 0) <;> simp
          rw [hmod_i, hdiv_i, hleg]
          simp only [↓reduceIte, hpol, hi, satPrefix, Nat.add_assoc]
      have hkm1 : vs.length - 1 < vs.length := by omega
      have hprev := hinner (vs.length - 1) hkm1
      have hstep_end : (j + 1) * vs.length = (j * vs.length + (vs.length - 1)) + 1 := by
        have : (j + 1) * vs.length = j * vs.length + vs.length := by ring
        omega
      rw [hstep_end, ωSequence.take_succ', productRun_append, productRun_cons, productRun_nil]
      simp only [productStep_eq, he2, he1, hprev]
      have hm_val : (productRun G T (G.init, T.start)
          (bs.take (j * vs.length + (vs.length - 1)))).2.val = vs.length - 1 := by
        rw [productRun_eq_pair, hmtr, Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hkm1]
      have hlab : (T.label (productRun G T (G.init, T.start)
          (bs.take (j * vs.length + (vs.length - 1)))).2).val =
          2 * (vs.length - 1) + (σ (vs.getD (vs.length - 1) 0)).toNat := by
        simp only [T, hm_val]
      have hpos_lt : j * vs.length + (vs.length - 1) < vs.length * φ.length := by
        have hmul : (j + 1) * vs.length ≤ φ.length * vs.length :=
          Nat.mul_le_mul_right vs.length hj_lt
        nlinarith
      rw [hlab, cnfE1Fn_step φ vs hpos_lt]
      have hmod_l : (j * vs.length + (vs.length - 1)) % vs.length = vs.length - 1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hkm1]
      have hdiv_l : (j * vs.length + (vs.length - 1)) / vs.length = j := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hkm1, Nat.zero_add]
      have hleg : (decide (2 * (vs.length - 1) + (σ (vs.getD (vs.length - 1) 0)).toNat =
            2 * (vs.length - 1)) ||
          decide (2 * (vs.length - 1) + (σ (vs.getD (vs.length - 1) 0)).toNat =
            2 * (vs.length - 1) + 1)) = true := by
        cases σ (vs.getD (vs.length - 1) 0) <;> simp
      have hpol : decide (2 * (vs.length - 1) + (σ (vs.getD (vs.length - 1) 0)).toNat =
          2 * (vs.length - 1) + 1) = σ (vs.getD (vs.length - 1) 0) := by
        cases σ (vs.getD (vs.length - 1) 0) <;> simp
      have hnot_lt : ¬(vs.length - 1 + 1 < vs.length) := by omega
      have hsat_fin : (satPrefix j (vs.length - 1) ||
          cnfClauseHasLit (φ.getD j []) (vs.getD (vs.length - 1) 0)
            (σ (vs.getD (vs.length - 1) 0))) = true := by
        have hs := hsatPrefix_k j hj_lt
        rw [show vs.length = (vs.length - 1) + 1 by omega] at hs
        simpa [satPrefix] using hs
      rw [hmod_l, hdiv_l, hleg]
      simp only [↓reduceIte, hpol, hnot_lt, hsat_fin, Bool.not_true, Bool.false_eq_true, hstep_end]
  have hp1_from : ∀ t : ℕ,
      (productRun G T (G.init, T.start) (bs.take (φ.length * vs.length + t))).1.val =
        2 * vs.length * φ.length := by
    intro t
    induction t with
    | zero => simpa using hclause_run φ.length le_rfl
    | succ t ih =>
      rw [show φ.length * vs.length + (t + 1) = (φ.length * vs.length + t) + 1 by omega,
        ωSequence.take_succ', productRun_append, productRun_cons, productRun_nil]
      simp only [productStep_eq, he2, he1, ih, cnfE1Fn_p1Win]
  rw [G.parityWins_playFrom_iff_stepColor] at hbs
  obtain ⟨c, hcEven, hcInf, _⟩ := hbs
  obtain ⟨n, hn_ge, hn_eq⟩ := Filter.frequently_atTop.mp hcInf (φ.length * vs.length)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn_ge
  have hr_eq := productRun_eq_pair G T G.init T.start (bs.take (φ.length * vs.length + t))
  have hcol1 : G.stepColorSeq G.init (productWord T T.start bs) (φ.length * vs.length + t) = 1 := by
    rw [ParityGame.stepColorSeq_apply, take_productWord, productWord_apply,
      ParityGame.stepColor_eq_max]
    have hu_eq : (G.runFrom₁ G.init (productWordFin T T.start
        (bs.take (φ.length * vs.length + t)))).val = 2 * vs.length * φ.length := by
      have h1 := congrArg Prod.fst hr_eq
      dsimp only at h1
      rw [← h1]
      exact hp1_from t
    rw [hc1, hc2, he1, hu_eq, cnfE1Fn_p1Win]
    simp
  change G.stepColorSeq G.init (productWord T T.start bs) (φ.length * vs.length + t) = c at hn_eq
  rw [hcol1] at hn_eq
  subst hn_eq
  exact absurd hcEven (by decide)

private theorem cnfMainGame_live_of_unsat (φ : CNF ℕ) (hk : 0 < φ.distinctVars.length)
    (hunsat : ¬φ.Satisfiable) :
    ((cnfMainGame φ φ.distinctVars).toParityGame
      (cnfMainGame_wellFormed φ φ.distinctVars hk)).IsKTransducerLiveParity
      φ.distinctVars.length := by
  set vs := φ.distinctVars
  have hwf := cnfMainGame_wellFormed φ vs hk
  let G := (cnfMainGame φ vs).toParityGame hwf
  have hr : 0 < φ.length := pos_clauses_of_pos_distinctVars φ hk
  have : Nonempty (Fin (cnfMainGame φ vs).numGamma) := ⟨⟨0, hwf.numGamma_pos⟩⟩
  let b0 : Fin (cnfMainGame φ vs).numGamma := ⟨0, hwf.numGamma_pos⟩
  have hb_eq0 : ∀ b : Fin (cnfMainGame φ vs).numGamma, b = b0 := fun b =>
    Fin.ext (by
      have hlt := b.isLt
      simp only [cnfMainGame] at hlt
      change b.val = 0
      omega)
  rw [isKTransducerLiveParity_iff_forall_productWinning]
  intro T um hreach
  rw [productReachable_iff] at hreach
  obtain ⟨bs₀, hbs₀⟩ := hreach
  let bsConst : ωSequence (Fin (cnfMainGame φ vs).numGamma) := ωSequence.const b0
  have hbs₀_eq : bs₀ = List.replicate bs₀.length b0 := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp [hb_eq0]
  have hrun_rep : ∀ t : ℕ, productRun G T (G.init, T.start) (List.replicate t b0) =
      productRun G T (G.init, T.start) (bsConst.take t) := fun t => by
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi _
    simp [bsConst, ωSequence.take_get]
  have he1 : ∀ u a, (G.e₁ u a).val = cnfE1Fn φ vs u.val a.val := cnfMainGame_e₁_val φ vs hk
  have he2 : ∀ v b, (G.e₂ v b).val = v.val := cnfMainGame_e₂_val φ vs hk
  have hc1 : ∀ u, G.color₁ u = if u.val = 2 * vs.length * φ.length + 1 then 2 else 1 :=
    cnfMainGame_color₁ φ vs hk
  have hc2 : ∀ v, G.color₂ v = if v.val = 2 * vs.length * φ.length + 1 then 2 else 1 :=
    cnfMainGame_color₂ φ vs hk
  have hinit0 : G.init.val = 0 := by
    rw [FinGameInstance.toParityGame_init_val]; rfl
  -- Show the unique trajectory from `(G.init, T.start)` hits `p2Win` (absorbing color 2).
  have hhits_p2 : ∃ t : ℕ,
      (productRun G T (G.init, T.start) (bsConst.take t)).1.val = 2 * vs.length * φ.length + 1 := by
    by_contra hno
    push Not at hno
    let mSeq : ℕ → Fin vs.length := fun t => T.mtr T.start (bsConst.take t)
    have hm_succ : ∀ t, mSeq (t + 1) = T.tr (mSeq t) b0 := fun t => by
      dsimp only [mSeq]
      rw [ωSequence.take_succ', Cslib.FLTS.mtr_concat_eq]
      rfl
    have hrun_snd : ∀ t, (productRun G T (G.init, T.start) (bsConst.take t)).2 = mSeq t :=
      fun t => by rw [productRun_eq_pair]
    have hstep_val : ∀ t,
        (productRun G T (G.init, T.start) (bsConst.take (t + 1))).1.val =
          cnfE1Fn φ vs (productRun G T (G.init, T.start) (bsConst.take t)).1.val
            (T.label (mSeq t)).val := fun t => by
      rw [ωSequence.take_succ', productRun_append, productRun_cons, productRun_nil]
      simp only [productStep_eq, he2, he1, hrun_snd]
    -- First clause: legal actions force `mSeq 0, ..., mSeq (k-1)` to have distinct labels.
    have hc0 : ∀ i ≤ vs.length,
        (i < vs.length →
          ∃ sat : Bool, (productRun G T (G.init, T.start) (bsConst.take i)).1.val =
            2 * i + sat.toNat) ∧
        ∀ p < i, (T.label (mSeq p)).val = 2 * p ∨ (T.label (mSeq p)).val = 2 * p + 1 := by
      intro i hi
      induction i with
      | zero =>
        refine ⟨fun _ => ⟨false, by simpa using hinit0⟩, fun p hp => by omega⟩
      | succ i ih =>
        have hi_lt : i < vs.length := by omega
        obtain ⟨hcur, hprev⟩ := ih (by omega)
        obtain ⟨sat, hsat⟩ := hcur hi_lt
        have hpos_lt : i < vs.length * φ.length :=
          lt_of_lt_of_le hi_lt (Nat.le_mul_of_pos_right _ hr)
        have hstep := hstep_val i
        rw [hsat, cnfE1Fn_step φ vs hpos_lt, Nat.mod_eq_of_lt hi_lt,
          Nat.div_eq_of_lt hi_lt] at hstep
        have hleg_i : (T.label (mSeq i)).val = 2 * i ∨ (T.label (mSeq i)).val = 2 * i + 1 := by
          by_contra hnot
          have hne1 : (T.label (mSeq i)).val ≠ 2 * i := fun h => hnot (Or.inl h)
          have hne2 : (T.label (mSeq i)).val ≠ 2 * i + 1 := fun h => hnot (Or.inr h)
          simp only [hne1, hne2, decide_false, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte] at hstep
          exact hno (i + 1) hstep
        refine ⟨fun hi1 => ?_, fun p hp => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
          · exact hprev p hlt
          · exact hleg_i⟩
        have hlegB : (decide ((T.label (mSeq i)).val = 2 * i) ||
            decide ((T.label (mSeq i)).val = 2 * i + 1)) = true := by
          rcases hleg_i with h | h <;> simp [h]
        rw [hlegB] at hstep
        simp only [↓reduceIte, hi1] at hstep
        exact ⟨_, hstep⟩
    have hc0_leg : ∀ i < vs.length,
        (T.label (mSeq i)).val = 2 * i ∨ (T.label (mSeq i)).val = 2 * i + 1 :=
      (hc0 vs.length le_rfl).2
    -- Injectivity (hence surjectivity) of `mSeq` on `Fin vs.length`.
    have hm_inj : Function.Injective (fun i : Fin vs.length => mSeq i.val) := by
      intro i₁ i₂ heq
      have hlab : (T.label (mSeq i₁.val)).val = (T.label (mSeq i₂.val)).val :=
        congrArg (fun m => (T.label m).val) heq
      have h1 := hc0_leg i₁.val i₁.isLt
      have h2 := hc0_leg i₂.val i₂.isLt
      apply Fin.ext; omega
    have hm_surj : Function.Surjective (fun i : Fin vs.length => mSeq i.val) :=
      Finite.injective_iff_surjective.mp hm_inj
    -- Truth assignment induced by the `k` distinct states `mSeq 0, ..., mSeq (k - 1)`.
    let σ : ℕ → Bool := fun v =>
      if hv : v ∈ vs then
        let i := vs.idxOf v
        decide ((T.label (mSeq i)).val = 2 * i + 1)
      else false
    have hσ_get : ∀ i (hi : i < vs.length),
        σ (vs.getD i 0) = decide ((T.label (mSeq i)).val = 2 * i + 1) := by
      intro i hi
      have hget : vs.getD i 0 = vs[i]'hi := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have hmem : vs[i]'hi ∈ vs := List.getElem_mem hi
      have hidx : vs.idxOf (vs[i]'hi) = i :=
        List.Nodup.idxOf_getElem (CNF.nodup_distinctVars φ) i hi
      simp only [σ, hget, hmem, ↓reduceDIte, hidx]
    -- Show every clause `j < φ.length` starts at `2 * (j * k)` with `mSeq (j * k) = mSeq 0` and
    -- is satisfied by `σ`.
    have hall_clauses : ∀ j ≤ φ.length,
        (j < φ.length →
          (productRun G T (G.init, T.start) (bsConst.take (j * vs.length))).1.val =
            2 * (j * vs.length) ∧
          mSeq (j * vs.length) = mSeq 0) ∧
        ∀ j' < j, (φ.getD j' []).eval σ = true := by
      intro j hj
      induction j with
      | zero =>
        refine ⟨fun _ => ⟨by simpa using hinit0, by rw [Nat.zero_mul]⟩, fun _ h => by omega⟩
      | succ j ih =>
        have hj_lt : j < φ.length := by omega
        obtain ⟨hcur, hprev⟩ := ih (by omega)
        obtain ⟨hstart_j, hm_j⟩ := hcur hj_lt
        have hm_clause : ∀ i < vs.length, mSeq (j * vs.length + i) = mSeq i := by
          intro i hi
          induction i with
          | zero => simpa using hm_j
          | succ i ihi =>
            rw [show j * vs.length + (i + 1) = (j * vs.length + i) + 1 by omega,
              hm_succ, ihi (by omega), ← hm_succ]
        have hinner : ∀ i < vs.length,
            ∃ sat : Bool,
              (productRun G T (G.init, T.start) (bsConst.take (j * vs.length + i))).1.val =
                2 * (j * vs.length + i) + sat.toNat ∧
              (sat = true → (φ.getD j []).eval σ = true) := by
          intro i hi
          induction i with
          | zero =>
            exact ⟨false, by simpa using hstart_j, fun h => by cases h⟩
          | succ i ihi =>
            have hi_lt : i < vs.length := by omega
            obtain ⟨sat, hsat, hsat_ev⟩ := ihi hi_lt
            have hstep := hstep_val (j * vs.length + i)
            have hpos_lt : j * vs.length + i < vs.length * φ.length := by
              have hmul : (j + 1) * vs.length ≤ φ.length * vs.length :=
                Nat.mul_le_mul_right vs.length hj_lt
              nlinarith
            rw [hsat, hm_clause i hi_lt, cnfE1Fn_step φ vs hpos_lt] at hstep
            have hmod_i : (j * vs.length + i) % vs.length = i := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi_lt]
            have hdiv_i : (j * vs.length + i) / vs.length = j := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hi_lt, Nat.zero_add]
            have hleg := hc0_leg i hi_lt
            have hlegB : (decide ((T.label (mSeq i)).val = 2 * i) ||
                decide ((T.label (mSeq i)).val = 2 * i + 1)) = true := by
              rcases hleg with h | h <;> simp [h]
            rw [hmod_i, hdiv_i, hlegB] at hstep
            simp only [↓reduceIte, hi] at hstep
            refine ⟨_, by rwa [show j * vs.length + (i + 1) = (j * vs.length + i) + 1 by omega],
              fun htrue => ?_⟩
            simp only [Bool.or_eq_true] at htrue
            rcases htrue with hs | hlit
            · exact hsat_ev hs
            · rw [cnfClauseHasLit_eq_true_iff] at hlit
              simp only [Clause.eval, List.any_eq_true]
              refine ⟨(vs.getD i 0, decide ((T.label (mSeq i)).val = 2 * i + 1)), hlit, ?_⟩
              rw [Literal.eval, hσ_get i hi_lt]
              simp
        have hkm1 : vs.length - 1 < vs.length := by omega
        obtain ⟨sat, hsat, hsat_ev⟩ := hinner (vs.length - 1) hkm1
        have hstep_end : (j + 1) * vs.length = (j * vs.length + (vs.length - 1)) + 1 := by
          have : (j + 1) * vs.length = j * vs.length + vs.length := by ring
          omega
        have hstep := hstep_val (j * vs.length + (vs.length - 1))
        have hpos_lt : j * vs.length + (vs.length - 1) < vs.length * φ.length := by
          have hmul : (j + 1) * vs.length ≤ φ.length * vs.length :=
            Nat.mul_le_mul_right vs.length hj_lt
          nlinarith
        rw [← hstep_end] at hstep
        rw [hsat, hm_clause (vs.length - 1) hkm1, cnfE1Fn_step φ vs hpos_lt] at hstep
        have hmod_l : (j * vs.length + (vs.length - 1)) % vs.length = vs.length - 1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hkm1]
        have hdiv_l : (j * vs.length + (vs.length - 1)) / vs.length = j := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hkm1, Nat.zero_add]
        have hleg := hc0_leg (vs.length - 1) hkm1
        have hlegB : (decide ((T.label (mSeq (vs.length - 1))).val = 2 * (vs.length - 1)) ||
            decide ((T.label (mSeq (vs.length - 1))).val = 2 * (vs.length - 1) + 1)) = true := by
          rcases hleg with h | h <;> simp [h]
        have hnot_lt : ¬(vs.length - 1 + 1 < vs.length) := by omega
        rw [hmod_l, hdiv_l, hlegB] at hstep
        simp only [↓reduceIte, hnot_lt] at hstep
        set sat' := sat || cnfClauseHasLit (φ.getD j []) (vs.getD (vs.length - 1) 0)
          (decide ((T.label (mSeq (vs.length - 1))).val = 2 * (vs.length - 1) + 1))
        have hsat'_true : sat' = true := by
          by_contra hsf
          have hsf' : sat' = false := Bool.eq_false_iff.mpr hsf
          simp only [hsf', Bool.not_false, ↓reduceIte] at hstep
          exact hno ((j + 1) * vs.length) hstep
        have hcj_true : (φ.getD j []).eval σ = true := by
          simp only [sat', Bool.or_eq_true] at hsat'_true
          rcases hsat'_true with hs | hlit
          · exact hsat_ev hs
          · rw [cnfClauseHasLit_eq_true_iff] at hlit
            simp only [Clause.eval, List.any_eq_true]
            refine ⟨(vs.getD (vs.length - 1) 0,
              decide ((T.label (mSeq (vs.length - 1))).val = 2 * (vs.length - 1) + 1)), hlit, ?_⟩
            rw [Literal.eval, hσ_get (vs.length - 1) hkm1]
            simp
        refine ⟨fun hj1 => ?_, fun j' hj' => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
          · exact hprev j' hlt
          · exact hcj_true⟩
        simp only [hsat'_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hj1] at hstep
        refine ⟨hstep, ?_⟩
        -- Since we did not hit `p2Win` at `(j + 1) * k + 1`, `mSeq ((j + 1) * k)` must have label
        -- in `{0, 1}`, hence must equal `mSeq 0` by surjectivity.
        obtain ⟨q, hq⟩ := hm_surj (mSeq ((j + 1) * vs.length))
        dsimp only at hq
        have hq0 : q.val = 0 := by
          by_contra hqne
          have hnext := hstep_val ((j + 1) * vs.length)
          have hpos1 : (j + 1) * vs.length < vs.length * φ.length :=
            Nat.mul_comm φ.length vs.length ▸ Nat.mul_lt_mul_of_pos_right hj1 hk
          have hzero : 2 * ((j + 1) * vs.length) = 2 * ((j + 1) * vs.length) + false.toNat := by
            simp
          rw [hstep, hzero, cnfE1Fn_step φ vs hpos1, Nat.mul_mod_left] at hnext
          have hlab_q : (T.label (mSeq ((j + 1) * vs.length))).val = (T.label (mSeq q.val)).val :=
            congrArg (fun m => (T.label m).val) hq.symm
          have hleg_q := hc0_leg q.val q.isLt
          have hne0 : (T.label (mSeq ((j + 1) * vs.length))).val ≠ 0 := by omega
          have hne1 : (T.label (mSeq ((j + 1) * vs.length))).val ≠ 1 := by omega
          simp only [Nat.mul_zero, Nat.zero_add, hne0, hne1, decide_false, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte] at hnext
          exact hno ((j + 1) * vs.length + 1) hnext
        rw [← hq, hq0]
    have hsat_φ : φ.eval σ = true := by
      simp only [CNF.eval, List.all_eq_true]
      intro c hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      have h := (hall_clauses φ.length le_rfl).2 j hj
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at h
    exact hunsat ⟨σ, hsat_φ⟩
  -- Since the deterministic ray reaches `p2Win` (absorbing color `2`), `bsConst` wins from `um`.
  obtain ⟨tHit, htHit⟩ := hhits_p2
  have hp2_stay : ∀ s : ℕ,
      (productRun G T (G.init, T.start) (bsConst.take (tHit + s))).1.val =
        2 * vs.length * φ.length + 1 := by
    intro s
    induction s with
    | zero => simpa using htHit
    | succ s ih =>
      rw [show tHit + (s + 1) = (tHit + s) + 1 by omega, ωSequence.take_succ',
        productRun_append, productRun_cons, productRun_nil]
      simp only [productStep_eq, he2, he1, ih, cnfE1Fn_p2Win]
  rw [productWinning_iff]
  refine ⟨bsConst, ?_⟩
  rw [G.parityWins_playFrom_iff_stepColor]
  refine ⟨2, by decide, ?_, ?_⟩
  · rw [mem_infOcc_iff, Filter.frequently_atTop]
    intro N
    refine ⟨max N tHit, le_max_left _ _, ?_⟩
    have htake : bs₀ ++ bsConst.take (max N tHit) = bsConst.take (bs₀.length + max N tHit) := by
      rw [hbs₀_eq]
      apply List.ext_getElem (by simp)
      intro i hi _
      by_cases hlt : i < bs₀.length
      · rw [List.getElem_append_left (by simp; omega)]
        simp [bsConst, ωSequence.take_get]
      · rw [List.getElem_append_right (by simp; omega)]
        simp [bsConst, ωSequence.take_get]
    have hrun_eq : productRun G T um (bsConst.take (max N tHit)) =
        productRun G T (G.init, T.start) (bsConst.take (bs₀.length + max N tHit)) := by
      rw [← hbs₀, ← productRun_append, htake]
    have hge : tHit ≤ bs₀.length + max N tHit :=
      le_trans (le_max_right N tHit) (Nat.le_add_left _ _)
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hge
    have hu_eq : (G.runFrom₁ um.1 (productWordFin T um.2 (bsConst.take (max N tHit)))).val =
        2 * vs.length * φ.length + 1 := by
      have h1 := congrArg Prod.fst (productRun_eq_pair G T um.1 um.2 (bsConst.take (max N tHit)))
      dsimp only at h1
      rw [← h1, hrun_eq, hs]
      exact hp2_stay s
    change G.stepColorSeq um.1 (productWord T um.2 bsConst) (max N tHit) = 2
    rw [ParityGame.stepColorSeq_apply, take_productWord, productWord_apply,
      ParityGame.stepColor_eq_max,
      hc1, hc2, he1, hu_eq, cnfE1Fn_p2Win]
    simp
  · intro c' hc'
    obtain ⟨n, _, hn⟩ := Filter.frequently_atTop.mp hc' 0
    change G.stepColorSeq um.1 (productWord T um.2 bsConst) n = c' at hn
    rw [ParityGame.stepColorSeq_apply, ParityGame.stepColor_eq_max, hc1, hc2] at hn
    rw [← hn]
    split_ifs <;> decide

/-- Exact correctness of `cnfReduce`: `cnfReduce φ` is `k`-transducer live (for Büchi, parity,
and reachability) if and only if `φ ∈ UNSAT`. -/
theorem cnfReduce_mem_iff (φ : CNF ℕ) :
    (cnfReduce φ ∈ KTransducerLiveBuchi ↔ φ ∈ UNSAT) ∧
    (cnfReduce φ ∈ KTransducerLiveParity ↔ φ ∈ UNSAT) ∧
    (cnfReduce φ ∈ KTransducerLiveReach ↔ φ ∈ UNSAT) := by
  have hwf := cnfReduce_wellFormed φ
  have hB := cnfReduce_isBuchi φ
  have hAbs := cnfReduce_isAbsorbing φ
  have hP : ((cnfReduce φ).toParityGame hwf).IsKTransducerLiveParity (cnfReduce φ).k ↔
      φ ∈ UNSAT := by
    rw [mem_UNSAT]
    by_cases h0 : φ.distinctVars.length = 0
    · by_cases hr0 : φ.length = 0
      · rw [isKTransducerLiveParity_of_eq (h₂ := trivNotLiveGame_wellFormed)
          (by simp [cnfReduce, h0, hr0])]
        have hnil : φ = [] := List.length_eq_zero_iff.mp hr0
        have hsat : φ.Satisfiable := ⟨fun _ => false, by simp [hnil]⟩
        refine iff_of_false ?_ (not_not.mpr hsat)
        have : Nonempty (Fin trivNotLiveGame.numGamma) := ⟨⟨0, by decide⟩⟩
        rw [isKTransducerLiveParity_iff_forall_productWinning]
        intro hlive
        let T : KTransducer (Fin trivNotLiveGame.numSigma) (Fin trivNotLiveGame.numGamma)
            trivNotLiveGame.k :=
          { start := ⟨0, by decide⟩, tr _ _ := ⟨0, by decide⟩, label _ := ⟨0, by decide⟩ }
        have hwin := hlive T ((trivNotLiveGame.toParityGame trivNotLiveGame_wellFormed).init,
          T.start) ((productReachable_iff _ _ _).mpr ⟨[], rfl⟩)
        rw [productWinning_iff] at hwin
        obtain ⟨bs, hbs⟩ := hwin
        rw [ParityGame.parityWins_playFrom_iff_stepColor] at hbs
        obtain ⟨c, hcEven, hcInf, _⟩ := hbs
        obtain ⟨n, _, hn⟩ := Filter.frequently_atTop.mp hcInf 0
        change ParityGame.stepColorSeq _ _ _ n = c at hn
        rw [ParityGame.stepColorSeq_apply, ParityGame.stepColor_eq_max,
          FinGameInstance.toParityGame_color₁, FinGameInstance.toParityGame_color₂] at hn
        have h1 : ∀ u : Fin trivNotLiveGame.numV₁, trivNotLiveGame.color₁.getD u.val 0 = 1 := by
          intro u; fin_cases u; rfl
        have h2 : ∀ v : Fin trivNotLiveGame.numV₂, trivNotLiveGame.color₂.getD v.val 0 = 1 := by
          intro v; fin_cases v; rfl
        rw [h1, h2] at hn
        simp only [max_self] at hn
        subst hn
        exact absurd hcEven (by decide)
      · rw [isKTransducerLiveParity_of_eq (h₂ := trivLiveGame_wellFormed)
          (by simp [cnfReduce, h0, hr0])]
        have hunsat : ¬φ.Satisfiable := by
          rintro ⟨σ, hσ⟩
          have hne : φ ≠ [] := List.ne_nil_of_length_pos (by omega)
          obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil φ hne
          have hc_nil : c = [] := by
            rw [List.eq_nil_iff_forall_not_mem]
            intro l hl
            have hv : l.1 ∈ φ.distinctVars := by
              rw [CNF.mem_distinctVars]
              simp only [CNF.vars, List.mem_map, List.mem_flatten]
              exact ⟨l, ⟨c, hc, hl⟩, rfl⟩
            have hnil_v : φ.distinctVars = [] := List.length_eq_zero_iff.mp h0
            rw [hnil_v] at hv
            exact List.not_mem_nil hv
          simp only [CNF.eval, List.all_eq_true] at hσ
          have hev := hσ c hc
          simp [hc_nil, Clause.eval] at hev
        refine iff_of_true ?_ hunsat
        have : Nonempty (Fin trivLiveGame.numGamma) := ⟨⟨0, by decide⟩⟩
        rw [isKTransducerLiveParity_iff_forall_productWinning]
        intro T um _
        rw [productWinning_iff]
        refine ⟨ωSequence.const ⟨0, by decide⟩, ?_⟩
        rw [ParityGame.parityWins_playFrom_iff_stepColor]
        have hcol2 : ∀ n, ParityGame.stepColorSeq
            (trivLiveGame.toParityGame trivLiveGame_wellFormed) um.1
            (productWord T um.2 (ωSequence.const ⟨0, by decide⟩)) n = 2 := fun n => by
          rw [ParityGame.stepColorSeq_apply, ParityGame.stepColor_eq_max,
            FinGameInstance.toParityGame_color₁, FinGameInstance.toParityGame_color₂]
          have hlt1 : ((trivLiveGame.toParityGame trivLiveGame_wellFormed).runFrom₁ um.1
            (ωSequence.take n (productWord T um.2 (ωSequence.const ⟨0, by decide⟩)))).val < 1 :=
            ((trivLiveGame.toParityGame trivLiveGame_wellFormed).runFrom₁ um.1
              (ωSequence.take n (productWord T um.2 (ωSequence.const ⟨0, by decide⟩)))).isLt
          have heq1 : ((trivLiveGame.toParityGame trivLiveGame_wellFormed).runFrom₁ um.1
            (ωSequence.take n (productWord T um.2 (ωSequence.const ⟨0, by decide⟩)))).val =
              0 := by omega
          have hlt2 : ((trivLiveGame.toParityGame trivLiveGame_wellFormed).e₁
            ((trivLiveGame.toParityGame trivLiveGame_wellFormed).runFrom₁ um.1
              (ωSequence.take n (productWord T um.2 (ωSequence.const ⟨0, by decide⟩))))
            ((productWord T um.2 (ωSequence.const ⟨0, by decide⟩)) n).1).val < 1 :=
            ((trivLiveGame.toParityGame trivLiveGame_wellFormed).e₁
              ((trivLiveGame.toParityGame trivLiveGame_wellFormed).runFrom₁ um.1
                (ωSequence.take n (productWord T um.2 (ωSequence.const ⟨0, by decide⟩))))
              ((productWord T um.2 (ωSequence.const ⟨0, by decide⟩)) n).1).isLt
          have heq2 : ((trivLiveGame.toParityGame trivLiveGame_wellFormed).e₁
            ((trivLiveGame.toParityGame trivLiveGame_wellFormed).runFrom₁ um.1
              (ωSequence.take n (productWord T um.2 (ωSequence.const ⟨0, by decide⟩))))
            ((productWord T um.2 (ωSequence.const ⟨0, by decide⟩)) n).1).val = 0 := by omega
          rw [heq1, heq2]; rfl
        refine ⟨2, by decide, ?_, ?_⟩
        · rw [mem_infOcc_iff, Filter.frequently_atTop]
          intro N; exact ⟨N, le_rfl, hcol2 N⟩
        · intro c' hc'
          obtain ⟨n, _, hn⟩ := Filter.frequently_atTop.mp hc' 0
          change ParityGame.stepColorSeq _ _ _ n = c' at hn
          rw [hcol2 n] at hn
          omega
    · have hk : 0 < φ.distinctVars.length := by omega
      rw [isKTransducerLiveParity_of_eq (h₂ := cnfMainGame_wellFormed φ φ.distinctVars hk)
        (by simp [cnfReduce, h0])]
      change ((cnfMainGame φ φ.distinctVars).toParityGame _).IsKTransducerLiveParity
        φ.distinctVars.length ↔ ¬φ.Satisfiable
      constructor
      · intro hlive hsat
        exact cnfMainGame_not_live_of_sat φ hk hsat hlive
      · intro hunsat
        exact cnfMainGame_live_of_unsat φ hk hunsat
  have hPB : ((cnfReduce φ).toParityGame hwf).IsKTransducerLiveParity (cnfReduce φ).k ↔
      ((cnfReduce φ).toParityGame hwf).IsKTransducerLiveBuchi (cnfReduce φ).k :=
    ParityGame.isKTransducerLiveParity_iff_buchi _ hB _
  have hBR : ((cnfReduce φ).toParityGame hwf).IsKTransducerLiveBuchi (cnfReduce φ).k ↔
      ((cnfReduce φ).toParityGame hwf).IsKTransducerLiveReach (cnfReduce φ).k :=
    ParityGame.isKTransducerLiveBuchi_iff_reach _ hAbs _
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_kTransducerLiveBuchi_iff]
    exact ⟨fun ⟨_, _, hl⟩ => hP.mp (hPB.mpr hl), fun h => ⟨hwf, hB, hPB.mp (hP.mpr h)⟩⟩
  · rw [mem_kTransducerLiveParity_iff]
    exact ⟨fun ⟨_, hl⟩ => hP.mp hl, fun h => ⟨hwf, hP.mpr h⟩⟩
  · rw [mem_kTransducerLiveReach_iff]
    exact ⟨fun ⟨_, _, hl⟩ => hP.mp (hPB.mpr (hBR.mpr hl)),
      fun h => ⟨hwf, hB, hBR.mp (hPB.mp (hP.mpr h))⟩⟩

/-! ### Polynomial-Time Computability of `cnfReduce` -/

section PolyTime

open ComputableInPolyTime

private theorem computableInPolyTime_boolToNat' {γ : Type} {encIn : γ ↪ List Bool}
    {b : γ → Bool} (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x => (b x).toNat) encIn encUnary := by
  have h : ComputableInPolyTime (fun x => if b x = true then (1 : ℕ) else 0) encIn encUnary :=
    ite' hb (const 1) (const 0)
  have hfn : (fun x => if b x = true then (1 : ℕ) else 0) = (fun x => (b x).toNat) := by
    funext x; cases b x <;> rfl
  rwa [hfn] at h

private theorem computableInPolyTime_cnfClauseHasLit {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → Clause ℕ} {v : γ → ℕ} {pol : γ → Bool}
    (hc : ComputableInPolyTime c encIn (encList (encPair encNat encBool)))
    (hv : ComputableInPolyTime v encIn encNat)
    (hpol : ComputableInPolyTime pol encIn encBool) :
    ComputableInPolyTime (fun x => cnfClauseHasLit (c x) (v x) (pol x)) encIn encBool := by
  unfold cnfClauseHasLit
  refine anyWithInput hc ?_
  have h1 := decide_eq' ((fst encNat encBool).comp' (snd encIn (encPair encNat encBool)))
    (hv.comp' (fst encIn (encPair encNat encBool)))
  have h2 := decide_eq' ((snd encNat encBool).comp' (snd encIn (encPair encNat encBool)))
    (hpol.comp' (fst encIn (encPair encNat encBool)))
  exact bool_and' h1 h2

private theorem computableInPolyTime_unfoldCNF :
    ComputableInPolyTime (id : CNF ℕ → List (Clause ℕ)) encCNF
      (encList (encList (encPair encNat encBool))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_cnfE1Fn :
    ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ => cnfE1Fn p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encCNF (encList encNat)) encUnary) encUnary) encUnary := by
  let encBase := encPair encCNF (encList encNat)
  let encP1 := encPair encBase encUnary
  let encP := encPair encP1 encUnary
  have hφ : ComputableInPolyTime (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ => p.1.1.1) encP encCNF :=
    (fst encCNF (encList encNat)).comp' ((fst encBase encUnary).comp' (fst encP1 encUnary))
  have hφList : ComputableInPolyTime (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ => p.1.1.1)
      encP (encList (encList (encPair encNat encBool))) :=
    computableInPolyTime_unfoldCNF.comp' hφ
  have hvs : ComputableInPolyTime (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ => p.1.1.2)
      encP (encList encNat) :=
    (snd encCNF (encList encNat)).comp' ((fst encBase encUnary).comp' (fst encP1 encUnary))
  have hu : ComputableInPolyTime (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ => p.1.2) encP encUnary :=
    (snd encBase encUnary).comp' (fst encP1 encUnary)
  have ha : ComputableInPolyTime (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ => p.2) encP encUnary :=
    snd encP1 encUnary
  have hk : ComputableInPolyTime (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ => p.1.1.2.length)
      encP encUnary := (length (enc := encNat)).comp' hvs
  have hr : ComputableInPolyTime (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ => p.1.1.1.length)
      encP encUnary := (length (enc := encList (encPair encNat encBool))).comp' hφList
  have hp1Win : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ => 2 * p.1.1.2.length * p.1.1.1.length) encP encUnary :=
    unary_mul.comp' ((unary_mul.comp' ((const 2).prod hk)).prod hr)
  have hp2Win : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ => 2 * p.1.1.2.length * p.1.1.1.length + 1)
      encP encUnary := unary_add.comp' (hp1Win.prod (const 1))
  have hpos := unary_div' hu (const 2)
  have hsat := decide_eq' (unary_mod.comp' (hu.prod (const 2))) (const 1)
  have hj := unary_div' hpos hk
  have hi := unary_mod.comp' (hpos.prod hk)
  have h2i : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ => 2 * (p.1.2 / 2 % p.1.1.2.length)) encP encUnary :=
    unary_mul.comp' ((const 2).prod hi)
  have h2ip1 := unary_add.comp' (h2i.prod (const 1))
  have hclause : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ => p.1.1.1.getD (p.1.2 / 2 / p.1.1.2.length) [])
      encP (encList (encPair encNat encBool)) := listGetDWithInput hφList hj []
  have hv : ComputableInPolyTime
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ => p.1.1.2.getD (p.1.2 / 2 % p.1.1.2.length) 0)
      encP encNat := listGetDWithInput hvs hi 0
  have hpol := decide_eq' ha h2ip1
  have hsat' := bool_or' hsat (computableInPolyTime_cnfClauseHasLit hclause hv hpol)
  have hstep1 := unary_add.comp'
    ((unary_mul.comp' ((const 2).prod (unary_add.comp' (hpos.prod (const 1))))).prod
      (computableInPolyTime_boolToNat' hsat'))
  have hnextC := unary_mul.comp'
    ((const 2).prod (unary_mul.comp' ((unary_add.comp' (hj.prod (const 1))).prod hk)))
  have hbranch := ite' (bool_or' (decide_eq' ha h2i) (decide_eq' ha h2ip1))
    (ite_decide (unary_lt' (unary_add.comp' (hi.prod (const 1))) hk) hstep1
      (ite' (bool_not.comp' hsat') hp2Win
        (ite_decide (unary_lt' (unary_add.comp' (hj.prod (const 1))) hr) hnextC hp1Win)))
    hp2Win
  have hall := ite_decide (unary_lt' hu hp1Win) hbranch
    (ite_decide (decide_eq' hu hp1Win) hp1Win hp2Win)
  have hfn :
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ =>
        if p.1.2 < 2 * p.1.1.2.length * p.1.1.1.length then
          if (decide (p.2 = 2 * (p.1.2 / 2 % p.1.1.2.length)) ||
              decide (p.2 = 2 * (p.1.2 / 2 % p.1.1.2.length) + 1)) = true then
            if p.1.2 / 2 % p.1.1.2.length + 1 < p.1.1.2.length then
              2 * (p.1.2 / 2 + 1) +
                (decide (p.1.2 % 2 = 1) ||
                  cnfClauseHasLit (p.1.1.1.getD (p.1.2 / 2 / p.1.1.2.length) [])
                    (p.1.1.2.getD (p.1.2 / 2 % p.1.1.2.length) 0)
                    (decide (p.2 = 2 * (p.1.2 / 2 % p.1.1.2.length) + 1))).toNat
            else if (!(decide (p.1.2 % 2 = 1) ||
                cnfClauseHasLit (p.1.1.1.getD (p.1.2 / 2 / p.1.1.2.length) [])
                  (p.1.1.2.getD (p.1.2 / 2 % p.1.1.2.length) 0)
                  (decide (p.2 = 2 * (p.1.2 / 2 % p.1.1.2.length) + 1)))) = true then
              2 * p.1.1.2.length * p.1.1.1.length + 1
            else if p.1.2 / 2 / p.1.1.2.length + 1 < p.1.1.1.length then
              2 * ((p.1.2 / 2 / p.1.1.2.length + 1) * p.1.1.2.length)
            else 2 * p.1.1.2.length * p.1.1.1.length
          else 2 * p.1.1.2.length * p.1.1.1.length + 1
        else if p.1.2 = 2 * p.1.1.2.length * p.1.1.1.length then
          2 * p.1.1.2.length * p.1.1.1.length
        else 2 * p.1.1.2.length * p.1.1.1.length + 1) =
      (fun p : ((CNF ℕ × List ℕ) × ℕ) × ℕ => cnfE1Fn p.1.1.1 p.1.1.2 p.1.2 p.2) := by
    funext p; rfl
  rwa [hfn] at hall

private theorem computableInPolyTime_cnfMainGame :
    ComputableInPolyTime (fun p : CNF ℕ × List ℕ => cnfMainGame p.1 p.2)
      (encPair encCNF (encList encNat)) encFinGameInstance := by
  let encP := encPair encCNF (encList encNat)
  have hφ := fst encCNF (encList encNat)
  have hvs := snd encCNF (encList encNat)
  have hk : ComputableInPolyTime (fun p : CNF ℕ × List ℕ => p.2.length) encP encUnary :=
    (length (enc := encNat)).comp' hvs
  have hr : ComputableInPolyTime (fun p : CNF ℕ × List ℕ => p.1.length) encP encUnary :=
    (length (enc := encList (encPair encNat encBool))).comp'
      (computableInPolyTime_unfoldCNF.comp' hφ)
  have h2k : ComputableInPolyTime (fun p : CNF ℕ × List ℕ => 2 * p.2.length) encP encUnary :=
    unary_mul.comp' ((const 2).prod hk)
  have hp1Win : ComputableInPolyTime (fun p : CNF ℕ × List ℕ => 2 * p.2.length * p.1.length)
      encP encUnary := unary_mul.comp' (h2k.prod hr)
  have hp2Win := unary_add.comp' (hp1Win.prod (const 1))
  have hn : ComputableInPolyTime (fun p : CNF ℕ × List ℕ => 2 * p.2.length * p.1.length + 2)
      encP encUnary := unary_add.comp' (hp1Win.prod (const 2))
  have he₁ : ComputableInPolyTime
      (fun p : CNF ℕ × List ℕ =>
        (List.range (2 * p.2.length * p.1.length + 2)).map fun u =>
          (List.range (2 * p.2.length)).map fun a => cnfE1Fn p.1 p.2 u a)
      encP (encList (encList encNat)) := by
    refine mapWithInput (unary_range' hn) ?_
    refine mapWithInput (unary_range' (h2k.comp' (fst encP encUnary))) ?_
    exact unary_to_binary.comp' computableInPolyTime_cnfE1Fn
  have he₂ : ComputableInPolyTime
      (fun p : CNF ℕ × List ℕ =>
        (List.range (2 * p.2.length * p.1.length + 2)).map fun v => [v])
      encP (encList (encList encNat)) := by
    refine mapWithInput (unary_range' hn) ?_
    have hcons : ComputableInPolyTime
        (fun q : (CNF ℕ × List ℕ) × ℕ => [q.2]) (encPair encP encUnary) (encList encNat) :=
      (cons encNat).comp' ((unary_to_binary.comp' (snd encP encUnary)).prod
        (const (encOut := encList encNat) []))
    exact hcons
  have hc : ComputableInPolyTime
      (fun p : CNF ℕ × List ℕ =>
        (List.range (2 * p.2.length * p.1.length + 2)).map fun u =>
          if u = 2 * p.2.length * p.1.length + 1 then 2 else 1)
      encP (encList encNat) := by
    refine mapWithInput (unary_range' hn) ?_
    exact ite_decide (decide_eq' (snd encP encUnary) (hp2Win.comp' (fst encP encUnary)))
      (const (encOut := encNat) 2) (const (encOut := encNat) 1)
  have hmk := computableInPolyTime_mkFinGameInstance
    hn hn h2k (const 1) (const (encOut := encNat) 0) he₁ he₂ hc hc hk
  have hfn :
      (fun p : CNF ℕ × List ℕ =>
        FinGameInstance.mk
          (2 * p.2.length * p.1.length + 2) (2 * p.2.length * p.1.length + 2)
          (2 * p.2.length) 1 0
          ((List.range (2 * p.2.length * p.1.length + 2)).map fun u =>
            (List.range (2 * p.2.length)).map fun a => cnfE1Fn p.1 p.2 u a)
          ((List.range (2 * p.2.length * p.1.length + 2)).map fun v => [v])
          ((List.range (2 * p.2.length * p.1.length + 2)).map fun u =>
            if u = 2 * p.2.length * p.1.length + 1 then 2 else 1)
          ((List.range (2 * p.2.length * p.1.length + 2)).map fun v =>
            if v = 2 * p.2.length * p.1.length + 1 then 2 else 1)
          p.2.length) =
      (fun p : CNF ℕ × List ℕ => cnfMainGame p.1 p.2) := by
    funext p; exact (cnfMainGame_eq p.1 p.2).symm
  rwa [hfn] at hmk

/-- `cnfReduce` is polynomial-time computable. -/
theorem computableInPolyTime_cnfReduce :
    ComputableInPolyTime cnfReduce encCNF encFinGameInstance := by
  have hvs : ComputableInPolyTime (CNF.distinctVars (V := ℕ)) encCNF (encList encNat) :=
    SAT.computableInPolyTime_distinctVars
  have hk := (length (enc := encNat)).comp' hvs
  have hr := (length (enc := encList (encPair encNat encBool))).comp' computableInPolyTime_unfoldCNF
  have hmain := computableInPolyTime_cnfMainGame.comp' ((id' (encIn := encCNF)).prod hvs)
  have hite := ite_decide (decide_eq' hk (const 0))
    (ite_decide (decide_eq' hr (const 0)) (const trivNotLiveGame) (const trivLiveGame))
    hmain
  have hfn :
      (fun a : CNF ℕ =>
        if a.distinctVars.length = 0 then
          if (id a).length = 0 then trivNotLiveGame else trivLiveGame
        else cnfMainGame (a, a.distinctVars).1 (a, a.distinctVars).2) = cnfReduce := by
    funext φ; rfl
  rwa [hfn] at hite

end PolyTime

/-! ### Theorem 4: co-NP-Hardness and co-NP-Completeness (`thm:klive_hardness`) -/

/-- `UNSAT` polynomial-time reduces to `KTransducerLiveBuchi`. -/
theorem polyTimeReducible_UNSAT_kTransducerLiveBuchi :
    PolyTimeReducible encCNF encFinGameInstance UNSAT KTransducerLiveBuchi :=
  ⟨cnfReduce, computableInPolyTime_cnfReduce, fun φ => (cnfReduce_mem_iff φ).1.symm⟩

/-- `UNSAT` polynomial-time reduces to `KTransducerLiveParity`. -/
theorem polyTimeReducible_UNSAT_kTransducerLiveParity :
    PolyTimeReducible encCNF encFinGameInstance UNSAT KTransducerLiveParity :=
  ⟨cnfReduce, computableInPolyTime_cnfReduce, fun φ => (cnfReduce_mem_iff φ).2.1.symm⟩

/-- `UNSAT` polynomial-time reduces to `KTransducerLiveReach`. -/
theorem polyTimeReducible_UNSAT_kTransducerLiveReach :
    PolyTimeReducible encCNF encFinGameInstance UNSAT KTransducerLiveReach :=
  ⟨cnfReduce, computableInPolyTime_cnfReduce, fun φ => (cnfReduce_mem_iff φ).2.2.symm⟩

/-- **Theorem 4 (`thm:klive_hardness`, `main.tex:645-786`)**: deciding whether a Büchi game `G` is
`k`-transducer live is **co-NP-hard**. -/
theorem kTransducerLiveBuchi_coNPHard :
    coNPHard encFinGameInstance KTransducerLiveBuchi :=
  CookLevin.UNSAT_coNPComplete.2.trans polyTimeReducible_UNSAT_kTransducerLiveBuchi

/-- **Theorem 4 (`thm:klive_hardness`) for parity games**: deciding whether a parity game `G` is
`k`-transducer live is **co-NP-hard**. -/
theorem kTransducerLiveParity_coNPHard :
    coNPHard encFinGameInstance KTransducerLiveParity :=
  CookLevin.UNSAT_coNPComplete.2.trans polyTimeReducible_UNSAT_kTransducerLiveParity

/-- **Theorem 4 (`thm:klive_hardness`) for reachability games**: deciding whether a reachability
game `G` is `k`-transducer live is **co-NP-hard**. -/
theorem kTransducerLiveReach_coNPHard :
    coNPHard encFinGameInstance KTransducerLiveReach :=
  CookLevin.UNSAT_coNPComplete.2.trans polyTimeReducible_UNSAT_kTransducerLiveReach

/-- **co-NP-completeness (Theorems 2 & 4, `main.tex:644-648`)**: deciding `k`-transducer liveness
of a Büchi game is **co-NP-complete**. -/
theorem kTransducerLiveBuchi_coNPComplete :
    coNPComplete encFinGameInstance KTransducerLiveBuchi :=
  ⟨kTransducerLiveBuchi_mem_coNP, kTransducerLiveBuchi_coNPHard⟩

/-- **co-NP-completeness (Theorems 2 & 4)** for parity games. -/
theorem kTransducerLiveParity_coNPComplete :
    coNPComplete encFinGameInstance KTransducerLiveParity :=
  ⟨kTransducerLiveParity_mem_coNP, kTransducerLiveParity_coNPHard⟩

/-- **co-NP-completeness (Theorems 2 & 4)** for reachability games. -/
theorem kTransducerLiveReach_coNPComplete :
    coNPComplete encFinGameInstance KTransducerLiveReach :=
  ⟨kTransducerLiveReach_mem_coNP, kTransducerLiveReach_coNPHard⟩

/-! ### Unconditional Non-Degenerate Ground Witnesses -/

/-- Non-degenerate unsatisfiable 2-variable CNF witness `x₀ ∧ (¬x₀ ∨ x₁) ∧ ¬x₁` whose Figure 3
game has `14` vertices per player and is `2`-transducer live. -/
theorem witness_cnfReduce_unsat_live :
    let φ : CNF ℕ := [[(0, true)], [(0, false), (1, true)], [(1, false)]]
    cnfReduce φ ∈ KTransducerLiveBuchi ∧
    (cnfReduce φ).numV₁ = 14 ∧ (cnfReduce φ).k = 2 := by
  intro φ
  have hunsat : φ ∈ UNSAT := by
    rw [mem_UNSAT]
    rintro ⟨σ, hσ⟩
    simp only [φ, CNF.eval, Clause.eval, Literal.eval, List.all_cons, List.all_nil,
      List.any_cons, List.any_nil, Bool.and_true, Bool.or_false] at hσ
    cases h0 : σ 0 <;> cases h1 : σ 1 <;> simp [h0, h1] at hσ
  refine ⟨(cnfReduce_mem_iff φ).1.mpr hunsat, ?_, ?_⟩
  · have hvs : φ.distinctVars.length = 2 := by decide
    simp [cnfReduce, cnfMainGame, φ, hvs]
  · have hvs : φ.distinctVars.length = 2 := by decide
    simp [cnfReduce, cnfMainGame, hvs]

/-- Non-degenerate satisfiable 2-variable CNF witness `(x₀ ∨ x₁) ∧ (¬x₀ ∨ x₁)` whose Figure 3 game
has `10` vertices per player and is NOT `2`-transducer live. -/
theorem witness_cnfReduce_sat_not_live :
    let φ : CNF ℕ := [[(0, true), (1, true)], [(0, false), (1, true)]]
    cnfReduce φ ∉ KTransducerLiveBuchi ∧
    (cnfReduce φ).numV₁ = 10 ∧ (cnfReduce φ).k = 2 := by
  intro φ
  have hsat : φ ∉ UNSAT := by
    rw [mem_UNSAT, not_not]
    exact ⟨fun _ => true, by decide⟩
  refine ⟨fun h => hsat ((cnfReduce_mem_iff φ).1.mp h), ?_, ?_⟩
  · have hvs : φ.distinctVars.length = 2 := by decide
    simp [cnfReduce, cnfMainGame, φ, hvs]
  · have hvs : φ.distinctVars.length = 2 := by decide
    simp [cnfReduce, cnfMainGame, hvs]

end Papers.arxiv_2109_08316
