/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Lukoťka, "Circular flow number of
   Goldberg snarks", arXiv:2109.02921, https://arxiv.org/abs/2109.02921, DOI:
   https://doi.org/10.1016/j.disc.2023.113792. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02921.BlockTypes

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Discharging Claims (`Claim 12`–`Claim 16`, Step 3 DAG, and Local Bounds)

This module proves all local discharging lemmas from Section 3 of
`goldberg.tex` (working in integer half-units `2 * charge`):

* Two-block colouring compatibility (`colCompat`, `colCompat_of_adj`) and **`Claim 16`**
  (`cl04_not_adj`, `pairValid`, `pairValid_of_adj`).
* Reachability criterion for internal `V \ S`-paths (`blockReachBool`, `isRbPair`, `isLbPair`,
  `isRightBoundary_of_isRbPair`, `isLeftBoundary_of_isLbPair`).
* **`Claim 12`** (`cl01_right`, `cl01_left`): receiving Step-2 charge from left (right)
  forces right (left) boundary and forbids Step-3 charge from that side.
* **`Claim 13`**, **`Claim 14`**, **`Claim 15`** (`claim_cl02`,
  `claim_cl02b`, `claim_cl03`, and reversed right-hand analogues).
* Step-3 DAG (`step3RightOut`, `step3LeftOut`, and exact forwarding/source identities) and the
  decoupled per-block half-unit discharging bound (`block_finalHalfCharge_le`).

## Source correspondence (`goldberg.tex`)

* `L353-359`: `step1RecvLeft`, `step2SendRight`, `step2SendLeft`, `step3RightOut`, `step3LeftOut`,
  `blockBaseCut`.
* `Claim 12` (`L373-391`): `isRbPair_of_step2SendRight`, `isLbPair_of_step2SendLeft`,
  `cl01_right`, `cl01_left`.
* `Claim 13` (`L394-396`): `claim_cl02`, `claim_cl02_right`.
* `Claim 14` (`L398-400`): `claim_cl02b`, `claim_cl02b_right`.
* `Claim 15` (`L402-404`): `claim_cl03`, `claim_cl03_right`.
* `Claim 16` (`L407-413`): `cl04_not_adj`.
* `L415-434`: `block_finalHalfCharge_le`.
-/

public section

namespace Papers.arxiv_2109_02921

open Finset Set Graph
open scoped Graph Sym2

/-! ### Surviving Block Types, Colour Pair Compatibility, `Claim 16`, and `pairValid` -/

section PairValidityAndCl04

/-- The 82 surviving block types (all 84 except `D_3` and `D_3^T`). -/
@[expose] def survivingBlockTypes : List BlockType :=
  allBlockTypes.filter fun t ↦ t.basic != .D3

theorem mem_survivingBlockTypes {t : BlockType} (ht : t.basic ≠ .D3) :
    t ∈ survivingBlockTypes :=
  List.mem_filter.mpr ⟨mem_allBlockTypes t, bne_iff_ne.mpr ht⟩

/-- Fourteen `path3`/`tree7` witnesses eliminating all 162 bad 2-block colourings. -/
@[expose] def colContraWitnesses : List Win2Contra :=
  [ .path3 (.a, false) (.b, false) (.a, true),
    .path3 (.a, true) (.b, false) (.c, false),
    .path3 (.f, false) (.g, false) (.f, true),
    .path3 (.g, false) (.f, true) (.c, true),
    .path3 (.g, false) (.f, true) (.g, true),
    .path3 (.b, false) (.a, true) (.b, true),
    .path3 (.e, false) (.g, false) (.f, true),
    .path3 (.b, false) (.a, true) (.e, true),
    .tree7 [(.a, false), (.b, false), (.c, false), (.e, false),
      (.f, false), (.a, true), (.b, true)],
    .tree7 [(.a, false), (.b, false), (.c, false), (.e, false),
      (.f, false), (.a, true), (.e, true)],
    .tree7 [(.a, false), (.b, false), (.a, true), (.b, true),
      (.c, true), (.e, true), (.g, true)],
    .tree7 [(.a, false), (.c, false), (.e, false), (.f, false),
      (.g, false), (.f, true), (.g, true)],
    .tree7 [(.b, false), (.c, false), (.a, true), (.b, true),
      (.c, true), (.e, true), (.g, true)],
    .tree7 [(.f, false), (.g, false), (.b, true), (.c, true),
      (.e, true), (.f, true), (.g, true)] ]

/-- True iff the 2-block colouring of `(L, R)` avoids all 14 `colContraWitnesses`. -/
@[expose] def colCompat (L R : BlockType) : Bool :=
  colContraWitnesses.all fun w ↦ !evalWin2Contra w (pairWinCol L R) (pairWinKnown true L R)

theorem colCompat_of_adj {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1))
    {L R : BlockType} (hL : HasBlockType b S i L) (hR : HasBlockType b S (i + 1) R) :
    colCompat L R = true := by
  rw [colCompat, List.all_eq_true]
  intro w _
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  intro hw
  exact evalWin2Contra_contra hk hcut i (winColors_pairWinCol hL.toPre hR.toPre)
    (winKnows_extPairWinKnown hcut hL hR) w hw

/-- Blocks appearing in `Claim 16`: `E_1, E_1^T, C_2, C_2^T, C_4, C_4^T`. -/
@[expose] def isCl04Block (t : BlockType) : Bool :=
  match t.basic with
  | .E1 | .C2 | .C4 => true
  | _ => false

theorem isCl04Block_rev (t : BlockType) : isCl04Block t.rev = isCl04Block t := by
  cases t with | mk bt r => cases bt <;> cases r <;> rfl

private def cl04Witness (L R : BlockType) : Option Win2Contra :=
  match L, R with
  | ⟨.E1, false⟩, ⟨.E1, false⟩ =>
      some (.addSwap [(.b, false), (.c, false), (.f, false), (.g, false),
        (.a, true), (.b, true), (.c, true), (.f, true)])
  | ⟨.E1, false⟩, ⟨.E1, true⟩ =>
      some (.addSwap [(.b, false), (.c, false), (.f, false), (.g, false),
        (.a, true), (.e, true), (.f, true), (.g, true)])
  | ⟨.E1, false⟩, ⟨.C2, false⟩ =>
      some (.addSwap [(.b, false), (.c, false), (.f, false), (.g, false),
        (.a, true), (.b, true), (.c, true), (.e, true), (.f, true), (.g, true)])
  | ⟨.E1, false⟩, ⟨.C2, true⟩ =>
      some (.splitOuter .bp
        (.addSwap [(.a, false), (.b, false)])
        (.addSwap [(.a, false), (.b, false), (.c, false), (.f, false), (.g, false),
          (.a, true), (.c, true), (.e, true), (.f, true), (.g, true)]))
  | ⟨.E1, true⟩, ⟨.E1, false⟩ =>
      some (.addSwap [(.a, false), (.b, false), (.e, false), (.g, false),
        (.a, true), (.b, true), (.c, true), (.f, true)])
  | ⟨.E1, true⟩, ⟨.E1, true⟩ =>
      some (.addSwap [(.a, false), (.b, false), (.e, false), (.g, false),
        (.a, true), (.e, true), (.f, true), (.g, true)])
  | ⟨.E1, true⟩, ⟨.C4, false⟩ =>
      some (.splitOuter .gp
        (.addSwap [(.f, false), (.g, false)])
        (.addSwap [(.a, false), (.b, false), (.e, false), (.f, false), (.g, false),
          (.a, true), (.b, true), (.c, true), (.e, true), (.f, true)]))
  | ⟨.E1, true⟩, ⟨.C4, true⟩ =>
      some (.addSwap [(.a, false), (.b, false), (.e, false), (.g, false),
        (.a, true), (.b, true), (.c, true), (.e, true), (.f, true), (.g, true)])
  | ⟨.C2, false⟩, ⟨.E1, true⟩ =>
      some (.splitOuter .bp
        (.addSwap [(.a, false), (.b, false), (.c, false), (.e, false), (.f, false), (.g, false)])
        (.addSwap [(.a, false), (.b, false), (.c, false), (.e, false), (.f, false), (.g, false),
          (.a, true), (.e, true), (.f, true), (.g, true)]))
  | ⟨.C2, true⟩, ⟨.E1, true⟩ =>
      some (.addSwap [(.a, false), (.b, false), (.c, false), (.e, false), (.f, false), (.g, false),
        (.a, true), (.e, true), (.f, true), (.g, true)])
  | ⟨.C2, true⟩, ⟨.C4, true⟩ =>
      some (.addSwap [(.a, false), (.b, false), (.c, false), (.e, false), (.f, false), (.g, false),
        (.a, true), (.b, true), (.c, true), (.e, true), (.f, true), (.g, true)])
  | ⟨.C4, false⟩, ⟨.E1, false⟩ =>
      some (.addSwap [(.a, false), (.b, false), (.c, false), (.e, false), (.f, false), (.g, false),
        (.a, true), (.b, true), (.c, true), (.f, true)])
  | ⟨.C4, false⟩, ⟨.C2, false⟩ =>
      some (.addSwap [(.a, false), (.b, false), (.c, false), (.e, false), (.f, false), (.g, false),
        (.a, true), (.b, true), (.c, true), (.e, true), (.f, true), (.g, true)])
  | ⟨.C4, true⟩, ⟨.E1, false⟩ =>
      some (.splitOuter .gp
        (.addSwap [(.a, false), (.b, false), (.c, false), (.e, false), (.f, false), (.g, false)])
        (.addSwap [(.a, false), (.b, false), (.c, false), (.e, false), (.f, false), (.g, false),
          (.a, true), (.b, true), (.c, true), (.f, true)]))
  | _, _ => none

private theorem cl04_check :
    survivingBlockTypes.all (fun L ↦
      if !isCl04Block L then true
      else
        survivingBlockTypes.all (fun R ↦
          if isCl04Block R && pairCompat true L R && colCompat L R then
            match cl04Witness L R with
            | some w => evalWin2Contra w (pairWinCol L R) (pairWinKnown true L R)
            | none => false
          else true)) = true := by
  decide +kernel

/-- **`Claim 16` (`goldberg.tex:407-413`)**: blocks of types
`E_1, E_1^T, C_2, C_2^T, C_4, C_4^T` cannot be adjacent. -/
theorem cl04_not_adj {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1))
    {L R : BlockType} (hL : HasBlockType b S i L) (hR : HasBlockType b S (i + 1) R)
    (hL4 : isCl04Block L = true) (hR4 : isCl04Block R = true) : False := by
  have hLD3 : L.basic ≠ .D3 := fun h ↦ by
    rw [isCl04Block, h] at hL4; cases hL4
  have hRD3 : R.basic ≠ .D3 := fun h ↦ by
    rw [isCl04Block, h] at hR4; cases hR4
  have hcomp := pairCompat_of_adj hk hcut i hL hR
  have hcol := colCompat_of_adj hk hcut i hL hR
  have hc := List.all_eq_true.mp cl04_check L (mem_survivingBlockTypes hLD3)
  simp only [hL4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
  have hc' := List.all_eq_true.mp hc R (mem_survivingBlockTypes hRD3)
  simp only [hR4, hcomp, hcol, Bool.and_self, ↓reduceIte] at hc'
  cases hw : cl04Witness L R with
  | none => simp [hw] at hc'
  | some w =>
    rw [hw] at hc'
    exact evalWin2Contra_contra hk hcut i (winColors_pairWinCol hL.toPre hR.toPre)
      (winKnows_extPairWinKnown hcut hL hR) w hc'

/-- Full local adjacency validity predicate on 2-block pairs `(L, R)`. -/
@[expose] def pairValid (L R : BlockType) : Bool :=
  (L.basic != .D3) && (R.basic != .D3) && !(isCl04Block L && isCl04Block R) &&
    pairCompat true L R && colCompat L R

theorem pairValid_of_adj {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1))
    {L R : BlockType} (hL : HasBlockType b S i L) (hR : HasBlockType b S (i + 1) R)
    (hLD3 : L.basic ≠ .D3) (hRD3 : R.basic ≠ .D3) :
    pairValid L R = true := by
  have hc1 := bne_iff_ne.mpr hLD3
  have hc2 := bne_iff_ne.mpr hRD3
  have hc3 := pairCompat_of_adj hk hcut i hL hR
  have hc4 := colCompat_of_adj hk hcut i hL hR
  have hnot : (isCl04Block L && isCl04Block R) = false := by
    rw [Bool.eq_false_iff]; intro h4
    rw [Bool.and_eq_true] at h4
    exact cl04_not_adj hk hcut i hL hR h4.1 h4.2
  rw [pairValid]
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨⟨⟨⟨hc1, hc2⟩, hnot⟩, hc3⟩, hc4⟩

private theorem pairValid_rev_check :
    allBlockTypes.all (fun L ↦
      allBlockTypes.all (fun R ↦ pairValid L R == pairValid R.rev L.rev)) = true := by
  decide +kernel

theorem pairValid_rev_iff (L R : BlockType) :
    pairValid R.rev L.rev = pairValid L R := by
  have hc := List.all_eq_true.mp (List.all_eq_true.mp pairValid_rev_check L (mem_allBlockTypes L))
    R (mem_allBlockTypes R)
  exact (beq_iff_eq.mp hc).symm

end PairValidityAndCl04

/-! ### Internal Complement Paths, Boundary Pairs, and `Claim 12` -/

section BoundaryAndCl01

/-- Explicit list of the seven block vertex slots. -/
@[expose] def allBlockSlots : List BlockSlot := [.a, .b, .c, .d, .e, .f, .g]

private theorem mem_allBlockSlots (s : BlockSlot) : s ∈ allBlockSlots := by
  cases s <;> decide

private theorem allBlockSlots_nodup : allBlockSlots.Nodup := by decide

/-- The eight internal undirected edge pairs of a block. -/
@[expose] def intBlockEdges : List (BlockSlot × BlockSlot) :=
  [(.a, .b), (.a, .e), (.b, .c), (.c, .d), (.c, .f), (.d, .e), (.e, .g), (.f, .g)]

/-- Adjacency in `V \ S` inside block type `M`. -/
@[expose] def blockComplAdj (M : BlockType) (u v : BlockSlot) : Bool :=
  !M.inS u && !M.inS v &&
    intBlockEdges.any fun p ↦ (p.1 == u && p.2 == v) || (p.2 == u && p.1 == v)

/-- One BFS step inside block type `M` outside `S`. -/
@[expose] def blockReachStep (M : BlockType) (R : List BlockSlot) : List BlockSlot :=
  allBlockSlots.filter fun v ↦ R.elem v || R.any fun u ↦ blockComplAdj M u v

/-- Iterate `blockReachStep M` `n` times starting from `R`. -/
@[expose] def blockReachIter (M : BlockType) : ℕ → List BlockSlot → List BlockSlot
  | 0, R => R
  | n + 1, R => blockReachStep M (blockReachIter M n R)

/-- Computable reachability in `V \ S` inside block type `M` from `s₀` to `s₁`. -/
@[expose] def blockReachBool (M : BlockType) (s₀ s₁ : BlockSlot) : Bool :=
  (blockReachIter M 7 [s₀]).elem s₁

private theorem zmod_one_ne_zero_dc {k : ℕ} (hk : 1 ≤ k) : (1 : ZMod (2 * k + 1)) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  change ((1 : ℕ) : ZMod (2 * k + 1)).val = (0 : ZMod (2 * k + 1)).val at hv
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private theorem blockReachStep_nodup (M : BlockType) (R : List BlockSlot) :
    (blockReachStep M R).Nodup :=
  allBlockSlots_nodup.filter _

private theorem blockReachStep_mem_of_mem (M : BlockType) {R : List BlockSlot}
    {v : BlockSlot} (hv : v ∈ R) : v ∈ blockReachStep M R := by
  rw [blockReachStep, List.mem_filter]
  refine ⟨mem_allBlockSlots v, ?_⟩
  rw [Bool.or_eq_true]; exact .inl (List.elem_eq_true_of_mem hv)

private theorem blockReachStep_mem_of_adj (M : BlockType) {R : List BlockSlot}
    {u v : BlockSlot} (hu : u ∈ R) (hadj : blockComplAdj M u v = true) :
    v ∈ blockReachStep M R := by
  rw [blockReachStep, List.mem_filter]
  refine ⟨mem_allBlockSlots v, ?_⟩
  rw [Bool.or_eq_true, List.any_eq_true]
  exact .inr ⟨u, hu, hadj⟩

private theorem blockReachStep_congr (M : BlockType) {R₁ R₂ : List BlockSlot}
    (heq : ∀ x, x ∈ R₁ ↔ x ∈ R₂) :
    blockReachStep M R₁ = blockReachStep M R₂ := by
  dsimp only [blockReachStep]
  refine List.filter_congr fun v _ ↦ ?_
  have helem : R₁.elem v = R₂.elem v := by
    rw [Bool.eq_iff_iff]
    exact ⟨fun h ↦ List.elem_eq_true_of_mem ((heq v).mp (List.mem_of_elem_eq_true h)),
      fun h ↦ List.elem_eq_true_of_mem ((heq v).mpr (List.mem_of_elem_eq_true h))⟩
  have hany : R₁.any (fun u ↦ blockComplAdj M u v) = R₂.any (fun u ↦ blockComplAdj M u v) := by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact ⟨fun ⟨u, hu, ha⟩ ↦ ⟨u, (heq u).mp hu, ha⟩,
      fun ⟨u, hu, ha⟩ ↦ ⟨u, (heq u).mpr hu, ha⟩⟩
  rw [helem, hany]

private theorem blockReachBool_closed (M : BlockType) (s₀ : BlockSlot) :
    ∀ u v, (blockReachIter M 7 [s₀]).elem u = true →
      blockComplAdj M u v = true →
      (blockReachIter M 7 [s₀]).elem v = true := by
  let f : ℕ → List BlockSlot := fun n ↦ blockReachIter M n [s₀]
  have hnod : ∀ n, (f n).Nodup := fun n ↦ by
    cases n with
    | zero => simp [f, blockReachIter]
    | succ m => exact blockReachStep_nodup M _
  have hsub : ∀ n, f n ⊆ f (n + 1) := fun n _ hx ↦ blockReachStep_mem_of_mem M hx
  have hle_len : ∀ n, (f n).length ≤ (f (n + 1)).length := fun n ↦
    List.Nodup.length_le_of_subset (hnod n) (hsub n)
  have hbound : ∀ n, (f n).length ≤ 7 := fun n ↦ by
    cases n with
    | zero => simp [f, blockReachIter]
    | succ m =>
      have hsubA : f (m + 1) ⊆ allBlockSlots := fun _ hx ↦ (List.mem_filter.mp hx).1
      exact (List.Nodup.length_le_of_subset (hnod (m + 1)) hsubA).trans (by decide)
  have hex_fix : ∃ m < 7, (f (m + 1)).length = (f m).length := by
    by_contra hno
    push Not at hno
    have hinc : ∀ m ≤ 7, m + 1 ≤ (f m).length := by
      intro m hm
      induction m with
      | zero => simp [f, blockReachIter]
      | succ m ih =>
        have hle := hle_len m
        have hne := hno m (by omega)
        have ihm := ih (by omega)
        omega
    have := hinc 7 le_rfl
    have := hbound 7
    omega
  obtain ⟨m, hm7, hmlen⟩ := hex_fix
  have hm_eq : ∀ x, x ∈ f (m + 1) ↔ x ∈ f m := fun x ↦ by
    constructor
    · intro hx
      by_contra hnx
      have hsub' : x :: f m ⊆ f (m + 1) := fun y hy ↦ by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact hsub m hy
      have hnod' : (x :: f m).Nodup := List.nodup_cons.mpr ⟨hnx, hnod m⟩
      have hle' := List.Nodup.length_le_of_subset hnod' hsub'
      simp only [List.length_cons] at hle'
      omega
    · exact fun hx ↦ hsub m hx
  have hstep_fix : ∀ k, m ≤ k → ∀ x, x ∈ f k ↔ x ∈ f m := by
    intro k hk
    induction k with
    | zero =>
      obtain rfl : m = 0 := by omega
      exact fun _ ↦ Iff.rfl
    | succ k ih =>
      by_cases hkm : m ≤ k
      · have heq : blockReachStep M (f k) = blockReachStep M (f m) :=
          blockReachStep_congr M (ih hkm)
        intro x
        change x ∈ blockReachStep M (f k) ↔ x ∈ f m
        rw [heq]
        exact hm_eq x
      · obtain rfl : m = k + 1 := by omega
        exact fun _ ↦ Iff.rfl
  have h7_eq : ∀ x, x ∈ f 8 ↔ x ∈ f 7 := fun x ↦ by
    have h8 := hstep_fix 8 (by omega) x
    have h7 := hstep_fix 7 (by omega) x
    exact h8.trans h7.symm
  intro u v hu hadj
  have hu7 : u ∈ f 7 := List.mem_of_elem_eq_true hu
  have hv8 : v ∈ f 8 := blockReachStep_mem_of_adj M hu7 hadj
  exact List.elem_eq_true_of_mem ((h7_eq v).mp hv8)

private theorem blockComplPath_implies_blockReachBool {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} {S : Set (ReducedVertex k)} {i : ZMod (2 * k + 1)}
    {M : BlockType} (hM : HasBlockType b S i M) {s₀ s₁ : BlockSlot}
    (hpath : BlockComplPath k S i s₀ s₁) :
    blockReachBool M s₀ s₁ = true := by
  obtain ⟨_, hMs, _⟩ := (hasBlockType_def b S i M).mp hM
  rw [blockComplPath_def] at hpath
  obtain ⟨w, hw⟩ := hpath
  have hwalk : ∀ {x y : ReducedVertex k} (p : (reducedGoldbergGraph k).Walk x y)
      (sx sy : BlockSlot), x = .block sx i → y = .block sy i →
      (∀ z ∈ p.support, (∃ u : BlockSlot, z = .block u i) ∧ z ∉ S) →
      (blockReachIter M 7 [s₀]).elem sx = true →
      (blockReachIter M 7 [s₀]).elem sy = true := by
    intro x y p
    induction p with
    | nil =>
      intro sx sy hx hy _ hsx
      rw [hx] at hy
      cases hy
      exact hsx
    | @cons x m z e hlink q ih =>
      intro sx sy hx hy hp hsx
      have hm_supp : m ∈ (Graph.Walk.cons e hlink q).support := by
        rw [Graph.Walk.support_cons]
        exact List.mem_cons_of_mem _ (Graph.Walk.start_mem_support q)
      have hx_supp : x ∈ (Graph.Walk.cons e hlink q).support :=
        Graph.Walk.start_mem_support _
      obtain ⟨⟨sm, rfl⟩, hmS⟩ := hp m hm_supp
      obtain ⟨_, hxS⟩ := hp x hx_supp
      have hxq : ∀ z₀ ∈ q.support, (∃ u : BlockSlot, z₀ = .block u i) ∧ z₀ ∉ S :=
        fun z₀ hz₀ ↦ hp z₀ (by rw [Graph.Walk.support_cons]; exact List.mem_cons_of_mem _ hz₀)
      rw [hx] at hlink hxS
      have hxs : M.inS sx = false := by
        rw [Bool.eq_false_iff]; exact fun h ↦ hxS ((hMs sx).mpr h)
      have hms : M.inS sm = false := by
        rw [Bool.eq_false_iff]; exact fun h ↦ hmS ((hMs sm).mpr h)
      have hedge : intBlockEdges.any
          (fun p ↦ (p.1 == sx && p.2 == sm) || (p.2 == sx && p.1 == sm)) = true := by
        rw [isLink_reducedGoldbergGraph_iff] at hlink
        rcases e with ⟨es, j⟩
        cases es <;> simp only [reducedEnds_ab, reducedEnds_ba, reducedEnds_ae, reducedEnds_bc,
          reducedEnds_cd, reducedEnds_de, reducedEnds_cf, reducedEnds_eg, reducedEnds_fg,
          reducedEnds_gf, reducedEnds_dh, Sym2.eq_iff, ReducedVertex.block.injEq] at hlink
        · rcases hlink with ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩ | ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩ <;> decide
        · rcases hlink with ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ | ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ <;>
            · have h10 : (1 : ZMod (2 * k + 1)) = 0 := by
                have := h1.symm.trans h2
                exact add_left_cancel (a := j) (by simpa using this.symm)
              exact absurd h10 (zmod_one_ne_zero_dc hk)
        · rcases hlink with ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩ | ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩ <;> decide
        · rcases hlink with ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩ | ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩ <;> decide
        · rcases hlink with ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩ | ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩ <;> decide
        · rcases hlink with ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩ | ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩ <;> decide
        · rcases hlink with ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩ | ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩ <;> decide
        · rcases hlink with ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩ | ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩ <;> decide
        · rcases hlink with ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩ | ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩ <;> decide
        · rcases hlink with ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ | ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ <;>
            · have h10 : (1 : ZMod (2 * k + 1)) = 0 := by
                have := h1.symm.trans h2
                exact add_left_cancel (a := j) (by simpa using this.symm)
              exact absurd h10 (zmod_one_ne_zero_dc hk)
        · simp at hlink
      have hadj : blockComplAdj M sx sm = true := by
        rw [blockComplAdj, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          Bool.not_eq_true']
        exact ⟨⟨hxs, hms⟩, hedge⟩
      exact ih sm sy rfl hy hxq (blockReachBool_closed M s₀ sx sm hsx hadj)
  have hs0 : (blockReachIter M 7 [s₀]).elem s₀ = true := by
    have hstep : ∀ n, s₀ ∈ blockReachIter M n [s₀] := fun n ↦ by
      induction n with
      | zero => simp [blockReachIter]
      | succ n ih => exact blockReachStep_mem_of_mem M ih
    exact List.elem_eq_true_of_mem (hstep 7)
  exact hwalk w s₀ s₁ rfl rfl hw hs0

/-- Right-boundary certificate on an adjacent pair `(L, M)` (captures all four clauses of
`IsRightBoundary`). -/
@[expose] def isRbPair (L M : BlockType) : Bool :=
  (!L.inS .b && M.inS .a && L.inS .g) ||
  (!L.inS .g && L.inS .b && M.inS .f) ||
  (!L.inS .b && !L.inS .g && M.inS .a && M.inS .f) ||
  ((!M.inS .a || !M.inS .f) &&
    !blockReachBool M .a .b && !blockReachBool M .a .g &&
    !blockReachBool M .f .b && !blockReachBool M .f .g)

theorem isRbPair_def (L M : BlockType) :
    isRbPair L M =
      ((!L.inS .b && M.inS .a && L.inS .g) ||
      (!L.inS .g && L.inS .b && M.inS .f) ||
      (!L.inS .b && !L.inS .g && M.inS .a && M.inS .f) ||
      ((!M.inS .a || !M.inS .f) &&
        !blockReachBool M .a .b && !blockReachBool M .a .g &&
        !blockReachBool M .f .b && !blockReachBool M .f .g)) := rfl

/-- Left-boundary certificate on an adjacent pair `(M, R)`, symmetric under `rev`. -/
@[expose] def isLbPair (M R : BlockType) : Bool :=
  isRbPair R.rev M.rev

theorem isLbPair_def (M R : BlockType) : isLbPair M R = isRbPair R.rev M.rev := rfl

theorem isRightBoundary_of_isRbPair {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} {i : ZMod (2 * k + 1)} {L M : BlockType}
    (hL : HasBlockType b S (i - 1) L) (hM : HasBlockType b S i M)
    (hrb : isRbPair L M = true) :
    IsRightBoundary k S i := by
  obtain ⟨_, hLs, _⟩ := (hasBlockType_def b S (i - 1) L).mp hL
  obtain ⟨_, hMs, _⟩ := (hasBlockType_def b S i M).mp hM
  rw [isRightBoundary_def]
  rw [isRbPair, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hrb
  rcases hrb with ((h1 | h2) | h3) | h4
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    exact .inl ⟨fun h ↦ Bool.false_ne_true (h1.1.1.symm.trans ((hLs .b).mp h)),
      (hMs .a).mpr h1.1.2, (hLs .g).mpr h1.2⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
    exact .inr (.inl ⟨fun h ↦ Bool.false_ne_true (h2.1.1.symm.trans ((hLs .g).mp h)),
      (hLs .b).mpr h2.1.2, (hMs .f).mpr h2.2⟩)
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h3
    exact .inr (.inr (.inl ⟨fun h ↦ Bool.false_ne_true (h3.1.1.1.symm.trans ((hLs .b).mp h)),
      fun h ↦ Bool.false_ne_true (h3.1.1.2.symm.trans ((hLs .g).mp h)),
      (hMs .a).mpr h3.1.2, (hMs .f).mpr h3.2⟩))
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h4
    refine .inr (.inr (.inr ⟨?_, fun ⟨x, hx, y, hy, hpath⟩ ↦ ?_⟩))
    · rcases h4.1.1.1.1 with ha | hf
      · exact .inl fun h ↦ Bool.false_ne_true (ha.symm.trans ((hMs .a).mp h))
      · exact .inr fun h ↦ Bool.false_ne_true (hf.symm.trans ((hMs .f).mp h))
    · have hreach := blockComplPath_implies_blockReachBool hk hM hpath
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [h4.1.1.1.2, h4.1.1.2, h4.1.2, h4.2] at hreach

private theorem hasBlockType_rev_at {k : ℕ} {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} {i : ZMod (2 * k + 1)} {M : BlockType}
    (hM : HasBlockType b S i M) :
    HasBlockType (fun v ↦ b v.rev) (ReducedVertex.rev ⁻¹' S) (-i) M.rev :=
  (hasBlockType_rev_iff b S i M.rev).mp (by simpa using hM)

private theorem hasBlockType_rev_next {k : ℕ} {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} {i : ZMod (2 * k + 1)} {R : BlockType}
    (hR : HasBlockType b S (i + 1) R) :
    HasBlockType (fun v ↦ b v.rev) (ReducedVertex.rev ⁻¹' S) (-i - 1) R.rev := by
  have hidx : -i - 1 = -(i + 1) := by ring
  rw [hidx]
  exact hasBlockType_rev_at hR

theorem isLeftBoundary_of_isLbPair {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} {i : ZMod (2 * k + 1)} {M R : BlockType}
    (hM : HasBlockType b S i M) (hR : HasBlockType b S (i + 1) R)
    (hlb : isLbPair M R = true) :
    IsLeftBoundary k S i := by
  have h := (isRightBoundary_iff_isLeftBoundary_rev (ReducedVertex.rev ⁻¹' S) (-i)).mp
    (isRightBoundary_of_isRbPair hk (hasBlockType_rev_next hR) (hasBlockType_rev_at hM) hlb)
  have hpre : ReducedVertex.rev ⁻¹' (ReducedVertex.rev ⁻¹' S) = S := by ext v; simp
  simpa [hpre, neg_neg] using h

/-- Half-unit Step-2 charge sent by block `t` to its right neighbour. -/
@[expose] def step2SendRight (t : BlockType) : ℕ :=
  match t with
  | ⟨.I1, true⟩ | ⟨.J1, false⟩ | ⟨.K1, false⟩ | ⟨.K1, true⟩ | ⟨.L1, true⟩
  | ⟨.M1, false⟩ | ⟨.E2, false⟩ | ⟨.E3, false⟩ | ⟨.F3, false⟩ | ⟨.E4, true⟩ => 4
  | ⟨.G2, true⟩ | ⟨.G4, false⟩ => 5
  | _ => 0

/-- Half-unit Step-2 charge sent by block `t` to its left neighbour. -/
@[expose] def step2SendLeft (t : BlockType) : ℕ :=
  step2SendRight t.rev

theorem step2SendLeft_rev (t : BlockType) : step2SendLeft t.rev = step2SendRight t := by
  simp [step2SendLeft]

/-- Pure boolean `Claim 12` guard: either `L` sends no Step-2 charge right or `(L, M)` is a
right-boundary pair. -/
@[expose] def step2OkLeft (L M : BlockType) : Bool :=
  (step2SendRight L == 0) || isRbPair L M

/-- Step-3 forwarding blocks: `C_2, C_2^T, G_3, G_3^T, C_4, C_4^T`. -/
@[expose] def isStep3Forwarder (t : BlockType) : Bool :=
  match t.basic with
  | .C2 | .G3 | .C4 => true
  | _ => false

theorem isStep3Forwarder_rev (t : BlockType) : isStep3Forwarder t.rev = isStep3Forwarder t := by
  cases t with | mk bt r => cases bt <;> cases r <;> rfl

/-- All blocks that send/forward Step-3 charge rightward (`E_1, E_1^T, C_2, C_2^T, G_3, G_3^T,
C_4, C_4^T`). -/
@[expose] def isStep3RightSender (t : BlockType) : Bool :=
  (t.basic == .E1) || isStep3Forwarder t

/-- All blocks that send/forward Step-3 charge leftward. -/
@[expose] def isStep3LeftSender (t : BlockType) : Bool :=
  isStep3RightSender t.rev

theorem isStep3RightSender_rev (t : BlockType) :
    isStep3RightSender t.rev = isStep3RightSender t := by
  cases t with | mk bt r => cases bt <;> cases r <;> rfl

theorem isStep3LeftSender_eq_right (t : BlockType) :
    isStep3LeftSender t = isStep3RightSender t := by
  rw [isStep3LeftSender, isStep3RightSender_rev]

private def cl01Witness (L R : BlockType) : Option Win2Contra :=
  match L, R with
  | ⟨.I1, true⟩, ⟨.I1, false⟩ =>
      some (.subSwapIsoS [(.a, false), (.e, false), (.b, true), (.c, true)]
        [(.a, true), (.b, false)])
  | ⟨.I1, true⟩, ⟨.I1, true⟩ =>
      some (.subSwapIsoS [(.a, false), (.b, false), (.e, false), (.a, true)] [(.e, true)])
  | ⟨.I1, true⟩, ⟨.K1, false⟩ | ⟨.I1, true⟩, ⟨.L1, false⟩ | ⟨.I1, true⟩, ⟨.E3, true⟩ =>
      some (.subSwapIsoS [(.a, false), (.e, false)] [(.a, true), (.b, false)])
  | ⟨.J1, false⟩, ⟨.J1, false⟩ =>
      some (.subSwapIsoS [(.c, false), (.f, false), (.g, false), (.f, true)] [(.c, true)])
  | ⟨.J1, false⟩, ⟨.J1, true⟩ =>
      some (.subSwapIsoS [(.c, false), (.f, false), (.e, true), (.g, true)]
        [(.f, true), (.g, false)])
  | ⟨.J1, false⟩, ⟨.K1, true⟩ | ⟨.J1, false⟩, ⟨.M1, true⟩ | ⟨.J1, false⟩, ⟨.F3, true⟩ =>
      some (.subSwapIsoS [(.c, false), (.f, false)] [(.f, true), (.g, false)])
  | ⟨.K1, false⟩, ⟨.J1, false⟩ | ⟨.M1, false⟩, ⟨.J1, false⟩ | ⟨.F3, false⟩, ⟨.J1, false⟩ =>
      some (.subSwapIsoS [(.g, false), (.f, true)] [(.c, true)])
  | ⟨.K1, false⟩, ⟨.J1, true⟩ | ⟨.M1, false⟩, ⟨.J1, true⟩ | ⟨.F3, false⟩, ⟨.J1, true⟩ =>
      some (.subSwapIsoS [(.e, true), (.g, true)] [(.f, true), (.g, false)])
  | ⟨.K1, false⟩, ⟨.K1, true⟩ | ⟨.K1, false⟩, ⟨.M1, true⟩ | ⟨.K1, false⟩, ⟨.F3, true⟩
  | ⟨.M1, false⟩, ⟨.K1, true⟩ | ⟨.M1, false⟩, ⟨.M1, true⟩ | ⟨.M1, false⟩, ⟨.F3, true⟩
  | ⟨.F3, false⟩, ⟨.K1, true⟩ | ⟨.F3, false⟩, ⟨.M1, true⟩ | ⟨.F3, false⟩, ⟨.F3, true⟩ =>
      some (.isoS [(.f, true), (.g, false)])
  | ⟨.K1, true⟩, ⟨.I1, false⟩ | ⟨.L1, true⟩, ⟨.I1, false⟩ | ⟨.E3, false⟩, ⟨.I1, false⟩ =>
      some (.subSwapIsoS [(.b, true), (.c, true)] [(.a, true), (.b, false)])
  | ⟨.K1, true⟩, ⟨.I1, true⟩ | ⟨.L1, true⟩, ⟨.I1, true⟩ | ⟨.E3, false⟩, ⟨.I1, true⟩ =>
      some (.subSwapIsoS [(.b, false), (.a, true)] [(.e, true)])
  | ⟨.K1, true⟩, ⟨.K1, false⟩ | ⟨.K1, true⟩, ⟨.L1, false⟩ | ⟨.K1, true⟩, ⟨.E3, true⟩
  | ⟨.L1, true⟩, ⟨.K1, false⟩ | ⟨.L1, true⟩, ⟨.L1, false⟩ | ⟨.L1, true⟩, ⟨.E3, true⟩
  | ⟨.E3, false⟩, ⟨.K1, false⟩ | ⟨.E3, false⟩, ⟨.L1, false⟩ | ⟨.E3, false⟩, ⟨.E3, true⟩ =>
      some (.isoS [(.a, true), (.b, false)])
  | ⟨.E2, false⟩, ⟨.I1, true⟩ =>
      some (.subSwapLB [(.a, true), (.e, true)])
  | ⟨.G2, true⟩, ⟨.I1, true⟩ =>
      some (.subSwapIsoS [(.d, false), (.e, false), (.a, true), (.e, true)]
        [(.b, false), (.c, false)])
  | ⟨.E4, true⟩, ⟨.J1, false⟩ =>
      some (.subSwapLB [(.c, true), (.f, true)])
  | ⟨.G4, false⟩, ⟨.J1, false⟩ =>
      some (.subSwapIsoS [(.c, false), (.d, false), (.c, true), (.f, true)]
        [(.e, false), (.g, false)])
  | _, _ => none

private theorem cl01_check :
    survivingBlockTypes.all (fun L ↦
      if step2SendRight L == 0 then true
      else
        survivingBlockTypes.all (fun R ↦
          if !isRbPair L R && pairValid L R then
            match cl01Witness L R with
            | some w => evalWin2Contra w (pairWinCol L R) (pairWinKnown true L R)
            | none => false
          else true)) = true := by
  decide +kernel

private theorem cl01_disjoint_step3_check :
    allBlockTypes.all (fun L ↦
      if !(step2SendRight L == 0) then !isStep3RightSender L else true) = true := by
  decide +kernel

theorem isRbPair_of_step2SendRight {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1))
    {L M : BlockType} (hL : HasBlockType b S (i - 1) L) (hM : HasBlockType b S i M)
    (hLD3 : L.basic ≠ .D3) (hMD3 : M.basic ≠ .D3) (hs2 : 0 < step2SendRight L) :
    isRbPair L M = true := by
  by_contra hnot
  have hM' : HasBlockType b S ((i - 1) + 1) M := by simpa [sub_add_cancel] using hM
  have hval := pairValid_of_adj hk hcut (i - 1) hL hM' hLD3 hMD3
  have hc := List.all_eq_true.mp cl01_check L (mem_survivingBlockTypes hLD3)
  have hz : (step2SendRight L == 0) = false := beq_false_of_ne (Nat.ne_of_gt hs2)
  simp only [hz, Bool.false_eq_true, ↓reduceIte] at hc
  have hc' := List.all_eq_true.mp hc M (mem_survivingBlockTypes hMD3)
  have hnot_b : (!isRbPair L M) = true := by cases hrb : isRbPair L M <;> simp_all
  simp only [hnot_b, hval, Bool.and_true, ↓reduceIte] at hc'
  cases hw : cl01Witness L M with
  | none => simp [hw] at hc'
  | some w =>
    rw [hw] at hc'
    exact evalWin2Contra_contra hk hcut (i - 1) (winColors_pairWinCol hL.toPre hM'.toPre)
      (winKnows_extPairWinKnown hcut hL hM') w hc'

theorem isLbPair_of_step2SendLeft {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1))
    {M R : BlockType} (hM : HasBlockType b S i M) (hR : HasBlockType b S (i + 1) R)
    (hMD3 : M.basic ≠ .D3) (hRD3 : R.basic ≠ .D3) (hs2 : 0 < step2SendLeft R) :
    isLbPair M R = true :=
  isRbPair_of_step2SendRight hk (optimalCut_rev hcut) (-i)
    (hasBlockType_rev_next hR) (hasBlockType_rev_at hM) hRD3 hMD3 hs2

private theorem step2OkLeft_of_adj {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1))
    {L M : BlockType} (hL : HasBlockType b S (i - 1) L) (hM : HasBlockType b S i M)
    (hLD3 : L.basic ≠ .D3) (hMD3 : M.basic ≠ .D3) :
    step2OkLeft L M = true := by
  rw [step2OkLeft, Bool.or_eq_true]
  by_cases hs2 : 0 < step2SendRight L
  · exact .inr (isRbPair_of_step2SendRight hk hcut i hL hM hLD3 hMD3 hs2)
  · have h0 : step2SendRight L = 0 := by omega
    exact .inl (by simp [h0])

theorem not_isStep3RightSender_of_step2SendRight_pos {L : BlockType} (hs2 : 0 < step2SendRight L) :
    isStep3RightSender L = false := by
  have hc := List.all_eq_true.mp cl01_disjoint_step3_check L (mem_allBlockTypes L)
  have hnz : (!(step2SendRight L == 0)) = true := by simp [Nat.ne_of_gt hs2]
  simp only [hnz, ↓reduceIte, Bool.not_eq_true'] at hc
  exact hc

theorem not_isStep3LeftSender_of_step2SendLeft_pos {R : BlockType} (hs2 : 0 < step2SendLeft R) :
    isStep3LeftSender R = false :=
  not_isStep3RightSender_of_step2SendRight_pos hs2

/-- **`Claim 12` (left-reception form, `goldberg.tex:373-391`)**: if block `i` receives
Step-2 charge from its left neighbour, then block `i` is a right boundary and its left neighbour
does not send/forward Step-3 charge right. -/
theorem cl01_right {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1))
    {L M : BlockType} (hL : HasBlockType b S (i - 1) L) (hM : HasBlockType b S i M)
    (hLD3 : L.basic ≠ .D3) (hMD3 : M.basic ≠ .D3) (hs2 : 0 < step2SendRight L) :
    IsRightBoundary k S i ∧ isStep3RightSender L = false :=
  ⟨isRightBoundary_of_isRbPair hk hL hM (isRbPair_of_step2SendRight hk hcut i hL hM hLD3 hMD3 hs2),
    not_isStep3RightSender_of_step2SendRight_pos hs2⟩

/-- **`Claim 12` (right-reception form, `goldberg.tex:373-391`)**: if block `i` receives
Step-2 charge from its right neighbour, then block `i` is a left boundary and its right neighbour
does not send/forward Step-3 charge left. -/
theorem cl01_left {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1))
    {M R : BlockType} (hM : HasBlockType b S i M) (hR : HasBlockType b S (i + 1) R)
    (hMD3 : M.basic ≠ .D3) (hRD3 : R.basic ≠ .D3) (hs2 : 0 < step2SendLeft R) :
    IsLeftBoundary k S i ∧ isStep3LeftSender R = false :=
  ⟨isLeftBoundary_of_isLbPair hk hM hR (isLbPair_of_step2SendLeft hk hcut i hM hR hMD3 hRD3 hs2),
    not_isStep3LeftSender_of_step2SendLeft_pos hs2⟩

end BoundaryAndCl01

/-! ### `Claim 13`, `Claim 14`, `Claim 15`, Step 3 DAG, and Local Bound -/

section ClaimsCl02Cl03AndDischarging

/-- Half-unit Step-1 charge received by block `M` from its left boundary edges `b_{i-1}a_i`,
`g_{i-1}f_i`. -/
@[expose] def step1RecvLeft (L M : BlockType) : ℕ :=
  (if M.inS .a && !L.inS .b then 2 else 0) + (if M.inS .f && !L.inS .g then 2 else 0)

theorem step1RecvLeft_def (L M : BlockType) :
    step1RecvLeft L M =
      (if M.inS .a && !L.inS .b then 2 else 0) + (if M.inS .f && !L.inS .g then 2 else 0) := rfl

/-- Maximum half-unit charge received by block `M` from its left neighbour `L` (Steps 1–3). -/
@[expose] def recvLeft (L M : BlockType) : ℕ :=
  step1RecvLeft L M + step2SendRight L +
    (if isStep3RightSender L && (step2SendRight L == 0) then 1 else 0)

/-- Maximum half-unit charge received by block `M` from its right neighbour `R` (Steps 1–3). -/
@[expose] def recvRight (M R : BlockType) : ℕ :=
  recvLeft R.rev M.rev

/-- Number of `{a, f}` slots belonging to `S` in block `M`. -/
@[expose] def afCount (M : BlockType) : ℕ :=
  (if M.inS .a then 1 else 0) + (if M.inS .f then 1 else 0)

private theorem cl02_check :
    survivingBlockTypes.all (fun L ↦
      survivingBlockTypes.all (fun M ↦
        if decide (recvLeft L M ≤ match afCount M with | 2 => 7 | 1 => 5 | _ => 1) then
          true
        else !(step2OkLeft L M && pairValid L M))) = true := by
  decide +kernel

private theorem cl02b_check :
    survivingBlockTypes.all (fun L ↦
      survivingBlockTypes.all (fun M ↦
        if decide (recvLeft L M ≤ match afCount M with | 2 => 6 | 1 => 4 | _ => 1) then
          true
        else !((L != ⟨.G2, true⟩) && (L != ⟨.G4, false⟩) && step2OkLeft L M &&
          pairValid L M))) = true := by
  decide +kernel

private theorem cl03_check :
    survivingBlockTypes.all (fun L ↦
      survivingBlockTypes.all (fun M ↦
        if decide (recvLeft L M ≤ match afCount M with | 2 => 0 | 1 => 3 | _ => 1) then
          true
        else !((step2SendRight L == 0) && !isRbPair L M && pairValid L M))) = true := by
  decide +kernel

/-- **`Claim 13` (`goldberg.tex:394-396`, left side)**: maximum half-unit charge block `i`
receives from its left neighbour is `7` (`3.5`), `5` (`2.5`), or `1` (`0.5`) according as
`|{a_i, f_i} ∩ S|` is `2`, `1`, or `0`. -/
theorem claim_cl02 {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1))
    {L M : BlockType} (hL : HasBlockType b S (i - 1) L) (hM : HasBlockType b S i M)
    (hLD3 : L.basic ≠ .D3) (hMD3 : M.basic ≠ .D3) :
    recvLeft L M ≤
      match (if M.inS .a then 1 else 0) + (if M.inS .f then 1 else 0) with
      | 2 => 7 | 1 => 5 | _ => 1 := by
  have hM' : HasBlockType b S ((i - 1) + 1) M := by simpa [sub_add_cancel] using hM
  have hval := pairValid_of_adj hk hcut (i - 1) hL hM' hLD3 hMD3
  have hok := step2OkLeft_of_adj hk hcut i hL hM hLD3 hMD3
  have hc := List.all_eq_true.mp (List.all_eq_true.mp cl02_check L (mem_survivingBlockTypes hLD3))
    M (mem_survivingBlockTypes hMD3)
  by_contra hbad
  have hd : decide (recvLeft L M ≤ match afCount M with | 2 => 7 | 1 => 5 | _ => 1) = false :=
    decide_eq_false hbad
  simp [hd, hok, hval] at hc

/-- **`Claim 13` (right side, `goldberg.tex:394-396`)**. -/
theorem claim_cl02_right {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1))
    {M R : BlockType} (hM : HasBlockType b S i M) (hR : HasBlockType b S (i + 1) R)
    (hMD3 : M.basic ≠ .D3) (hRD3 : R.basic ≠ .D3) :
    recvRight M R ≤
      match (if M.inS .b then 1 else 0) + (if M.inS .g then 1 else 0) with
      | 2 => 7 | 1 => 5 | _ => 1 := by
  have h := claim_cl02 hk (optimalCut_rev hcut) (-i)
    (hasBlockType_rev_next hR) (hasBlockType_rev_at hM) hRD3 hMD3
  simpa [recvRight, BlockType.inS_rev] using h

/-- **`Claim 14` (`goldberg.tex:398-400`, left side)**: when left neighbour is not
`G_2^T` or `G_4`, maximum half-unit charge from left is `6` (`3`), `4` (`2`), or `1` (`0.5`). -/
theorem claim_cl02b {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1))
    {L M : BlockType} (hL : HasBlockType b S (i - 1) L) (hM : HasBlockType b S i M)
    (hLD3 : L.basic ≠ .D3) (hMD3 : M.basic ≠ .D3)
    (hG2 : L ≠ ⟨.G2, true⟩) (hG4 : L ≠ ⟨.G4, false⟩) :
    recvLeft L M ≤
      match (if M.inS .a then 1 else 0) + (if M.inS .f then 1 else 0) with
      | 2 => 6 | 1 => 4 | _ => 1 := by
  have hM' : HasBlockType b S ((i - 1) + 1) M := by simpa [sub_add_cancel] using hM
  have hval := pairValid_of_adj hk hcut (i - 1) hL hM' hLD3 hMD3
  have hok := step2OkLeft_of_adj hk hcut i hL hM hLD3 hMD3
  have hn2 : (L != ⟨.G2, true⟩) = true := bne_iff_ne.mpr hG2
  have hn4 : (L != ⟨.G4, false⟩) = true := bne_iff_ne.mpr hG4
  have hc := List.all_eq_true.mp (List.all_eq_true.mp cl02b_check L (mem_survivingBlockTypes hLD3))
    M (mem_survivingBlockTypes hMD3)
  by_contra hbad
  have hd : decide (recvLeft L M ≤ match afCount M with | 2 => 6 | 1 => 4 | _ => 1) = false :=
    decide_eq_false hbad
  simp [hd, hn2, hn4, hok, hval] at hc

/-- **`Claim 14` (right side, `goldberg.tex:398-400`)**. -/
theorem claim_cl02b_right {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1))
    {M R : BlockType} (hM : HasBlockType b S i M) (hR : HasBlockType b S (i + 1) R)
    (hMD3 : M.basic ≠ .D3) (hRD3 : R.basic ≠ .D3)
    (hG2 : R ≠ ⟨.G2, false⟩) (hG4 : R ≠ ⟨.G4, true⟩) :
    recvRight M R ≤
      match (if M.inS .b then 1 else 0) + (if M.inS .g then 1 else 0) with
      | 2 => 6 | 1 => 4 | _ => 1 := by
  have hG2' : R.rev ≠ ⟨.G2, true⟩ := fun h ↦ hG2 (by
    have := congrArg BlockType.rev h; rwa [BlockType.rev_rev] at this)
  have hG4' : R.rev ≠ ⟨.G4, false⟩ := fun h ↦ hG4 (by
    have := congrArg BlockType.rev h; rwa [BlockType.rev_rev] at this)
  have h := claim_cl02b hk (optimalCut_rev hcut) (-i)
    (hasBlockType_rev_next hR) (hasBlockType_rev_at hM) hRD3 hMD3 hG2' hG4'
  simpa [recvRight, BlockType.inS_rev] using h

/-- **`Claim 15` (`goldberg.tex:402-404`, pair form)**: when `isRbPair L M = false`,
maximum half-unit charge from left is `0`, `3` (`1.5`), or `1` (`0.5`). -/
theorem claim_cl03_of_isRbPair_false {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1))
    {L M : BlockType} (hL : HasBlockType b S (i - 1) L) (hM : HasBlockType b S i M)
    (hLD3 : L.basic ≠ .D3) (hMD3 : M.basic ≠ .D3) (hnrb : isRbPair L M = false) :
    recvLeft L M ≤
      match (if M.inS .a then 1 else 0) + (if M.inS .f then 1 else 0) with
      | 2 => 0 | 1 => 3 | _ => 1 := by
  have hM' : HasBlockType b S ((i - 1) + 1) M := by simpa [sub_add_cancel] using hM
  have hval := pairValid_of_adj hk hcut (i - 1) hL hM' hLD3 hMD3
  have hok := step2OkLeft_of_adj hk hcut i hL hM hLD3 hMD3
  have hs0 : (step2SendRight L == 0) = true := by simpa [step2OkLeft, hnrb] using hok
  have hc := List.all_eq_true.mp (List.all_eq_true.mp cl03_check L (mem_survivingBlockTypes hLD3))
    M (mem_survivingBlockTypes hMD3)
  by_contra hbad
  have hd : decide (recvLeft L M ≤ match afCount M with | 2 => 0 | 1 => 3 | _ => 1) = false :=
    decide_eq_false hbad
  simp [hd, hs0, hnrb, hval] at hc

/-- **`Claim 15` (`goldberg.tex:402-404`, left side)**: when block `i` is not a right
boundary, maximum half-unit charge from left is `0`, `3` (`1.5`), or `1` (`0.5`). -/
theorem claim_cl03 {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1))
    {L M : BlockType} (hL : HasBlockType b S (i - 1) L) (hM : HasBlockType b S i M)
    (hLD3 : L.basic ≠ .D3) (hMD3 : M.basic ≠ .D3) (hnrb : ¬ IsRightBoundary k S i) :
    recvLeft L M ≤
      match (if M.inS .a then 1 else 0) + (if M.inS .f then 1 else 0) with
      | 2 => 0 | 1 => 3 | _ => 1 :=
  claim_cl03_of_isRbPair_false hk hcut i hL hM hLD3 hMD3
    (Bool.eq_false_iff.mpr fun h ↦ hnrb (isRightBoundary_of_isRbPair hk hL hM h))

/-- **`Claim 15` (right side, pair form, `goldberg.tex:402-404`)**. -/
theorem claim_cl03_right_of_isLbPair_false {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1))
    {M R : BlockType} (hM : HasBlockType b S i M) (hR : HasBlockType b S (i + 1) R)
    (hMD3 : M.basic ≠ .D3) (hRD3 : R.basic ≠ .D3) (hnlb : isLbPair M R = false) :
    recvRight M R ≤
      match (if M.inS .b then 1 else 0) + (if M.inS .g then 1 else 0) with
      | 2 => 0 | 1 => 3 | _ => 1 := by
  have h := claim_cl03_of_isRbPair_false hk (optimalCut_rev hcut) (-i)
    (hasBlockType_rev_next hR) (hasBlockType_rev_at hM) hRD3 hMD3 hnlb
  simpa [recvRight, BlockType.inS_rev] using h

/-- **`Claim 15` (right side, `goldberg.tex:402-404`)**. -/
theorem claim_cl03_right {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S) (i : ZMod (2 * k + 1))
    {M R : BlockType} (hM : HasBlockType b S i M) (hR : HasBlockType b S (i + 1) R)
    (hMD3 : M.basic ≠ .D3) (hRD3 : R.basic ≠ .D3) (hnlb : ¬ IsLeftBoundary k S i) :
    recvRight M R ≤
      match (if M.inS .b then 1 else 0) + (if M.inS .g then 1 else 0) with
      | 2 => 0 | 1 => 3 | _ => 1 :=
  claim_cl03_right_of_isLbPair_false hk hcut i hM hR hMD3 hRD3
    (Bool.eq_false_iff.mpr fun h ↦ hnlb (isLeftBoundary_of_isLbPair hk hM hR h))

/-- Blocks that can carry active rightward Step-3 charge (`E_1, E_1^T, G_3^T, C_2^T, C_4`). -/
@[expose] def isStep3SourceRight (t : BlockType) : Bool :=
  (t.basic == .E1) || (t == ⟨.G3, true⟩) || (t == ⟨.C2, true⟩) || (t == ⟨.C4, false⟩)

/-- Exact rightward Step-3 half-unit flow emitted by block `c` with two predecessors `(a, b)`. -/
@[expose] def step3RightOut (a b c : BlockType) : ℤ :=
  if (c.basic == .E1) ||
     (c == ⟨.G3, true⟩ && (b.basic == .E1)) ||
     ((c == ⟨.C2, true⟩ || c == ⟨.C4, false⟩) && b == ⟨.G3, true⟩ && (a.basic == .E1)) then
    1
  else 0

/-- Exact leftward Step-3 half-unit flow emitted by block `c` with right successors `(b, a)`. -/
@[expose] def step3LeftOut (c b a : BlockType) : ℤ :=
  step3RightOut a.rev b.rev c.rev

private theorem step3_dag_pair_check :
    survivingBlockTypes.all (fun x ↦
      survivingBlockTypes.all (fun y ↦
        ((if y.basic == .E1 then !isStep3SourceRight x else true) &&
          (if y == ⟨.G3, true⟩ then isStep3SourceRight x == (x.basic == .E1) else true) &&
          (if y == ⟨.C2, true⟩ || y == ⟨.C4, false⟩ then
              isStep3SourceRight x == (x == ⟨.G3, true⟩) else true) &&
          (if y == ⟨.C2, false⟩ || y == ⟨.C4, true⟩ || y == ⟨.G3, false⟩ then
              !isStep3SourceRight x else true)) ||
        !pairValid x y)) = true := by
  decide +kernel

theorem step3RightOut_le_source {a b c : BlockType} :
    step3RightOut a b c ≤ if isStep3SourceRight c then 1 else 0 := by
  dsimp only [step3RightOut]
  cases hc : isStep3SourceRight c
  · simp only [isStep3SourceRight, Bool.or_eq_false_iff] at hc
    rcases hc with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    simp [h1, h2, h3, h4]
  · simp only [↓reduceIte]
    split_ifs <;> norm_num

theorem step3RightOut_nonneg {a b c : BlockType} : 0 ≤ step3RightOut a b c := by
  dsimp only [step3RightOut]
  split_ifs <;> norm_num

private theorem step3_dag_pair {c M : BlockType} (hcD : c.basic ≠ .D3) (hMD : M.basic ≠ .D3)
    (hval : pairValid c M = true) :
    (if M.basic == .E1 then !isStep3SourceRight c else true) = true ∧
    (if M == ⟨.G3, true⟩ then isStep3SourceRight c == (c.basic == .E1) else true) = true ∧
    (if M == ⟨.C2, true⟩ || M == ⟨.C4, false⟩ then
      isStep3SourceRight c == (c == ⟨.G3, true⟩) else true) = true ∧
    (if M == ⟨.C2, false⟩ || M == ⟨.C4, true⟩ || M == ⟨.G3, false⟩ then
      !isStep3SourceRight c else true) = true := by
  have hc := List.all_eq_true.mp (List.all_eq_true.mp step3_dag_pair_check c
    (mem_survivingBlockTypes hcD)) M (mem_survivingBlockTypes hMD)
  simp only [hval, Bool.not_true, Bool.or_false, Bool.and_eq_true] at hc
  exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩

theorem step3RightOut_before_E1 {a b c M : BlockType}
    (hcD : c.basic ≠ .D3) (hMD : M.basic ≠ .D3) (hval : pairValid c M = true)
    (hE1 : M.basic = .E1) :
    step3RightOut a b c = 0 := by
  have h1 := (step3_dag_pair hcD hMD hval).1
  simp only [hE1, beq_self_eq_true, ↓reduceIte, Bool.not_eq_true'] at h1
  have hle := step3RightOut_le_source (a := a) (b := b) (c := c)
  have hge := step3RightOut_nonneg (a := a) (b := b) (c := c)
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hle
  omega

theorem step3RightOut_eq_of_E1 {a b c : BlockType} (hc : c.basic = .E1) :
    step3RightOut a b c = 1 := by
  simp [step3RightOut, hc]

private theorem step3RightOut_eq_zero_of_not_source {a b c : BlockType}
    (hns : isStep3SourceRight c = false) : step3RightOut a b c = 0 := by
  have hle := step3RightOut_le_source (a := a) (b := b) (c := c)
  have hge := step3RightOut_nonneg (a := a) (b := b) (c := c)
  simp only [hns, Bool.false_eq_true, ↓reduceIte] at hle
  omega

theorem step3RightOut_forwarder {a b c M : BlockType}
    (_hbD : b.basic ≠ .D3) (hcD : c.basic ≠ .D3) (hMD : M.basic ≠ .D3)
    (hvcM : pairValid c M = true) (_hvbc : pairValid b c = true)
    (hfwd : isStep3Forwarder M = true) :
    step3RightOut b c M = step3RightOut a b c := by
  have hdag := step3_dag_pair hcD hMD hvcM
  have hM_cases : M = ⟨.C2, false⟩ ∨ M = ⟨.C2, true⟩ ∨ M = ⟨.C4, false⟩ ∨
      M = ⟨.C4, true⟩ ∨ M = ⟨.G3, false⟩ ∨ M = ⟨.G3, true⟩ := by
    rcases M with ⟨bt, r⟩
    cases bt <;> cases r <;> simp [isStep3Forwarder] at hfwd <;> simp
  rcases hM_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · have hns : isStep3SourceRight c = false := by
      have h4 := hdag.2.2.2
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, Bool.not_eq_true'] at h4
      exact h4
    rw [step3RightOut_eq_zero_of_not_source hns]
    simp [step3RightOut]
  · have heqc : isStep3SourceRight c = (c == ⟨.G3, true⟩) := by
      have h3 := hdag.2.2.1
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, beq_iff_eq] at h3
      exact h3
    by_cases hG3T : c = ⟨.G3, true⟩
    · subst hG3T
      by_cases hb : b.basic = .E1 <;> simp [step3RightOut, hb]
    · have hns : isStep3SourceRight c = false := heqc.trans (beq_false_of_ne hG3T)
      rw [step3RightOut_eq_zero_of_not_source hns]
      simp [step3RightOut, hG3T]
  · have heqc : isStep3SourceRight c = (c == ⟨.G3, true⟩) := by
      have h3 := hdag.2.2.1
      simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte, beq_iff_eq] at h3
      exact h3
    by_cases hG3T : c = ⟨.G3, true⟩
    · subst hG3T
      by_cases hb : b.basic = .E1 <;> simp [step3RightOut, hb]
    · have hns : isStep3SourceRight c = false := heqc.trans (beq_false_of_ne hG3T)
      rw [step3RightOut_eq_zero_of_not_source hns]
      simp [step3RightOut, hG3T]
  · have hns : isStep3SourceRight c = false := by
      have h4 := hdag.2.2.2
      simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte,
        Bool.not_eq_true'] at h4
      exact h4
    rw [step3RightOut_eq_zero_of_not_source hns]
    simp [step3RightOut]
  · have hns : isStep3SourceRight c = false := by
      have h4 := hdag.2.2.2
      simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte, Bool.not_eq_true'] at h4
      exact h4
    rw [step3RightOut_eq_zero_of_not_source hns]
    simp [step3RightOut]
  · have heqc : isStep3SourceRight c = (c.basic == .E1) := by
      have h2 := hdag.2.1
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h2
      exact h2
    by_cases hcE1 : c.basic = .E1
    · rw [step3RightOut_eq_of_E1 hcE1]
      simp [step3RightOut, hcE1]
    · have hns : isStep3SourceRight c = false := heqc.trans (beq_false_of_ne hcE1)
      rw [step3RightOut_eq_zero_of_not_source hns]
      simp [step3RightOut, hcE1]

/-- Number of internal cut edges (`8` block edges) of block type `M`. -/
@[expose] def blockIntCut (M : BlockType) : ℕ :=
  intBlockEdges.countP fun p ↦ M.inS p.1 != M.inS p.2

private theorem countP_cons_eq_add {α : Type*} (p : α → Bool) (x : α) (xs : List α) :
    (x :: xs).countP p = xs.countP p + (if p x then 1 else 0) := by
  rw [List.countP_cons]

theorem blockIntCut_eq (M : BlockType) :
    blockIntCut M =
      (if M.inS .a != M.inS .b then 1 else 0) +
      (if M.inS .a != M.inS .e then 1 else 0) +
      (if M.inS .b != M.inS .c then 1 else 0) +
      (if M.inS .c != M.inS .d then 1 else 0) +
      (if M.inS .c != M.inS .f then 1 else 0) +
      (if M.inS .d != M.inS .e then 1 else 0) +
      (if M.inS .e != M.inS .g then 1 else 0) +
      (if M.inS .f != M.inS .g then 1 else 0) := by
  rw [blockIntCut, intBlockEdges]
  repeat rw [countP_cons_eq_add]
  simp only [List.countP_nil, Nat.zero_add]
  ac_rfl

/-- Hub cut edge contribution (`d_i ∉ S`) of block type `M` (`1` iff `d_i ∉ S`, since
`.center ∈ S`). -/
@[expose] def blockDhCut (M : BlockType) : ℕ :=
  if M.inS .d then 0 else 1

theorem blockDhCut_def (M : BlockType) : blockDhCut M = if M.inS .d then 0 else 1 := rfl

/-- Base internal + hub cut contribution of block `M` in half-units (`2 * intCut + 2 * dhCut`). -/
@[expose] def blockBaseCut (M : BlockType) : ℕ :=
  2 * blockIntCut M + 2 * blockDhCut M

theorem blockBaseCut_def (M : BlockType) :
    blockBaseCut M = 2 * blockIntCut M + 2 * blockDhCut M := rfl

/-- Right-boundary check using precomputed internal complement reachability `r4`. -/
private def isRbPairWith (r4 : Bool) (L M : BlockType) : Bool :=
  (!L.inS .b && M.inS .a && L.inS .g) ||
  (!L.inS .g && L.inS .b && M.inS .f) ||
  (!L.inS .b && !L.inS .g && M.inS .a && M.inS .f) ||
  ((!M.inS .a || !M.inS .f) && r4)

private theorem isRbPairWith_eq (L M : BlockType) :
    isRbPairWith
      (!blockReachBool M .a .b && !blockReachBool M .a .g &&
       !blockReachBool M .f .b && !blockReachBool M .f .g) L M = isRbPair L M := by
  simp [isRbPairWith, isRbPair, Bool.and_assoc]

/-- Upper bound on half-unit left-side Step-1+2+3 contribution into `M` when right-boundary bit
equals `rb`. -/
@[expose] def maxLeftHalf (M : BlockType) (rb : Bool) : ℤ :=
  survivingBlockTypes.foldl (fun acc L ↦
    if pairValid L M && (isRbPair L M == rb) && step2OkLeft L M then
      let s1 : ℤ := step1RecvLeft L M
      let s2 : ℤ := step2SendRight L
      let s3 : ℤ :=
        if (M.basic == .E1) || isStep3Forwarder M || !isStep3SourceRight L then 0 else 1
      max acc (s1 + s2 + s3)
    else acc) (-100)

private def maxLeftHalfFast (M : BlockType) (rb : Bool) : ℤ :=
  let r4 := !blockReachBool M .a .b && !blockReachBool M .a .g &&
    !blockReachBool M .f .b && !blockReachBool M .f .g
  let noS3M := (M.basic == .E1) || isStep3Forwarder M
  survivingBlockTypes.foldl (fun acc L ↦
    let s1 : ℤ := step1RecvLeft L M
    let s2 : ℤ := step2SendRight L
    let s3 : ℤ := if noS3M || !isStep3SourceRight L then 0 else 1
    let val := s1 + s2 + s3
    if acc < val then
      if ((step2SendRight L == 0) || rb) && (isRbPairWith r4 L M == rb) && pairValid L M then
        val
      else acc
    else acc) (-100)

private theorem foldl_max_if_congr {α : Type*} (xs : List α) (p p' : α → Bool)
    (hp : ∀ x ∈ xs, p x = p' x) (f : α → ℤ) (init : ℤ) :
    xs.foldl (fun acc x ↦ if p x then max acc (f x) else acc) init =
      xs.foldl (fun acc x ↦
        let val := f x
        if acc < val then if p' x then val else acc else acc) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons hd tl ih =>
    have hhd := hp hd List.mem_cons_self
    have htl : ∀ x ∈ tl, p x = p' x := fun x hx ↦ hp x (List.mem_cons_of_mem hd hx)
    simp only [List.foldl_cons]
    have hstep :
        (if p hd = true then max init (f hd) else init) =
          (if init < f hd then if p' hd = true then f hd else init else init) := by
      rw [hhd]
      cases p' hd <;> simp
      omega
    rw [hstep]
    exact ih htl _

private theorem maxLeftHalf_eq_fast (M : BlockType) (rb : Bool) :
    maxLeftHalf M rb = maxLeftHalfFast M rb := by
  dsimp only [maxLeftHalf, maxLeftHalfFast]
  refine foldl_max_if_congr survivingBlockTypes _ _ (fun L _ ↦ ?_) _ (-100)
  rw [isRbPairWith_eq]
  cases hrb : isRbPair L M <;> cases rb <;> cases h0 : (step2SendRight L == 0) <;>
    cases pairValid L M <;> simp [step2OkLeft, hrb, h0]

private theorem le_foldl_max {α : Type*} (xs : List α) (p : α → Bool) (f : α → ℤ)
    (init : ℤ) {x₀ : α} (hx₀ : x₀ ∈ xs) (hp : p x₀ = true) :
    f x₀ ≤ xs.foldl (fun acc x ↦ if p x then max acc (f x) else acc) init := by
  have hge_init : ∀ (l : List α) a,
      a ≤ l.foldl (fun acc x ↦ if p x then max acc (f x) else acc) a := by
    intro l
    induction l with
    | nil => intro a; exact le_rfl
    | cons hd tl ih =>
      intro a
      rw [List.foldl_cons]
      split_ifs
      · exact (le_max_left a (f hd)).trans (ih _)
      · exact ih a
  induction xs generalizing init with
  | nil => cases hx₀
  | cons hd tl ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx₀ with rfl | htl
    · simp only [hp, ↓reduceIte]
      exact (le_max_right init (f x₀)).trans (hge_init tl _)
    · exact ih _ htl

private theorem discharging_local_bound_fast_check :
    survivingBlockTypes.all (fun M ↦
      let mRF := maxLeftHalfFast M false
      let mRT := maxLeftHalfFast M true
      let mLF := maxLeftHalfFast M.rev false
      let mLT := maxLeftHalfFast M.rev true
      let out : ℤ := (step2SendLeft M : ℤ) + (step2SendRight M : ℤ) +
        (if M.basic == .E1 then (2 : ℤ) else 0)
      let base : ℤ := (blockBaseCut M : ℤ) - out
      (base + mRF + mLF ≤ 4) &&
      (base + mRF + mLT ≤ 10) &&
      (base + mRT + mLF ≤ 10) &&
      (base + mRT + mLT ≤ 16)) = true := by
  decide +kernel

private theorem discharging_local_bound_check :
    survivingBlockTypes.all (fun M ↦
      ([false, true] : List Bool).all (fun rb ↦
        ([false, true] : List Bool).all (fun lb ↦
          (blockBaseCut M : ℤ) + maxLeftHalf M rb + maxLeftHalf M.rev lb -
            ((step2SendLeft M : ℤ) + (step2SendRight M : ℤ) +
              (if M.basic == .E1 then (2 : ℤ) else 0)) ≤
            4 + (if rb then 6 else 0) + (if lb then 6 else 0)))) = true := by
  rw [List.all_eq_true]
  intro M hM
  have hc := List.all_eq_true.mp discharging_local_bound_fast_check M hM
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  simp only [maxLeftHalf_eq_fast]
  rw [List.all_eq_true]
  rintro (_ | _) _ <;> rw [List.all_eq_true] <;> rintro (_ | _) _ <;>
    simp only [decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
  · linarith [hc.1.1.1]
  · linarith [hc.1.1.2]
  · linarith [hc.1.2]
  · linarith [hc.2]

/-- Local half-unit discharging inequality at block `i`: for any block sequence `t` realized by
an optimal maximal cut `(b, S)` with `φ(b) < 4 + 1/(k+1)`, the net half-unit charge at block `i`
is at most `4 + 6 · rb + 6 · lb` (`2 + 3 · rb + 3 · lb` in unit charges). -/
theorem block_finalHalfCharge_le {k : ℕ} (hk : 1 ≤ k) {b : ReducedVertex k → ℤ}
    {S : Set (ReducedVertex k)} (hcut : IsOptimalMaximalCut b S)
    (t : ZMod (2 * k + 1) → BlockType)
    (htD : ∀ j, (t j).basic ≠ .D3)
    (ht : ∀ j, HasBlockType b S j (t j)) (i : ZMod (2 * k + 1)) :
    (blockBaseCut (t i) : ℤ) +
      ((step1RecvLeft (t (i - 1)) (t i) : ℤ) + (step1RecvLeft (t (i + 1)).rev (t i).rev : ℤ)) +
      ((step2SendRight (t (i - 1)) : ℤ) + (step2SendLeft (t (i + 1)) : ℤ) -
        (step2SendLeft (t i) : ℤ) - (step2SendRight (t i) : ℤ)) +
      (step3RightOut (t (i - 3)) (t (i - 2)) (t (i - 1)) -
        step3RightOut (t (i - 2)) (t (i - 1)) (t i)) +
      (step3LeftOut (t (i + 1)) (t (i + 2)) (t (i + 3)) -
        step3LeftOut (t i) (t (i + 1)) (t (i + 2))) ≤
      4 + (if isRbPair (t (i - 1)) (t i) then 6 else 0) +
        (if isLbPair (t i) (t (i + 1)) then 6 else 0) := by
  let L := t (i - 1)
  let M := t i
  let R := t (i + 1)
  have hL := ht (i - 1); have hM := ht i; have hR := ht (i + 1)
  have hLD := htD (i - 1); have hMD := htD i; have hRD := htD (i + 1)
  have hM' : HasBlockType b S ((i - 1) + 1) M := by simpa [sub_add_cancel] using hM
  have hvLM : pairValid L M = true := pairValid_of_adj hk hcut (i - 1) hL hM' hLD hMD
  have hvMR : pairValid M R = true := pairValid_of_adj hk hcut i hM hR hMD hRD
  have hvRM' : pairValid R.rev M.rev = true := (pairValid_rev_iff M R).trans hvMR
  have hokL : step2OkLeft L M = true := step2OkLeft_of_adj hk hcut i hL hM hLD hMD
  have hokR : step2OkLeft R.rev M.rev = true :=
    step2OkLeft_of_adj hk (optimalCut_rev hcut) (-i)
      (hasBlockType_rev_next hR) (hasBlockType_rev_at hM) hRD hMD
  have hidx2 : (i - 2 : ZMod (2 * k + 1)) + 1 = i - 1 := by ring
  have hv21 : pairValid (t (i - 2)) L = true :=
    pairValid_of_adj hk hcut (i - 2) (ht (i - 2)) (by simpa [hidx2] using hL) (htD (i - 2)) hLD
  let s3L : ℤ :=
    if (M.basic == .E1) || isStep3Forwarder M || !isStep3SourceRight L then 0 else 1
  let s3R : ℤ :=
    if (M.rev.basic == .E1) || isStep3Forwarder M.rev || !isStep3SourceRight R.rev then 0 else 1
  have hs3L_bound : step3RightOut (t (i - 3)) (t (i - 2)) L -
      step3RightOut (t (i - 2)) L M ≤ s3L - (if M.basic == .E1 then 1 else 0) := by
    by_cases hE1 : M.basic = .E1
    · have h0 : step3RightOut (t (i - 3)) (t (i - 2)) L = 0 :=
        step3RightOut_before_E1 (a := t (i - 3)) (b := t (i - 2)) hLD hMD hvLM hE1
      have h1 : step3RightOut (t (i - 2)) L M = 1 :=
        step3RightOut_eq_of_E1 (a := t (i - 2)) (b := L) hE1
      rw [h0, h1]
      simp [s3L, hE1]
    · by_cases hfwd : isStep3Forwarder M = true
      · have heq : step3RightOut (t (i - 2)) L M = step3RightOut (t (i - 3)) (t (i - 2)) L :=
          step3RightOut_forwarder (a := t (i - 3)) (htD (i - 2)) hLD hMD hvLM hv21 hfwd
        rw [heq]
        simp [s3L, hE1, hfwd]
      · have hle := step3RightOut_le_source (a := t (i - 3)) (b := t (i - 2)) (c := L)
        have hge := step3RightOut_nonneg (a := t (i - 2)) (b := L) (c := M)
        cases hsrc : isStep3SourceRight L <;> simp [s3L, hE1, hfwd, hsrc] at hle ⊢ <;> omega
  have hidx_p2 : (i + 1 : ZMod (2 * k + 1)) + 1 = i + 2 := by ring
  have hv12 : pairValid R (t (i + 2)) = true :=
    pairValid_of_adj hk hcut (i + 1) hR (by simpa [hidx_p2] using ht (i + 2)) hRD (htD (i + 2))
  have hv21R : pairValid (t (i + 2)).rev R.rev = true :=
    (pairValid_rev_iff R (t (i + 2))).trans hv12
  have hs3R_bound : step3LeftOut R (t (i + 2)) (t (i + 3)) - step3LeftOut M R (t (i + 2)) ≤
      s3R - (if M.basic == .E1 then 1 else 0) := by
    change step3RightOut (t (i + 3)).rev (t (i + 2)).rev R.rev -
        step3RightOut (t (i + 2)).rev R.rev M.rev ≤
      s3R - (if M.basic == .E1 then 1 else 0)
    have hMD' : M.rev.basic ≠ .D3 := hMD
    have hRD' : R.rev.basic ≠ .D3 := hRD
    have h2D' : (t (i + 2)).rev.basic ≠ .D3 := htD (i + 2)
    by_cases hE1 : M.basic = .E1
    · have hE1' : M.rev.basic = .E1 := hE1
      have h0 : step3RightOut (t (i + 3)).rev (t (i + 2)).rev R.rev = 0 :=
        step3RightOut_before_E1 (a := (t (i + 3)).rev) (b := (t (i + 2)).rev)
          hRD' hMD' hvRM' hE1'
      have h1 : step3RightOut (t (i + 2)).rev R.rev M.rev = 1 :=
        step3RightOut_eq_of_E1 (a := (t (i + 2)).rev) (b := R.rev) hE1'
      rw [h0, h1]
      simp [s3R, hE1, hE1']
    · by_cases hfwd : isStep3Forwarder M = true
      · have hfwd' : isStep3Forwarder M.rev = true := (isStep3Forwarder_rev M).trans hfwd
        have heq : step3RightOut (t (i + 2)).rev R.rev M.rev =
            step3RightOut (t (i + 3)).rev (t (i + 2)).rev R.rev :=
          step3RightOut_forwarder (a := (t (i + 3)).rev) h2D' hRD' hMD' hvRM' hv21R hfwd'
        rw [heq]
        simp [s3R, hE1, hfwd']
      · have hfwd' : isStep3Forwarder M.rev = false := by
          rw [isStep3Forwarder_rev]; exact Bool.eq_false_iff.mpr hfwd
        have hE1' : M.rev.basic ≠ .E1 := hE1
        have hle := step3RightOut_le_source (a := (t (i + 3)).rev) (b := (t (i + 2)).rev)
          (c := R.rev)
        have hge := step3RightOut_nonneg (a := (t (i + 2)).rev) (b := R.rev) (c := M.rev)
        cases hsrc : isStep3SourceRight R.rev <;>
          simp [s3R, hE1, hE1', hfwd', hsrc] at hle ⊢ <;> omega
  have hmaxL : (step1RecvLeft L M : ℤ) + (step2SendRight L : ℤ) + s3L ≤
      maxLeftHalf M (isRbPair L M) :=
    le_foldl_max survivingBlockTypes
      (fun x ↦ pairValid x M && (isRbPair x M == isRbPair L M) && step2OkLeft x M)
      (fun x ↦ (step1RecvLeft x M : ℤ) + (step2SendRight x : ℤ) +
        (if (M.basic == .E1) || isStep3Forwarder M || !isStep3SourceRight x then 0 else 1))
      (-100) (mem_survivingBlockTypes hLD)
      (by simp only [Bool.and_eq_true, beq_self_eq_true, and_true]; exact ⟨hvLM, hokL⟩)
  have hmaxR : (step1RecvLeft R.rev M.rev : ℤ) + (step2SendLeft R : ℤ) + s3R ≤
      maxLeftHalf M.rev (isLbPair M R) := by
    change (step1RecvLeft R.rev M.rev : ℤ) + (step2SendRight R.rev : ℤ) + s3R ≤
      maxLeftHalf M.rev (isRbPair R.rev M.rev)
    exact le_foldl_max survivingBlockTypes
      (fun x ↦ pairValid x M.rev && (isRbPair x M.rev == isRbPair R.rev M.rev) &&
        step2OkLeft x M.rev)
      (fun x ↦ (step1RecvLeft x M.rev : ℤ) + (step2SendRight x : ℤ) +
        (if (M.rev.basic == .E1) || isStep3Forwarder M.rev || !isStep3SourceRight x then 0 else 1))
      (-100) (mem_survivingBlockTypes hRD)
      (by simp only [Bool.and_eq_true, beq_self_eq_true, and_true]; exact ⟨hvRM', hokR⟩)
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    discharging_local_bound_check M (mem_survivingBlockTypes hMD))
    (isRbPair L M) (by cases isRbPair L M <;> simp))
    (isLbPair M R) (by cases isLbPair M R <;> simp)
  rw [decide_eq_true_eq] at hchk
  have he1_sum :
      (if M.basic == .E1 then (1 : ℤ) else 0) + (if M.basic == .E1 then (1 : ℤ) else 0) =
        if M.basic == .E1 then (2 : ℤ) else 0 := by
    cases M.basic == .E1 <;> rfl
  change (blockBaseCut M : ℤ) +
      ((step1RecvLeft L M : ℤ) + (step1RecvLeft R.rev M.rev : ℤ)) +
      ((step2SendRight L : ℤ) + (step2SendLeft R : ℤ) -
        (step2SendLeft M : ℤ) - (step2SendRight M : ℤ)) +
      (step3RightOut (t (i - 3)) (t (i - 2)) L -
        step3RightOut (t (i - 2)) L M) +
      (step3LeftOut R (t (i + 2)) (t (i + 3)) -
        step3LeftOut M R (t (i + 2))) ≤
      4 + (if isRbPair L M then 6 else 0) + (if isLbPair M R then 6 else 0)
  linarith [hchk, hmaxL, hmaxR, hs3L_bound, hs3R_bound, he1_sum]

end ClaimsCl02Cl03AndDischarging

end Papers.arxiv_2109_02921
