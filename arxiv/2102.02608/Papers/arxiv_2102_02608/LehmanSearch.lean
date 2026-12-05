module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mira Gonen, Michael Langberg, Alex
   Sprintson, "Minimizing the alphabet size in codes with restricted error sets",
   arXiv:2102.02608 (v1), https://arxiv.org/abs/2102.02608, DOI:
   https://doi.org/10.1109/tit.2024.3352052. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02608.LehmanCanon
public import Papers.arxiv_2102_02608.LehmanSearchBranch4
public import Papers.arxiv_2102_02608.LehmanSearchBranch54
public import Papers.arxiv_2102_02608.LehmanSearchBranchOrb108

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Symmetry-Reduced Soundness Proof for Non-5-Colorability of $G_{3,2}$

This module connects the symmetry-reduced 5-coloring refutation certificates in
`LehmanSearchCert`, `LehmanSearchBranch4`, `LehmanSearchBranch54`, and `LehmanSearchBranchOrb108`
to strong colorings of $G_{3,2} = \mathrm{extremalHypergraph}\;3\;2$ via the tree-backed
canonical indexing in `LehmanCanon`, proving
`six_le_strongChromaticNumber_extremalHypergraph_three_two` ($\chi(G_{3,2}) \ge 6$) in
Proposition 3 (`\label{prop:gap}`) of Gonen, Langberg, and Sprintson, *Minimizing the alphabet
size in codes with restricted error sets*.

## Main declarations

* `Papers.«arxiv-2102.02608».six_le_strongChromaticNumber_extremalHypergraph_three_two`:
  $\chi(G_{3,2}) \ge 6$.

## Source correspondence

* `CodedCooperative31.tex`:
  `\label{prop:gap}` (`six_le_strongChromaticNumber_extremalHypergraph_three_two`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_02608

open Hypergraph

section OrbitReduction

private def toFun9 (t : List ℕ) (i : Fin 9) : Fin 9 :=
  ⟨t.getD i.1 0 % 9, Nat.mod_lt _ (by decide)⟩

private def permIdx (t : List ℕ) (i : ℕ) : ℕ :=
  let v := canonVecTree.lookup i
  match t with
  | [t0, t1, t2, t3, t4, t5, t6, t7, t8] =>
    canonVec9 (v.get (t0 % 9)) (v.get (t1 % 9)) (v.get (t2 % 9))
      (v.get (t3 % 9)) (v.get (t4 % 9)) (v.get (t5 % 9))
      (v.get (t6 % 9)) (v.get (t7 % 9)) (v.get (t8 % 9))
  | _ =>
    canonVec9 (v.get (toFun9 t 0).1) (v.get (toFun9 t 1).1) (v.get (toFun9 t 2).1)
      (v.get (toFun9 t 3).1) (v.get (toFun9 t 4).1) (v.get (toFun9 t 5).1)
      (v.get (toFun9 t 6).1) (v.get (toFun9 t 7).1) (v.get (toFun9 t 8).1)

private def permAction (t : List ℕ) (i : Fin 280) : Fin 280 :=
  let raw := permIdx t i.1
  if h : raw < 280 then ⟨raw, h⟩ else 0

private lemma permAction_eq_canonIdx (t : List ℕ) (i : Fin 280) :
    permAction t i = canonIdx fun j ↦ vecOfIdx i (toFun9 t j) := by
  have hidx_eq : permIdx t i.1 = canonVec9
      (vecOfIdx i (toFun9 t 0)).1 (vecOfIdx i (toFun9 t 1)).1
      (vecOfIdx i (toFun9 t 2)).1 (vecOfIdx i (toFun9 t 3)).1
      (vecOfIdx i (toFun9 t 4)).1 (vecOfIdx i (toFun9 t 5)).1
      (vecOfIdx i (toFun9 t 6)).1 (vecOfIdx i (toFun9 t 7)).1
      (vecOfIdx i (toFun9 t 8)).1 := by
    rw [← vecTree_get_eq i (toFun9 t 0), ← vecTree_get_eq i (toFun9 t 1),
      ← vecTree_get_eq i (toFun9 t 2), ← vecTree_get_eq i (toFun9 t 3),
      ← vecTree_get_eq i (toFun9 t 4), ← vecTree_get_eq i (toFun9 t 5),
      ← vecTree_get_eq i (toFun9 t 6), ← vecTree_get_eq i (toFun9 t 7),
      ← vecTree_get_eq i (toFun9 t 8)]
    dsimp only [permIdx]
    split <;> simp [toFun9, List.getD]
  dsimp only [permAction]
  rw [canonIdx_def, hidx_eq]

private lemma permAction_eq_of_val {t : List ℕ} {i u : Fin 280}
    (h : permIdx t i.1 = u.1) : permAction t i = u := by
  dsimp only [permAction]
  rw [dite_eq_left (h ▸ u.2)]
  exact Fin.ext h

private def isK4PermNat (t : List ℕ) : Bool :=
  let k0 := permIdx t 0
  let k1 := permIdx t 155
  let k2 := permIdx t 217
  let k3 := permIdx t 236
  let inK4 (x : ℕ) : Bool := x == 0 || x == 155 || x == 217 || x == 236
  (List.range 9).all (fun x ↦ (List.range 9).any fun y ↦ t.getD y 0 % 9 == x) &&
    inK4 k0 && inK4 k1 && inK4 k2 && inK4 k3 &&
    k0 != k1 && k0 != k2 && k0 != k3 && k1 != k2 && k1 != k3 && k2 != k3

private lemma permFive_of_distinct {c0 c1 c2 c3 c4 : Fin 5}
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h03 : c0 ≠ c3) (h04 : c0 ≠ c4)
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h14 : c1 ≠ c4)
    (h23 : c2 ≠ c3) (h24 : c2 ≠ c4) (h34 : c3 ≠ c4) :
    ∃ σ : Equiv.Perm (Fin 5),
      σ c0 = 0 ∧ σ c1 = 1 ∧ σ c2 = 2 ∧ σ c3 = 3 ∧ σ c4 = 4 := by
  let invMap : Fin 5 → Fin 5 := ![c0, c1, c2, c3, c4]
  have hinv_val : ∀ x : Fin 5,
      invMap x = match x with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 := by
    intro x; fin_cases x <;> rfl
  have hinv_inj : Function.Injective invMap := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp only [hinv_val] at hab <;>
      first | rfl | exact absurd hab h01 | exact absurd hab h02 | exact absurd hab h03 |
        exact absurd hab h04 | exact absurd hab h12 | exact absurd hab h13 |
        exact absurd hab h14 | exact absurd hab h23 | exact absurd hab h24 |
        exact absurd hab h34 | exact absurd hab h01.symm | exact absurd hab h02.symm |
        exact absurd hab h03.symm | exact absurd hab h04.symm | exact absurd hab h12.symm |
        exact absurd hab h13.symm | exact absurd hab h14.symm | exact absurd hab h23.symm |
        exact absurd hab h24.symm | exact absurd hab h34.symm
  let σ : Equiv.Perm (Fin 5) := (Equiv.ofBijective invMap
    ((Fintype.bijective_iff_injective_and_card invMap).mpr ⟨hinv_inj, rfl⟩)).symm
  refine ⟨σ, Equiv.symm_apply_apply _ 0, Equiv.symm_apply_apply _ 1,
    Equiv.symm_apply_apply _ 2, Equiv.symm_apply_apply _ 3, Equiv.symm_apply_apply _ 4⟩

private lemma permAction_preserves_adj {t : List ℕ} (ht : Function.Bijective (toFun9 t))
    {i j : Fin 280} (hadj : (getMaskBits280 i.1).testBit j.1 = true) :
    (getMaskBits280 (permAction t i).1).testBit (permAction t j).1 = true := by
  have hadj' : AreAdjacentThreeTwo (toVec32 (canonVecAt i.1)) (toVec32 (canonVecAt j.1)) :=
    (adjMasks_testBit_iff i j).mp hadj
  rw [← vecOfIdx_eq i, ← vecOfIdx_eq j] at hadj'
  have hbal : ∀ k : Fin 280, isBalancedVec 3 2 (fun x ↦ vecOfIdx k (toFun9 t x)) := by
    intro k c
    have hk := canonVecs_balanced_at k
    rw [← vecOfIdx_eq k] at hk
    let e := Equiv.ofBijective (toFun9 t) ht
    have hpre : {x : Fin (3 ^ 2) | vecOfIdx k (toFun9 t x) = c} =
        e.symm '' {y : Fin (3 ^ 2) | vecOfIdx k y = c} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_image]
      refine ⟨fun hx ↦ ⟨toFun9 t x, hx, Equiv.symm_apply_apply e x⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
      change vecOfIdx k (e x) = c
      rw [← hyx, Equiv.apply_symm_apply e y]
      exact hy
    rw [hpre, Set.ncard_image_of_injective _ e.symm.injective]
    exact hk c
  obtain ⟨τi, hτi⟩ := canonIdx_spec (fun x ↦ vecOfIdx i (toFun9 t x)) (hbal i)
  obtain ⟨τj, hτj⟩ := canonIdx_spec (fun x ↦ vecOfIdx j (toFun9 t x)) (hbal j)
  have hi_eq : (canonIdx fun x : Fin (3 ^ 2) ↦ vecOfIdx i (toFun9 t x)) = permAction t i :=
    (permAction_eq_canonIdx t i).symm
  have hj_eq : (canonIdx fun x : Fin (3 ^ 2) ↦ vecOfIdx j (toFun9 t x)) = permAction t j :=
    (permAction_eq_canonIdx t j).symm
  rw [hi_eq] at hτi
  rw [hj_eq] at hτj
  refine (adjMasks_testBit_iff (permAction t i) (permAction t j)).mpr ?_
  rw [areAdjacentThreeTwo_def]
  rw [areAdjacentThreeTwo_def] at hadj'
  have hcomp : (fun x : Fin (3 ^ 2) ↦
      (toVec32 (canonVecAt (permAction t i).1) x, toVec32 (canonVecAt (permAction t j).1) x)) =
      (Prod.map τi τj) ∘ (fun x : Fin (3 ^ 2) ↦ (vecOfIdx i x, vecOfIdx j x)) ∘
        toFun9 t := by
    funext x
    exact Prod.ext (congrFun hτi x) (congrFun hτj x)
  rw [hcomp]
  exact ((τi.bijective.prodMap τj.bijective).comp hadj').comp ht

private lemma cols_injOn_K4 {cols : Fin 280 → Fin 5}
    (hk0 : cols 0 = 0) (hk1 : cols 155 = 1) (hk2 : cols 217 = 2) (hk3 : cols 236 = 3)
    {a b : Fin 280}
    (ha : a = 0 ∨ a = 155 ∨ a = 217 ∨ a = 236)
    (hb : b = 0 ∨ b = 155 ∨ b = 217 ∨ b = 236)
    (hab : a ≠ b) : cols a ≠ cols b ∧ cols a ≠ 4 := by
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    simp only [hk0, hk1, hk2, hk3] <;>
    first | exact absurd rfl hab | exact ⟨by decide, by decide⟩

private lemma exists_pullback_of_isK4Perm {t : List ℕ} (ht : isK4PermNat t = true)
    {cols : Fin 280 → Fin 5} (hvalid : ValidFiveCol cols)
    (hk0 : cols 0 = 0) (hk1 : cols 155 = 1) (hk2 : cols 217 = 2) (hk3 : cols 236 = 3) :
    ∃ cols' : Fin 280 → Fin 5, ValidFiveCol cols' ∧
      cols' 0 = 0 ∧ cols' 155 = 1 ∧ cols' 217 = 2 ∧ cols' 236 = 3 ∧
      ∀ u : Fin 280, cols' u = 4 ↔ cols (permAction t u) = 4 := by
  dsimp only [isK4PermNat] at ht
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsurj, h0⟩, h1⟩, h2⟩, h3⟩, n01⟩, n02⟩, n03⟩, n12⟩, n13⟩, n23⟩ := ht
  have hbij : Function.Bijective (toFun9 t) := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun x ↦ ?_, rfl⟩
    have hx := List.all_eq_true.mp hsurj x.1 (List.mem_range.mpr x.2)
    obtain ⟨y, hy_lt, hy⟩ := List.any_eq_true.mp hx
    rw [List.mem_range] at hy_lt
    exact ⟨⟨y, hy_lt⟩, Fin.ext (beq_iff_eq.mp hy)⟩
  have hmemK4 : ∀ {i : Fin 280},
      (permIdx t i.1 = 0 ∨ permIdx t i.1 = 155 ∨ permIdx t i.1 = 217 ∨ permIdx t i.1 = 236) →
      permAction t i = 0 ∨ permAction t i = 155 ∨ permAction t i = 217 ∨
        permAction t i = 236 := by
    intro i hi
    rcases hi with h | h | h | h
    · exact Or.inl (permAction_eq_of_val (u := 0) h)
    · exact Or.inr (Or.inl (permAction_eq_of_val (u := 155) h))
    · exact Or.inr (Or.inr (Or.inl (permAction_eq_of_val (u := 217) h)))
    · exact Or.inr (Or.inr (Or.inr (permAction_eq_of_val (u := 236) h)))
  have h0' := hmemK4 (i := 0) (by rcases h0 with ((h | h) | h) | h <;> simp [h])
  have h1' := hmemK4 (i := 155) (by rcases h1 with ((h | h) | h) | h <;> simp [h])
  have h2' := hmemK4 (i := 217) (by rcases h2 with ((h | h) | h) | h <;> simp [h])
  have h3' := hmemK4 (i := 236) (by rcases h3 with ((h | h) | h) | h <;> simp [h])
  have hlt_K4 : ∀ {a : Fin 280},
      (permIdx t a.1 = 0 ∨ permIdx t a.1 = 155 ∨ permIdx t a.1 = 217 ∨
        permIdx t a.1 = 236) → permIdx t a.1 < 280 := by
    intro a ha; rcases ha with h | h | h | h <;> omega
  have hlt0 : permIdx t (0 : Fin 280).1 < 280 :=
    hlt_K4 (by rcases h0 with ((h | h) | h) | h <;> simp [h])
  have hlt1 : permIdx t (155 : Fin 280).1 < 280 :=
    hlt_K4 (by rcases h1 with ((h | h) | h) | h <;> simp [h])
  have hlt2 : permIdx t (217 : Fin 280).1 < 280 :=
    hlt_K4 (by rcases h2 with ((h | h) | h) | h <;> simp [h])
  have hlt3 : permIdx t (236 : Fin 280).1 < 280 :=
    hlt_K4 (by rcases h3 with ((h | h) | h) | h <;> simp [h])
  have hne : ∀ {a b : Fin 280}, permIdx t a.1 < 280 → permIdx t b.1 < 280 →
      permIdx t a.1 ≠ permIdx t b.1 → permAction t a ≠ permAction t b := by
    intro a b ha hb hab heq
    have hval := congrArg Fin.val heq
    dsimp only [permAction] at hval
    rw [dite_eq_left ha, dite_eq_left hb] at hval
    exact hab hval
  have m01 := hne hlt0 hlt1 n01
  have m02 := hne hlt0 hlt2 n02
  have m03 := hne hlt0 hlt3 n03
  have m12 := hne hlt1 hlt2 n12
  have m13 := hne hlt1 hlt3 n13
  have m23 := hne hlt2 hlt3 n23
  have ⟨c01, c04⟩ := cols_injOn_K4 hk0 hk1 hk2 hk3 h0' h1' m01
  have ⟨c02, _⟩ := cols_injOn_K4 hk0 hk1 hk2 hk3 h0' h2' m02
  have ⟨c03, _⟩ := cols_injOn_K4 hk0 hk1 hk2 hk3 h0' h3' m03
  have ⟨c12, c14⟩ := cols_injOn_K4 hk0 hk1 hk2 hk3 h1' h2' m12
  have ⟨c13, _⟩ := cols_injOn_K4 hk0 hk1 hk2 hk3 h1' h3' m13
  have ⟨c23, c24⟩ := cols_injOn_K4 hk0 hk1 hk2 hk3 h2' h3' m23
  have ⟨_, c34⟩ := cols_injOn_K4 hk0 hk1 hk2 hk3 h3' h0' m03.symm
  obtain ⟨σ, hs0, hs1, hs2, hs3, hs4⟩ :=
    permFive_of_distinct c01 c02 c03 c04 c12 c13 c14 c23 c24 c34
  let cols' : Fin 280 → Fin 5 := fun u ↦ σ (cols (permAction t u))
  have hv := (validFiveCol_def cols).mp hvalid
  refine ⟨cols', (validFiveCol_def cols').mpr fun i j hadj hcol ↦ ?_, hs0, hs1, hs2, hs3,
    fun u ↦ ?_⟩
  · exact hv _ _ (permAction_preserves_adj hbij hadj) (σ.injective hcol)
  · constructor
    · intro h4; exact σ.injective (h4.trans hs4.symm)
    · intro h4; dsimp only [cols']; rw [h4, hs4]

private def stab18 : List (List ℕ) := [
  [0, 3, 6, 1, 4, 7, 2, 5, 8],
  [4, 7, 1, 5, 8, 2, 3, 6, 0],
  [8, 2, 5, 6, 0, 3, 7, 1, 4],
  [1, 3, 8, 0, 5, 7, 2, 4, 6],
  [5, 7, 0, 4, 6, 2, 3, 8, 1],
  [6, 2, 4, 8, 1, 3, 7, 0, 5],
  [0, 1, 2, 3, 4, 5, 6, 7, 8],
  [4, 5, 3, 7, 8, 6, 1, 2, 0],
  [8, 6, 7, 2, 0, 1, 5, 3, 4],
  [1, 0, 2, 3, 5, 4, 8, 7, 6],
  [5, 4, 3, 7, 6, 8, 0, 2, 1],
  [6, 8, 7, 2, 1, 0, 4, 3, 5],
  [2, 6, 4, 8, 3, 1, 5, 0, 7],
  [3, 1, 8, 0, 7, 5, 6, 4, 2],
  [7, 5, 0, 4, 2, 6, 1, 8, 3],
  [2, 8, 5, 6, 3, 0, 4, 1, 7],
  [3, 0, 6, 1, 7, 4, 8, 5, 2],
  [7, 4, 1, 5, 2, 8, 0, 6, 3]
]

private def coset29to18 : List ℕ := [0, 3, 6, 7, 1, 4, 5, 8, 2]
private def coset54to18 : List ℕ := [0, 3, 6, 5, 8, 2, 7, 1, 4]
private def coset99to18 : List ℕ := [3, 6, 0, 4, 7, 1, 5, 8, 2]
private def coset1to1 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8]
private def coset2to1 : List ℕ := [1, 0, 2, 4, 3, 5, 7, 6, 8]
private def coset3to1 : List ℕ := [0, 2, 1, 4, 3, 5, 8, 7, 6]
private def coset7to1 : List ℕ := [2, 1, 0, 5, 4, 3, 8, 7, 6]
private def coset8to1 : List ℕ := [2, 0, 1, 5, 3, 4, 8, 6, 7]
private def coset22to1 : List ℕ := [3, 6, 0, 1, 4, 7, 8, 2, 5]
private def coset84to1 : List ℕ := [3, 0, 6, 7, 4, 1, 2, 8, 5]

private def orb29List : List (Fin 280) :=
  [29, 37, 41, 60, 77, 88, 111, 124, 132, 166, 175, 181, 197, 208, 225, 245, 262, 270]
private def orb54List : List (Fin 280) := [54, 100, 143]
private def orb99List : List (Fin 280) := [99, 251]
private def orb24Minus18List : List (Fin 280) := orb29List ++ orb54List ++ orb99List
private def orb24List : List (Fin 280) := 18 :: orb24Minus18List
private def s1List : List (Fin 280) :=
  [1, 6, 55, 58, 90, 93, 95, 105, 109, 140, 149, 150, 159, 231, 233, 253, 254, 256]
private def s2List : List (Fin 280) :=
  [2, 5, 48, 49, 65, 69, 70, 72, 154, 157, 176, 178, 180, 186, 205, 206, 230, 235]
private def s3List : List (Fin 280) :=
  [3, 4, 26, 34, 80, 113, 129, 130, 152, 156, 168, 195, 226, 237, 239, 248, 268, 273]
private def s7List : List (Fin 280) :=
  [7, 9, 20, 30, 83, 119, 126, 137, 151, 158, 165, 196, 227, 232, 238, 246, 263, 275]
private def s8List : List (Fin 280) := [8, 10, 11, 16, 59, 103, 145, 153, 234]
private def s22List : List (Fin 280) :=
  [22, 32, 42, 63, 74, 127, 134, 167, 177, 188, 207, 210, 212, 214, 215, 216, 218, 267]
private def s84List : List (Fin 280) := [84, 117, 198, 211, 213, 219, 228, 247, 279]
private def orb108List : List (Fin 280) :=
  s1List ++ s2List ++ s3List ++ s7List ++ s8List ++ s22List ++ s84List

private def checkOrbit (r : Fin 280) (L : List (Fin 280)) : Bool :=
  let Ln := L.map Fin.val
  (let imgs := stab18.map fun s ↦ permIdx s r.1
   Ln.all fun u ↦ imgs.contains u) &&
  stab18.all fun s ↦ Ln.all fun u ↦ Ln.contains (permIdx s u)

private lemma stab18_valid :
    stab18.all (fun s ↦ isK4PermNat s && (permIdx s 18 == 18)) = true := rfl

private lemma orb29_ok : checkOrbit 29 orb29List = true := rfl
private lemma orb54_ok : checkOrbit 54 orb54List = true := rfl
private lemma orb99_ok : checkOrbit 99 orb99List = true := rfl
private lemma s1_ok : checkOrbit 1 s1List = true := rfl
private lemma s2_ok : checkOrbit 2 s2List = true := rfl
private lemma s3_ok : checkOrbit 3 s3List = true := rfl
private lemma s7_ok : checkOrbit 7 s7List = true := rfl
private lemma s8_ok : checkOrbit 8 s8List = true := rfl
private lemma s22_ok : checkOrbit 22 s22List = true := rfl
private lemma s84_ok : checkOrbit 84 s84List = true := rfl

private lemma coset18_ok :
    (isK4PermNat coset29to18 && (permIdx coset29to18 18 == 29) &&
     isK4PermNat coset54to18 && (permIdx coset54to18 18 == 54) &&
     isK4PermNat coset99to18 && (permIdx coset99to18 18 == 99)) = true := rfl

private def isOrb24Coset (q : List ℕ) (r : Fin 280) : Bool :=
  let o24n := orb24List.map Fin.val
  isK4PermNat q && (permIdx q 1 == r.1) &&
    o24n.all fun u ↦ o24n.contains (permIdx q u)

private lemma coset1_ok :
    (isOrb24Coset coset1to1 1 && isOrb24Coset coset2to1 2 &&
     isOrb24Coset coset3to1 3 && isOrb24Coset coset7to1 7 &&
     isOrb24Coset coset8to1 8 && isOrb24Coset coset22to1 22 &&
     isOrb24Coset coset84to1 84) = true := rfl

private lemma checkOrbit_inv {r : Fin 280} {L : List (Fin 280)}
    (horb : checkOrbit r L = true) {s : List ℕ} (hs : s ∈ stab18) {u : Fin 280}
    (hu : u ∈ L) : permAction s u ∈ L := by
  dsimp only [checkOrbit] at horb
  have h2 := (Bool.and_eq_true _ _ ▸ horb).2
  have hs' := List.all_eq_true.mp h2 s hs
  have hu' := List.all_eq_true.mp hs' u.1 (List.mem_map_of_mem hu)
  simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at hu'
  obtain ⟨v, hvL, hv⟩ := hu'
  rw [permAction_eq_of_val hv.symm]
  exact hvL

private lemma stab18_orb24Minus18_inv :
    ∀ s ∈ stab18, ∀ u ∈ orb24Minus18List, permAction s u ∈ orb24Minus18List := by
  intro s hs u hu
  simp only [orb24Minus18List, List.mem_append] at hu ⊢
  rcases hu with (hu | hu) | hu
  · exact Or.inl (Or.inl (checkOrbit_inv orb29_ok hs hu))
  · exact Or.inl (Or.inr (checkOrbit_inv orb54_ok hs hu))
  · exact Or.inr (checkOrbit_inv orb99_ok hs hu)

private lemma stab18_orb24_inv :
    ∀ s ∈ stab18, ∀ u ∈ orb24List, permAction s u ∈ orb24List := by
  intro s hs u hu
  have hs18 := List.all_eq_true.mp stab18_valid s hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hs18
  simp only [orb24List, List.mem_cons] at hu ⊢
  rcases hu with rfl | hu'
  · left; exact permAction_eq_of_val (u := 18) hs18.2
  · right; exact stab18_orb24Minus18_inv s hs u hu'

private lemma stab18_pullback {r : Fin 280} {L : List (Fin 280)}
    (horb : checkOrbit r L = true) {u : Fin 280} (hu : u ∈ L)
    {cols : Fin 280 → Fin 5} (hvalid : ValidFiveCol cols)
    (hk0 : cols 0 = 0) (hk1 : cols 155 = 1) (hk2 : cols 217 = 2) (hk3 : cols 236 = 3)
    (hu4 : cols u = 4) :
    ∃ s ∈ stab18, permAction s r = u ∧
      ∃ cols' : Fin 280 → Fin 5, ValidFiveCol cols' ∧
        cols' 0 = 0 ∧ cols' 155 = 1 ∧ cols' 217 = 2 ∧ cols' 236 = 3 ∧
        cols' r = 4 ∧ (∀ v : Fin 280, cols' v = 4 ↔ cols (permAction s v) = 4) := by
  dsimp only [checkOrbit] at horb
  rw [Bool.and_eq_true] at horb
  have himg := List.all_eq_true.mp horb.1 u.1 (List.mem_map_of_mem hu)
  simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at himg
  obtain ⟨s, hs, hsr_val⟩ := himg
  have hsr : permAction s r = u := permAction_eq_of_val hsr_val
  have hsk := List.all_eq_true.mp stab18_valid s hs
  rw [Bool.and_eq_true] at hsk
  obtain ⟨cols', hv', hk0', hk1', hk2', hk3', hiff⟩ :=
    exists_pullback_of_isK4Perm hsk.1 hvalid hk0 hk1 hk2 hk3
  exact ⟨s, hs, hsr, cols', hv', hk0', hk1', hk2', hk3', (hiff r).mpr (hsr ▸ hu4), hiff⟩

private lemma stab18_orbit_step {cols : Fin 280 → Fin 5} (hvalid : ValidFiveCol cols)
    (hk0 : cols 0 = 0) (hk1 : cols 155 = 1) (hk2 : cols 217 = 2) (hk3 : cols 236 = 3)
    (h18 : cols 18 = 4)
    {r : Fin 280} {L prev : List (Fin 280)} {mask : Bits280}
    (horb : checkOrbit r L = true)
    (hprev_inv : ∀ s ∈ stab18, ∀ u ∈ prev, permAction s u ∈ prev)
    (hmask : allRangeAux (fun u ↦ !mask.testBit u || (prev.map Fin.val).contains u) 0 280 9 = true)
    (hprev : ∀ u ∈ prev, cols u ≠ 4)
    (href : ∀ cols' : Fin 280 → Fin 5, ValidFiveCol cols' →
      cols' 0 = 0 → cols' 155 = 1 → cols' 217 = 2 → cols' 236 = 3 →
      cols' 18 = 4 → cols' r = 4 →
      (∀ u : Fin 280, mask.testBit u.1 = true → cols' u ≠ 4) → False) :
    ∀ u ∈ L, cols u ≠ 4 := by
  intro u hu hu4
  obtain ⟨s, hs, _, cols', hv', hk0', hk1', hk2', hk3', hr4, hiff⟩ :=
    stab18_pullback horb hu hvalid hk0 hk1 hk2 hk3 hu4
  have hs18_val : permIdx s 18 = 18 :=
    beq_iff_eq.mp (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp stab18_valid s hs).2
  have hs18 : permAction s 18 = 18 := permAction_eq_of_val (u := 18) hs18_val
  have h18' : cols' 18 = 4 := (hiff 18).mpr (by rw [hs18]; exact h18)
  have hf4' : ∀ v : Fin 280, mask.testBit v.1 = true → cols' v ≠ 4 := by
    intro v hbv hv4
    have hv_prev := allRangeAux_true _ 9 0 280 (by decide) hmask v.1 (Nat.zero_le _) v.2
    simp only [hbv, Bool.not_true, Bool.false_or, List.contains_eq_mem,
      decide_eq_true_eq, List.mem_map] at hv_prev
    obtain ⟨w, hw_prev, hwv⟩ := hv_prev
    have hvw : v = w := Fin.ext hwv.symm
    subst hvw
    exact hprev (permAction s v) (hprev_inv s hs v hw_prev) ((hiff v).mp hv4)
  exact href cols' hv' hk0' hk1' hk2' hk3' h18' hr4 hf4'

private lemma mask_sub_list {mask : Bits280} {L : List (Fin 280)}
    (h : allRangeAux (fun u ↦ !mask.testBit u || (L.map Fin.val).contains u) 0 280 9 = true)
    {cols : Fin 280 → Fin 5} (hL : ∀ u ∈ L, cols u ≠ 4) :
    ∀ u : Fin 280, mask.testBit u.1 = true → cols u ≠ 4 := by
  intro u hbu
  have hm := allRangeAux_true _ 9 0 280 (by decide) h u.1 (Nat.zero_le _) u.2
  simp only [hbu, Bool.not_true, Bool.false_or, List.contains_eq_mem,
    decide_eq_true_eq, List.mem_map] at hm
  obtain ⟨w, hwL, hwu⟩ := hm
  exact (Fin.ext hwu) ▸ hL w hwL

private def p2List : List (Fin 280) := orb24Minus18List ++ s1List
private def p3List : List (Fin 280) := p2List ++ s2List
private def p7List : List (Fin 280) := p3List ++ s3List
private def p8List : List (Fin 280) := p7List ++ s7List
private def p22List : List (Fin 280) := p8List ++ s8List
private def p84List : List (Fin 280) := p22List ++ s22List
private def pAllList : List (Fin 280) := p84List ++ s84List

private def mF29 : Bits280 :=
  ⟨0x1000022020000000, 0x1000800001002000, 0x20804000000010, 0x20000200010020, 0x4040⟩
private def mS1 : Bits280 :=
  ⟨0x1040022020000000, 0x1000801801002000, 0x20804000008010, 0x820000200010020, 0x4040⟩
private def mS2 : Bits280 :=
  ⟨0x14c0022020000042, 0x1000a218a5002000, 0x20804080609010, 0x6820028200010020, 0x4041⟩
private def mS3 : Bits280 :=
  ⟨0x14c3022020000066, 0x1000a218a5002162, 0x4358040a4609010, 0x68200ac200016020, 0x4041⟩
private def mS7 : Bits280 :=
  ⟨0x14c302242400007e, 0x1002a218a5012162, 0x4358140b5609016, 0x6920aac600016028, 0x25041⟩
private def mS8 : Bits280 :=
  ⟨0x14c30224641002fe, 0x5082a218a5092162, 0x4358160f5e09216, 0x6960ebce00016038, 0xa50c1⟩
private def mS22 : Bits280 :=
  ⟨0x1cc3022464110ffe, 0x5082a298a5092162, 0x4358160f7e29216, 0x6960efce00016038, 0xa50c1⟩
private def mS84 : Bits280 :=
  ⟨0x9cc3062564510ffe, 0xd082a298a5092562, 0x143781e0f7e29256, 0x6960efce05d5e038, 0xa58c1⟩
private def mF108 : Bits280 :=
  ⟨0x9cc3062564510ffe, 0xd0a2a298a5192562, 0x143781e0f7e29256, 0x69e0efde0dfde078, 0x8a58c1⟩

private lemma hm_F29 :
    allRangeAux (fun u ↦ !mF29.testBit u || (orb29List.map Fin.val).contains u) 0 280 9 = true := by
  decide +kernel

private lemma hm_s1 :
    allRangeAux (fun u ↦ !mS1.testBit u || (orb24Minus18List.map Fin.val).contains u)
      0 280 9 = true := by
  decide +kernel

private lemma hm_s2 :
    allRangeAux (fun u ↦ !mS2.testBit u || (p2List.map Fin.val).contains u) 0 280 9 = true := by
  decide +kernel

private lemma hm_s3 :
    allRangeAux (fun u ↦ !mS3.testBit u || (p3List.map Fin.val).contains u) 0 280 9 = true := by
  decide +kernel

private lemma hm_s7 :
    allRangeAux (fun u ↦ !mS7.testBit u || (p7List.map Fin.val).contains u) 0 280 9 = true := by
  decide +kernel

private lemma hm_s8 :
    allRangeAux (fun u ↦ !mS8.testBit u || (p8List.map Fin.val).contains u) 0 280 9 = true := by
  decide +kernel

private lemma hm_s22 :
    allRangeAux (fun u ↦ !mS22.testBit u || (p22List.map Fin.val).contains u)
      0 280 9 = true := by
  decide +kernel

private lemma hm_s84 :
    allRangeAux (fun u ↦ !mS84.testBit u || (p84List.map Fin.val).contains u)
      0 280 9 = true := by
  decide +kernel

private lemma hm_F108 :
    allRangeAux (fun u ↦ !mF108.testBit u || (pAllList.map Fin.val).contains u)
      0 280 9 = true := by
  decide +kernel

private lemma refute_at_18 {cols : Fin 280 → Fin 5} (hvalid : ValidFiveCol cols)
    (hk0 : cols 0 = 0) (hk1 : cols 155 = 1) (hk2 : cols 217 = 2) (hk3 : cols 236 = 3)
    (h18 : cols 18 = 4) : False := by
  have h29 : ∀ u ∈ orb29List, cols u ≠ 4 := by
    intro u hu hu4
    obtain ⟨s, hs, _, cols', hv', hk0', hk1', hk2', hk3', hr4, hiff⟩ :=
      stab18_pullback orb29_ok hu hvalid hk0 hk1 hk2 hk3 hu4
    have hs18_val : permIdx s 18 = 18 :=
      beq_iff_eq.mp (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp stab18_valid s hs).2
    have hs18 : permAction s 18 = 18 := permAction_eq_of_val (u := 18) hs18_val
    exact refute_18_29 cols' hv' hk0' hk1' hk2' hk3'
      ((hiff 18).mpr (by rw [hs18]; exact h18)) hr4
  have h99 : ∀ u ∈ orb99List, cols u ≠ 4 := by
    have hadj_18_99 : (getMaskBits280 (18 : Fin 280).1).testBit (99 : Fin 280).1 = true := by
      decide +kernel
    have hadj_18_251 : (getMaskBits280 (18 : Fin 280).1).testBit (251 : Fin 280).1 = true := by
      decide +kernel
    have hv := (validFiveCol_def cols).mp hvalid
    intro u hu
    simp only [orb99List, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact fun h ↦ hv 18 99 hadj_18_99 (h18.trans h.symm)
    · exact fun h ↦ hv 18 251 hadj_18_251 (h18.trans h.symm)
  have h54 : ∀ u ∈ orb54List, cols u ≠ 4 :=
    stab18_orbit_step hvalid hk0 hk1 hk2 hk3 h18 orb54_ok
      (fun _ hs _ hu ↦ checkOrbit_inv orb29_ok hs hu) hm_F29 h29
      (fun c hv h0 h1 h2 h3 h18' h54' hf ↦ refute_18_54_F29 c hv h0 h1 h2 h3 h18' h54' hf)
  have hF24m18 : ∀ u ∈ orb24Minus18List, cols u ≠ 4 := by
    intro u hu
    simp only [orb24Minus18List, List.mem_append] at hu
    rcases hu with (hu | hu) | hu
    · exact h29 u hu
    · exact h54 u hu
    · exact h99 u hu
  have hs1 : ∀ u ∈ s1List, cols u ≠ 4 :=
    stab18_orbit_step hvalid hk0 hk1 hk2 hk3 h18 s1_ok stab18_orb24Minus18_inv hm_s1 hF24m18
      (fun c hv h0 h1 h2 h3 h18' hs' hf ↦ refute_18_F24_s1 c hv h0 h1 h2 h3 h18' hs' hf)
  have hp2_inv : ∀ s ∈ stab18, ∀ u ∈ p2List, permAction s u ∈ p2List := fun s hs u hu ↦
    (List.mem_append.mp hu).elim (fun h ↦ List.mem_append.mpr (Or.inl
      (stab18_orb24Minus18_inv s hs u h))) (fun h ↦ List.mem_append.mpr (Or.inr
      (checkOrbit_inv s1_ok hs h)))
  have hp2 : ∀ u ∈ p2List, cols u ≠ 4 := fun u hu ↦
    (List.mem_append.mp hu).elim (hF24m18 u) (hs1 u)
  have hs2 : ∀ u ∈ s2List, cols u ≠ 4 :=
    stab18_orbit_step hvalid hk0 hk1 hk2 hk3 h18 s2_ok hp2_inv hm_s2 hp2
      (fun c hv h0 h1 h2 h3 h18' hs' hf ↦ refute_18_F24_s2 c hv h0 h1 h2 h3 h18' hs' hf)
  have hp3_inv : ∀ s ∈ stab18, ∀ u ∈ p3List, permAction s u ∈ p3List := fun s hs u hu ↦
    (List.mem_append.mp hu).elim (fun h ↦ List.mem_append.mpr (Or.inl (hp2_inv s hs u h)))
      (fun h ↦ List.mem_append.mpr (Or.inr (checkOrbit_inv s2_ok hs h)))
  have hp3 : ∀ u ∈ p3List, cols u ≠ 4 := fun u hu ↦ (List.mem_append.mp hu).elim (hp2 u) (hs2 u)
  have hs3 : ∀ u ∈ s3List, cols u ≠ 4 :=
    stab18_orbit_step hvalid hk0 hk1 hk2 hk3 h18 s3_ok hp3_inv hm_s3 hp3
      (fun c hv h0 h1 h2 h3 h18' hs' hf ↦ refute_18_F24_s3 c hv h0 h1 h2 h3 h18' hs' hf)
  have hp7_inv : ∀ s ∈ stab18, ∀ u ∈ p7List, permAction s u ∈ p7List := fun s hs u hu ↦
    (List.mem_append.mp hu).elim (fun h ↦ List.mem_append.mpr (Or.inl (hp3_inv s hs u h)))
      (fun h ↦ List.mem_append.mpr (Or.inr (checkOrbit_inv s3_ok hs h)))
  have hp7 : ∀ u ∈ p7List, cols u ≠ 4 := fun u hu ↦ (List.mem_append.mp hu).elim (hp3 u) (hs3 u)
  have hs7 : ∀ u ∈ s7List, cols u ≠ 4 :=
    stab18_orbit_step hvalid hk0 hk1 hk2 hk3 h18 s7_ok hp7_inv hm_s7 hp7
      (fun c hv h0 h1 h2 h3 h18' hs' hf ↦ refute_18_F24_s7 c hv h0 h1 h2 h3 h18' hs' hf)
  have hp8_inv : ∀ s ∈ stab18, ∀ u ∈ p8List, permAction s u ∈ p8List := fun s hs u hu ↦
    (List.mem_append.mp hu).elim (fun h ↦ List.mem_append.mpr (Or.inl (hp7_inv s hs u h)))
      (fun h ↦ List.mem_append.mpr (Or.inr (checkOrbit_inv s7_ok hs h)))
  have hp8 : ∀ u ∈ p8List, cols u ≠ 4 := fun u hu ↦ (List.mem_append.mp hu).elim (hp7 u) (hs7 u)
  have hs8 : ∀ u ∈ s8List, cols u ≠ 4 :=
    stab18_orbit_step hvalid hk0 hk1 hk2 hk3 h18 s8_ok hp8_inv hm_s8 hp8
      (fun c hv h0 h1 h2 h3 h18' hs' hf ↦ refute_18_F24_s8 c hv h0 h1 h2 h3 h18' hs' hf)
  have hp22_inv : ∀ s ∈ stab18, ∀ u ∈ p22List, permAction s u ∈ p22List := fun s hs u hu ↦
    (List.mem_append.mp hu).elim (fun h ↦ List.mem_append.mpr (Or.inl (hp8_inv s hs u h)))
      (fun h ↦ List.mem_append.mpr (Or.inr (checkOrbit_inv s8_ok hs h)))
  have hp22 : ∀ u ∈ p22List, cols u ≠ 4 := fun u hu ↦ (List.mem_append.mp hu).elim (hp8 u) (hs8 u)
  have hs22 : ∀ u ∈ s22List, cols u ≠ 4 :=
    stab18_orbit_step hvalid hk0 hk1 hk2 hk3 h18 s22_ok hp22_inv hm_s22 hp22
      (fun c hv h0 h1 h2 h3 h18' hs' hf ↦ refute_18_F24_s22 c hv h0 h1 h2 h3 h18' hs' hf)
  have hp84_inv : ∀ s ∈ stab18, ∀ u ∈ p84List, permAction s u ∈ p84List := fun s hs u hu ↦
    (List.mem_append.mp hu).elim (fun h ↦ List.mem_append.mpr (Or.inl (hp22_inv s hs u h)))
      (fun h ↦ List.mem_append.mpr (Or.inr (checkOrbit_inv s22_ok hs h)))
  have hp84 : ∀ u ∈ p84List, cols u ≠ 4 := fun u hu ↦ (List.mem_append.mp hu).elim (hp22 u) (hs22 u)
  have hs84 : ∀ u ∈ s84List, cols u ≠ 4 :=
    stab18_orbit_step hvalid hk0 hk1 hk2 hk3 h18 s84_ok hp84_inv hm_s84 hp84
      (fun c hv h0 h1 h2 h3 h18' hs' hf ↦ refute_18_F24_s84 c hv h0 h1 h2 h3 h18' hs' hf)
  have hpAll : ∀ u ∈ pAllList, cols u ≠ 4 := fun u hu ↦
    (List.mem_append.mp hu).elim (hp84 u) (hs84 u)
  exact refute_18_F24_F108 cols hvalid hk0 hk1 hk2 hk3 h18 (mask_sub_list hm_F108 hpAll)

private lemma hm_F24 :
    allRangeAux (fun u ↦ !(Bits280.mk 0x1040022020040000 0x1000801801002000 0x20804000008010
      0x820000200010020 0x4040).testBit u || (orb24List.map Fin.val).contains u)
      0 280 9 = true := by
  decide +kernel

private lemma hm_F24_F108 :
    allRangeAux (fun u ↦ !(Bits280.mk 0x9cc3062564550ffe 0xd0a2a298a5192562 0x143781e0f7e29256
      0x69e0efde0dfde078 0x8a58c1).testBit u || ((orb24List ++ orb108List).map Fin.val).contains u)
      0 280 9 = true := by
  decide +kernel

private lemma orb108_suborbit_false {cols : Fin 280 → Fin 5} (hvalid : ValidFiveCol cols)
    (hk0 : cols 0 = 0) (hk1 : cols 155 = 1) (hk2 : cols 217 = 2) (hk3 : cols 236 = 3)
    {r : Fin 280} {L : List (Fin 280)} {q : List ℕ}
    (horb : checkOrbit r L = true) (hcos : isOrb24Coset q r = true)
    (hF24 : ∀ u ∈ orb24List, cols u ≠ 4)
    {u : Fin 280} (hu : u ∈ L) (hu4 : cols u = 4) : False := by
  obtain ⟨s, hs, _, cols1, hv1, h01, h11, h21, h31, hr4, hiff1⟩ :=
    stab18_pullback horb hu hvalid hk0 hk1 hk2 hk3 hu4
  have hF24_1 : ∀ v ∈ orb24List, cols1 v ≠ 4 := fun v hv hv4 ↦
    hF24 (permAction s v) (stab18_orb24_inv s hs v hv) ((hiff1 v).mp hv4)
  dsimp only [isOrb24Coset] at hcos
  simp only [Bool.and_eq_true, beq_iff_eq] at hcos
  obtain ⟨⟨hqk, hqr_val⟩, hq24⟩ := hcos
  have hqr : permAction q 1 = r := permAction_eq_of_val hqr_val
  obtain ⟨cols2, hv2, h02, h12, h22, h32, hiff2⟩ :=
    exists_pullback_of_isK4Perm hqk hv1 h01 h11 h21 h31
  have hF24_2 : ∀ v ∈ orb24List, cols2 v ≠ 4 := by
    intro v hv hv4
    have hact := List.all_eq_true.mp hq24 v.1 (List.mem_map_of_mem hv)
    simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at hact
    obtain ⟨w, hw24, hw⟩ := hact
    exact hF24_1 w hw24 ((permAction_eq_of_val hw.symm) ▸ (hiff2 v).mp hv4)
  exact refute_F24_one4 cols2 hv2 h02 h12 h22 h32 ((hiff2 1).mpr (by rw [hqr]; exact hr4))
    (mask_sub_list hm_F24 hF24_2)

private lemma orb24_suborbit_false {cols : Fin 280 → Fin 5} (hvalid : ValidFiveCol cols)
    (hk0 : cols 0 = 0) (hk1 : cols 155 = 1) (hk2 : cols 217 = 2) (hk3 : cols 236 = 3)
    {r : Fin 280} {L : List (Fin 280)} {t : List ℕ}
    (horb : checkOrbit r L = true) (hkt : isK4PermNat t = true) (htr_val : permIdx t 18 = r.1)
    {u : Fin 280} (hu : u ∈ L) (hu4 : cols u = 4) : False := by
  have htr : permAction t 18 = r := permAction_eq_of_val htr_val
  obtain ⟨_, _, _, cols1, hv1, h01, h11, h21, h31, hr4, _⟩ :=
    stab18_pullback horb hu hvalid hk0 hk1 hk2 hk3 hu4
  obtain ⟨cols2, hv2, h02, h12, h22, h32, hiff2⟩ :=
    exists_pullback_of_isK4Perm hkt hv1 h01 h11 h21 h31
  exact refute_at_18 hv2 h02 h12 h22 h32 ((hiff2 18).mpr (by rw [htr]; exact hr4))

private lemma refute_normalized_K4 {cols : Fin 280 → Fin 5} (hvalid : ValidFiveCol cols)
    (hk0 : cols 0 = 0) (hk1 : cols 155 = 1) (hk2 : cols 217 = 2) (hk3 : cols 236 = 3) :
    False := by
  have hc18 := coset18_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hc18
  rcases hc18 with ⟨⟨⟨⟨⟨hk29, he29⟩, hk54⟩, he54⟩, hk99⟩, he99⟩
  have hc1 := coset1_ok
  simp only [Bool.and_eq_true] at hc1
  rcases hc1 with ⟨⟨⟨⟨⟨⟨hs1c, hs2c⟩, hs3c⟩, hs7c⟩, hs8c⟩, hs22c⟩, hs84c⟩
  by_cases h24 : ∃ u ∈ orb24List, cols u = 4
  · obtain ⟨u, hu, hu4⟩ := h24
    simp only [orb24List, orb24Minus18List, List.mem_cons, List.mem_append] at hu
    rcases hu with rfl | ((hu29 | hu54) | hu99)
    · exact refute_at_18 hvalid hk0 hk1 hk2 hk3 hu4
    · exact orb24_suborbit_false hvalid hk0 hk1 hk2 hk3 orb29_ok hk29 he29 hu29 hu4
    · exact orb24_suborbit_false hvalid hk0 hk1 hk2 hk3 orb54_ok hk54 he54 hu54 hu4
    · exact orb24_suborbit_false hvalid hk0 hk1 hk2 hk3 orb99_ok hk99 he99 hu99 hu4
  · push Not at h24
    by_cases h108 : ∃ u ∈ orb108List, cols u = 4
    · obtain ⟨u, hu, hu4⟩ := h108
      simp only [orb108List, List.mem_append] at hu
      rcases hu with (((((hs1 | hs2) | hs3) | hs7) | hs8) | hs22) | hs84
      · exact orb108_suborbit_false hvalid hk0 hk1 hk2 hk3 s1_ok hs1c h24 hs1 hu4
      · exact orb108_suborbit_false hvalid hk0 hk1 hk2 hk3 s2_ok hs2c h24 hs2 hu4
      · exact orb108_suborbit_false hvalid hk0 hk1 hk2 hk3 s3_ok hs3c h24 hs3 hu4
      · exact orb108_suborbit_false hvalid hk0 hk1 hk2 hk3 s7_ok hs7c h24 hs7 hu4
      · exact orb108_suborbit_false hvalid hk0 hk1 hk2 hk3 s8_ok hs8c h24 hs8 hu4
      · exact orb108_suborbit_false hvalid hk0 hk1 hk2 hk3 s22_ok hs22c h24 hs22 hu4
      · exact orb108_suborbit_false hvalid hk0 hk1 hk2 hk3 s84_ok hs84c h24 hs84 hu4
    · push Not at h108
      have hAll : ∀ u ∈ orb24List ++ orb108List, cols u ≠ 4 := fun u hu ↦
        (List.mem_append.mp hu).elim (h24 u) (h108 u)
      exact refute_F24_F108 cols hvalid hk0 hk1 hk2 hk3 (mask_sub_list hm_F24_F108 hAll)

end OrbitReduction

section MainBound

private lemma exists_fifth_color (c0 c1 c2 c3 : Fin 5) :
    ∃ c4 : Fin 5, c0 ≠ c4 ∧ c1 ≠ c4 ∧ c2 ≠ c4 ∧ c3 ≠ c4 := by
  by_contra h
  have hall : ∀ x : Fin 5, x ∈ ({c0, c1, c2, c3} : Finset (Fin 5)) := by
    intro x
    by_contra hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact h ⟨x, Ne.symm hx.1, Ne.symm hx.2.1, Ne.symm hx.2.2.1, Ne.symm hx.2.2.2⟩
  have hsub : (Finset.univ : Finset (Fin 5)) ⊆ {c0, c1, c2, c3} := fun x _ ↦ hall x
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_fin] at hcard
  have hle4 : ({c0, c1, c2, c3} : Finset (Fin 5)).card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_singleton _).le)))))
  omega

/-- Strong chromatic lower bound on `extremalHypergraph 3 2`: $\chi(G_{3,2}) \ge 6$. -/
theorem six_le_strongChromaticNumber_extremalHypergraph_three_two :
    6 ≤ strongChromaticNumber (extremalHypergraph 3 2) := by
  by_contra hlt
  have hle5 : strongChromaticNumber (extremalHypergraph 3 2) ≤ 5 := by omega
  let _ : Finite V(extremalHypergraph 3 2) := extremalHypergraph_vertexSet_finite 3 2
  obtain ⟨g, hg⟩ := (strongChromaticNumber_le_iff (extremalHypergraph 3 2)).mp hle5
  let vert : Fin 280 → V(extremalHypergraph 3 2) :=
    fun i ↦ ⟨toVec32 (canonVecAt i.1), canonVecs_balanced_at i⟩
  let rawCols : Fin 280 → Fin 5 := fun i ↦ g (vert i)
  have hrawValid : ValidFiveCol rawCols := by
    refine (validFiveCol_def rawCols).mpr fun i j hadj hcol ↦ ?_
    have hadj' : AreAdjacentThreeTwo (vert i).1 (vert j).1 := (adjMasks_testBit_iff i j).mp hadj
    have hedge := pair_mem_edgeSet_extremalHypergraph_three_two hadj'
    have hveq : vert i = vert j :=
      hg _ hedge (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)) hcol
    rw [areAdjacentThreeTwo_def] at hadj'
    obtain ⟨x, hx⟩ := hadj'.2 ((0 : Fin 3), (1 : Fin 3))
    have h0 : (vert i).1 x = 0 := congrArg Prod.fst hx
    have h1 : (vert j).1 x = 1 := congrArg Prod.snd hx
    have hval := congrFun (congrArg Subtype.val hveq) x
    rw [h0, h1] at hval
    exact absurd hval (by decide)
  have hvraw := (validFiveCol_def rawCols).mp hrawValid
  have hadj_0_155 : (getMaskBits280 (0 : Fin 280).1).testBit (155 : Fin 280).1 = true := by
    decide +kernel
  have hadj_0_217 : (getMaskBits280 (0 : Fin 280).1).testBit (217 : Fin 280).1 = true := by
    decide +kernel
  have hadj_0_236 : (getMaskBits280 (0 : Fin 280).1).testBit (236 : Fin 280).1 = true := by
    decide +kernel
  have hadj_155_217 :
      (getMaskBits280 (155 : Fin 280).1).testBit (217 : Fin 280).1 = true := by
    decide +kernel
  have hadj_155_236 :
      (getMaskBits280 (155 : Fin 280).1).testBit (236 : Fin 280).1 = true := by
    decide +kernel
  have hadj_217_236 :
      (getMaskBits280 (217 : Fin 280).1).testBit (236 : Fin 280).1 = true := by
    decide +kernel
  have h01 := hvraw 0 155 hadj_0_155
  have h02 := hvraw 0 217 hadj_0_217
  have h03 := hvraw 0 236 hadj_0_236
  have h12 := hvraw 155 217 hadj_155_217
  have h13 := hvraw 155 236 hadj_155_236
  have h23 := hvraw 217 236 hadj_217_236
  obtain ⟨c4, h04, h14, h24, h34⟩ :=
    exists_fifth_color (rawCols 0) (rawCols 155) (rawCols 217) (rawCols 236)
  obtain ⟨σ, hs0, hs1, hs2, hs3, -⟩ :=
    permFive_of_distinct h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  let cols : Fin 280 → Fin 5 := σ ∘ rawCols
  have hvalid : ValidFiveCol cols :=
    (validFiveCol_def cols).mpr fun i j hadj hcol ↦ hvraw i j hadj (σ.injective hcol)
  exact refute_normalized_K4 hvalid hs0 hs1 hs2 hs3

end MainBound

end Papers.arxiv_2102_02608
