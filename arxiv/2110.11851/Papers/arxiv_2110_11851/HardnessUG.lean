module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Méot, Arnaud de Mesmay, Moritz
   Mühlenthaler, Alantha Newman, "Voting algorithms for unique games on complete graphs",
   arXiv:2110.11851, https://arxiv.org/abs/2110.11851. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2110_11851.HardnessNP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `NP`-Hardness of Complete-Graph `Min-2Lin(2)` and Unique Games (`arXiv:2110.11851`, Theorem 5.1)

Formalizes **Theorem 5.1** (`\label{thm:NP-hardness}`, `main.tex:941–944`, Appendix C
`main.tex:1331–1378`):
- `minLinEqFull_two_npHard`: `MinLinEqFull 2` is `NP`-hard (`MinDisAgree2 ≤_p MinLinEqFull 2`).
- `minUniqueGamesFull_npHard`: `MinUniqueGamesFull hq` is `NP`-hard for every `q ≥ 2`
  (`MinDisAgree2 ≤_p MinUniqueGamesFull hq`, using intra-group `G_i` edges so the proof works
  uniformly for all `q ≥ 3`, including `q = 3`).
-/

public section

namespace Papers.arxiv_2110_11851

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Theorem 5.1 (Part 1): `NP`-Hardness of Complete-Graph `\minLinEqQcomp` for `q = 2` -/

section MinLinEq2Hardness

/-- Direct reduction from `MinDisAgree2` to `MinLinEqFull 2` (`main.tex:1342–1348`):
`+`-edges get `c = 0`, `-`-edges get `c = 1`. -/
def minDisAgree2ToLinEq2 (x : MinDisAgree2Instance) : MinLinEqFullInstance :=
  ⟨x.n, (List.range x.n).map fun u => (List.range x.n).map fun v =>
    if x.isPlus u v then 0 else 1, x.bound⟩

theorem computableInPolyTime_minDisAgree2ToLinEq2 :
    ComputableInPolyTime minDisAgree2ToLinEq2 encMinDisAgree2 encMinLinEqFull := by
  have hn : ComputableInPolyTime (fun x : MinDisAgree2Instance => x.n)
      encMinDisAgree2 encUnary := by fun_prop
  have hB : ComputableInPolyTime (fun x : MinDisAgree2Instance => x.bound)
      encMinDisAgree2 encNat := by fun_prop
  have hisPlus : ComputableInPolyTime
      (fun p : (MinDisAgree2Instance × ℕ) × ℕ => p.1.1.isPlus p.1.2 p.2)
      (encPair (encPair encMinDisAgree2 encUnary) encUnary) encBool := by
    simp_rw [MinDisAgree2Instance.isPlus_eq_any]
    fun_prop
  have htable : ComputableInPolyTime
      (fun x : MinDisAgree2Instance =>
        (List.range x.n).map fun u => (List.range x.n).map fun v => if x.isPlus u v then 0 else 1)
      encMinDisAgree2 (encList (encList encNat)) := by
    refine mapWithInput (unary_range' hn) ?_
    refine mapWithInput (unary_range' (hn.comp (fst _ _))) ?_
    exact hisPlus.ite' (const 0) (const 1)
  unfold minDisAgree2ToLinEq2
  exact encMinLinEqFull_mk_polyTime hn htable hB

private theorem list_map_range_getD {α : Type*} (f : ℕ → α) (n i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi])]
  simp

theorem minDisAgree2ToLinEq2_mem_iff (x : MinDisAgree2Instance) :
    x ∈ MinDisAgree2 ↔ minDisAgree2ToLinEq2 x ∈ MinLinEqFull 2 := by
  rw [mem_MinDisAgree2_iff_optVal, mem_MinLinEqFull_iff]
  unfold minDisAgree2ToLinEq2
  have hInst : ((⟨x.n, (List.range x.n).map fun u => (List.range x.n).map fun v =>
      if x.isPlus u v then 0 else 1, x.bound⟩ : MinLinEqFullInstance).toLinearEq 2) =
      x.toLinearEq2 := by
    ext u v
    rw [MinLinEqFullInstance.toLinearEq_c, MinDisAgree2Instance.toLinearEq2_c]
    dsimp only
    by_cases huv : u = v
    · simp [huv]
    · simp only [huv, ↓reduceIte]
      by_cases hlt : u.val < v.val
      · simp only [hlt, ↓reduceIte]
        rw [list_map_range_getD _ _ _ _ u.isLt, list_map_range_getD _ _ _ _ v.isLt]
        split_ifs <;> simp
      · have hgt : v.val < u.val := by have : u.val ≠ v.val := fun h => huv (Fin.ext h); omega
        simp only [hlt, ↓reduceIte]
        rw [list_map_range_getD _ _ _ _ v.isLt, list_map_range_getD _ _ _ _ u.isLt,
          x.isPlus_symm v.val u.val]
        split_ifs <;> decide
  rw [hInst]

theorem polyTimeReducible_MinDisAgree2_MinLinEqFull_two :
    PolyTimeReducible encMinDisAgree2 encMinLinEqFull MinDisAgree2 (MinLinEqFull 2) :=
  ⟨minDisAgree2ToLinEq2, computableInPolyTime_minDisAgree2ToLinEq2, minDisAgree2ToLinEq2_mem_iff⟩

/-- **Theorem 5.1 (Part 1)** (`\label{thm:NP-hardness}`, `main.tex:941–944`):
complete-graph `\minLinEqQcomp` is `NP`-hard for `q = 2`. -/
theorem minLinEqFull_two_npHard : NPHard encMinLinEqFull (MinLinEqFull 2) :=
  MinDisAgree2_npHard.trans polyTimeReducible_MinDisAgree2_MinLinEqFull_two

end MinLinEq2Hardness

/-! ### Theorem 5.1 (Part 2): `NP`-Hardness of Complete-Graph `\UGC` for Every `q ≥ 2` -/

section MinUniqueGamesFullHardness

/-- Executable permutation function on `{0, ..., q - 1}` fixing `i` and cycling all other `q - 1`
letters with no fixed points (`σ` in `main.tex:1357–1363`). -/
def nextSkip (q i a : ℕ) : ℕ :=
  if a == i then i
  else
    let nxt := (a + 1) % q
    if nxt == i then (nxt + 1) % q else nxt

private theorem mod_succ_pred {q a : ℕ} (hq : 2 ≤ q) (ha : a < q) :
    ((a + 1) % q + q - 1) % q = a := by
  by_cases h : a + 1 < q
  · rw [Nat.mod_eq_of_lt h, show a + 1 + q - 1 = a + q by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt ha]
  · have hqeq : a + 1 = q := by omega
    rw [hqeq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega

private theorem mod_pred_succ {q b : ℕ} (hq : 2 ≤ q) (hb : b < q) :
    ((b + q - 1) % q + 1) % q = b := by
  by_cases h : b = 0
  · subst h
    rw [Nat.zero_add, Nat.mod_eq_of_lt (show q - 1 < q by omega),
      show q - 1 + 1 = q by omega, Nat.mod_self]
  · rw [show b + q - 1 = (b - 1) + q by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show b - 1 < q by omega), show b - 1 + 1 = b by omega,
      Nat.mod_eq_of_lt hb]

private theorem mod_succ_ne {q a : ℕ} (hq : 2 ≤ q) (ha : a < q) : (a + 1) % q ≠ a := by
  by_cases h : a + 1 < q
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : a + 1 = q := by omega
    rw [this, Nat.mod_self]; omega

private theorem mod_pred_ne {q a : ℕ} (hq : 2 ≤ q) (ha : a < q) : (a + q - 1) % q ≠ a := by
  by_cases h : a = 0
  · subst h; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show a + q - 1 = (a - 1) + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem mod_succ_succ_ne {q a : ℕ} (hq : 3 ≤ q) (ha : a < q) :
    ((a + 1) % q + 1) % q ≠ a := by
  by_cases h1 : a + 1 < q
  · rw [Nat.mod_eq_of_lt h1]
    by_cases h2 : a + 2 < q
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have : a + 1 + 1 = q := by omega
      rw [this, Nat.mod_self]; omega
  · have : a + 1 = q := by omega
    rw [this, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega

private theorem div_lt_of_lt_mul_right {a b c : ℕ} (h : a < c * b) : a / b < c :=
  Nat.div_lt_of_lt_mul (by rwa [mul_comm])

private theorem mod_add_ne_of_ge_two {q a g : ℕ} (ha2 : 2 ≤ a) (haq : a < q) (hg : g + 2 < q) :
    (a + (g + 2)) % q ≠ g + 2 ∧ (a + (g + 1)) % q ≠ g + 2 := by
  constructor
  · by_cases h : a + (g + 2) < q
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [show a + (g + 2) = (a + (g + 2) - q) + q by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]; omega
  · by_cases h : a + (g + 1) < q
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [show a + (g + 1) = (a + (g + 1) - q) + q by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]; omega

/-- Bijection `skipPerm hq i : Equiv.Perm (Fin q)` fixing ONLY `i` when `q ≥ 3`. -/
def skipPerm {q : ℕ} (hq : 3 ≤ q) (i : Fin q) : Equiv.Perm (Fin q) where
  toFun a := ⟨nextSkip q i.val a.val, by
    unfold nextSkip
    by_cases ha : a.val = i.val
    · simp [ha, i.isLt]
    · simp only [beq_iff_eq, ha, ↓reduceIte]
      split_ifs <;> exact Nat.mod_lt _ (by omega)⟩
  invFun b := ⟨if b.val = i.val then i.val
    else
      let prv := (b.val + q - 1) % q
      if prv = i.val then (prv + q - 1) % q else prv, by
    by_cases h1 : b.val = i.val
    · simp [h1, i.isLt]
    · simp only [h1, ↓reduceIte]
      split_ifs <;> exact Nat.mod_lt _ (by omega)⟩
  left_inv a := by
    ext; dsimp only [nextSkip]
    have ha_lt := a.isLt; have hi_lt := i.isLt
    by_cases hai : a.val = i.val
    · simp [hai]
    · simp only [beq_iff_eq, hai, ↓reduceIte]
      by_cases h1 : (a.val + 1) % q = i.val
      · simp only [h1, ↓reduceIte]
        have hne2 : (i.val + 1) % q ≠ i.val := mod_succ_ne (by omega) hi_lt
        have hprv : ((i.val + 1) % q + q - 1) % q = i.val := mod_succ_pred (by omega) hi_lt
        have hprv2 : (i.val + q - 1) % q = a.val := by
          rw [← h1]; exact mod_succ_pred (by omega) ha_lt
        simp [hne2, hprv, hprv2]
      · simp only [h1, ↓reduceIte]
        have hprv : ((a.val + 1) % q + q - 1) % q = a.val := mod_succ_pred (by omega) ha_lt
        simp [hprv, hai]
  right_inv b := by
    ext; dsimp only [nextSkip]
    have hb_lt := b.isLt; have hi_lt := i.isLt
    by_cases hbi : b.val = i.val
    · simp [hbi]
    · simp only [hbi, ↓reduceIte]
      by_cases h1 : (b.val + q - 1) % q = i.val
      · simp only [h1, ↓reduceIte]
        have hne2 : (i.val + q - 1) % q ≠ i.val := mod_pred_ne (by omega) hi_lt
        have hn1 : ((i.val + q - 1) % q + 1) % q = i.val := mod_pred_succ (by omega) hi_lt
        have hn2 : (i.val + 1) % q = b.val := by
          rw [← h1]; exact mod_pred_succ (by omega) hb_lt
        simp [beq_iff_eq, hne2, hn1, hn2]
      · simp only [h1, ↓reduceIte]
        have hn1 : ((b.val + q - 1) % q + 1) % q = b.val := mod_pred_succ (by omega) hb_lt
        simp [beq_iff_eq, h1, hn1, hbi]

private theorem skipPerm_apply_self {q : ℕ} (hq : 3 ≤ q) (i : Fin q) :
    skipPerm hq i i = i := by
  ext; simp [skipPerm, nextSkip]

private theorem skipPerm_apply_ne_self {q : ℕ} (hq : 3 ≤ q) (i a : Fin q) (h : a ≠ i) :
    skipPerm hq i a ≠ a := by
  intro heq
  have hv := congrArg Fin.val heq
  have ha : a.val ≠ i.val := fun h' => h (Fin.ext h')
  have ha_lt := a.isLt
  change nextSkip q i.val a.val = a.val at hv
  unfold nextSkip at hv
  simp only [beq_iff_eq, ha, ↓reduceIte] at hv
  split_ifs at hv with h1
  · exact mod_succ_succ_ne hq ha_lt hv
  · exact mod_succ_ne (by omega) ha_lt hv

/-- Cyclic shift permutation `a ↦ (a + d) % q` on `Fin q`. -/
def shiftPerm {q : ℕ} (hq : 0 < q) (d : ℕ) : Equiv.Perm (Fin q) where
  toFun a := ⟨(a.val + d) % q, Nat.mod_lt _ hq⟩
  invFun b := ⟨(b.val + (q - d % q)) % q, Nat.mod_lt _ hq⟩
  left_inv a := by
    ext; dsimp only
    have ha := a.isLt; have hd := Nat.mod_lt d hq; have hdm := Nat.div_add_mod d q
    rw [Nat.mod_add_mod]
    have h1 : a.val + d + (q - d % q) = a.val + (d / q + 1) * q := by
      have : (d / q + 1) * q = q * (d / q) + q := by ring
      omega
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  right_inv b := by
    ext; dsimp only
    have hb := b.isLt; have hd := Nat.mod_lt d hq; have hdm := Nat.div_add_mod d q
    rw [Nat.mod_add_mod]
    have h1 : b.val + (q - d % q) + d = b.val + (d / q + 1) * q := by
      have : (d / q + 1) * q = q * (d / q) + q := by ring
      omega
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- Swap `0 ↔ 1`, fix all `a ≥ 2`, on `Fin q` (`q ≥ 2`). -/
def swap01Perm {q : ℕ} (hq : 2 ≤ q) : Equiv.Perm (Fin q) where
  toFun a := ⟨if a.val = 0 then 1 else if a.val = 1 then 0 else a.val, by
    have := a.isLt; split_ifs <;> omega⟩
  invFun a := ⟨if a.val = 0 then 1 else if a.val = 1 then 0 else a.val, by
    have := a.isLt; split_ifs <;> omega⟩
  left_inv a := by
    ext; dsimp only
    by_cases h0 : a.val = 0 <;> [simp [h0]; (by_cases h1 : a.val = 1 <;> simp [h0, h1])]
  right_inv a := by
    ext; dsimp only
    by_cases h0 : a.val = 0 <;> [simp [h0]; (by_cases h1 : a.val = 1 <;> simp [h0, h1])]

/-- Half-block size `hM = 64 * q^3 * n + 16 * n^2 + 16` for each padding group `G_i`. -/
def ugPadHalf (q n : ℕ) : ℕ := 64 * q * q * q * n + 16 * n * n + 16

/-- Permutation entry `(u, v)` (`u < v`) for the padded `\UGC` reduction (`main.tex:1351–1366`). -/
private def ugPadEntry (q : ℕ) (x : MinDisAgree2Instance) (u v : ℕ) : List ℕ :=
  let n := x.n
  let hM := ugPadHalf q n
  let M := 2 * hM
  if !(decide (u < v)) then []
  else if u < n && v < n then
    if x.isPlus u v then List.range q
    else (List.range q).map fun a => if a == 0 then 1 else if a == 1 then 0 else a
  else if u < n && n ≤ v then
    let g := (v - n) / M
    let r := (v - n) % M
    let d := if r < hM then g + 2 else g + 1
    (List.range q).map fun a => (a + d) % q
  else
    let gu := (u - n) / M
    let gv := (v - n) / M
    if gu == gv then
      let i := gu + 2
      (List.range q).map fun a => nextSkip q i a
    else
      let d := gv - gu
      (List.range q).map fun a => (a + d) % q

private def ugPadInst (q : ℕ) (x : MinDisAgree2Instance) : MinUniqueGamesFullInstance :=
  let n := x.n
  let hM := ugPadHalf q n
  let M := 2 * hM
  let N := n + (q - 2) * M
  let B' := x.bound + n * hM * (q - 2)
  ⟨N, (List.range N).map fun u => (List.range N).map fun v => ugPadEntry q x u v, B'⟩

/-- Polynomial-time reduction from `MinDisAgree2` to `MinUniqueGamesFull` for any `q ≥ 2`
(`main.tex:1351–1378`). -/
def minDisAgree2ToUG (q : ℕ) (x : MinDisAgree2Instance) : MinUniqueGamesFullInstance :=
  if q == 2 then
    ⟨x.n, (List.range x.n).map fun u => (List.range x.n).map fun v =>
      if x.isPlus u v then [0, 1] else [1, 0], x.bound⟩
  else if decide (x.n * (x.n - 1) ≤ 2 * x.bound) then
    ⟨1, [[]], 0⟩
  else
    ugPadInst q x

theorem computableInPolyTime_minDisAgree2ToUG (q : ℕ) :
    ComputableInPolyTime (minDisAgree2ToUG q) encMinDisAgree2 encMinUniqueGamesFull := by
  have hnU : ComputableInPolyTime (fun x : MinDisAgree2Instance => x.n)
      encMinDisAgree2 encUnary := by fun_prop
  have hnB : ComputableInPolyTime (fun x : MinDisAgree2Instance => x.n)
      encMinDisAgree2 encNat := unary_to_binary.comp hnU
  have hB : ComputableInPolyTime (fun x : MinDisAgree2Instance => x.bound)
      encMinDisAgree2 encNat := by fun_prop
  unfold minDisAgree2ToUG ugPadInst
  by_cases hq2 : q == 2
  · simp only [hq2, ↓reduceIte]
    have hisPlus : ComputableInPolyTime
        (fun p : (MinDisAgree2Instance × ℕ) × ℕ => p.1.1.isPlus p.1.2 p.2)
        (encPair (encPair encMinDisAgree2 encUnary) encUnary) encBool := by
      simp_rw [MinDisAgree2Instance.isPlus_eq_any]; fun_prop
    have htable : ComputableInPolyTime
        (fun x : MinDisAgree2Instance =>
          (List.range x.n).map fun u => (List.range x.n).map fun v =>
            if x.isPlus u v then [0, 1] else [1, 0])
        encMinDisAgree2 (encList (encList (encList encNat))) := by
      refine mapWithInput (unary_range' hnU) ?_
      refine mapWithInput (unary_range' (hnU.comp (fst _ _))) ?_
      exact hisPlus.ite' (const [0, 1]) (const [1, 0])
    exact encMinUniqueGamesFull_mk_polyTime hnU htable hB
  · simp only [hq2, Bool.false_eq_true, ↓reduceIte]
    have htriv : ComputableInPolyTime
        (fun x : MinDisAgree2Instance => decide (x.n * (x.n - 1) ≤ 2 * x.bound))
        encMinDisAgree2 encBool := by fun_prop
    have hhMU : ComputableInPolyTime (fun x : MinDisAgree2Instance => ugPadHalf q x.n)
        encMinDisAgree2 encUnary := by
      unfold ugPadHalf
      have h1 : ComputableInPolyTime (fun x : MinDisAgree2Instance => 64 * q * q * q * x.n)
          encMinDisAgree2 encUnary := unary_mul.comp ((const (64 * q * q * q)).prod hnU)
      have h2 : ComputableInPolyTime (fun x : MinDisAgree2Instance => 16 * x.n * x.n)
          encMinDisAgree2 encUnary :=
        unary_mul.comp ((unary_mul.comp ((const 16).prod hnU)).prod hnU)
      exact unary_add.comp ((unary_add.comp (h1.prod h2)).prod (const 16))
    have hMU : ComputableInPolyTime (fun x : MinDisAgree2Instance => 2 * ugPadHalf q x.n)
        encMinDisAgree2 encUnary := unary_mul.comp ((const 2).prod hhMU)
    have hNU : ComputableInPolyTime
        (fun x : MinDisAgree2Instance => x.n + (q - 2) * (2 * ugPadHalf q x.n))
        encMinDisAgree2 encUnary :=
      unary_add.comp (hnU.prod (unary_mul.comp ((const (q - 2)).prod hMU)))
    have hB' : ComputableInPolyTime
        (fun x : MinDisAgree2Instance => x.bound + x.n * ugPadHalf q x.n * (q - 2))
        encMinDisAgree2 encNat := by
      have hhMB : ComputableInPolyTime (fun x : MinDisAgree2Instance => ugPadHalf q x.n)
          encMinDisAgree2 encNat := unary_to_binary.comp hhMU
      fun_prop
    have hentry : ComputableInPolyTime
        (fun p : (MinDisAgree2Instance × ℕ) × ℕ => ugPadEntry q p.1.1 p.1.2 p.2)
        (encPair (encPair encMinDisAgree2 encUnary) encUnary) (encList encNat) := by
      unfold ugPadEntry
      let encP := encPair (encPair encMinDisAgree2 encUnary) encUnary
      have hx : ComputableInPolyTime (fun p : (MinDisAgree2Instance × ℕ) × ℕ => p.1.1)
          encP encMinDisAgree2 := (fst _ _).comp (fst _ _)
      have huU : ComputableInPolyTime (fun p : (MinDisAgree2Instance × ℕ) × ℕ => p.1.2)
          encP encUnary := (snd _ _).comp (fst _ _)
      have hvU : ComputableInPolyTime (fun p : (MinDisAgree2Instance × ℕ) × ℕ => p.2)
          encP encUnary := snd _ _
      have huB : ComputableInPolyTime (fun p : (MinDisAgree2Instance × ℕ) × ℕ => p.1.2)
          encP encNat := unary_to_binary.comp huU
      have hvB : ComputableInPolyTime (fun p : (MinDisAgree2Instance × ℕ) × ℕ => p.2)
          encP encNat := unary_to_binary.comp hvU
      have hnP : ComputableInPolyTime (fun p : (MinDisAgree2Instance × ℕ) × ℕ => p.1.1.n)
          encP encNat := hnB.comp hx
      have hhMP : ComputableInPolyTime
          (fun p : (MinDisAgree2Instance × ℕ) × ℕ => ugPadHalf q p.1.1.n)
          encP encNat := (unary_to_binary.comp hhMU).comp hx
      have hMP : ComputableInPolyTime
          (fun p : (MinDisAgree2Instance × ℕ) × ℕ => 2 * ugPadHalf q p.1.1.n)
          encP encNat := (unary_to_binary.comp hMU).comp hx
      have hplus : ComputableInPolyTime
          (fun p : (MinDisAgree2Instance × ℕ) × ℕ => p.1.1.isPlus p.1.2 p.2)
          encP encBool := by simp_rw [MinDisAgree2Instance.isPlus_eq_any]; fun_prop
      have hlt_uv : ComputableInPolyTime
          (fun p : (MinDisAgree2Instance × ℕ) × ℕ => !(decide (p.1.2 < p.2)))
          encP encBool := by fun_prop
      have hlt_both : ComputableInPolyTime
          (fun p : (MinDisAgree2Instance × ℕ) × ℕ =>
            decide (p.1.2 < p.1.1.n) && decide (p.2 < p.1.1.n))
          encP encBool := by fun_prop
      have hlt_cross : ComputableInPolyTime
          (fun p : (MinDisAgree2Instance × ℕ) × ℕ =>
            decide (p.1.2 < p.1.1.n) && decide (p.1.1.n ≤ p.2))
          encP encBool := by fun_prop
      have hshift_map : ∀ (d : (MinDisAgree2Instance × ℕ) × ℕ → ℕ),
          ComputableInPolyTime d encP encNat →
          ComputableInPolyTime
            (fun p : (MinDisAgree2Instance × ℕ) × ℕ => (List.range q).map fun a => (a + d p) % q)
            encP (encList encNat) := by
        intro d hd
        refine mapWithInput (encA := encNat) (const (List.range q)) ?_
        exact binary_mod' (binary_add' (snd _ _) (hd.comp (fst _ _))) (const q)
      have hbranch_H : ComputableInPolyTime
          (fun p : (MinDisAgree2Instance × ℕ) × ℕ =>
            if p.1.1.isPlus p.1.2 p.2 then List.range q
            else (List.range q).map fun a => if a == 0 then 1 else if a == 1 then 0 else a)
          encP (encList encNat) :=
        hplus.ite' (const (List.range q))
          (const ((List.range q).map fun a => if a == 0 then 1 else if a == 1 then 0 else a))
      have hbranch_cross : ComputableInPolyTime
          (fun p : (MinDisAgree2Instance × ℕ) × ℕ =>
            let g := (p.2 - p.1.1.n) / (2 * ugPadHalf q p.1.1.n)
            let r := (p.2 - p.1.1.n) % (2 * ugPadHalf q p.1.1.n)
            let d := if r < ugPadHalf q p.1.1.n then g + 2 else g + 1
            (List.range q).map fun a => (a + d) % q)
          encP (encList encNat) := by
        refine hshift_map _ ?_
        have hg : ComputableInPolyTime
            (fun p : (MinDisAgree2Instance × ℕ) × ℕ =>
              (p.2 - p.1.1.n) / (2 * ugPadHalf q p.1.1.n)) encP encNat := by fun_prop
        have hr : ComputableInPolyTime
            (fun p : (MinDisAgree2Instance × ℕ) × ℕ =>
              (p.2 - p.1.1.n) % (2 * ugPadHalf q p.1.1.n)) encP encNat :=
          binary_mod' (by fun_prop) hMP
        have hcmp : ComputableInPolyTime
            (fun p : (MinDisAgree2Instance × ℕ) × ℕ =>
              decide ((p.2 - p.1.1.n) % (2 * ugPadHalf q p.1.1.n) < ugPadHalf q p.1.1.n))
            encP encBool := by fun_prop
        exact by
          simpa only [decide_eq_true_eq] using
            hcmp.ite' (binary_add' hg (const 2)) (binary_add' hg (const 1))
      have hbranch_GG : ComputableInPolyTime
          (fun p : (MinDisAgree2Instance × ℕ) × ℕ =>
            let gu := (p.1.2 - p.1.1.n) / (2 * ugPadHalf q p.1.1.n)
            let gv := (p.2 - p.1.1.n) / (2 * ugPadHalf q p.1.1.n)
            if gu == gv then (List.range q).map fun a => nextSkip q (gu + 2) a
            else (List.range q).map fun a => (a + (gv - gu)) % q)
          encP (encList encNat) := by
        have hgu : ComputableInPolyTime
            (fun p : (MinDisAgree2Instance × ℕ) × ℕ =>
              (p.1.2 - p.1.1.n) / (2 * ugPadHalf q p.1.1.n)) encP encNat := by fun_prop
        have hgv : ComputableInPolyTime
            (fun p : (MinDisAgree2Instance × ℕ) × ℕ =>
              (p.2 - p.1.1.n) / (2 * ugPadHalf q p.1.1.n)) encP encNat := by fun_prop
        have heq_g : ComputableInPolyTime
            (fun p : (MinDisAgree2Instance × ℕ) × ℕ =>
              ((p.1.2 - p.1.1.n) / (2 * ugPadHalf q p.1.1.n)) ==
                ((p.2 - p.1.1.n) / (2 * ugPadHalf q p.1.1.n))) encP encBool := by fun_prop
        have hskip : ComputableInPolyTime
            (fun p : (MinDisAgree2Instance × ℕ) × ℕ =>
              (List.range q).map fun a =>
                nextSkip q ((p.1.2 - p.1.1.n) / (2 * ugPadHalf q p.1.1.n) + 2) a)
            encP (encList encNat) := by
          refine mapWithInput (encA := encNat) (const (List.range q)) ?_
          unfold nextSkip
          have hi : ComputableInPolyTime
              (fun r : ((MinDisAgree2Instance × ℕ) × ℕ) × ℕ =>
                (r.1.1.2 - r.1.1.1.n) / (2 * ugPadHalf q r.1.1.1.n) + 2)
              (encPair encP encNat) encNat :=
            binary_add' (hgu.comp (fst _ _)) (const 2)
          have ha : ComputableInPolyTime
              (fun r : ((MinDisAgree2Instance × ℕ) × ℕ) × ℕ => r.2)
              (encPair encP encNat) encNat := snd _ _
          have hnxt : ComputableInPolyTime
              (fun r : ((MinDisAgree2Instance × ℕ) × ℕ) × ℕ => (r.2 + 1) % q)
              (encPair encP encNat) encNat :=
            binary_mod' (binary_add' ha (const 1)) (const q)
          have hnxt2 : ComputableInPolyTime
              (fun r : ((MinDisAgree2Instance × ℕ) × ℕ) × ℕ => ((r.2 + 1) % q + 1) % q)
              (encPair encP encNat) encNat :=
            binary_mod' (binary_add' hnxt (const 1)) (const q)
          have hc1 : ComputableInPolyTime
              (fun r : ((MinDisAgree2Instance × ℕ) × ℕ) × ℕ =>
                r.2 == (r.1.1.2 - r.1.1.1.n) / (2 * ugPadHalf q r.1.1.1.n) + 2)
              (encPair encP encNat) encBool := ComputableInPolyTime.beq ha hi
          have hc2 : ComputableInPolyTime
              (fun r : ((MinDisAgree2Instance × ℕ) × ℕ) × ℕ =>
                (r.2 + 1) % q == (r.1.1.2 - r.1.1.1.n) / (2 * ugPadHalf q r.1.1.1.n) + 2)
              (encPair encP encNat) encBool := ComputableInPolyTime.beq hnxt hi
          exact hc1.ite' hi (hc2.ite' hnxt2 hnxt)
        exact heq_g.ite' hskip (hshift_map _ (by fun_prop))
      exact hlt_uv.ite' (const [])
        (hlt_both.ite' hbranch_H (hlt_cross.ite' hbranch_cross hbranch_GG))
    have htable : ComputableInPolyTime
        (fun x : MinDisAgree2Instance =>
          let N := x.n + (q - 2) * (2 * ugPadHalf q x.n)
          (List.range N).map fun u => (List.range N).map fun v => ugPadEntry q x u v)
        encMinDisAgree2 (encList (encList (encList encNat))) := by
      refine mapWithInput (unary_range' hNU) ?_
      refine mapWithInput (unary_range' (hNU.comp (fst _ _))) ?_
      exact hentry
    exact htriv.ite' (const (⟨1, [[]], 0⟩ : MinUniqueGamesFullInstance))
      (encMinUniqueGamesFull_mk_polyTime hNU htable hB')

/-- Single-vertex update identity for `UniqueGamesInstance`: changing vertex `v`'s label from `f v`
to `a` changes `unsatCount` by `unsatDeg (update f v a) v - unsatDeg f v`. -/
private theorem unsatCount_update_add_deg {V Q : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Q] {G : SimpleGraph V} [DecidableRel G.Adj]
    (I : UniqueGamesInstance V G Q) (f : V → Q) (v : V) (a : Q) :
    I.unsatCount (Function.update f v a) + I.unsatDeg f v =
      I.unsatCount f + I.unsatDeg (Function.update f v a) v := by
  classical
  have hsplit : ∀ g : V → Q,
      I.unsatCount g =
        I.unsatDeg g v + ((I.unsatEdges g).filter fun e => v ∉ e).card := by
    intro g
    rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges]
    have hdisj : Disjoint ((I.unsatEdges g).filter fun e => v ∈ e)
        ((I.unsatEdges g).filter fun e => v ∉ e) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : ((I.unsatEdges g).filter fun e => v ∈ e) ∪
        ((I.unsatEdges g).filter fun e => v ∉ e) = I.unsatEdges g := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hpart : ((I.unsatEdges g).filter fun e => v ∈ e).card +
        ((I.unsatEdges g).filter fun e => v ∉ e).card = (I.unsatEdges g).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hinc : ((I.unsatEdges g).filter fun e => v ∈ e).card = I.unsatDeg g v := by
      rw [UniqueGamesInstance.unsatDeg_eq_card]
      refine (Finset.card_bij (fun u _ => s(v, u)) ?_ ?_ ?_).symm
      · intro u hu
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset,
          UniqueGamesInstance.satisfiesEdge_iff] at hu
        simp only [Finset.mem_filter, UniqueGamesInstance.mem_unsatEdges,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          UniqueGamesInstance.satisfiesSym2_mk, Sym2.mem_mk_left, and_true]
        exact hu
      · intro u₁ hu₁ u₂ hu₂ heq
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu₁ hu₂
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨h1, _⟩
        · exact h
        · exact (hu₂.1.ne h1).elim
      · intro e he
        induction e using Sym2.ind with
        | _ x y =>
          simp only [Finset.mem_filter, UniqueGamesInstance.mem_unsatEdges,
            SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            UniqueGamesInstance.satisfiesSym2_mk, Sym2.mem_iff] at he
          rcases he with ⟨⟨hadj, hns⟩, rfl | rfl⟩
          · exact ⟨y, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset ..).mpr hadj,
              fun h => hns ((I.satisfiesEdge_iff g v y).mp h)⟩, rfl⟩
          · exact ⟨x, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset ..).mpr hadj.symm,
              fun h => hns ((I.satisfiesEdge_iff g x v).mp
                ((I.satisfiesEdge_comm g x v).mpr h))⟩, Sym2.eq_swap⟩
    omega
  have hnoninc : ((I.unsatEdges (Function.update f v a)).filter fun e => v ∉ e) =
      ((I.unsatEdges f).filter fun e => v ∉ e) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_filter, UniqueGamesInstance.mem_unsatEdges,
        UniqueGamesInstance.satisfiesSym2_mk, Sym2.mem_iff, not_or]
      refine and_congr_left fun ⟨hvx, hvy⟩ => and_congr_right fun _ => not_congr ?_
      rw [Function.update_of_ne (Ne.symm hvx), Function.update_of_ne (Ne.symm hvy)]
  have h1 := hsplit (Function.update f v a)
  have h2 := hsplit f
  rw [hnoninc] at h1
  omega

private theorem ugPadInst_π_lt {q : ℕ} (hq3 : 3 ≤ q) (x : MinDisAgree2Instance)
    (u v : Fin (ugPadInst q x).n) (huv : u.val < v.val) :
    let n := x.n
    let hM := ugPadHalf q n
    let M := 2 * hM
    let hq0 : 0 < q := by omega
    let U := (ugPadInst q x).toUniqueGames hq0
    (u.val < n ∧ v.val < n →
      U.π u v = if x.isPlus u.val v.val then Equiv.refl (Fin q) else swap01Perm (by omega)) ∧
    (u.val < n ∧ n ≤ v.val →
      let g := (v.val - n) / M
      let r := (v.val - n) % M
      U.π u v = shiftPerm hq0 (if r < hM then g + 2 else g + 1)) ∧
    (n ≤ u.val ∧ n ≤ v.val →
      let gu := (u.val - n) / M
      let gv := (v.val - n) / M
      U.π u v = if gu = gv then
        skipPerm hq3 ⟨gu + 2, by
          have hvlt : v.val < x.n + (q - 2) * (2 * ugPadHalf q x.n) := v.isLt
          have hM_pos : 0 < 2 * ugPadHalf q x.n := by unfold ugPadHalf; positivity
          have hprod_pos : 0 < (q - 2) * (2 * ugPadHalf q x.n) := Nat.mul_pos (by omega) hM_pos
          have hq2_lt : gu < q - 2 := by
            change (u.val - x.n) / (2 * ugPadHalf q x.n) < q - 2
            exact div_lt_of_lt_mul_right (by omega)
          omega⟩
        else shiftPerm hq0 (gv - gu)) := by
  intro n hM M hq0 U
  have hdec : U.π u v = decodePerm hq0 (ugPadEntry q x u.val v.val) := by
    dsimp only [U]
    rw [MinUniqueGamesFullInstance.toUniqueGames_π]
    simp only [huv, ↓reduceIte]
    have huN : u.val < n + (q - 2) * M := u.isLt
    have hvN : v.val < n + (q - 2) * M := v.isLt
    have htab : (ugPadInst q x).permTable = (List.range (n + (q - 2) * M)).map fun a =>
        (List.range (n + (q - 2) * M)).map fun b => ugPadEntry q x a b := rfl
    rw [htab, list_map_range_getD _ _ _ _ huN, list_map_range_getD _ _ _ _ hvN]
  rw [hdec]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hu, hv⟩
    dsimp only [n] at hu hv
    unfold ugPadEntry
    simp only [huv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hu, hv,
      Bool.and_self]
    split_ifs with hp
    · refine decodePerm_of_bijective hq0 _ _ fun a => ?_
      rw [List.getD_eq_getElem _ _ (by simp [a.isLt])]
      simp [Nat.mod_eq_of_lt a.isLt]
    · refine decodePerm_of_bijective hq0 _ _ fun a => ?_
      rw [list_map_range_getD _ _ _ _ a.isLt]
      simp only [swap01Perm, Equiv.coe_fn_mk, beq_iff_eq]
      have := a.isLt; split_ifs <;> exact Nat.mod_eq_of_lt (by omega)
  · rintro ⟨hu, hv⟩
    dsimp only
    dsimp only [n] at hu hv
    unfold ugPadEntry
    have hnv : ¬ v.val < x.n := by omega
    simp only [huv, decide_true, decide_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hu, hv, hnv, Bool.and_false, Bool.and_self]
    refine decodePerm_of_bijective hq0 _ _ fun a => ?_
    rw [list_map_range_getD _ _ _ _ a.isLt]
    simp only [shiftPerm, Equiv.coe_fn_mk, n, hM, M]
    rw [Nat.mod_mod]
  · rintro ⟨hu, hv⟩
    dsimp only
    dsimp only [n] at hu hv
    unfold ugPadEntry
    have hnu : ¬ u.val < x.n := by omega
    simp only [huv, decide_true, decide_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hnu, Bool.false_and]
    by_cases hgg : (u.val - n) / M = (v.val - n) / M
    · have hggb : ((u.val - x.n) / (2 * ugPadHalf q x.n) ==
          (v.val - x.n) / (2 * ugPadHalf q x.n)) = true := beq_iff_eq.mpr hgg
      rw [ite_eq_left hgg, ite_eq_left hggb]
      refine decodePerm_of_bijective hq0 _ _ fun a => ?_
      rw [list_map_range_getD _ _ _ _ a.isLt]
      simp only [skipPerm, Equiv.coe_fn_mk, n, hM, M]
      have hlt_q : nextSkip q ((u.val - x.n) / (2 * ugPadHalf q x.n) + 2) a.val < q := by
        unfold nextSkip
        by_cases ha : a.val = (u.val - x.n) / (2 * ugPadHalf q x.n) + 2
        · have hvlt : v.val < x.n + (q - 2) * (2 * ugPadHalf q x.n) := v.isLt
          have : (u.val - x.n) / (2 * ugPadHalf q x.n) < q - 2 :=
            div_lt_of_lt_mul_right (by omega)
          simp only [beq_iff_eq, ha, ↓reduceIte]; omega
        · simp only [beq_iff_eq, ha, ↓reduceIte]
          split_ifs <;> exact Nat.mod_lt _ hq0
      exact Nat.mod_eq_of_lt hlt_q
    · have hggb : ((u.val - x.n) / (2 * ugPadHalf q x.n) ==
          (v.val - x.n) / (2 * ugPadHalf q x.n)) = false := beq_false_of_ne hgg
      rw [ite_eq_right hgg, ite_eq_right (by rw [hggb]; decide)]
      refine decodePerm_of_bijective hq0 _ _ fun a => ?_
      rw [list_map_range_getD _ _ _ _ a.isLt]
      simp only [shiftPerm, Equiv.coe_fn_mk, n, hM, M]
      rw [Nat.mod_mod]

private theorem ugPadInst_GG_map {q : ℕ} (hq3 : 3 ≤ q) (x : MinDisAgree2Instance)
    (u v : Fin (ugPadInst q x).n) (huv : u ≠ v) (hu : x.n ≤ u.val) (hv : x.n ≤ v.val)
    (hu_lt : (u.val - x.n) / (2 * ugPadHalf q x.n) + 2 < q)
    (hv_lt : (v.val - x.n) / (2 * ugPadHalf q x.n) + 2 < q) :
    ((ugPadInst q x).toUniqueGames (by omega)).π u v
      ⟨(u.val - x.n) / (2 * ugPadHalf q x.n) + 2, hu_lt⟩ =
      ⟨(v.val - x.n) / (2 * ugPadHalf q x.n) + 2, hv_lt⟩ := by
  let M := 2 * ugPadHalf q x.n
  let U := (ugPadInst q x).toUniqueGames (by omega : 0 < q)
  have hlt_case : ∀ a b : Fin (ugPadInst q x).n, a.val < b.val → x.n ≤ a.val → x.n ≤ b.val →
      ∀ (ha_lt : (a.val - x.n) / M + 2 < q) (hb_lt : (b.val - x.n) / M + 2 < q),
      U.π a b ⟨(a.val - x.n) / M + 2, ha_lt⟩ = ⟨(b.val - x.n) / M + 2, hb_lt⟩ := by
    intro a b hab ha hb ha_lt hb_lt
    rw [(ugPadInst_π_lt hq3 x a b hab).2.2 ⟨ha, hb⟩]
    have hga_le_gb : (a.val - x.n) / M ≤ (b.val - x.n) / M := Nat.div_le_div_right (by omega)
    dsimp only [M] at hga_le_gb ha_lt hb_lt ⊢
    split_ifs with hgg
    · have hval : (b.val - x.n) / (2 * ugPadHalf q x.n) + 2 =
          (a.val - x.n) / (2 * ugPadHalf q x.n) + 2 := by omega
      have h2 : (⟨(b.val - x.n) / (2 * ugPadHalf q x.n) + 2, hb_lt⟩ : Fin q) =
          ⟨(a.val - x.n) / (2 * ugPadHalf q x.n) + 2, by omega⟩ := Fin.ext hval
      rw [h2, skipPerm_apply_self]
    · ext; dsimp only [shiftPerm, Equiv.coe_fn_mk]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  rcases lt_or_gt_of_ne (fun h => huv (Fin.ext h)) with hlt | hgt
  · exact hlt_case u v hlt hu hv hu_lt hv_lt
  · rw [U.π_symm v u, Equiv.symm_apply_eq]
    exact (hlt_case v u hgt hv hu hv_lt hu_lt).symm

private theorem ugPadInst_std_cost {q : ℕ} (hq3 : 3 ≤ q) (x : MinDisAgree2Instance)
    (f : Fin (ugPadInst q x).n → Fin q)
    (hH : ∀ u : Fin (ugPadInst q x).n, u.val < x.n → (f u).val < 2)
    (hG : ∀ v : Fin (ugPadInst q x).n, x.n ≤ v.val →
      (f v).val = (v.val - x.n) / (2 * ugPadHalf q x.n) + 2) :
    ((ugPadInst q x).toUniqueGames (by omega)).unsatCount f =
      x.disagree (fun u => decide ((f ⟨u.val, by dsimp only [ugPadInst]; omega⟩).val = 1)) +
        x.n * ugPadHalf q x.n * (q - 2) := by
  classical
  set n := x.n
  set hM := ugPadHalf q n
  set M := 2 * hM
  set U := (ugPadInst q x).toUniqueGames (by omega : 0 < q)
  have hhM_pos : 0 < hM := by dsimp only [hM, ugPadHalf]; positivity
  have hM_pos : 0 < M := by dsimp only [M]; omega
  rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges]
  let eH : Finset (Sym2 (Fin (ugPadInst q x).n)) := (U.unsatEdges f).filter fun e =>
    Sym2.lift ⟨fun u v => decide (u.val < n ∧ v.val < n),
      fun u v => by dsimp only; exact decide_eq_decide.mpr and_comm⟩ e = true
  let eCross : Finset (Sym2 (Fin (ugPadInst q x).n)) := (U.unsatEdges f).filter fun e =>
    Sym2.lift ⟨fun u v => decide ((u.val < n ∧ n ≤ v.val) ∨ (v.val < n ∧ n ≤ u.val)),
      fun u v => by dsimp only; exact decide_eq_decide.mpr or_comm⟩ e = true
  have hGG_sat : ∀ u v : Fin (ugPadInst q x).n, u ≠ v → n ≤ u.val → n ≤ v.val →
      U.SatisfiesEdge f u v := by
    intro u v huv hu hv
    have hu_lt : (u.val - n) / M + 2 < q := by
      have hult : u.val < n + (q - 2) * M := u.isLt
      have := div_lt_of_lt_mul_right (a := u.val - n) (b := M) (c := q - 2) (by omega)
      omega
    have hv_lt : (v.val - n) / M + 2 < q := by
      have hvlt : v.val < n + (q - 2) * M := v.isLt
      have := div_lt_of_lt_mul_right (a := v.val - n) (b := M) (c := q - 2) (by omega)
      omega
    rw [UniqueGamesInstance.satisfiesEdge_iff]
    have hfu : f u = ⟨(u.val - n) / M + 2, hu_lt⟩ := Fin.ext (hG u hu)
    have hfv : f v = ⟨(v.val - n) / M + 2, hv_lt⟩ := Fin.ext (hG v hv)
    rw [hfu, hfv]
    exact (ugPadInst_GG_map hq3 x u v huv hu hv hu_lt hv_lt).symm
  have hpart : U.unsatEdges f = eH ∪ eCross := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_union, eH, eCross, Finset.mem_filter, Sym2.lift_mk,
        decide_eq_true_eq, UniqueGamesInstance.mem_unsatEdges, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, UniqueGamesInstance.satisfiesSym2_mk]
      constructor
      · rintro ⟨huv, hns⟩
        by_cases hu : u.val < n <;> by_cases hv : v.val < n
        · exact Or.inl ⟨⟨huv, hns⟩, hu, hv⟩
        · exact Or.inr ⟨⟨huv, hns⟩, Or.inl ⟨hu, by omega⟩⟩
        · exact Or.inr ⟨⟨huv, hns⟩, Or.inr ⟨hv, by omega⟩⟩
        · exact (hns ((U.satisfiesEdge_iff f u v).mp (hGG_sat u v huv (by omega) (by omega)))).elim
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint eH eCross := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with
    | _ u v =>
      simp only [eH, eCross, Finset.mem_filter, Sym2.lift_mk, decide_eq_true_eq] at h1 h2
      omega
  let ι : Fin x.n → Fin (ugPadInst q x).n := fun u => ⟨u.val, by dsimp only [ugPadInst]; omega⟩
  have hι_inj : Function.Injective ι := fun u v h =>
    Fin.ext (congrArg (Fin.val : Fin (ugPadInst q x).n → ℕ) h)
  have hH_sat_iff : ∀ u v : Fin x.n, u ≠ v →
      (¬ U.SatisfiesEdge f (ι u) (ι v) ↔
        (x.isPlus u.val v.val = true ∧ decide ((f (ι u)).val = 1) ≠ decide ((f (ι v)).val = 1)) ∨
        (x.isPlus u.val v.val = false ∧
          decide ((f (ι u)).val = 1) = decide ((f (ι v)).val = 1))) := by
    intro u v huv
    have hlt_case : ∀ a b : Fin x.n, a.val < b.val →
        (¬ U.SatisfiesEdge f (ι a) (ι b) ↔
          (x.isPlus a.val b.val = true ∧
            decide ((f (ι a)).val = 1) ≠ decide ((f (ι b)).val = 1)) ∨
          (x.isPlus a.val b.val = false ∧
            decide ((f (ι a)).val = 1) = decide ((f (ι b)).val = 1))) := by
      intro a b hab
      rw [UniqueGamesInstance.satisfiesEdge_iff,
        (ugPadInst_π_lt hq3 x (ι a) (ι b) hab).1 ⟨a.isLt, b.isLt⟩]
      have hfa : (f (ι a)).val = 0 ∨ (f (ι a)).val = 1 := by have := hH (ι a) a.isLt; omega
      have hfb : (f (ι b)).val = 0 ∨ (f (ι b)).val = 1 := by have := hH (ι b) b.isLt; omega
      cases hp : x.isPlus a.val b.val <;> rcases hfa with ha | ha <;> rcases hfb with hb | hb <;>
        simp [swap01Perm, Fin.ext_iff, ha, hb]
    rcases lt_or_gt_of_ne (fun h => huv (Fin.ext h)) with hlt | hgt
    · exact hlt_case u v hlt
    · rw [U.satisfiesEdge_comm f (ι u) (ι v), hlt_case v u hgt, x.isPlus_symm v.val u.val]
      tauto
  have heH_card : eH.card = x.disagree (fun u => decide ((f (ι u)).val = 1)) := by
    rw [MinDisAgree2Instance.disagree_eq_card]
    refine (Finset.card_bij (fun e _ => Sym2.map ι e) ?_ ?_ ?_).symm
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.top_adj, Sym2.lift_mk, decide_eq_true_eq, Bool.not_eq_true'] at he
        simp only [Sym2.map_mk, eH, Finset.mem_filter, UniqueGamesInstance.mem_unsatEdges,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj,
          UniqueGamesInstance.satisfiesSym2_mk, ← UniqueGamesInstance.satisfiesEdge_iff,
          Sym2.lift_mk, decide_eq_true_eq]
        refine ⟨⟨fun h => he.1 (hι_inj h), (hH_sat_iff u v he.1).mpr he.2⟩, u.isLt, v.isLt⟩
    · intro _ _ _ _ h; exact Sym2.map.injective hι_inj h
    · intro e he
      induction e using Sym2.ind with
      | _ u' v' =>
        simp only [eH, Finset.mem_filter, UniqueGamesInstance.mem_unsatEdges,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj,
          UniqueGamesInstance.satisfiesSym2_mk, ← UniqueGamesInstance.satisfiesEdge_iff,
          Sym2.lift_mk, decide_eq_true_eq] at he
        let u : Fin x.n := ⟨u'.val, he.2.1⟩
        let v : Fin x.n := ⟨v'.val, he.2.2⟩
        have hu : ι u = u' := Fin.ext rfl
        have hv : ι v = v' := Fin.ext rfl
        have huv : u ≠ v := fun h => he.1.1 (by rw [← hu, ← hv, h])
        refine ⟨s(u, v), ?_, by simp [hu, hv]⟩
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.top_adj, Sym2.lift_mk, decide_eq_true_eq, Bool.not_eq_true']
        exact ⟨huv, (hH_sat_iff u v huv).mp (by rw [hu, hv]; exact he.1.2)⟩
  have heCross_card : eCross.card = n * hM * (q - 2) := by
    let vBad : Fin x.n → Fin (q - 2) → Fin hM → Fin (ugPadInst q x).n := fun u g r =>
      ⟨n + g.val * M + (if (f (ι u)).val = 0 then hM + r.val else r.val), by
        have := g.isLt; have := r.isLt
        have hmul : (g.val + 1) * M ≤ (q - 2) * M := Nat.mul_le_mul_right M (by omega)
        have hmul2 : g.val * M + M = (g.val + 1) * M := by ring
        have hM2 : M = 2 * hM := rfl
        change n + g.val * M + _ < n + (q - 2) * M
        split_ifs <;> omega⟩
    have hcard_prod : Fintype.card (Fin x.n × Fin (q - 2) × Fin hM) = n * hM * (q - 2) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; ring
    rw [← hcard_prod, ← Finset.card_univ]
    refine (Finset.card_bij (fun (t : Fin x.n × Fin (q - 2) × Fin hM) _ =>
        s(ι t.1, vBad t.1 t.2.1 t.2.2)) ?_ ?_ ?_).symm
    · rintro ⟨u, g, r⟩ _
      set w := vBad u g r
      have hw_ge : n ≤ w.val := by dsimp only [w, vBad]; omega
      have huv_lt : (ι u).val < w.val := by dsimp only [ι]; omega
      have hw_div : (w.val - n) / M = g.val := by
        dsimp only [w, vBad]
        have h1 : n + g.val * M + (if (f (ι u)).val = 0 then hM + r.val else r.val) - n =
            (if (f (ι u)).val = 0 then hM + r.val else r.val) + M * g.val := by ring_nf; omega
        rw [h1, Nat.add_mul_div_left _ _ hM_pos, Nat.div_eq_of_lt (by split_ifs <;> omega)]
        omega
      have hw_mod : (w.val - n) % M = if (f (ι u)).val = 0 then hM + r.val else r.val := by
        dsimp only [w, vBad]
        have h1 : n + g.val * M + (if (f (ι u)).val = 0 then hM + r.val else r.val) - n =
            (if (f (ι u)).val = 0 then hM + r.val else r.val) + M * g.val := by ring_nf; omega
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by split_ifs <;> omega)]
      simp only [eCross, Finset.mem_filter, UniqueGamesInstance.mem_unsatEdges,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj,
        UniqueGamesInstance.satisfiesSym2_mk, Sym2.lift_mk, decide_eq_true_eq]
      refine ⟨⟨fun h => by have := congrArg Fin.val h; omega, ?_⟩, Or.inl ⟨u.isLt, hw_ge⟩⟩
      rw [(ugPadInst_π_lt hq3 x (ι u) w huv_lt).2.1 ⟨u.isLt, hw_ge⟩]
      dsimp only [shiftPerm, Equiv.coe_fn_mk]
      intro heq
      have hv := congrArg Fin.val heq
      rw [hG w hw_ge] at hv
      change (w.val - n) / M + 2 = ((f (ι u)).val +
        if (w.val - n) % M < hM then (w.val - n) / M + 2 else (w.val - n) / M + 1) % q at hv
      rw [hw_div, hw_mod] at hv
      have hfu : (f (ι u)).val = 0 ∨ (f (ι u)).val = 1 := by have := hH (ι u) u.isLt; omega
      rcases hfu with h0 | h1
      · simp only [h0, ↓reduceIte, show ¬ hM + r.val < hM by omega, Nat.zero_add] at hv
        rw [Nat.mod_eq_of_lt (by have := g.isLt; omega)] at hv; omega
      · simp only [h1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, r.isLt] at hv
        have hg_lt := g.isLt
        by_cases hwrap : 1 + (g.val + 2) < q
        · rw [Nat.mod_eq_of_lt hwrap] at hv; omega
        · have hqeq : 1 + (g.val + 2) = q := by omega
          rw [hqeq, Nat.mod_self] at hv; omega
    · rintro ⟨u₁, g₁, r₁⟩ _ ⟨u₂, g₂, r₂⟩ _ heq
      rw [Sym2.eq_iff] at heq
      have hu1_lt : (ι u₁).val < n := u₁.isLt
      have hu2_lt : (ι u₂).val < n := u₂.isLt
      have hv1_ge : n ≤ (vBad u₁ g₁ r₁).val := by dsimp only [vBad]; omega
      have hv2_ge : n ≤ (vBad u₂ g₂ r₂).val := by dsimp only [vBad]; omega
      rcases heq with ⟨hu, hv⟩ | ⟨h1, _⟩
      · have hu_eq : u₁ = u₂ := hι_inj hu
        subst hu_eq
        have hv_val := congrArg Fin.val hv
        dsimp only [vBad] at hv_val
        have hg_eq : g₁.val = g₂.val := by
          set o₁ := if (f (ι u₁)).val = 0 then hM + r₁.val else r₁.val
          set o₂ := if (f (ι u₁)).val = 0 then hM + r₂.val else r₂.val
          have ho1 : o₁ < M := by dsimp only [o₁]; split_ifs <;> omega
          have ho2 : o₂ < M := by dsimp only [o₂]; split_ifs <;> omega
          have hd1 : (g₁.val * M + o₁) / M = g₁.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt ho1, Nat.add_zero]
          have hd2 : (g₂.val * M + o₂) / M = g₂.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt ho2, Nat.add_zero]
          have : g₁.val * M + o₁ = g₂.val * M + o₂ := by dsimp only [o₁, o₂]; omega
          rw [← hd1, ← hd2, this]
        have hg_eq' : g₁ = g₂ := Fin.ext hg_eq
        subst hg_eq'
        have hr_eq : r₁ = r₂ := Fin.ext (by split_ifs at hv_val <;> omega)
        subst hr_eq; rfl
      · have hv1 := congrArg Fin.val h1; dsimp only [ι, vBad] at hv1; omega
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        simp only [eCross, Finset.mem_filter, UniqueGamesInstance.mem_unsatEdges,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj,
          UniqueGamesInstance.satisfiesSym2_mk, ← UniqueGamesInstance.satisfiesEdge_iff,
          Sym2.lift_mk, decide_eq_true_eq] at he
        have hpair : ∀ u' v' : Fin (ugPadInst q x).n, u'.val < n → n ≤ v'.val →
            ¬ U.SatisfiesEdge f u' v' →
            ∃ t : Fin x.n × Fin (q - 2) × Fin hM, s(ι t.1, vBad t.1 t.2.1 t.2.2) = s(u', v') := by
          intro u' v' hu' hv' hns
          let u : Fin x.n := ⟨u'.val, hu'⟩
          have hu_eq : ι u = u' := Fin.ext rfl
          have hvlt : v'.val < n + (q - 2) * M := v'.isLt
          have hg_lt : (v'.val - n) / M < q - 2 := div_lt_of_lt_mul_right (by omega)
          let g : Fin (q - 2) := ⟨(v'.val - n) / M, hg_lt⟩
          set rem := (v'.val - n) % M
          have hrem_lt : rem < M := Nat.mod_lt _ hM_pos
          have hv_decomp : v'.val = n + g.val * M + rem := by
            have := Nat.div_add_mod (v'.val - n) M
            rw [Nat.mul_comm] at this
            dsimp only [g, rem]; omega
          have hfu : (f u').val = 0 ∨ (f u').val = 1 := by have := hH u' hu'; omega
          rw [UniqueGamesInstance.satisfiesEdge_iff,
            (ugPadInst_π_lt hq3 x u' v' (by omega)).2.1 ⟨hu', hv'⟩] at hns
          rcases hfu with h0 | h1
          · have hrem_ge : hM ≤ rem := by
              by_contra hlt
              apply hns; ext
              dsimp only [shiftPerm, Equiv.coe_fn_mk]
              change (f v').val = ((f u').val +
                if (v'.val - n) % M < hM then (v'.val - n) / M + 2 else (v'.val - n) / M + 1) % q
              have hlt' : (v'.val - n) % M < hM := by dsimp only [rem] at hlt; omega
              rw [h0, hG v' hv', ite_eq_left hlt', Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            let r : Fin hM := ⟨rem - hM, by omega⟩
            refine ⟨(u, g, r), ?_⟩
            have hv_eq : vBad u g r = v' := by
              ext; dsimp only [vBad, r]; rw [hu_eq, ite_eq_left h0]; omega
            rw [hu_eq, hv_eq]
          · have hrem_lt_hM : rem < hM := by
              by_contra hge
              apply hns; ext
              dsimp only [shiftPerm, Equiv.coe_fn_mk]
              change (f v').val = ((f u').val +
                if (v'.val - n) % M < hM then (v'.val - n) / M + 2 else (v'.val - n) / M + 1) % q
              have hge' : ¬ (v'.val - n) % M < hM := by dsimp only [rem] at hge; omega
              rw [h1, hG v' hv', ite_eq_right hge', Nat.mod_eq_of_lt (by omega)]; omega
            let r : Fin hM := ⟨rem, hrem_lt_hM⟩
            refine ⟨(u, g, r), ?_⟩
            have hv_eq : vBad u g r = v' := by
              ext; dsimp only [vBad, r]; rw [hu_eq, ite_eq_right (by omega : (f u').val ≠ 0)]
              omega
            rw [hu_eq, hv_eq]
        rcases he.2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · obtain ⟨t, ht⟩ := hpair a b ha hb he.1.2
          exact ⟨t, Finset.mem_univ t, ht⟩
        · obtain ⟨t, ht⟩ := hpair b a hb ha (fun h => he.1.2 ((U.satisfiesEdge_comm f a b).mpr h))
          exact ⟨t, Finset.mem_univ t, ht.trans Sym2.eq_swap⟩
  rw [hpart, Finset.card_union_of_disjoint hdisj, heH_card, heCross_card]

private theorem ugPadHalf_bounds {q n : ℕ} (hq : 3 ≤ q) (hn : 2 ≤ n) :
    4 * q ≤ ugPadHalf q n ∧ 64 * q * q ≤ ugPadHalf q n ∧ n < ugPadHalf q n ∧
    16 * n * n < ugPadHalf q n ∧ 64 * q * q * q * n < ugPadHalf q n := by
  unfold ugPadHalf
  have h1 : q ≤ q * q * q * n := by
    calc q = q * 1 * 1 * 1 := by ring
      _ ≤ q * q * q * n :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left q (by omega)) (by omega)) (by omega)
  have h2 : q * q ≤ q * q * q * n := by
    calc q * q = q * q * 1 * 1 := by ring
      _ ≤ q * q * q * n := Nat.mul_le_mul (Nat.mul_le_mul_left (q * q) (by omega)) (by omega)
  have h3 : 64 * (q * q * q * n) = 64 * q * q * q * n := by ring
  have h4 : n ≤ n * n := Nat.le_mul_self n
  have h5 : 16 * (n * n) = 16 * n * n := by ring
  have h6 : 64 * (q * q) = 64 * q * q := by ring
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem ugPadInst_opt_mpr {q : ℕ} (hq3 : 3 ≤ q) (x : MinDisAgree2Instance)
    (htriv : ¬ x.n * (x.n - 1) ≤ 2 * x.bound)
    (hopt : ((ugPadInst q x).toUniqueGames (q := q) (by omega)).optVal ≤
      x.bound + x.n * ugPadHalf q x.n * (q - 2)) :
    ∃ c : Fin x.n → Bool, x.disagree c ≤ x.bound := by
  classical
  have hq0 : 0 < q := by omega
  have : Nonempty (Fin q) := ⟨⟨0, hq0⟩⟩
  have hn2 : 2 ≤ x.n := by
    by_contra hlt
    have : x.n * (x.n - 1) = 0 := by
      cases hx : x.n with
      | zero => simp
      | succ k =>
        cases k with
        | zero => simp
        | succ m => rw [hx] at hlt; omega
    omega
  have hB_lt : 2 * x.bound < x.n * (x.n - 1) := by omega
  set n := x.n
  set hM := ugPadHalf q n
  set M := 2 * hM
  set B' := x.bound + n * hM * (q - 2)
  have hhM_pos : 0 < hM := by dsimp only [hM, ugPadHalf]; positivity
  have hM_pos : 0 < M := by dsimp only [M]; omega
  have hfin_lt : ∀ w : Fin (ugPadInst q x).n, w.val < n + (q - 2) * M := fun w => w.isLt
  have hbounds := ugPadHalf_bounds hq3 hn2
  change 4 * q ≤ hM ∧ 64 * q * q ≤ hM ∧ n < hM ∧ 16 * n * n < hM ∧ 64 * q * q * q * n < hM
    at hbounds
  have hn_lt_hM : n < (q - 2) * hM :=
    lt_of_lt_of_le hbounds.2.2.1 (Nat.le_mul_of_pos_left hM (by omega))
  have hM2_split : (q - 2) * M = (q - 2) * hM + (q - 2) * hM := by dsimp only [M]; ring
  set U := (ugPadInst q x).toUniqueGames hq0
  obtain ⟨f, hf_opt⟩ := U.exists_optimal
  have hf_le : U.unsatCount f ≤ B' := hf_opt.le.trans hopt
  -- Step A: in every `G_g`, every non-canonical color `a ≠ g + 2` has `< hM/(2q)` vertices.
  have hsmall_bad_color : ∀ (g : Fin (q - 2)) (a : Fin q), a.val ≠ g.val + 2 →
      2 * q * ((Finset.univ.filter fun v : Fin (ugPadInst q x).n =>
        n ≤ v.val ∧ (v.val - n) / M = g.val ∧ f v = a).card) < hM := by
    intro g a ha_ne
    set S := Finset.univ.filter fun v : Fin (ugPadInst q x).n =>
      n ≤ v.val ∧ (v.val - n) / M = g.val ∧ f v = a
    have hpair_unsat : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ U.SatisfiesEdge f u v := by
      have hlt_case : ∀ u v : Fin (ugPadInst q x).n,
          u ∈ S → v ∈ S → u.val < v.val → ¬ U.SatisfiesEdge f u v := by
        intro u v hu hv hlt
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        rw [UniqueGamesInstance.satisfiesEdge_iff, (ugPadInst_π_lt hq3 x u v hlt).2.2 ⟨hu.1, hv.1⟩]
        have hgg : (u.val - n) / M = (v.val - n) / M := hu.2.1.trans hv.2.1.symm
        change ¬ f v = (if (u.val - n) / M = (v.val - n) / M then
          skipPerm hq3 ⟨(u.val - n) / M + 2, by have := g.isLt; omega⟩ else _) (f u)
        rw [ite_eq_left hgg, hu.2.2, hv.2.2]
        exact (skipPerm_apply_ne_self hq3 _ a (fun h =>
          ha_ne (by have := congrArg Fin.val h; dsimp only at this; omega))).symm
      intro u hu v hv huv
      rcases lt_or_gt_of_ne (fun h => huv (Fin.ext h)) with hlt | hgt
      · exact hlt_case u v hu hv hlt
      · exact fun h => hlt_case v u hv hu hgt ((U.satisfiesEdge_comm f u v).mp h)
    have hdeg_ge : ∀ u ∈ S, S.card - 1 ≤ U.unsatDeg f u := by
      intro u hu
      rw [UniqueGamesInstance.unsatDeg_eq_card]
      have hsub : S.erase u ⊆
          ((⊤ : SimpleGraph (Fin (ugPadInst q x).n)).neighborFinset u).filter
            (fun v => ¬ U.SatisfiesEdge f u v) := by
        intro v hv
        rw [Finset.mem_erase] at hv
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj]
        exact ⟨hv.1.symm, hpair_unsat u hu v hv.2 hv.1.symm⟩
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_erase_of_mem hu] at hle
    have hsum_le : S.card * (S.card - 1) ≤ 2 * B' := by
      calc S.card * (S.card - 1)
          = ∑ _u ∈ S, (S.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ u ∈ S, U.unsatDeg f u := Finset.sum_le_sum hdeg_ge
        _ ≤ ∑ u : Fin (ugPadInst q x).n, U.unsatDeg f u :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = 2 * U.unsatCount f := U.sum_unsatDeg f
        _ ≤ 2 * B' := by omega
    by_contra hge
    push Not at hge
    set k := S.card
    have hq3_le : 4 * q ≤ hM := hbounds.1
    have hk2 : 2 ≤ k := by nlinarith
    have hsq_le : (2 * q * k) * (2 * q * k) ≤ 8 * q * q * (k * (k - 1)) := by
      have hk_sub : k ≤ 2 * (k - 1) := by omega
      calc (2 * q * k) * (2 * q * k) = 4 * q * q * (k * k) := by ring
        _ ≤ 4 * q * q * (k * (2 * (k - 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left k hk_sub)
        _ = 8 * q * q * (k * (k - 1)) := by ring
    have hB'_le : B' ≤ n * n + q * n * hM := by
      have h1 : x.bound ≤ n * n := by
        have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
        omega
      have h2 : n * hM * (q - 2) ≤ q * n * hM := by
        calc n * hM * (q - 2) = (q - 2) * (n * hM) := by ring
          _ ≤ q * (n * hM) := Nat.mul_le_mul_right _ (Nat.sub_le q 2)
          _ = q * n * hM := by ring
      omega
    have h16B : 4 * (16 * q * q * B') < 4 * (hM * hM) := by
      have ht1 : 4 * (16 * q * q * (n * n)) < hM * hM := by
        have h16_eq : 16 * (n * n) = 16 * n * n := by ring
        calc 4 * (16 * q * q * (n * n)) = (64 * q * q) * (n * n) := by ring
          _ ≤ (64 * q * q) * (16 * n * n) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ hM * (16 * n * n) := Nat.mul_le_mul_right _ hbounds.2.1
          _ < hM * hM := Nat.mul_lt_mul_of_pos_left hbounds.2.2.2.1 hhM_pos
      have ht2 : 4 * (16 * q * q * (q * n * hM)) < hM * hM := by
        calc 4 * (16 * q * q * (q * n * hM)) = (64 * q * q * q * n) * hM := by ring
          _ < hM * hM := Nat.mul_lt_mul_of_pos_right hbounds.2.2.2.2 hhM_pos
      have ht3 : 4 * (16 * q * q * B') ≤
          4 * (16 * q * q * (n * n)) + 4 * (16 * q * q * (q * n * hM)) := by
        have := Nat.mul_le_mul_left (4 * (16 * q * q)) hB'_le
        linarith
      omega
    have hhM_sq : hM * hM ≤ (2 * q * k) * (2 * q * k) := Nat.mul_le_mul hge hge
    have hchain : (2 * q * k) * (2 * q * k) ≤ 16 * q * q * B' := by
      calc (2 * q * k) * (2 * q * k) ≤ 8 * q * q * (k * (k - 1)) := hsq_le
        _ ≤ 8 * q * q * (2 * B') := Nat.mul_le_mul_left _ hsum_le
        _ = 16 * q * q * B' := by ring
    omega
  -- Step B: every vertex in `G` MUST have its canonical label `(v.val - n) / M + 2`.
  let Hset : Finset (Fin (ugPadInst q x).n) := Finset.univ.filter fun w => w.val < n
  have hHset_card : Hset.card = n := by
    rw [← Fintype.card_fin n, ← Finset.card_univ]
    refine (Finset.card_bij (fun (w : Fin n) _ =>
        (⟨w.val, by dsimp only [ugPadInst]; omega⟩ : Fin (ugPadInst q x).n)) ?_ ?_ ?_).symm
    · intro w _; simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and]; exact w.isLt
    · intro _ _ _ _ h; exact Fin.ext (congrArg (Fin.val : Fin (ugPadInst q x).n → ℕ) h)
    · intro w hw
      simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨⟨w.val, hw⟩, Finset.mem_univ _, Fin.ext rfl⟩
  let Gset : Finset (Fin (ugPadInst q x).n) := Finset.univ.filter fun w => n ≤ w.val
  have hGset_card : Gset.card = (q - 2) * M := by
    rw [← Fintype.card_fin ((q - 2) * M), ← Finset.card_univ]
    refine (Finset.card_bij (fun (t : Fin ((q - 2) * M)) _ =>
        (⟨n + t.val, by change n + t.val < n + (q - 2) * M; omega⟩ :
          Fin (ugPadInst q x).n)) ?_ ?_ ?_).symm
    · intro t _; simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro t₁ _ t₂ _ h
      have hv := congrArg Fin.val h; dsimp only at hv
      exact Fin.ext (by omega)
    · intro w hw
      simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨⟨w.val - n, by have := hfin_lt w; omega⟩,
        Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
  have hfG : ∀ v : Fin (ugPadInst q x).n, n ≤ v.val → (f v).val = (v.val - n) / M + 2 := by
    let GoodG : Finset (Fin (ugPadInst q x).n) := Finset.univ.filter fun w =>
      n ≤ w.val ∧ (f w).val = (w.val - n) / M + 2
    let BadG : Finset (Fin (ugPadInst q x).n) := Finset.univ.filter fun w =>
      n ≤ w.val ∧ (f w).val ≠ (w.val - n) / M + 2
    have hG_total : GoodG.card + BadG.card = (q - 2) * M := by
      have hdisjG : Disjoint GoodG BadG := by
        rw [Finset.disjoint_left]; intro w h1 h2
        simp only [GoodG, BadG, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h2.2 h1.2
      have hunionG : GoodG ∪ BadG = Gset := by
        ext w; simp only [Finset.mem_union, GoodG, BadG, Gset, Finset.mem_filter, Finset.mem_univ,
          true_and]; tauto
      rw [← Finset.card_union_of_disjoint hdisjG, hunionG, hGset_card]
    have hBad_lt : 2 * BadG.card < (q - 2) * hM := by
      have hBad_sub : BadG ⊆ Finset.univ.biUnion fun (p : Fin (q - 2) × Fin q) =>
          if p.2.val ≠ p.1.val + 2 then
            Finset.univ.filter fun w : Fin (ugPadInst q x).n =>
              n ≤ w.val ∧ (w.val - n) / M = p.1.val ∧ f w = p.2
          else ∅ := by
        intro w hw
        simp only [BadG, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hg_lt : (w.val - n) / M < q - 2 :=
          div_lt_of_lt_mul_right (by have := hfin_lt w; omega)
        refine Finset.mem_biUnion.mpr ⟨(⟨(w.val - n) / M, hg_lt⟩, f w), Finset.mem_univ _, ?_⟩
        simp only [hw.1, hw.2, ne_eq, not_false_eq_true, ↓reduceIte, Finset.mem_filter,
          Finset.mem_univ, and_self]
      have hstrict : 2 * q * BadG.card < (q - 2) * q * hM := by
        let p0 : Fin (q - 2) × Fin q := (⟨0, by omega⟩, ⟨2, by omega⟩)
        have h1 : 2 * q * BadG.card ≤ ∑ p : Fin (q - 2) × Fin q,
            2 * q * (if p.2.val ≠ p.1.val + 2 then
              (Finset.univ.filter fun w : Fin (ugPadInst q x).n =>
                n ≤ w.val ∧ (w.val - n) / M = p.1.val ∧ f w = p.2).card
            else 0) := by
          rw [← Finset.mul_sum]
          refine Nat.mul_le_mul_left _ ((Finset.card_le_card hBad_sub).trans ?_)
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => ?_)
          split_ifs <;> simp
        have h2 : ∑ p : Fin (q - 2) × Fin q,
            2 * q * (if p.2.val ≠ p.1.val + 2 then
              (Finset.univ.filter fun w : Fin (ugPadInst q x).n =>
                n ≤ w.val ∧ (w.val - n) / M = p.1.val ∧ f w = p.2).card
            else 0) < ∑ _p : Fin (q - 2) × Fin q, hM := by
          refine Finset.sum_lt_sum (fun p _ => ?_) ⟨p0, Finset.mem_univ _, ?_⟩
          · split_ifs with hne
            · exact (hsmall_bad_color p.1 p.2 hne).le
            · simp
          · simp [p0, hhM_pos]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, smul_eq_mul] at h2
        exact lt_of_le_of_lt h1 h2
      have : 2 * BadG.card * q < (q - 2) * hM * q := by linarith
      exact Nat.lt_of_mul_lt_mul_right this
    intro v hv
    by_contra hne
    have hv_lt : (v.val - n) / M + 2 < q := by
      have := div_lt_of_lt_mul_right (a := v.val - n) (b := M) (c := q - 2)
        (by have := hfin_lt v; omega)
      omega
    let c_v : Fin q := ⟨(v.val - n) / M + 2, hv_lt⟩
    let f' := Function.update f v c_v
    have hfv_ne : f v ≠ c_v := fun h => hne (congrArg Fin.val h)
    have hdeg_f : GoodG.card ≤ U.unsatDeg f v := by
      rw [UniqueGamesInstance.unsatDeg_eq_card]
      refine Finset.card_le_card fun w hw => ?_
      simp only [GoodG, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hvw : v ≠ w := fun h => hne (by rw [h]; exact hw.2)
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj]
      refine ⟨hvw, ?_⟩
      rw [UniqueGamesInstance.satisfiesEdge_iff]
      have hw_lt : (w.val - n) / M + 2 < q := by
        have := div_lt_of_lt_mul_right (a := w.val - n) (b := M) (c := q - 2)
          (by have := hfin_lt w; omega)
        omega
      have hfw : f w = ⟨(w.val - n) / M + 2, hw_lt⟩ := Fin.ext hw.2
      have hmap := ugPadInst_GG_map hq3 x v w hvw hv hw.1 hv_lt hw_lt
      intro hsat
      exact hfv_ne ((U.π v w).injective (hsat.symm.trans (hfw.trans hmap.symm)))
    have hdeg_f' : U.unsatDeg f' v ≤ n + BadG.card := by
      rw [UniqueGamesInstance.unsatDeg_eq_card]
      have hsub : ((⊤ : SimpleGraph (Fin (ugPadInst q x).n)).neighborFinset v).filter
          (fun w => ¬ U.SatisfiesEdge f' v w) ⊆ Hset ∪ BadG := by
        intro w hw
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj] at hw
        simp only [Finset.mem_union, Hset, BadG, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hwH : w.val < n
        · exact Or.inl hwH
        · right
          refine ⟨by omega, ?_⟩
          intro hgood
          apply hw.2
          rw [UniqueGamesInstance.satisfiesEdge_iff]
          have hw_lt : (w.val - n) / M + 2 < q := by
            have := div_lt_of_lt_mul_right (a := w.val - n) (b := M) (c := q - 2)
              (by have := hfin_lt w; omega)
            omega
          have hf'v : f' v = c_v := Function.update_self v c_v f
          have hf'w : f' w = ⟨(w.val - n) / M + 2, hw_lt⟩ := by
            dsimp only [f']; rw [Function.update_of_ne hw.1.symm]; exact Fin.ext hgood
          rw [hf'v, hf'w]
          exact (ugPadInst_GG_map hq3 x v w hw.1 hv (by omega) hv_lt hw_lt).symm
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le Hset BadG).trans (by omega))
    have hdeg_strict : U.unsatDeg f' v < U.unsatDeg f v := by omega
    have hupd := unsatCount_update_add_deg U f v c_v
    have hopt_le := U.optVal_le f'
    dsimp only [f'] at hdeg_strict hopt_le
    omega
  -- Step C: every vertex in `H` MUST have `(f u).val < 2`.
  have hfH : ∀ u : Fin (ugPadInst q x).n, u.val < n → (f u).val < 2 := by
    intro u hu
    by_contra hge
    let f' := Function.update f u ⟨0, hq0⟩
    have hdeg_f : (q - 2) * M ≤ U.unsatDeg f u := by
      rw [UniqueGamesInstance.unsatDeg_eq_card, ← hGset_card]
      refine Finset.card_le_card fun w hw => ?_
      simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj]
      refine ⟨fun h => by have := congrArg Fin.val h; omega, ?_⟩
      rw [UniqueGamesInstance.satisfiesEdge_iff,
        (ugPadInst_π_lt hq3 x u w (by omega)).2.1 ⟨hu, hw⟩]
      intro hsat
      have hv := congrArg Fin.val hsat
      dsimp only [shiftPerm, Equiv.coe_fn_mk] at hv
      rw [hfG w hw] at hv
      change (w.val - n) / M + 2 = ((f u).val +
        if (w.val - n) % M < hM then (w.val - n) / M + 2 else (w.val - n) / M + 1) % q at hv
      have hg_lt : (w.val - n) / M < q - 2 :=
        div_lt_of_lt_mul_right (by have := hfin_lt w; omega)
      have hne_both := mod_add_ne_of_ge_two (g := (w.val - n) / M)
        (by omega : 2 ≤ (f u).val) (f u).isLt (by omega)
      split_ifs at hv
      · exact hne_both.1 hv.symm
      · exact hne_both.2 hv.symm
    have hdeg_f' : U.unsatDeg f' u ≤ n + (q - 2) * hM := by
      rw [UniqueGamesInstance.unsatDeg_eq_card]
      let Gupper : Finset (Fin (ugPadInst q x).n) := Finset.univ.filter fun w =>
        n ≤ w.val ∧ hM ≤ (w.val - n) % M
      have hGupper_card : Gupper.card = (q - 2) * hM := by
        rw [← Fintype.card_fin hM, ← Fintype.card_fin (q - 2), ← Fintype.card_prod,
          ← Finset.card_univ]
        refine (Finset.card_bij (fun (p : Fin (q - 2) × Fin hM) _ =>
            (⟨n + p.1.val * M + hM + p.2.val, by
              have := p.1.isLt; have := p.2.isLt
              have hmul : (p.1.val + 1) * M ≤ (q - 2) * M := Nat.mul_le_mul_right M (by omega)
              have hmul2 : p.1.val * M + M = (p.1.val + 1) * M := by ring
              have hM2 : M = 2 * hM := rfl
              change n + p.1.val * M + hM + p.2.val < n + (q - 2) * M; omega⟩ :
                Fin (ugPadInst q x).n)) ?_ ?_ ?_).symm
        · rintro ⟨g, r⟩ _
          simp only [Gupper, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by omega, ?_⟩
          have h1 : n + g.val * M + hM + r.val - n = (hM + r.val) + M * g.val := by
            ring_nf; omega
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
        · rintro ⟨g₁, r₁⟩ _ ⟨g₂, r₂⟩ _ h
          have hv := congrArg Fin.val h; dsimp only at hv
          have h1 : g₁.val * M + (hM + r₁.val) = g₂.val * M + (hM + r₂.val) := by omega
          have hd1 : (g₁.val * M + (hM + r₁.val)) / M = g₁.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hd2 : (g₂.val * M + (hM + r₂.val)) / M = g₂.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hg : g₁ = g₂ := Fin.ext (by rw [← hd1, ← hd2, h1])
          subst hg
          have hr : r₁.val = r₂.val := by omega
          exact Prod.ext rfl (Fin.ext hr)
        · intro w hw
          simp only [Gupper, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          have hg_lt : (w.val - n) / M < q - 2 :=
            div_lt_of_lt_mul_right (by have := hfin_lt w; omega)
          have hrem_lt : (w.val - n) % M < M := Nat.mod_lt _ hM_pos
          refine ⟨(⟨(w.val - n) / M, hg_lt⟩, ⟨(w.val - n) % M - hM, by omega⟩),
            Finset.mem_univ _, Fin.ext ?_⟩
          have := Nat.div_add_mod (w.val - n) M
          rw [Nat.mul_comm] at this
          dsimp only; omega
      have hsub : ((⊤ : SimpleGraph (Fin (ugPadInst q x).n)).neighborFinset u).filter
          (fun w => ¬ U.SatisfiesEdge f' u w) ⊆ Hset ∪ Gupper := by
        intro w hw
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj] at hw
        simp only [Finset.mem_union, Hset, Gupper, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hwH : w.val < n
        · exact Or.inl hwH
        · right
          refine ⟨by omega, ?_⟩
          by_contra hlt_hM
          apply hw.2
          rw [UniqueGamesInstance.satisfiesEdge_iff,
            (ugPadInst_π_lt hq3 x u w (by omega)).2.1 ⟨hu, by omega⟩]
          ext
          dsimp only [shiftPerm, Equiv.coe_fn_mk, f']
          change (Function.update f u ⟨0, hq0⟩ w).val = ((Function.update f u ⟨0, hq0⟩ u).val +
            if (w.val - n) % M < hM then (w.val - n) / M + 2 else (w.val - n) / M + 1) % q
          rw [Function.update_self, Function.update_of_ne hw.1.symm, hfG w (by omega),
            ite_eq_left (by omega : (w.val - n) % M < hM)]
          have hg_lt : (w.val - n) / M < q - 2 :=
            div_lt_of_lt_mul_right (by have := hfin_lt w; omega)
          change (w.val - n) / M + 2 = (0 + ((w.val - n) / M + 2)) % q
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le Hset Gupper).trans (by omega))
    have hdeg_strict : U.unsatDeg f' u < U.unsatDeg f u := by omega
    have hupd := unsatCount_update_add_deg U f u ⟨0, hq0⟩
    have hopt_le := U.optVal_le f'
    dsimp only [f'] at hdeg_strict hopt_le
    omega
  -- Step D: apply `ugPadInst_std_cost` directly to `f`!
  have hcost := ugPadInst_std_cost hq3 x f hfH hfG
  refine ⟨fun u => decide ((f ⟨u.val, by dsimp only [ugPadInst]; omega⟩).val = 1), ?_⟩
  change U.unsatCount f = _ + n * hM * (q - 2) at hcost
  omega

/-- Correctness of `minDisAgree2ToUG` for all `q ≥ 2` (`main.tex:1369–1378`). -/
theorem minDisAgree2ToUG_mem_iff {q : ℕ} (hq : 2 ≤ q) (x : MinDisAgree2Instance) :
    x ∈ MinDisAgree2 ↔ minDisAgree2ToUG q x ∈ MinUniqueGamesFull (by omega : 0 < q) := by
  classical
  have hq0 : 0 < q := by omega
  have : NeZero q := ⟨by omega⟩
  -- Case 1: `q = 2`.
  by_cases hq2 : q = 2
  · subst hq2
    rw [mem_MinDisAgree2_iff_optVal, mem_MinUniqueGamesFull_iff]
    simp only [minDisAgree2ToUG, beq_self_eq_true, ↓reduceIte]
    let U := (⟨x.n, (List.range x.n).map fun u => (List.range x.n).map fun v =>
      if x.isPlus u v then [0, 1] else [1, 0], x.bound⟩ :
        MinUniqueGamesFullInstance).toUniqueGames (by omega : 0 < 2)
    let e2 : ZMod 2 ≃ Fin 2 :=
      { toFun := fun z => ⟨z.val, z.val_lt⟩
        invFun := fun a => (a.val : ZMod 2)
        left_inv := fun z => by fin_cases z <;> rfl
        right_inv := fun a => by fin_cases a <;> rfl }
    have hsat_iff : ∀ (g : Fin x.n → ZMod 2) (u v : Fin x.n), u ≠ v →
        (U.SatisfiesEdge (fun w => e2 (g w)) u v ↔ x.toLinearEq2.toUG.SatisfiesEdge g u v) := by
      intro g u v huv
      have hπ : ∀ a b : Fin x.n, a.val < b.val →
          U.π a b = if x.isPlus a.val b.val then Equiv.refl (Fin 2) else swap01Perm (by omega) := by
        intro a b hlt
        dsimp only [U]
        rw [MinUniqueGamesFullInstance.toUniqueGames_π]
        simp only [hlt, ↓reduceIte]
        rw [list_map_range_getD _ _ _ _ a.isLt, list_map_range_getD _ _ _ _ b.isLt]
        split_ifs with hp
        · exact decodePerm_of_bijective _ [0, 1] (Equiv.refl (Fin 2))
            (fun c => by fin_cases c <;> rfl)
        · exact decodePerm_of_bijective _ [1, 0] (swap01Perm (by omega))
            (fun c => by fin_cases c <;> rfl)
      rw [UniqueGamesInstance.satisfiesEdge_iff, UniqueGamesInstance.satisfiesEdge_iff,
        LinearEqInstance.toUG_π_apply, MinDisAgree2Instance.toLinearEq2_c]
      simp only [huv, ↓reduceIte]
      have hu01 : g u = 0 ∨ g u = 1 := by
        generalize g u = z; fin_cases z
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hv01 : g v = 0 ∨ g v = 1 := by
        generalize g v = z; fin_cases z
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases lt_or_gt_of_ne (fun h => huv (Fin.ext h)) with hlt | hgt
      · rw [hπ u v hlt]
        cases hp : x.isPlus u.val v.val <;> rcases hu01 with hu | hu <;>
          rcases hv01 with hv | hv <;>
          (simp only [e2, swap01Perm, hu, hv, Equiv.coe_fn_mk, Equiv.refl_apply,
            Bool.false_eq_true, ↓reduceIte, Fin.mk.injEq]; decide)
      · have hsym := U.π_symm v u
        rw [hsym, hπ v u hgt, x.isPlus_symm v.val u.val]
        cases hp : x.isPlus u.val v.val <;> rcases hu01 with hu | hu <;>
          rcases hv01 with hv | hv <;>
          (simp only [e2, swap01Perm, hu, hv, Equiv.coe_fn_mk, Equiv.refl_symm, Equiv.refl_apply,
            Equiv.coe_fn_symm_mk, Bool.false_eq_true, ↓reduceIte, Fin.mk.injEq]; decide)
    have hcnt : ∀ g : Fin x.n → ZMod 2,
        U.unsatCount (fun w => e2 (g w)) = x.toLinearEq2.toUG.unsatCount g := by
      intro g
      rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges,
        UniqueGamesInstance.unsatCount_eq_card_unsatEdges]
      congr 1; ext s
      induction s using Sym2.ind with
      | _ u v =>
        simp only [UniqueGamesInstance.mem_unsatEdges, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
        refine and_congr_right fun huv => ?_
        have h1 : U.SatisfiesSym2 (fun w => e2 (g w)) s(u, v) ↔
            U.SatisfiesEdge (fun w => e2 (g w)) u v := by
          rw [UniqueGamesInstance.satisfiesSym2_mk, UniqueGamesInstance.satisfiesEdge_iff]
        have h2 : x.toLinearEq2.toUG.SatisfiesSym2 g s(u, v) ↔
            x.toLinearEq2.toUG.SatisfiesEdge g u v := by
          rw [UniqueGamesInstance.satisfiesSym2_mk, UniqueGamesInstance.satisfiesEdge_iff]
        rw [h1, h2]
        exact not_congr (hsat_iff g u v huv)
    have hopt_eq : U.optVal = x.toLinearEq2.toUG.optVal := by
      apply le_antisymm
      · obtain ⟨g, hg⟩ := x.toLinearEq2.toUG.exists_optimal
        exact (U.optVal_le (fun w => e2 (g w))).trans (by rw [hcnt, hg])
      · obtain ⟨f, hf⟩ := U.exists_optimal
        have heq : (fun w => e2 (e2.symm (f w))) = f := by ext w; simp
        calc x.toLinearEq2.toUG.optVal
            ≤ x.toLinearEq2.toUG.unsatCount (fun w => e2.symm (f w)) :=
              x.toLinearEq2.toUG.optVal_le _
          _ = U.unsatCount f := by rw [← hcnt, heq]
          _ = U.optVal := hf
    change x.toLinearEq2.toUG.optVal ≤ x.bound ↔ U.optVal ≤ x.bound
    rw [hopt_eq]
  -- Case 2: `q ≥ 3`.
  have hq3 : 3 ≤ q := by omega
  have hq2b : (q == 2) = false := beq_false_of_ne hq2
  -- Trivial YES subcase: `x.n * (x.n - 1) ≤ 2 * x.bound`.
  by_cases htriv : x.n * (x.n - 1) ≤ 2 * x.bound
  · have hred : minDisAgree2ToUG q x = ⟨1, [[]], 0⟩ := by
      unfold minDisAgree2ToUG; simp [hq2b, htriv]
    rw [hred]
    constructor
    · intro _
      rw [mem_MinUniqueGamesFull_iff]
      have h0 : ((⟨1, [[]], 0⟩ : MinUniqueGamesFullInstance).toUniqueGames hq0).unsatCount
          (fun _ => (0 : Fin q)) = 0 := by
        rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges]
        have he : (⊤ : SimpleGraph (Fin 1)).edgeFinset = ∅ := by decide
        have hsub : ((⟨1, [[]], 0⟩ : MinUniqueGamesFullInstance).toUniqueGames hq0).unsatEdges
            (fun _ => (0 : Fin q)) ⊆ (⊤ : SimpleGraph (Fin 1)).edgeFinset := fun e h =>
          (UniqueGamesInstance.mem_unsatEdges _ _ _).mp h |>.1
        rw [he, Finset.subset_empty] at hsub
        rw [hsub, Finset.card_empty]
      exact (UniqueGamesInstance.optVal_le _ _).trans h0.le
    · intro _
      rw [mem_MinDisAgree2_iff]
      refine ⟨fun _ => false, ?_⟩
      have hle : x.disagree (fun _ => false) ≤ (⊤ : SimpleGraph (Fin x.n)).edgeFinset.card := by
        rw [MinDisAgree2Instance.disagree_eq_card]; exact Finset.card_filter_le _ _
      have h2m := UniqueGamesInstance.twice_card_edgeFinset_top (V := Fin x.n)
      simp only [Fintype.card_fin] at h2m
      omega
  -- Main subcase: `q ≥ 3`, `2 * x.bound < x.n * (x.n - 1)`.
  have hred : minDisAgree2ToUG q x = ugPadInst q x := by
    unfold minDisAgree2ToUG; simp [hq2b, htriv]
  rw [hred, mem_MinDisAgree2_iff, mem_MinUniqueGamesFull_iff]
  change (∃ c, x.disagree c ≤ x.bound) ↔
    ((ugPadInst q x).toUniqueGames hq0).optVal ≤ x.bound + x.n * ugPadHalf q x.n * (q - 2)
  constructor
  · rintro ⟨c, hc⟩
    let M := 2 * ugPadHalf q x.n
    let f : Fin (ugPadInst q x).n → Fin q := fun v =>
      if hv : v.val < x.n then
        if c ⟨v.val, hv⟩ then ⟨1, by omega⟩ else ⟨0, hq0⟩
      else
        ⟨(v.val - x.n) / M + 2, by
          have hvlt : v.val < x.n + (q - 2) * M := v.isLt
          have := div_lt_of_lt_mul_right (a := v.val - x.n) (b := M) (c := q - 2) (by omega)
          omega⟩
    have hfH : ∀ u : Fin (ugPadInst q x).n, u.val < x.n → (f u).val < 2 := by
      intro u hu; dsimp only [f]; rw [dite_eq_left hu]; split_ifs <;> simp
    have hfG : ∀ v : Fin (ugPadInst q x).n, x.n ≤ v.val → (f v).val = (v.val - x.n) / M + 2 := by
      intro v hv; dsimp only [f]; rw [dite_eq_right (by omega)]
    have hcost := ugPadInst_std_cost hq3 x f hfH hfG
    have hce : (fun u : Fin x.n =>
        decide ((f ⟨u.val, by dsimp only [ugPadInst]; omega⟩).val = 1)) = c := by
      ext u; dsimp only [f]; simp only [u.isLt, ↓reduceDIte]; cases c u <;> rfl
    rw [hce] at hcost
    exact (((ugPadInst q x).toUniqueGames hq0).optVal_le f).trans (by omega)
  · exact ugPadInst_opt_mpr hq3 x htriv

theorem polyTimeReducible_MinDisAgree2_MinUniqueGamesFull {q : ℕ} (hq : 2 ≤ q) :
    PolyTimeReducible encMinDisAgree2 encMinUniqueGamesFull
      MinDisAgree2 (MinUniqueGamesFull (by omega : 0 < q)) :=
  ⟨minDisAgree2ToUG q, computableInPolyTime_minDisAgree2ToUG q, minDisAgree2ToUG_mem_iff hq⟩

/-- **Theorem 5.1 (Part 2)** (`\label{thm:NP-hardness}`, `main.tex:941–944`):
complete-graph `\UGC` (`MinUniqueGamesFull`) is `NP`-hard for every alphabet size `q ≥ 2`. -/
theorem minUniqueGamesFull_npHard {q : ℕ} (hq : 2 ≤ q) :
    NPHard encMinUniqueGamesFull (MinUniqueGamesFull (by omega : 0 < q)) :=
  MinDisAgree2_npHard.trans (polyTimeReducible_MinDisAgree2_MinUniqueGamesFull hq)

end MinUniqueGamesFullHardness

end Papers.arxiv_2110_11851

