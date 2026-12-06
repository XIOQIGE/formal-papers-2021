module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Barsukov, Mamadou Moustapha Kanté,
   "Generalisations of Matrix Partitions : Complexity and Obstructions", arXiv:2107.13809,
   https://arxiv.org/abs/2107.13809, DOI: https://doi.org/10.1016/j.tcs.2024.114652. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13809.TreeSoundness

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Tactic.FinCases

/-!
# `NP`-Completeness of Matrix Partition on `01`-Trees (Theorem 7.1 and Remark 7.5)

This module completes Section 7 of Barsukov and Kanté (`arXiv:2107.13809`,
`mpartition_arxiv.tex:1140-1258`), establishing the polynomial-time many-one reduction from
`Cslib.Complexity.EUThreeSAT` to `MPTree`, Theorem 7.1 (`thm_3sat`: `NPComplete encMPTree MPTree`),
and Remark 7.5 (`hasPathwidthAtMost_three_threeSATTree`, `rem_3sat_bounded_pathwidth`: pathwidth
at most `3` and `NP`-completeness on `01`-trees of pathwidth at most `k` for all `k ≥ 3`).
-/

public section

namespace Papers.arxiv_2107_13809

open Function PaperLib PaperLib.Digraph Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### 4. Polynomial-Time Reduction from `EUThreeSAT` and Theorem 7.1 (`thm:3sat`) -/

/-- Fixed rejecting instance `(T_no, H_no) ∉ MPTree`: `2`-vertex directed edge vs. `1`-vertex
loopless `0`-graph. -/
private def rejectingMPTreePair :
    FinRelStruct FinSignature.dirGraphSig Poset01 ×
      FinRelStruct FinSignature.dirGraphSig PosetStar :=
  ({ numVerts := 2
     struct := { interp := fun _ t ↦ if (t 0).1 = 0 ∧ (t 1).1 = 1 then .one else .zero } },
   { numVerts := 1
     struct := { interp := fun _ _ ↦ .zero } })

private theorem rejectingMPTreePair_not_mem : rejectingMPTreePair ∉ MPTree := by
  rintro ⟨_, ⟨f⟩⟩
  let u0 : Fin (lift01ToStar rejectingMPTreePair.1).numVerts :=
    ⟨0, by dsimp [rejectingMPTreePair]; omega⟩
  let u1 : Fin (lift01ToStar rejectingMPTreePair.1).numVerts :=
    ⟨1, by dsimp [rejectingMPTreePair]; omega⟩
  have hrel := f.map_rel 0 ![u0, u1]
  change poset01EmbedStar (if (u0 : ℕ) = 0 ∧ (u1 : ℕ) = 1 then Poset01.one else .zero) ≤
    PosetStar.zero at hrel
  exact absurd hrel (by decide)

/-- Sort `3` `(varIdx, forbidBit)` pairs in ascending order of `varIdx` via a `3`-swap network. -/
private def sort3Lits (a b c : ℕ × Bool) : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool) :=
  let s1 := if b.1 < a.1 then (b, a) else (a, b)
  let s2 := if c.1 < s1.2.1 then (c, s1.2) else (s1.2, c)
  let s3 := if s2.1.1 < s1.1.1 then (s2.1, s1.1) else (s1.1, s2.1)
  (s3.1, s3.2, s2.2)

private theorem sort3Lits_spec (a b c : ℕ × Bool) (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) :
    (sort3Lits a b c).1.1 < (sort3Lits a b c).2.1.1 ∧
    (sort3Lits a b c).2.1.1 < (sort3Lits a b c).2.2.1 ∧
    ∀ s : ℕ × Bool,
      (s = (sort3Lits a b c).1 ∨ s = (sort3Lits a b c).2.1 ∨ s = (sort3Lits a b c).2.2) ↔
        (s = a ∨ s = b ∨ s = c) := by
  simp only [sort3Lits, apply_ite Prod.fst, apply_ite Prod.snd]
  split_ifs <;> exact ⟨by omega, by omega, fun s ↦ by tauto⟩

private abbrev RawCl : Type := (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)

private abbrev encRawCl : RawCl ↪ List Bool :=
  encPair (encPair encUnary encBool)
    (encPair (encPair encUnary encBool) (encPair encUnary encBool))

private theorem ptCongr {α β : Type*} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f eA eB) (h : ∀ x, g x = f x) :
    ComputableInPolyTime g eA eB :=
  hf.of_enc_eq fun x ↦ congrArg eB (h x)

private def swapLitPair (pq : (ℕ × Bool) × (ℕ × Bool)) : (ℕ × Bool) × (ℕ × Bool) :=
  if pq.2.1 < pq.1.1 then (pq.2, pq.1) else (pq.1, pq.2)

private theorem computableInPolyTime_swapLitPair :
    ComputableInPolyTime swapLitPair
      (encPair (encPair encUnary encBool) (encPair encUnary encBool))
      (encPair (encPair encUnary encBool) (encPair encUnary encBool)) := by
  have h := ComputableInPolyTime.id'
    (encIn := encPair (encPair encUnary encBool) (encPair encUnary encBool))
  refine ptCongr (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' h.snd'.fst' h.fst'.fst')
    (h.snd'.prod h.fst') (h.fst'.prod h.snd')) fun pq ↦ ?_
  dsimp only [Function.comp_def, swapLitPair]
  by_cases hlt : pq.2.1 < pq.1.1 <;> simp [hlt]

private theorem computableInPolyTime_sort3Lits :
    ComputableInPolyTime (fun t : RawCl ↦ sort3Lits t.1 t.2.1 t.2.2) encRawCl encRawCl := by
  have ht := ComputableInPolyTime.id' (encIn := encRawCl)
  have hstep1 : ComputableInPolyTime
      (fun t : RawCl ↦ let s := swapLitPair (t.1, t.2.1); (s.1, s.2, t.2.2))
      encRawCl encRawCl := by
    have hs := computableInPolyTime_swapLitPair.comp (ht.fst'.prod ht.snd'.fst')
    exact ptCongr (hs.fst'.prod (hs.snd'.prod ht.snd'.snd')) fun _ ↦ rfl
  have hstep2 : ComputableInPolyTime
      (fun t : RawCl ↦ let s := swapLitPair (t.2.1, t.2.2); (t.1, s.1, s.2))
      encRawCl encRawCl := by
    have hs := computableInPolyTime_swapLitPair.comp (ht.snd'.fst'.prod ht.snd'.snd')
    exact ptCongr (ht.fst'.prod (hs.fst'.prod hs.snd')) fun _ ↦ rfl
  exact ptCongr (hstep1.comp (hstep2.comp hstep1)) fun _ ↦ rfl

/-- Compile a well-formed `EUThreeSAT` formula `φ` into `List (Clause3 φ.distinctVars.length)`. -/
private def compileEUThreeSAT (φ : CNF ℕ) (hw : φ.IsExactThreeDistinct) :
    List (Clause3 φ.distinctVars.length) :=
  let vars := φ.distinctVars
  let n := vars.length
  φ.attach.map fun ⟨cl, hcl_mem⟩ ↦
    have hcl : Clause.IsExactThreeDistinct cl := hw cl hcl_mem
    have hlen : cl.length = 3 := hcl.1
    let l0 := cl[0]'(by omega)
    let l1 := cl[1]'(by omega)
    let l2 := cl[2]'(by omega)
    have hmem_vars : ∀ l ∈ cl, l.1 ∈ vars := fun l hl ↦
      CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨cl, hcl_mem, l.2, hl⟩)
    let p0 : ℕ × Bool := (vars.idxOf l0.1, !l0.2)
    let p1 : ℕ × Bool := (vars.idxOf l1.1, !l1.2)
    let p2 : ℕ × Bool := (vars.idxOf l2.1, !l2.2)
    have hlt0 : p0.1 < n := List.idxOf_lt_length_iff.mpr (hmem_vars l0 (List.getElem_mem _))
    have hlt1 : p1.1 < n := List.idxOf_lt_length_iff.mpr (hmem_vars l1 (List.getElem_mem _))
    have hlt2 : p2.1 < n := List.idxOf_lt_length_iff.mpr (hmem_vars l2 (List.getElem_mem _))
    have hnd : (cl.map Prod.fst).Nodup := hcl.2
    have hml : (cl.map Prod.fst).length = 3 := by simp [hlen]
    have hne01 : p0.1 ≠ p1.1 := fun he ↦ by
      have hv : l0.1 = l1.1 := by
        have g0 := List.getElem_idxOf hlt0; have g1 := List.getElem_idxOf hlt1
        exact g0.symm.trans ((by simp [he] : vars[p0.1] = vars[p1.1]).trans g1)
      have := (hnd.getElem_inj_iff (i := 0) (j := 1) (hi := by omega)
        (hj := by omega)).mp (by simp [l0, l1, hv])
      omega
    have hne12 : p1.1 ≠ p2.1 := fun he ↦ by
      have hv : l1.1 = l2.1 := by
        have g1 := List.getElem_idxOf hlt1; have g2 := List.getElem_idxOf hlt2
        exact g1.symm.trans ((by simp [he] : vars[p1.1] = vars[p2.1]).trans g2)
      have := (hnd.getElem_inj_iff (i := 1) (j := 2) (hi := by omega)
        (hj := by omega)).mp (by simp [l1, l2, hv])
      omega
    have hne02 : p0.1 ≠ p2.1 := fun he ↦ by
      have hv : l0.1 = l2.1 := by
        have g0 := List.getElem_idxOf hlt0; have g2 := List.getElem_idxOf hlt2
        exact g0.symm.trans ((by simp [he] : vars[p0.1] = vars[p2.1]).trans g2)
      have := (hnd.getElem_inj_iff (i := 0) (j := 2) (hi := by omega)
        (hj := by omega)).mp (by simp [l0, l2, hv])
      omega
    let s := sort3Lits p0 p1 p2
    have hsp := sort3Lits_spec p0 p1 p2 hne01 hne12 hne02
    have hs0 : s.1.1 < n := by
      rcases (hsp.2.2 s.1).mp (Or.inl rfl) with h | h | h <;> rw [h] <;> assumption
    have hs1 : s.2.1.1 < n := by
      rcases (hsp.2.2 s.2.1).mp (Or.inr (Or.inl rfl)) with h | h | h <;> rw [h] <;> assumption
    have hs2 : s.2.2.1 < n := by
      rcases (hsp.2.2 s.2.2).mp (Or.inr (Or.inr rfl)) with h | h | h <;> rw [h] <;> assumption
    { x0 := ⟨s.1.1, hs0⟩
      x1 := ⟨s.2.1.1, hs1⟩
      x2 := ⟨s.2.2.1, hs2⟩
      b0 := s.1.2
      b1 := s.2.1.2
      b2 := s.2.2.2
      h01 := hsp.1
      h12 := hsp.2.1 }

private def compileClause (φ : CNF ℕ) (hw : φ.IsExactThreeDistinct)
    (cl : Clause ℕ) (hcl_mem : cl ∈ φ) : Clause3 φ.distinctVars.length :=
  have hcl : Clause.IsExactThreeDistinct cl := hw cl hcl_mem
  have hlen : cl.length = 3 := hcl.1
  let vars := φ.distinctVars
  let n := vars.length
  let l0 := cl[0]'(by omega)
  let l1 := cl[1]'(by omega)
  let l2 := cl[2]'(by omega)
  have hmem_vars : ∀ l ∈ cl, l.1 ∈ vars := fun l hl ↦
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨cl, hcl_mem, l.2, hl⟩)
  let p0 : ℕ × Bool := (vars.idxOf l0.1, !l0.2)
  let p1 : ℕ × Bool := (vars.idxOf l1.1, !l1.2)
  let p2 : ℕ × Bool := (vars.idxOf l2.1, !l2.2)
  have hlt0 : p0.1 < n := List.idxOf_lt_length_iff.mpr (hmem_vars l0 (List.getElem_mem _))
  have hlt1 : p1.1 < n := List.idxOf_lt_length_iff.mpr (hmem_vars l1 (List.getElem_mem _))
  have hlt2 : p2.1 < n := List.idxOf_lt_length_iff.mpr (hmem_vars l2 (List.getElem_mem _))
  have hnd : (cl.map Prod.fst).Nodup := hcl.2
  have hml : (cl.map Prod.fst).length = 3 := by simp [hlen]
  have hne01 : p0.1 ≠ p1.1 := fun he ↦ by
    have hv : l0.1 = l1.1 := by
      have g0 := List.getElem_idxOf hlt0; have g1 := List.getElem_idxOf hlt1
      exact g0.symm.trans ((by simp [he] : vars[p0.1] = vars[p1.1]).trans g1)
    have := (hnd.getElem_inj_iff (i := 0) (j := 1) (hi := by omega)
      (hj := by omega)).mp (by simp [l0, l1, hv])
    omega
  have hne12 : p1.1 ≠ p2.1 := fun he ↦ by
    have hv : l1.1 = l2.1 := by
      have g1 := List.getElem_idxOf hlt1; have g2 := List.getElem_idxOf hlt2
      exact g1.symm.trans ((by simp [he] : vars[p1.1] = vars[p2.1]).trans g2)
    have := (hnd.getElem_inj_iff (i := 1) (j := 2) (hi := by omega)
      (hj := by omega)).mp (by simp [l1, l2, hv])
    omega
  have hne02 : p0.1 ≠ p2.1 := fun he ↦ by
    have hv : l0.1 = l2.1 := by
      have g0 := List.getElem_idxOf hlt0; have g2 := List.getElem_idxOf hlt2
      exact g0.symm.trans ((by simp [he] : vars[p0.1] = vars[p2.1]).trans g2)
    have := (hnd.getElem_inj_iff (i := 0) (j := 2) (hi := by omega)
      (hj := by omega)).mp (by simp [l0, l2, hv])
    omega
  let s := sort3Lits p0 p1 p2
  have hsp := sort3Lits_spec p0 p1 p2 hne01 hne12 hne02
  have hs0 : s.1.1 < n := by
    rcases (hsp.2.2 s.1).mp (Or.inl rfl) with h | h | h <;> rw [h] <;> assumption
  have hs1 : s.2.1.1 < n := by
    rcases (hsp.2.2 s.2.1).mp (Or.inr (Or.inl rfl)) with h | h | h <;> rw [h] <;> assumption
  have hs2 : s.2.2.1 < n := by
    rcases (hsp.2.2 s.2.2).mp (Or.inr (Or.inr rfl)) with h | h | h <;> rw [h] <;> assumption
  { x0 := ⟨s.1.1, hs0⟩
    x1 := ⟨s.2.1.1, hs1⟩
    x2 := ⟨s.2.2.1, hs2⟩
    b0 := s.1.2
    b1 := s.2.1.2
    b2 := s.2.2.2
    h01 := hsp.1
    h12 := hsp.2.1 }

private theorem compileEUThreeSAT_eq (φ : CNF ℕ) (hw : φ.IsExactThreeDistinct) :
    compileEUThreeSAT φ hw = φ.attach.map fun ⟨cl, hcl_mem⟩ ↦ compileClause φ hw cl hcl_mem :=
  rfl

private theorem compileEUThreeSAT_satisfiable_iff (φ : CNF ℕ) (hw : φ.IsExactThreeDistinct) :
    φ.Satisfiable ↔
      ∃ α : Fin φ.distinctVars.length → Bool, ∀ c ∈ compileEUThreeSAT φ hw, c.eval α = true := by
  let vars := φ.distinctVars
  have hnd_vars : vars.Nodup := φ.nodup_distinctVars
  have hcl_iff : ∀ (cl : Clause ℕ) (hcl_mem : cl ∈ φ) (σ : ℕ → Bool)
      (α : Fin vars.length → Bool),
      (∀ i : Fin vars.length, σ vars[i] = α i) →
      (cl.eval σ = true ↔ (compileClause φ hw cl hcl_mem).eval α = true) := by
    intro cl hcl_mem σ α hσα
    have hcl : Clause.IsExactThreeDistinct cl := hw cl hcl_mem
    have hlen : cl.length = 3 := hcl.1
    have hcl_eq : cl = [cl[0]'(by omega), cl[1]'(by omega), cl[2]'(by omega)] := by
      rcases cl with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | _⟩⟩⟩ <;> simp at hlen ⊢
    let p (k : ℕ) (hk : k < 3) : ℕ × Bool :=
      (vars.idxOf (cl[k]'(by omega)).1, !(cl[k]'(by omega)).2)
    have hp_lt (k : ℕ) (hk : k < 3) : (p k hk).1 < vars.length :=
      List.idxOf_lt_length_iff.mpr (CNF.mem_distinctVars.mpr
        (CNF.mem_vars.mpr ⟨cl, hcl_mem, (cl[k]'(by omega)).2, List.getElem_mem _⟩))
    have hlit (k : ℕ) (hk : k < 3) :
        Literal.eval σ (cl[k]'(by omega)) = true ↔ α ⟨(p k hk).1, hp_lt k hk⟩ ≠ (p k hk).2 := by
      have hg : vars[(p k hk).1]'(hp_lt k hk) = (cl[k]'(by omega)).1 :=
        List.getElem_idxOf (hp_lt k hk)
      have hαv : α ⟨(p k hk).1, hp_lt k hk⟩ = σ (cl[k]'(by omega)).1 :=
        (hσα ⟨(p k hk).1, hp_lt k hk⟩).symm.trans (congrArg σ hg)
      simp only [Literal.eval, beq_iff_eq, hαv, p]
      cases σ (cl[k]'(by omega)).1 <;> cases (cl[k]'(by omega)).2 <;> decide
    let p0 := p 0 (by decide)
    let p1 := p 1 (by decide)
    let p2 := p 2 (by decide)
    dsimp only [compileClause]
    let s := sort3Lits p0 p1 p2
    have hperm : ∀ z : ℕ × Bool, (z = s.1 ∨ z = s.2.1 ∨ z = s.2.2) ↔
        (z = p0 ∨ z = p1 ∨ z = p2) := by
      simp only [s, sort3Lits, apply_ite Prod.fst, apply_ite Prod.snd]
      split_ifs <;> intro z <;> tauto
    have hev_cl : cl.eval σ = true ↔
        ∃ z : ℕ × Bool, (z = p0 ∨ z = p1 ∨ z = p2) ∧
          ∃ hz : z.1 < vars.length, α ⟨z.1, hz⟩ ≠ z.2 := by
      conv_lhs => rw [hcl_eq]
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
        hlit 0 (by decide), hlit 1 (by decide), hlit 2 (by decide)]
      constructor
      · rintro (h0 | h1 | h2)
        · exact ⟨p0, Or.inl rfl, hp_lt 0 (by decide), h0⟩
        · exact ⟨p1, Or.inr (Or.inl rfl), hp_lt 1 (by decide), h1⟩
        · exact ⟨p2, Or.inr (Or.inr rfl), hp_lt 2 (by decide), h2⟩
      · rintro ⟨_, (rfl | rfl | rfl), _, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    have hp0_lt : p0.1 < vars.length := hp_lt 0 (by decide)
    have hp1_lt : p1.1 < vars.length := hp_lt 1 (by decide)
    have hp2_lt : p2.1 < vars.length := hp_lt 2 (by decide)
    have hs0 : s.1.1 < vars.length := by
      rcases (hperm s.1).mp (Or.inl rfl) with h | h | h <;> rw [h] <;> assumption
    have hs1 : s.2.1.1 < vars.length := by
      rcases (hperm s.2.1).mp (Or.inr (Or.inl rfl)) with h | h | h <;> rw [h] <;> assumption
    have hs2 : s.2.2.1 < vars.length := by
      rcases (hperm s.2.2).mp (Or.inr (Or.inr rfl)) with h | h | h <;> rw [h] <;> assumption
    rw [hev_cl]
    simp only [Clause3.eval_eq, Clause3.forbid_eq, decide_eq_true_eq, ne_eq, Prod.mk.injEq,
      not_and_or, ← hperm]
    constructor
    · rintro ⟨_, (rfl | rfl | rfl), _, hne⟩
      · exact Or.inl hne
      · exact Or.inr (Or.inl hne)
      · exact Or.inr (Or.inr hne)
    · rintro (h0 | h1 | h2)
      · exact ⟨s.1, Or.inl rfl, hs0, h0⟩
      · exact ⟨s.2.1, Or.inr (Or.inl rfl), hs1, h1⟩
      · exact ⟨s.2.2, Or.inr (Or.inr rfl), hs2, h2⟩
  rw [compileEUThreeSAT_eq]
  constructor
  · rintro ⟨σ, hσ⟩
    let α (i : Fin vars.length) : Bool := σ vars[i]
    refine ⟨α, ?_⟩
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists, forall_exists_index]
    rintro _ cl hcl_mem rfl
    have hcl_sat : cl.eval σ = true := by
      simp only [CNF.eval, List.all_eq_true] at hσ
      exact hσ cl hcl_mem
    exact (hcl_iff cl hcl_mem σ α fun _ ↦ rfl).mp hcl_sat
  · rintro ⟨α, hα⟩
    let σ (v : ℕ) : Bool :=
      if h : vars.idxOf v < vars.length then α ⟨vars.idxOf v, h⟩ else false
    have hσα : ∀ i : Fin vars.length, σ vars[i] = α i := fun i ↦ by
      have hidx : vars.idxOf vars[i] = i.1 := hnd_vars.idxOf_getElem i.1 i.2
      dsimp only [σ]; simp only [hidx, i.2, ↓reduceDIte]
      exact congrArg α (Fin.ext rfl)
    refine ⟨σ, ?_⟩
    simp only [CNF.eval, List.all_eq_true]
    intro cl hcl_mem
    exact (hcl_iff cl hcl_mem σ α hσα).mpr
      (hα _ (List.mem_map.mpr ⟨⟨cl, hcl_mem⟩, List.mem_attach _ _, rfl⟩))

/-- Full polynomial-time many-one reduction `φ ↦ (T, H)` from `EUThreeSAT` to `MPTree`
(`mpartition_arxiv.tex:1144-1253`). -/
def euThreeSATToMPTree (φ : CNF ℕ) :
    FinRelStruct FinSignature.dirGraphSig Poset01 ×
      FinRelStruct FinSignature.dirGraphSig PosetStar :=
  if h : EUThreeSAT.syntaxCheck φ = true then
    let cls := compileEUThreeSAT φ ((EUThreeSAT.syntaxCheck_iff φ).mp h)
    (threeSATTree φ.distinctVars.length cls, threeSATTarget φ.distinctVars.length cls)
  else rejectingMPTreePair

private theorem computableInPolyTime_euThreeSATToMPTree :
    ComputableInPolyTime euThreeSATToMPTree encCNF encMPTree := by
  let negCodeRaw (cl : RawCl) : ℕ :=
    (if cl.1.2 then 4 else 0) + (if cl.2.1.2 then 2 else 0) + (if cl.2.2.2 then 1 else 0)
  let varAtRaw (cl : RawCl) (s : ℕ) : ℕ :=
    if s == 0 then cl.1.1 else if s == 1 then cl.2.1.1 else cl.2.2.1
  let forbidRaw (cl : RawCl) : Bool × Bool × Bool := (cl.1.2, cl.2.1.2, cl.2.2.2)
  let dfltCl : RawCl := ((0, false), (0, false), (0, false))
  let varsOf (φ : CNF ℕ) : List ℕ := φ.distinctVars
  let rawClsOf (φ : CNF ℕ) : List RawCl :=
    let vars := varsOf φ
    φ.map fun c ↦
      let l0 := c.getD 0 (0, false)
      let l1 := c.getD 1 (0, false)
      let l2 := c.getD 2 (0, false)
      sort3Lits (vars.idxOf l0.1, !l0.2) (vars.idxOf l1.1, !l1.2) (vars.idxOf l2.1, !l2.2)
  let treeParRaw (n : ℕ) (cls : List RawCl) (u : ℕ) : ℕ × Bool :=
    let blk := treeBlockSize n
    let c := (u - 1) / blk
    let loc := (u - 1) % blk
    let negR := if c < cls.length then negCodeRaw (cls.getD c dfltCl) + 2 else 2
    if loc == 0 then (0, true)
    else if loc < 12 then (u - 1, !(loc == negR))
    else if loc == 12 then (u - 1, true)
    else
      let rem := loc - 13
      let s := rem / (n + 4)
      let p := rem % (n + 4)
      let varR := if c < cls.length && s < 3 then varAtRaw (cls.getD c dfltCl) s + 2 else 2
      if p == 0 then (1 + c * blk + 12, true)
      else (u - 1, !(p == varR))
  let targetParRaw (n : ℕ) (cls : List RawCl) (u : ℕ) : ℕ × Bool :=
    let blk := targetBlockSize n
    let sub := targetSubBlock n
    let c := (u - 1) / blk
    let loc := (u - 1) % blk
    let negR := if c < cls.length then negCodeRaw (cls.getD c dfltCl) + 2 else 2
    if loc == 0 then (0, true)
    else if loc < 12 then (u - 1, !(loc == negR))
    else
      let a := (loc - 12) / sub
      let rem := (loc - 12) % sub
      if rem == 0 then (1 + c * blk + 11, true)
      else
        let s := (rem - 1) / (n + 4)
        let p := (rem - 1) % (n + 4)
        let varR := if c < cls.length && s < 3 then varAtRaw (cls.getD c dfltCl) s + 2 else 2
        if p == 0 then (1 + c * blk + 12 + a * sub, true)
        else (u - 1, !(p == varR))
  let tripleBit (tr : Bool × Bool × Bool) (s : ℕ) : Bool :=
    if s == 0 then tr.1 else if s == 1 then tr.2.1 else tr.2.2
  let leafRaw (n : ℕ) (cls : List RawCl) (u : ℕ) : Bool × (ℕ × Bool) :=
    if u == 0 then (false, (0, false))
    else
      let blk := targetBlockSize n
      let sub := targetSubBlock n
      let c := (u - 1) / blk
      let loc := (u - 1) % blk
      if c < cls.length then
        if loc < 12 then (false, (0, false))
        else
          let a := (loc - 12) / sub
          let rem := (loc - 12) % sub
          if a < 7 then
            if rem == 0 then (false, (0, false))
            else
              let s := (rem - 1) / (n + 4)
              let p := (rem - 1) % (n + 4)
              if s < 3 then
                if p == n + 3 then
                  let cl := cls.getD c dfltCl
                  let tr := (validTriples (forbidRaw cl)).getD a (false, false, false)
                  (true, (varAtRaw cl s, tripleBit tr s))
                else (false, (0, false))
              else (false, (0, false))
          else (false, (0, false))
      else (false, (0, false))
  let evalTree : Fin FinSignature.dirGraphSig.numRels → CNF ℕ → List ℕ → Poset01 :=
    fun _ φ xs ↦
      let n := (varsOf φ).length
      let cls := rawClsOf φ
      let x := xs.getD 0 0
      let y := xs.getD 1 0
      let py := treeParRaw n cls y
      let px := treeParRaw n cls x
      if (0 < y && x == py.1 && py.2) || (0 < x && y == px.1 && !px.2) then .one else .zero
  let evalTarget : Fin FinSignature.dirGraphSig.numRels → CNF ℕ → List ℕ → PosetStar :=
    fun _ φ xs ↦
      let n := (varsOf φ).length
      let cls := rawClsOf φ
      let x := xs.getD 0 0
      let y := xs.getD 1 0
      let py := targetParRaw n cls y
      let px := targetParRaw n cls x
      let isT := (0 < y && x == py.1 && py.2) || (0 < x && y == px.1 && !px.2)
      let lx := leafRaw n cls x
      let ly := leafRaw n cls y
      let isC := lx.1 && ly.1 && lx.2.2 && !ly.2.2 && (lx.2.1 == ly.2.1)
      if isT || isC then .one else .zero
  let buildTreeRaw : CNF ℕ → ℕ × List (List Poset01) :=
    rawBuildStruct FinSignature.dirGraphSig
      (fun φ ↦ 1 + (rawClsOf φ).length * treeBlockSize (varsOf φ).length) evalTree
  let buildTargetRaw : CNF ℕ → ℕ × List (List PosetStar) :=
    rawBuildStruct FinSignature.dirGraphSig
      (fun φ ↦ 1 + (rawClsOf φ).length * targetBlockSize (varsOf φ).length) evalTarget
  have hφ := ComputableInPolyTime.id' (encIn := encCNF)
  have hvars : ComputableInPolyTime varsOf encCNF (encList encNat) :=
    SAT.computableInPolyTime_distinctVars
  have hn_pt : ComputableInPolyTime (fun φ : CNF ℕ ↦ (varsOf φ).length) encCNF encUnary :=
    (ComputableInPolyTime.length_list _).comp hvars
  have hcls : ComputableInPolyTime rawClsOf encCNF (encList encRawCl) := by
    refine ComputableInPolyTime.mapWithInput hφ ?_
    have hp := ComputableInPolyTime.id'
      (encIn := encPair encCNF (encList (encPair encNat encBool)))
    have mkLit (k : ℕ) : ComputableInPolyTime
        (fun p : CNF ℕ × Clause ℕ ↦
          let l := p.2.getD k (0, false)
          ((varsOf p.1).idxOf l.1, !l.2))
        (encPair encCNF (encList (encPair encNat encBool))) (encPair encUnary encBool) := by
      have hl := ComputableInPolyTime.listGetDWithInput hp.snd' (ComputableInPolyTime.const k)
        (0, false)
      exact ((ComputableInPolyTime.idxOf encNat).comp ((hvars.comp hp.fst').prod hl.fst')).prod
        (ComputableInPolyTime.bool_not.comp hl.snd')
    exact ptCongr (computableInPolyTime_sort3Lits.comp
      ((mkLit 0).prod ((mkLit 1).prod (mkLit 2)))) fun _ ↦ rfl
  have hm_pt : ComputableInPolyTime (fun φ : CNF ℕ ↦ (rawClsOf φ).length) encCNF encUnary :=
    (ComputableInPolyTime.length_list _).comp hcls
  have hnegCode_pt : ComputableInPolyTime negCodeRaw encRawCl encUnary := by
    have hc := ComputableInPolyTime.id' (encIn := encRawCl)
    have b4 := ComputableInPolyTime.ite hc.fst'.snd'
      (ComputableInPolyTime.const (encOut := encUnary) 4)
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have b2 := ComputableInPolyTime.ite hc.snd'.fst'.snd'
      (ComputableInPolyTime.const (encOut := encUnary) 2)
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have b1 := ComputableInPolyTime.ite hc.snd'.snd'.snd'
      (ComputableInPolyTime.const (encOut := encUnary) 1)
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    exact ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp (b4.prod b2)).prod b1)
  have hvarAt_pt : ComputableInPolyTime (fun q : RawCl × ℕ ↦ varAtRaw q.1 q.2)
      (encPair encRawCl encUnary) encUnary := by
    have hq := ComputableInPolyTime.id' (encIn := encPair encRawCl encUnary)
    exact ComputableInPolyTime.ite
      (ComputableInPolyTime.unary_beq hq.snd' (ComputableInPolyTime.const 0)) hq.fst'.fst'.fst'
      (ComputableInPolyTime.ite
        (ComputableInPolyTime.unary_beq hq.snd' (ComputableInPolyTime.const 1))
        hq.fst'.snd'.fst'.fst' hq.fst'.snd'.snd'.fst')
  have hblkT_pt : ComputableInPolyTime (fun n : ℕ ↦ treeBlockSize n) encUnary encUnary := by
    simp only [treeBlockSize_eq]; fun_prop
  have hsubH_pt : ComputableInPolyTime (fun n : ℕ ↦ targetSubBlock n) encUnary encUnary := by
    simp only [targetSubBlock_eq]; fun_prop
  have hblkH_pt : ComputableInPolyTime (fun n : ℕ ↦ targetBlockSize n) encUnary encUnary := by
    simp only [targetBlockSize_eq, targetSubBlock_eq]; fun_prop
  have hsub1 : ComputableInPolyTime (fun u : ℕ ↦ u - 1) encUnary encUnary := by fun_prop
  have htreePar_pt : ∀ {γ : Type} {eG : γ ↪ List Bool} {fφ : γ → CNF ℕ} {fu : γ → ℕ},
      ComputableInPolyTime fφ eG encCNF →
      ComputableInPolyTime fu eG encUnary →
      ComputableInPolyTime (fun z ↦ treeParRaw (varsOf (fφ z)).length (rawClsOf (fφ z)) (fu z))
        eG (encPair encUnary encBool) := by
    intro γ eG fφ fu hfφ hfu
    have hn := hn_pt.comp hfφ
    have hcl := hcls.comp hfφ
    have hm := hm_pt.comp hfφ
    have hblk := hblkT_pt.comp hn
    have hum1 := hsub1.comp hfu
    have hc := computableInPolyTime_unary_div.comp (hum1.prod hblk)
    have hloc := computableInPolyTime_unary_mod.comp (hum1.prod hblk)
    have hcl_c := ComputableInPolyTime.listGetDWithInput hcl hc dfltCl
    have hnegR := ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hc hm)
      (ComputableInPolyTime.unary_add.comp ((hnegCode_pt.comp hcl_c).prod
        (ComputableInPolyTime.const 2)))
      (ComputableInPolyTime.const 2)
    have hrem : ComputableInPolyTime (fun z ↦ (fu z - 1) % treeBlockSize (varsOf (fφ z)).length -
      13)
        eG encUnary := (show ComputableInPolyTime (fun a : ℕ ↦ a - 13) encUnary encUnary by
          fun_prop).comp hloc
    have hn4 := ComputableInPolyTime.unary_add.comp (hn.prod (ComputableInPolyTime.const 4))
    have hs := computableInPolyTime_unary_div.comp (hrem.prod hn4)
    have hp := computableInPolyTime_unary_mod.comp (hrem.prod hn4)
    have hvarR := ComputableInPolyTime.ite
      (ptAnd (ComputableInPolyTime.unary_lt' hc hm)
        (ComputableInPolyTime.unary_lt' hs (ComputableInPolyTime.const 3)))
      (ComputableInPolyTime.unary_add.comp
        ((hvarAt_pt.comp (hcl_c.prod hs)).prod (ComputableInPolyTime.const 2)))
      (ComputableInPolyTime.const 2)
    have hjunc := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.const 1).prod
            (ComputableInPolyTime.unary_mul.comp (hc.prod hblk)))).prod
        (ComputableInPolyTime.const 12))
    refine ptCongr (ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hloc
        (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const (0, true))
      (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hloc
          (ComputableInPolyTime.const 12))
        (hum1.prod (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_beq hloc hnegR)))
        (ComputableInPolyTime.ite
          (ComputableInPolyTime.unary_beq hloc (ComputableInPolyTime.const 12))
          (hum1.prod (ComputableInPolyTime.const true))
          (ComputableInPolyTime.ite
            (ComputableInPolyTime.unary_beq hp (ComputableInPolyTime.const 0))
            (hjunc.prod (ComputableInPolyTime.const true))
            (hum1.prod (ComputableInPolyTime.bool_not.comp
              (ComputableInPolyTime.unary_beq hp hvarR))))))) fun z ↦ by
      dsimp only [treeParRaw, Function.comp_def]
      simp only [decide_eq_true_eq]
  have htargetPar_pt : ∀ {γ : Type} {eG : γ ↪ List Bool} {fφ : γ → CNF ℕ} {fu : γ → ℕ},
      ComputableInPolyTime fφ eG encCNF →
      ComputableInPolyTime fu eG encUnary →
      ComputableInPolyTime (fun z ↦ targetParRaw (varsOf (fφ z)).length (rawClsOf (fφ z)) (fu z))
        eG (encPair encUnary encBool) := by
    intro γ eG fφ fu hfφ hfu
    have hn := hn_pt.comp hfφ
    have hcl := hcls.comp hfφ
    have hm := hm_pt.comp hfφ
    have hblk := hblkH_pt.comp hn
    have hsub := hsubH_pt.comp hn
    have hum1 := hsub1.comp hfu
    have hc := computableInPolyTime_unary_div.comp (hum1.prod hblk)
    have hloc := computableInPolyTime_unary_mod.comp (hum1.prod hblk)
    have hcl_c := ComputableInPolyTime.listGetDWithInput hcl hc dfltCl
    have hnegR := ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hc hm)
      (ComputableInPolyTime.unary_add.comp ((hnegCode_pt.comp hcl_c).prod
        (ComputableInPolyTime.const 2)))
      (ComputableInPolyTime.const 2)
    have hl12 := (show ComputableInPolyTime (fun x : ℕ ↦ x - 12) encUnary encUnary by
      fun_prop).comp hloc
    have ha := computableInPolyTime_unary_div.comp (hl12.prod hsub)
    have hrem := computableInPolyTime_unary_mod.comp (hl12.prod hsub)
    have hrm1 := hsub1.comp hrem
    have hn4 := ComputableInPolyTime.unary_add.comp (hn.prod (ComputableInPolyTime.const 4))
    have hs := computableInPolyTime_unary_div.comp (hrm1.prod hn4)
    have hp := computableInPolyTime_unary_mod.comp (hrm1.prod hn4)
    have hvarR := ComputableInPolyTime.ite
      (ptAnd (ComputableInPolyTime.unary_lt' hc hm)
        (ComputableInPolyTime.unary_lt' hs (ComputableInPolyTime.const 3)))
      (ComputableInPolyTime.unary_add.comp
        ((hvarAt_pt.comp (hcl_c.prod hs)).prod (ComputableInPolyTime.const 2)))
      (ComputableInPolyTime.const 2)
    have hbase := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.const 1).prod (ComputableInPolyTime.unary_mul.comp (hc.prod hblk)))
    have h11 := ComputableInPolyTime.unary_add.comp (hbase.prod (ComputableInPolyTime.const 11))
    have hjunc := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp (hbase.prod (ComputableInPolyTime.const 12))).prod
        (ComputableInPolyTime.unary_mul.comp (ha.prod hsub)))
    refine ptCongr (ComputableInPolyTime.ite
      (ComputableInPolyTime.unary_beq hloc (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const (0, true))
      (ComputableInPolyTime.ite
        (ComputableInPolyTime.unary_lt' hloc (ComputableInPolyTime.const 12))
        (hum1.prod (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_beq hloc hnegR)))
        (ComputableInPolyTime.ite
          (ComputableInPolyTime.unary_beq hrem (ComputableInPolyTime.const 0))
          (h11.prod (ComputableInPolyTime.const true))
          (ComputableInPolyTime.ite
            (ComputableInPolyTime.unary_beq hp (ComputableInPolyTime.const 0))
            (hjunc.prod (ComputableInPolyTime.const true))
            (hum1.prod (ComputableInPolyTime.bool_not.comp
              (ComputableInPolyTime.unary_beq hp hvarR))))))) fun z ↦ by
      dsimp only [targetParRaw, Function.comp_def]
      simp only [decide_eq_true_eq]
  have hleaf_pt : ∀ {γ : Type} {eG : γ ↪ List Bool} {fφ : γ → CNF ℕ} {fu : γ → ℕ},
      ComputableInPolyTime fφ eG encCNF →
      ComputableInPolyTime fu eG encUnary →
      ComputableInPolyTime (fun z ↦ leafRaw (varsOf (fφ z)).length (rawClsOf (fφ z)) (fu z))
        eG (encPair encBool (encPair encUnary encBool)) := by
    intro γ eG fφ fu hfφ hfu
    have hn := hn_pt.comp hfφ
    have hcl := hcls.comp hfφ
    have hm := hm_pt.comp hfφ
    have hblk := hblkH_pt.comp hn
    have hsub := hsubH_pt.comp hn
    have hum1 := hsub1.comp hfu
    have hc := computableInPolyTime_unary_div.comp (hum1.prod hblk)
    have hloc := computableInPolyTime_unary_mod.comp (hum1.prod hblk)
    have hcl_c := ComputableInPolyTime.listGetDWithInput hcl hc dfltCl
    have hl12 := (show ComputableInPolyTime (fun x : ℕ ↦ x - 12) encUnary encUnary by
      fun_prop).comp hloc
    have ha := computableInPolyTime_unary_div.comp (hl12.prod hsub)
    have hrem := computableInPolyTime_unary_mod.comp (hl12.prod hsub)
    have hrm1 := hsub1.comp hrem
    have hn4 := ComputableInPolyTime.unary_add.comp (hn.prod (ComputableInPolyTime.const 4))
    have hn3 := ComputableInPolyTime.unary_add.comp (hn.prod (ComputableInPolyTime.const 3))
    have hs := computableInPolyTime_unary_div.comp (hrm1.prod hn4)
    have hp := computableInPolyTime_unary_mod.comp (hrm1.prod hn4)
    let encB3 : (Bool × Bool × Bool) ↪ List Bool := encPair encBool (encPair encBool encBool)
    have hfb : ComputableInPolyTime (fun z ↦ forbidRaw ((rawClsOf (fφ z)).getD
        ((fu z - 1) / targetBlockSize (varsOf (fφ z)).length) dfltCl)) eG encB3 :=
      hcl_c.fst'.snd'.prod (hcl_c.snd'.fst'.snd'.prod hcl_c.snd'.snd'.snd')
    -- Finite lookup of `tripleBit ((validTriples fb).getD a _) s` via `of_finite` on `B3 × Fin 7 ×
    -- Fin 3`!
    have hlbl : ComputableInPolyTime
        (fun z ↦
          let cl := (rawClsOf (fφ z)).getD
            ((fu z - 1) / targetBlockSize (varsOf (fφ z)).length) dfltCl
          let loc := (fu z - 1) % targetBlockSize (varsOf (fφ z)).length
          let sub := targetSubBlock (varsOf (fφ z)).length
          let a := (loc - 12) / sub
          let s := ((loc - 12) % sub - 1) / ((varsOf (fφ z)).length + 4)
          tripleBit ((validTriples (forbidRaw cl)).getD a (false, false, false)) s)
        eG encBool := by
      have hvlist : ComputableInPolyTime (validTriples : Bool × Bool × Bool → _)
          encB3 (encList encB3) := ComputableInPolyTime.of_finite _
      have htr := ComputableInPolyTime.listGetDWithInput (hvlist.comp hfb) ha (false, false, false)
      exact ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hs
          (ComputableInPolyTime.const 0))
        htr.fst'
        (ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hs (ComputableInPolyTime.const 1))
          htr.snd'.fst' htr.snd'.snd')
    have hnone : ComputableInPolyTime (fun _ : γ ↦ (false, (0, false)))
        eG (encPair encBool (encPair encUnary encBool)) :=
      ComputableInPolyTime.const (false, (0, false))
    have hsome := (ComputableInPolyTime.const (encIn := eG) (encOut := encBool) true).prod
      ((hvarAt_pt.comp (hcl_c.prod hs)).prod hlbl)
    refine ptCongr (ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hfu
        (ComputableInPolyTime.const 0))
      hnone
      (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hc hm)
        (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hloc
            (ComputableInPolyTime.const 12))
          hnone
          (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' ha
              (ComputableInPolyTime.const 7))
            (ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hrem
                (ComputableInPolyTime.const 0))
              hnone
              (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hs
                  (ComputableInPolyTime.const 3))
                (ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hp hn3) hsome hnone)
                hnone))
            hnone))
        hnone)) fun z ↦ by
      dsimp only [leafRaw, Function.comp_def]
      simp only [decide_eq_true_eq]
  have hbuildTree : ComputableInPolyTime buildTreeRaw encCNF (encRaw encPoset01) := by
    have hnT := ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.const 1).prod
      (ComputableInPolyTime.unary_mul.comp (hm_pt.prod (hblkT_pt.comp hn_pt))))
    refine computableInPolyTime_rawBuildStruct FinSignature.dirGraphSig hnT fun _ ↦ ?_
    have hp := ComputableInPolyTime.id' (encIn := encPair encCNF (encList encUnary))
    have hx := ComputableInPolyTime.listGetDWithInput hp.snd' (ComputableInPolyTime.const 0) 0
    have hy := ComputableInPolyTime.listGetDWithInput hp.snd' (ComputableInPolyTime.const 1) 0
    have hpy := htreePar_pt hp.fst' hy
    have hpx := htreePar_pt hp.fst' hx
    have hc1 := ptAnd
      (ptAnd (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hy)
        (ComputableInPolyTime.unary_beq hx hpy.fst')) hpy.snd'
    have hc2 := ptAnd
      (ptAnd (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hx)
        (ComputableInPolyTime.unary_beq hy hpx.fst'))
      (ComputableInPolyTime.bool_not.comp hpx.snd')
    exact ptCongr (ComputableInPolyTime.ite (ptOr hc1 hc2)
      (ComputableInPolyTime.const Poset01.one) (ComputableInPolyTime.const Poset01.zero))
      fun _ ↦ rfl
  have hbuildTarget : ComputableInPolyTime buildTargetRaw encCNF (encRaw encPosetStar) := by
    have hnH := ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.const 1).prod
      (ComputableInPolyTime.unary_mul.comp (hm_pt.prod (hblkH_pt.comp hn_pt))))
    refine computableInPolyTime_rawBuildStruct FinSignature.dirGraphSig hnH fun _ ↦ ?_
    have hp := ComputableInPolyTime.id' (encIn := encPair encCNF (encList encUnary))
    have hx := ComputableInPolyTime.listGetDWithInput hp.snd' (ComputableInPolyTime.const 0) 0
    have hy := ComputableInPolyTime.listGetDWithInput hp.snd' (ComputableInPolyTime.const 1) 0
    have hpy := htargetPar_pt hp.fst' hy
    have hpx := htargetPar_pt hp.fst' hx
    have hlx := hleaf_pt hp.fst' hx
    have hly := hleaf_pt hp.fst' hy
    have ht1 := ptAnd
      (ptAnd (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hy)
        (ComputableInPolyTime.unary_beq hx hpy.fst')) hpy.snd'
    have ht2 := ptAnd
      (ptAnd (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hx)
        (ComputableInPolyTime.unary_beq hy hpx.fst'))
      (ComputableInPolyTime.bool_not.comp hpx.snd')
    have hcC := ptAnd
      (ptAnd
        (ptAnd (ptAnd hlx.fst' hly.fst') hlx.snd'.snd')
        (ComputableInPolyTime.bool_not.comp hly.snd'.snd'))
      (ComputableInPolyTime.unary_beq hlx.snd'.fst' hly.snd'.fst')
    exact ptCongr (ComputableInPolyTime.ite (ptOr (ptOr ht1 ht2) hcC)
      (ComputableInPolyTime.const PosetStar.one) (ComputableInPolyTime.const PosetStar.zero))
      fun _ ↦ rfl
  have hfull_raw : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        if EUThreeSAT.syntaxCheck φ then (buildTreeRaw φ, buildTargetRaw φ)
        else (toRaw rejectingMPTreePair.1, toRaw rejectingMPTreePair.2))
      encCNF (encPair (encRaw encPoset01) (encRaw encPosetStar)) :=
    ComputableInPolyTime.ite EUThreeSAT.computableInPolyTime_syntaxCheck
      (hbuildTree.prod hbuildTarget)
      (ComputableInPolyTime.const (toRaw rejectingMPTreePair.1, toRaw rejectingMPTreePair.2))
  refine hfull_raw.of_enc_eq fun φ ↦ ?_
  simp only [encMPTree_eq, encPair_apply, encFinRelStruct_apply]; dsimp [euThreeSATToMPTree]
  by_cases hsyn : EUThreeSAT.syntaxCheck φ = true
  · simp only [hsyn, ↓reduceDIte, ↓reduceIte]
    have hw := (EUThreeSAT.syntaxCheck_iff φ).mp hsyn
    let n0 := φ.distinctVars.length
    let cls0 := compileEUThreeSAT φ hw
    have hvars_eq : (varsOf φ).length = n0 := rfl
    have hcls_eq : rawClsOf φ = cls0.map fun cl ↦
        ((cl.x0.1, cl.b0), (cl.x1.1, cl.b1), (cl.x2.1, cl.b2)) := by
      refine List.ext_getElem (by simp [rawClsOf, cls0, compileEUThreeSAT]) fun i h1 h2 ↦ ?_
      have hi : i < φ.length := by simpa [rawClsOf] using h1
      have hlen : φ[i].length = 3 := (hw φ[i] (List.getElem_mem hi)).1
      have hg0 : φ[i].getD 0 (0, false) = φ[i][0]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, hlen]
      have hg1 : φ[i].getD 1 (0, false) = φ[i][1]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, hlen]
      have hg2 : φ[i].getD 2 (0, false) = φ[i][2]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, hlen]
      have hlhs : (rawClsOf φ)[i]'h1 =
          sort3Lits (φ.distinctVars.idxOf (φ[i][0]'(by omega)).1, !(φ[i][0]'(by omega)).2)
            (φ.distinctVars.idxOf (φ[i][1]'(by omega)).1, !(φ[i][1]'(by omega)).2)
            (φ.distinctVars.idxOf (φ[i][2]'(by omega)).1, !(φ[i][2]'(by omega)).2) := by
        simp only [rawClsOf, varsOf, List.getElem_map]
        rw [hg0, hg1, hg2]
      have hrhs : (cls0.map fun cl ↦
          ((cl.x0.1, cl.b0), (cl.x1.1, cl.b1), (cl.x2.1, cl.b2)))[i]'h2 =
          sort3Lits (φ.distinctVars.idxOf (φ[i][0]'(by omega)).1, !(φ[i][0]'(by omega)).2)
            (φ.distinctVars.idxOf (φ[i][1]'(by omega)).1, !(φ[i][1]'(by omega)).2)
            (φ.distinctVars.idxOf (φ[i][2]'(by omega)).1, !(φ[i][2]'(by omega)).2) := by
        simp only [cls0, compileEUThreeSAT, List.getElem_map, List.getElem_attach]
      exact hlhs.trans hrhs.symm
    have hvarAt_eq : ∀ (c : Fin cls0.length) (s : Fin 3),
        varAtRaw ((rawClsOf φ).getD c.1 dfltCl) s.1 = (cls0[c].varAt s).1 := by
      intro c s
      rw [hcls_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem c.2, Option.map_some, Option.getD_some]
      fin_cases s <;> rfl
    have hneg_eq : ∀ c : Fin cls0.length,
        negCodeRaw ((rawClsOf φ).getD c.1 dfltCl) = cls0[c].negCode.1 := by
      intro c
      rw [hcls_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem c.2, Option.map_some, Option.getD_some]
      rfl
    have hfb_eq : ∀ c : Fin cls0.length,
        forbidRaw ((rawClsOf φ).getD c.1 dfltCl) = cls0[c].forbid := by
      intro c
      rw [hcls_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem c.2, Option.map_some, Option.getD_some]
      rfl
    have hne_bool : ∀ a b : ℕ, (!(a == b)) = decide (a ≠ b) := fun a b ↦
      Bool.eq_iff_iff.mpr (by simp)
    have htPar_eq : ∀ u : ℕ, treeParRaw n0 (rawClsOf φ) u = treeParentDir n0 cls0 u := by
      intro u
      have hlen : (rawClsOf φ).length = cls0.length := by simp [hcls_eq]
      simp only [treeParRaw, treeParentDir_eq]
      simp only [hlen]
      have hnr : (if (u - 1) / treeBlockSize n0 < cls0.length then
          negCodeRaw ((rawClsOf φ).getD ((u - 1) / treeBlockSize n0) dfltCl) + 2 else 2) =
        (if hc : (u - 1) / treeBlockSize n0 < cls0.length then
          cls0[(u - 1) / treeBlockSize n0].negCode.1 + 2 else 2) := by
        split_ifs with hc
        · exact congrArg (· + 2) (hneg_eq ⟨_, hc⟩)
        · rfl
      have hvr : (if (decide ((u - 1) / treeBlockSize n0 < cls0.length) &&
            decide (((u - 1) % treeBlockSize n0 - 13) / (n0 + 4) < 3)) = true then
          varAtRaw ((rawClsOf φ).getD ((u - 1) / treeBlockSize n0) dfltCl)
            (((u - 1) % treeBlockSize n0 - 13) / (n0 + 4)) + 2 else 2) =
        (if h : (u - 1) / treeBlockSize n0 < cls0.length ∧
            ((u - 1) % treeBlockSize n0 - 13) / (n0 + 4) < 3 then
          ((cls0[(u - 1) / treeBlockSize n0]'h.1).varAt ⟨_, h.2⟩).1 + 2 else 2) := by
        by_cases hcs : (u - 1) / treeBlockSize n0 < cls0.length ∧
            ((u - 1) % treeBlockSize n0 - 13) / (n0 + 4) < 3
        · simp only [hcs.1, hcs.2, and_self, decide_true, Bool.and_self, ↓reduceIte, ↓reduceDIte]
          exact congrArg (· + 2) (hvarAt_eq ⟨_, hcs.1⟩ ⟨_, hcs.2⟩)
        · have hb : (decide ((u - 1) / treeBlockSize n0 < cls0.length) &&
              decide (((u - 1) % treeBlockSize n0 - 13) / (n0 + 4) < 3)) = false := by
            rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; tauto
          simp only [hcs, hb, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      rw [hnr, hvr]
      simp only [hne_bool]
    have hhPar_eq : ∀ u : ℕ, targetParRaw n0 (rawClsOf φ) u =
      targetParentDir n0 cls0 u := by
      intro u
      have hlen : (rawClsOf φ).length = cls0.length := by simp [hcls_eq]
      simp only [targetParRaw, targetParentDir_eq]; simp only [hlen]
      have hnr : (if (u - 1) / targetBlockSize n0 < cls0.length then
          negCodeRaw ((rawClsOf φ).getD ((u - 1) / targetBlockSize n0) dfltCl) + 2 else 2) =
        (if hc : (u - 1) / targetBlockSize n0 < cls0.length then
          cls0[(u - 1) / targetBlockSize n0].negCode.1 + 2 else 2) := by
        split_ifs with hc
        · exact congrArg (· + 2) (hneg_eq ⟨_, hc⟩)
        · rfl
      have hvr : (if (decide ((u - 1) / targetBlockSize n0 < cls0.length) &&
            decide ((((u - 1) % targetBlockSize n0 - 12) % targetSubBlock n0 - 1) /
              (n0 + 4) < 3)) = true then
          varAtRaw ((rawClsOf φ).getD ((u - 1) / targetBlockSize n0) dfltCl)
            ((((u - 1) % targetBlockSize n0 - 12) % targetSubBlock n0 - 1) / (n0 + 4)) + 2
          else 2) =
        (if h : (u - 1) / targetBlockSize n0 < cls0.length ∧
            (((u - 1) % targetBlockSize n0 - 12) % targetSubBlock n0 - 1) / (n0 + 4) < 3 then
          ((cls0[(u - 1) / targetBlockSize n0]'h.1).varAt ⟨_, h.2⟩).1 + 2 else 2) := by
        by_cases hcs : (u - 1) / targetBlockSize n0 < cls0.length ∧
            (((u - 1) % targetBlockSize n0 - 12) % targetSubBlock n0 - 1) / (n0 + 4) < 3
        · simp only [hcs.1, hcs.2, and_self, decide_true, Bool.and_self, ↓reduceIte, ↓reduceDIte]
          exact congrArg (· + 2) (hvarAt_eq ⟨_, hcs.1⟩ ⟨_, hcs.2⟩)
        · have hb : (decide ((u - 1) / targetBlockSize n0 < cls0.length) &&
              decide ((((u - 1) % targetBlockSize n0 - 12) % targetSubBlock n0 - 1) /
                (n0 + 4) < 3)) = false := by
            rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; tauto
          simp only [hcs, hb, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      rw [hnr, hvr]
      simp only [hne_bool]
    have hleaf_eq : ∀ u : ℕ, leafRaw n0 (rawClsOf φ) u =
        match targetLeafInfo n0 cls0 u with
        | some p => (true, p) | none => (false, (0, false)) := by
      intro u
      have hlen : (rawClsOf φ).length = cls0.length := by simp [hcls_eq]
      simp only [leafRaw, targetLeafInfo_eq]; simp only [hlen, beq_iff_eq]
      by_cases g0 : u = 0; · simp [g0]
      simp only [g0, ↓reduceIte]
      by_cases gc : (u - 1) / targetBlockSize n0 < cls0.length
      · simp only [gc, ↓reduceIte, ↓reduceDIte]
        split_ifs with g12 ga gr0 gs gp <;> try rfl
        have hv := hvarAt_eq ⟨_, gc⟩ ⟨_, gs⟩
        have hf := hfb_eq ⟨_, gc⟩
        rw [hv, hf]
        have hget : ∀ fb : Bool × Bool × Bool,
            (validTriples fb).getD (((u - 1) % targetBlockSize n0 - 12) / targetSubBlock n0)
              (false, false, false) =
            (validTriples fb)[((u - 1) % targetBlockSize n0 - 12) / targetSubBlock n0]'(by
              simp [ga]) := fun fb ↦ by
          simp [List.getD_eq_getElem?_getD, ga]
        have htb : ∀ (tr : Bool × Bool × Bool) (s : ℕ) (hs : s < 3),
            tripleBit tr s = boolTripleAt tr ⟨s, hs⟩ := by
          intro tr s hs
          have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
          rcases hs_cases with rfl | rfl | rfl <;> rfl
        rw [hget, htb _ _ gs]; rfl
      · simp [gc]
    have hT_raw : toRaw (threeSATTree n0 cls0) = buildTreeRaw φ := by
      have hlen : (rawClsOf φ).length = cls0.length := by simp [hcls_eq]
      refine toRaw_eq_rawBuildStruct (fun _ : Unit ↦ threeSATTree n0 cls0)
        (fun _ : Unit ↦ 1 + (rawClsOf φ).length * treeBlockSize (varsOf φ).length)
        (fun i _ ↦ evalTree i φ)
        (fun _ ↦ ?_) (fun _ i t ↦ ?_) ()
      · simp [threeSATTree_numVerts, hvars_eq, hlen]
      · obtain rfl : i = 0 := Fin.eq_zero i
        have ht0 : (tupleToList t).getD 0 0 = (t 0).1 := getD_tupleToList t 0 0
        have ht1 : (tupleToList t).getD 1 0 = (t 1).1 := getD_tupleToList t 1 0
        dsimp only [evalTree]
        rw [threeSATTree_interp]
        simp only [ht0, ht1, hvars_eq, htPar_eq]
        have hb : ((decide (0 < (t 1).1) && ((t 0).1 == (treeParentDir n0 cls0 (t 1).1).1) &&
            (treeParentDir n0 cls0 (t 1).1).2) ||
          (decide (0 < (t 0).1) && ((t 1).1 == (treeParentDir n0 cls0 (t 0).1).1) &&
            !(treeParentDir n0 cls0 (t 0).1).2)) =
          decide ((0 < (t 1).1 ∧ (t 0).1 = (treeParentDir n0 cls0 (t 1).1).1 ∧
            (treeParentDir n0 cls0 (t 1).1).2 = true) ∨
            (0 < (t 0).1 ∧ (t 1).1 = (treeParentDir n0 cls0 (t 0).1).1 ∧
              (treeParentDir n0 cls0 (t 0).1).2 = false)) := by
          apply Bool.eq_iff_iff.mpr
          simp [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc]
        rw [hb]; simp only [decide_eq_true_eq]
    have hH_raw : toRaw (threeSATTarget n0 cls0) = buildTargetRaw φ := by
      have hlen : (rawClsOf φ).length = cls0.length := by simp [hcls_eq]
      refine toRaw_eq_rawBuildStruct (fun _ : Unit ↦ threeSATTarget n0 cls0)
        (fun _ : Unit ↦ 1 + (rawClsOf φ).length * targetBlockSize (varsOf φ).length)
        (fun i _ ↦ evalTarget i φ)
        (fun _ ↦ ?_) (fun _ i t ↦ ?_) ()
      · simp [threeSATTarget_numVerts, hvars_eq, hlen]
      · obtain rfl : i = 0 := Fin.eq_zero i
        have ht0 : (tupleToList t).getD 0 0 = (t 0).1 := getD_tupleToList t 0 0
        have ht1 : (tupleToList t).getD 1 0 = (t 1).1 := getD_tupleToList t 1 0
        dsimp only [evalTarget]
        rw [threeSATTarget_interp]
        simp only [ht0, ht1, hvars_eq, hhPar_eq, hleaf_eq]
        have hb1 : ((decide (0 < (t 1).1) &&
            ((t 0).1 == (targetParentDir n0 cls0 (t 1).1).1) &&
            (targetParentDir n0 cls0 (t 1).1).2) ||
          (decide (0 < (t 0).1) && ((t 1).1 == (targetParentDir n0 cls0 (t 0).1).1) &&
            !(targetParentDir n0 cls0 (t 0).1).2)) =
          decide ((0 < (t 1).1 ∧ (t 0).1 = (targetParentDir n0 cls0 (t 1).1).1 ∧
            (targetParentDir n0 cls0 (t 1).1).2 = true) ∨
            (0 < (t 0).1 ∧ (t 1).1 = (targetParentDir n0 cls0 (t 0).1).1 ∧
              (targetParentDir n0 cls0 (t 0).1).2 = false)) := by
          apply Bool.eq_iff_iff.mpr
          simp [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc]
        have hb2 : ∀ (ox oy : Option (ℕ × Bool)),
            (let lx := match ox with | some p => (true, p) | none => (false, (0, false))
             let ly := match oy with | some p => (true, p) | none => (false, (0, false))
             lx.1 && ly.1 && lx.2.2 && !ly.2.2 && (lx.2.1 == ly.2.1)) =
            (match ox, oy with
             | some (vx, true), some (vy, false) => vx == vy
             | _, _ => false) := by
          rintro (_ | ⟨vx, _ | _⟩) (_ | ⟨vy, _ | _⟩) <;> simp
        rw [hb1, hb2]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [hT_raw, hH_raw]
  · simp [hsyn]

/-- `euThreeSATToMPTree` is a deterministic multi-tape polynomial-time many-one reduction from
`EUThreeSAT` to `MPTree`. -/
theorem polyTimeReducible_euThreeSAT_mpTree :
    PolyTimeReducible encCNF encMPTree EUThreeSAT MPTree := by
  refine ⟨euThreeSATToMPTree, computableInPolyTime_euThreeSATToMPTree, fun φ ↦ ?_⟩
  change (φ.IsExactThreeDistinct ∧ φ.Satisfiable) ↔ euThreeSATToMPTree φ ∈ MPTree
  by_cases hsyn : EUThreeSAT.syntaxCheck φ = true
  · have hw := (EUThreeSAT.syntaxCheck_iff φ).mp hsyn
    let cls := compileEUThreeSAT φ hw
    have heu : euThreeSATToMPTree φ =
        (threeSATTree φ.distinctVars.length cls,
         threeSATTarget φ.distinctVars.length cls) := dite_eq_left hsyn
    rw [heu, mem_mpTree_iff]
    exact ⟨fun ⟨_, hsat⟩ ↦ ⟨is01Tree_threeSATTree _ _,
        (threeSAT_satisfiable_iff_mem_mpGraph _ _).mp
          ((compileEUThreeSAT_satisfiable_iff φ hw).mp hsat)⟩,
      fun ⟨_, hmp⟩ ↦ ⟨hw,
        (compileEUThreeSAT_satisfiable_iff φ hw).mpr
          ((threeSAT_satisfiable_iff_mem_mpGraph _ _).mpr hmp)⟩⟩
  · have hnw : ¬ φ.IsExactThreeDistinct :=
      fun hw ↦ hsyn ((EUThreeSAT.syntaxCheck_iff φ).mpr hw)
    have heu : euThreeSATToMPTree φ = rejectingMPTreePair := dite_eq_right hsyn
    rw [heu]
    exact ⟨fun ⟨hw, _⟩ ↦ (hnw hw).elim, fun hmp ↦ (rejectingMPTreePair_not_mem hmp).elim⟩

/-- **Theorem 7.1 (`thm:3sat`, `mpartition_arxiv.tex:1140`)**: the uniform `01`-tree matrix
partition problem `MP(𝒯, -)` (`MPTree`) is `NP`-complete. -/
theorem thm_3sat : NPComplete encMPTree MPTree :=
  ⟨mpTree_mem_NP, EUThreeSAT_npComplete.2.trans polyTimeReducible_euThreeSAT_mpTree⟩

/-! ### 5. Remark 7.5: Bounded Pathwidth of the `3`-SAT `01`-Trees (`mpartition_arxiv.tex:1255`) -/

/-- A finite `01`-graph `G` has **pathwidth at most `k`** (Robertson--Seymour 1983) if there exists
a path decomposition `bags : List (Finset (Fin G.numVerts))` whose bags each have cardinality at
most `k + 1`, covering all vertices and all `1`-arcs of `G`, and satisfying the running-intersection
(contiguity) condition `i ≤ j ≤ l ∧ v ∈ bags[i] ∧ v ∈ bags[l] → v ∈ bags[j]`. -/
@[expose] def HasPathwidthAtMost (k : ℕ) (G : FinRelStruct FinSignature.dirGraphSig Poset01) :
    Prop :=
  ∃ bags : List (Finset (Fin G.numVerts)),
    (∀ b ∈ bags, b.card ≤ k + 1) ∧
    (∀ v : Fin G.numVerts, ∃ b ∈ bags, v ∈ b) ∧
    (∀ u v : Fin G.numVerts, G.struct.interp 0 ![u, v] = .one → ∃ b ∈ bags, u ∈ b ∧ v ∈ b) ∧
    (∀ (i j l : ℕ) (hi : i < bags.length) (hj : j < bags.length) (hl : l < bags.length)
      (v : Fin G.numVerts), i ≤ j → j ≤ l → v ∈ bags[i] → v ∈ bags[l] → v ∈ bags[j])

/-- **Remark 7.5 (`mpartition_arxiv.tex:1255-1257`)**: every `3`-SAT gadget `01`-tree
`threeSATTree n cls` has pathwidth at most `3` (in fact every bag has cardinality at most `4`:
`{r_T, w_c, u - 1, u}`). -/
theorem hasPathwidthAtMost_three_threeSATTree (n : ℕ) (cls : List (Clause3 n)) :
    HasPathwidthAtMost 3 (threeSATTree n cls) := by
  let N := (threeSATTree n cls).numVerts
  have hN : N = 1 + cls.length * treeBlockSize n := threeSATTree_numVerts n cls
  let rT : Fin N := ⟨0, by omega⟩
  let bagOf (u : Fin N) : Finset (Fin N) :=
    if hu : u.1 = 0 then {rT}
    else
      let c := (u.1 - 1) / treeBlockSize n
      let jv : Fin N := ⟨1 + c * treeBlockSize n + 12, by
        have hc : c < cls.length :=
          Nat.div_lt_of_lt_mul (by
            have hu2 : u.1 < 1 + cls.length * treeBlockSize n := hN ▸ u.2
            rw [mul_comm]; exact Nat.sub_lt_left_of_lt_add (by omega) hu2)
        have hm : (c + 1) * treeBlockSize n ≤ cls.length * treeBlockSize n :=
          Nat.mul_le_mul_right _ hc
        have hb : 12 < treeBlockSize n := by rw [treeBlockSize_eq]; omega
        rw [Nat.succ_mul] at hm; omega⟩
      let pv : Fin N := ⟨(treeParentDir n cls u.1).1, by
        have hu2 : u.1 < N := u.2
        have hd := Nat.div_add_mod (u.1 - 1) (treeBlockSize n); rw [mul_comm] at hd
        rw [treeParentDir_eq]; dsimp only
        split_ifs <;> dsimp only <;> omega⟩
      {rT, jv, pv, u}
  let bags : List (Finset (Fin N)) := (List.finRange N).map bagOf
  refine ⟨bags, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rcases List.mem_map.mp hb with ⟨u, _, rfl⟩
    dsimp only [bagOf]
    by_cases hu : u.1 = 0
    · rw [dite_eq_left hu, Finset.card_singleton]; omega
    · rw [dite_eq_right hu]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])) 1)) 1)
  · intro v
    refine ⟨bagOf v, List.mem_map_of_mem (List.mem_finRange v), ?_⟩
    dsimp only [bagOf]
    by_cases hv : v.1 = 0
    · rw [dite_eq_left hv]
      have hvr : v = rT := Fin.ext hv
      rw [hvr]; exact Finset.mem_singleton_self rT
    · rw [dite_eq_right hv]
      simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  · intro x y hxy
    rw [threeSATTree_interp] at hxy
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hxy
    by_cases hcond :
        (0 < y.1 ∧ x.1 = (treeParentDir n cls y.1).1 ∧ (treeParentDir n cls y.1).2 = true) ∨
        (0 < x.1 ∧ y.1 = (treeParentDir n cls x.1).1 ∧ (treeParentDir n cls x.1).2 = false)
    · rcases hcond with ⟨hy, hx, _⟩ | ⟨hx, hy, _⟩
      · refine ⟨bagOf y, List.mem_map_of_mem (List.mem_finRange y), ?_⟩
        have hynz : y.1 ≠ 0 := by omega
        dsimp only [bagOf]; rw [dite_eq_right hynz]
        simp only [Finset.mem_insert, Finset.mem_singleton, or_true, and_true]
        exact Or.inr (Or.inr (Or.inl (Fin.ext hx)))
      · refine ⟨bagOf x, List.mem_map_of_mem (List.mem_finRange x), ?_⟩
        have hxnz : x.1 ≠ 0 := by omega
        dsimp only [bagOf]; rw [dite_eq_right hxnz]
        simp only [Finset.mem_insert, Finset.mem_singleton, or_true, true_and]
        exact Or.inr (Or.inr (Or.inl (Fin.ext hy)))
    · simp only [hcond, ↓reduceIte] at hxy
      exact Poset01.noConfusion hxy
  · intro i j l hi hj hl v hij hjl hvi hvl
    have hlen_bags : bags.length = N := by simp only [bags, List.length_map, List.length_finRange]
    have hi' : i < N := hlen_bags ▸ hi
    have hj' : j < N := hlen_bags ▸ hj
    have hl' : l < N := hlen_bags ▸ hl
    have hbag_get : ∀ (m : ℕ) (hm : m < bags.length),
        bags[m]'hm = bagOf ⟨m, hlen_bags ▸ hm⟩ := fun m hm ↦ by
      simp only [bags, List.getElem_map]
      exact congrArg bagOf (Fin.ext (by simp))
    rw [hbag_get i hi] at hvi
    rw [hbag_get l hl] at hvl
    rw [hbag_get j hj]
    by_cases hv0 : v = rT
    · subst hv0; dsimp only [bagOf]
      by_cases hj0 : (⟨j, hj'⟩ : Fin N).1 = 0
      · rw [dite_eq_left hj0]; exact Finset.mem_singleton_self rT
      · rw [dite_eq_right hj0]; simp only [Finset.mem_insert, true_or]
    have hinz : i ≠ 0 := fun e ↦ by
      subst e; dsimp only [bagOf] at hvi
      rw [dite_eq_left (rfl : (⟨0, hi'⟩ : Fin N).1 = 0), Finset.mem_singleton] at hvi
      exact hv0 hvi
    have hjnz : j ≠ 0 := by omega
    have hlnz : l ≠ 0 := by omega
    let blk := treeBlockSize n
    have hblk : 0 < blk := by simp only [blk, treeBlockSize_eq]; omega
    have hmem_char : ∀ (k : ℕ) (hk : k < N) (hknz : k ≠ 0),
        v ∈ bagOf ⟨k, hk⟩ →
          if (v.1 - 1) % blk = 12 then (k - 1) / blk = (v.1 - 1) / blk
          else k = v.1 ∨ k = v.1 + 1 := by
      intro k hk hknz hmem
      dsimp only [bagOf] at hmem; rw [dite_eq_right hknz] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, hv0, false_or] at hmem
      simp only [Fin.ext_iff] at hmem
      change v.1 = 1 + (k - 1) / blk * blk + 12 ∨
        v.1 = (treeParentDir n cls k).1 ∨ v.1 = k at hmem
      have hvnz : v.1 ≠ 0 := fun e ↦ hv0 (Fin.ext e)
      have hpv_cases : (treeParentDir n cls k).1 = 0 ∨
          (treeParentDir n cls k).1 = k - 1 ∨
          (treeParentDir n cls k).1 = 1 + (k - 1) / blk * blk + 12 := by
        rw [treeParentDir_eq]; dsimp only [blk]
        split_ifs <;> dsimp only <;> omega
      split_ifs with hv12
      · rcases hmem with hjv | hpv | hkv
        · have dm := div_mod_block blk ((k - 1) / blk) 12
            (by simp only [blk, treeBlockSize_eq]; omega)
          have hs : v.1 - 1 = (k - 1) / blk * blk + 12 := by omega
          rw [hs, dm.1]
        · rcases hpv_cases with hp0 | hp1 | hp12
          · omega
          · have dmv := Nat.div_add_mod (v.1 - 1) blk; rw [mul_comm] at dmv
            have hs : k - 1 = (v.1 - 1) / blk * blk + 13 := by omega
            have dm := div_mod_block blk ((v.1 - 1) / blk) 13
              (by simp only [blk, treeBlockSize_eq]; omega)
            rw [hs, dm.1]
          · have dm := div_mod_block blk ((k - 1) / blk) 12
              (by simp only [blk, treeBlockSize_eq]; omega)
            have hs : v.1 - 1 = (k - 1) / blk * blk + 12 := by omega
            rw [hs, dm.1]
        · rw [hkv]
      · rcases hmem with hjv | hpv | hkv
        · exfalso
          have dm := div_mod_block blk ((k - 1) / blk) 12
            (by simp only [blk, treeBlockSize_eq]; omega)
          have hs : v.1 - 1 = (k - 1) / blk * blk + 12 := by omega
          exact hv12 (hs ▸ dm.2)
        · rcases hpv_cases with hp0 | hp1 | hp12
          · omega
          · exact Or.inr (by omega)
          · exfalso
            have dm := div_mod_block blk ((k - 1) / blk) 12
              (by simp only [blk, treeBlockSize_eq]; omega)
            have hs : v.1 - 1 = (k - 1) / blk * blk + 12 := by omega
            exact hv12 (hs ▸ dm.2)
        · exact Or.inl hkv.symm
    have hci := hmem_char i hi' hinz hvi
    have hcl := hmem_char l hl' hlnz hvl
    by_cases hv12 : (v.1 - 1) % blk = 12
    · simp only [hv12, ↓reduceIte] at hci hcl
      have hcj : (j - 1) / blk = (v.1 - 1) / blk :=
        le_antisymm (hcl ▸ Nat.div_le_div_right (by omega))
          (hci ▸ Nat.div_le_div_right (by omega))
      have hv_eq : v.1 = 1 + (j - 1) / blk * blk + 12 := by
        have hd := Nat.div_add_mod (v.1 - 1) blk
        have hvnz : v.1 ≠ 0 := fun e ↦ hv0 (Fin.ext e)
        rw [mul_comm, ← hcj, hv12] at hd; omega
      dsimp only [bagOf]; rw [dite_eq_right (hjnz : (⟨j, hj'⟩ : Fin N).1 ≠ 0)]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr (Or.inl (Fin.ext hv_eq))
    · simp only [hv12, ↓reduceIte] at hci hcl
      have hj_eq : j = i ∨ j = l := by omega
      rcases hj_eq with rfl | rfl
      · exact hvi
      · exact hvl

/-- **Remark 7.5 (`mpartition_arxiv.tex:1255-1257`)**: for every `k ≥ 3` and every class `𝒯_k` of
`01`-trees containing all `01`-trees of pathwidth at most `k` (`{T | Is01Tree T ∧
HasPathwidthAtMost k T}`),
the problem `MP(𝒯_k, -)` is `NP`-hard (and reduces from `EUThreeSAT` in polynomial time). -/
theorem rem_3sat_bounded_pathwidth (k : ℕ) (hk : 3 ≤ k) :
    NPHard encMPTree { p | Is01Tree p.1 ∧ HasPathwidthAtMost k p.1 ∧ p.1 ∈ MPGraph p.2 } := by
  refine EUThreeSAT_npComplete.2.trans
    ⟨euThreeSATToMPTree, computableInPolyTime_euThreeSATToMPTree, fun φ ↦ ?_⟩
  have hmono : ∀ T, HasPathwidthAtMost 3 T → HasPathwidthAtMost k T :=
    fun T ⟨bs, hbd, hv, he, hc⟩ ↦ ⟨bs, fun b hb ↦ (hbd b hb).trans (by omega), hv, he, hc⟩
  change (φ.IsExactThreeDistinct ∧ φ.Satisfiable) ↔
    (Is01Tree (euThreeSATToMPTree φ).1 ∧ HasPathwidthAtMost k (euThreeSATToMPTree φ).1 ∧
      (euThreeSATToMPTree φ).1 ∈ MPGraph (euThreeSATToMPTree φ).2)
  by_cases hsyn : EUThreeSAT.syntaxCheck φ = true
  · have hw := (EUThreeSAT.syntaxCheck_iff φ).mp hsyn
    let cls := compileEUThreeSAT φ hw
    have heu : euThreeSATToMPTree φ =
        (threeSATTree φ.distinctVars.length cls,
         threeSATTarget φ.distinctVars.length cls) := dite_eq_left hsyn
    rw [heu]
    exact ⟨fun ⟨_, hsat⟩ ↦ ⟨is01Tree_threeSATTree _ _,
        hmono _ (hasPathwidthAtMost_three_threeSATTree _ _),
        (threeSAT_satisfiable_iff_mem_mpGraph _ _).mp
          ((compileEUThreeSAT_satisfiable_iff φ hw).mp hsat)⟩,
      fun ⟨_, _, hmp⟩ ↦ ⟨hw,
        (compileEUThreeSAT_satisfiable_iff φ hw).mpr
          ((threeSAT_satisfiable_iff_mem_mpGraph _ _).mpr hmp)⟩⟩
  · have hnw : ¬ φ.IsExactThreeDistinct :=
      fun hw ↦ hsyn ((EUThreeSAT.syntaxCheck_iff φ).mpr hw)
    have heu : euThreeSATToMPTree φ = rejectingMPTreePair := dite_eq_right hsyn
    rw [heu]
    exact ⟨fun ⟨hw, _⟩ ↦ (hnw hw).elim,
      fun ⟨ht, _, hmp⟩ ↦ (rejectingMPTreePair_not_mem ⟨ht, hmp⟩).elim⟩

end Papers.arxiv_2107_13809
