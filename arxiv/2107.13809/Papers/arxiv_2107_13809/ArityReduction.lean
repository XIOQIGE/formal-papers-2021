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

public import Papers.arxiv_2107_13809.HadamardEquiv
public import Papers.arxiv_2107_13809.EmptyToCSP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Foundations.Data.List.IdxOf
import Mathlib.Tactic.FinCases

/-!
# Arity Reduction: Primitive-Positive Definability, Graphs to Many Relations, Many Relations to One

This module formalizes Sections 5.0, 5.1, and 5.2 (and Figure 1, `fig:aritiesdiagram`) of Barsukov
and Kanté (`arXiv:2107.13809`, `mpartition_arxiv.tex:420-660`):

* Theorem 5.1 (`thm:pp-definition`, `mpartition_arxiv.tex:436`, Jeavons 1998; Barto--Kozik 2017):
  if a finite relational `σ`-structure `A` primitive-positively defines a `σ'`-structure `A'` on
  the same domain, then `CSP^{σ'}(A')` reduces in polynomial time to `CSP^σ(A)` via deterministic
  multi-tape gadget contraction `PaperLib.ppContract`;
* Section 5.1 (`mpartition_arxiv.tex:441-488`): Theorem 5.2 (`thm:binary-to-many`,
  `mpartition_arxiv.tex:450`) and its arity-`ℓ ≥ 2` generalization (`mpartition_arxiv.tex:486-487`),
  including explicit mutual primitive-positive definitions between `H_CSP` and `A_CSP`
  (`eq:bi-many1`, `eq:bi-many2`, `eq:many-bi`) and full multi-tape polynomial-time equivalence
  `MP_⋆(H_⋆) ≡_P MP_⋆^σ(A_⋆)`;
* Section 5.2 (`mpartition_arxiv.tex:491-658`): single-relation signature `tildeSig σ` of arity
  `maxArity σ + σ.numRels - 1`, target construction `toSingleRel A` (`Ã = A ⊔ {c_A}`),
  Lemma 5.3 (`lem:sigmatotildesigma`, `mpartition_arxiv.tex:517`), Lemma 5.4
  (`lem:tildesigmatosigma`, `mpartition_arxiv.tex:553`), Theorem 5.5 (`thm:manytoone`,
  `mpartition_arxiv.tex:638`), and the full Figure 1 (`mpartition_arxiv.tex:651-658`) dichotomy
  implication chain from `MP^{σ̃}` down to `MP_⋆^{σ̃}`, `MP_⋆^σ`, `MP^σ`, `MP_⋆`, and `MP`.
-/

public section

namespace Papers.arxiv_2107_13809

open Function PaperLib Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Multi-Tape Polynomial-Time Gadget Contraction (`thm:pp-definition`) -/

section PPDefinitionPolyTime

/-- Raw natural-number implementation of one label-minimization step `PaperLib.compMinStep`. -/
private def compMinStepNat (pairs : List (ℕ × ℕ)) (labels : List ℕ) : List ℕ :=
  (List.range labels.length).map fun u ↦
    pairs.foldl
      (fun acc p ↦
        let v1 := if p.1 == u then min acc (labels.getD p.2 acc) else acc
        if p.2 == u then min v1 (labels.getD p.1 v1) else v1)
      (labels.getD u u)

private theorem compMinStepNat_eq {N : ℕ} (pairs : List (Fin N × Fin N)) (f : Fin N → Fin N) :
    compMinStepNat (pairs.map fun p ↦ (p.1.1, p.2.1)) (List.ofFn fun u : Fin N ↦ (f u).1) =
      List.ofFn fun u : Fin N ↦ (compMinStep pairs f u).1 := by
  have hrange : List.range N = (List.finRange N).map Fin.val :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  refine List.ext_getElem (by simp [compMinStepNat]) fun idx h1 h2 ↦ ?_
  let u : Fin N := ⟨idx, by simpa using h2⟩
  simp only [compMinStepNat, List.length_ofFn, List.getElem_map, List.getElem_range,
    List.getElem_ofFn, compMinStep_apply]
  have hget : ∀ w : Fin N, ∀ d, (List.ofFn fun x : Fin N ↦ (f x).1).getD w.1 d = (f w).1 :=
    fun w d ↦ by simp [List.getD_eq_getElem?_getD, w.2]
  have hinit : (List.ofFn fun x : Fin N ↦ (f x).1).getD idx idx = (f u).1 := hget u idx
  rw [hinit, List.foldl_map]
  suffices hfold : ∀ (ps : List (Fin N × Fin N)) (acc : Fin N),
      ps.foldl (fun a (p : Fin N × Fin N) ↦
        let v1 := if p.1.1 == idx then min a ((List.ofFn fun x : Fin N ↦ (f x).1).getD p.2.1 a)
          else a
        if p.2.1 == idx then min v1 ((List.ofFn fun x : Fin N ↦ (f x).1).getD p.1.1 v1) else v1)
        acc.1 =
      (ps.foldl (fun a (p : Fin N × Fin N) ↦
        if p.1 = u then min a (f p.2) else if p.2 = u then min a (f p.1) else a) acc).1 from
    hfold pairs (f u)
  have hmin : ∀ a b : Fin N, min a.1 b.1 = (min a b).1 := fun a b ↦ by
    by_cases h : a ≤ b
    · have h1 : a.1 ≤ b.1 := h; rw [min_eq_left h1, min_eq_left h]
    · have h' : b ≤ a := le_of_not_ge h; have h1' : b.1 ≤ a.1 := h'
      rw [min_eq_right h1', min_eq_right h']
  intro ps
  induction ps with
  | nil => intro acc; rfl
  | cons p ps ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [← ih]
    congr 1
    have he1 : (p.1.1 == idx) = decide (p.1 = u) := by
      simp [u, Fin.ext_iff, beq_eq_decide]
    have he2 : (p.2.1 == idx) = decide (p.2 = u) := by
      simp [u, Fin.ext_iff, beq_eq_decide]
    simp only [he1, he2, hget]
    by_cases hc1 : p.1 = u <;> by_cases hc2 : p.2 = u
    · simp only [hc1, hc2, decide_true, ↓reduceIte, hmin, min_assoc, min_self]
    · simp only [hc1, hc2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, hmin]
    · simp only [hc1, hc2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, hmin]
    · simp only [hc1, hc2, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem compMinStepNat_bounds {N : ℕ} (pairs : List (ℕ × ℕ)) (labels : List ℕ)
    (hlen : labels.length = N) (hbd : ∀ x ∈ labels, x ≤ N) :
    (compMinStepNat pairs labels).length = N ∧ ∀ x ∈ compMinStepNat pairs labels, x ≤ N := by
  refine ⟨by rw [compMinStepNat, List.length_map, List.length_range, hlen], fun x hx ↦ ?_⟩
  simp only [compMinStepNat, List.mem_map, List.mem_range] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  have hinit : labels.getD u u ≤ N := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
    exact hbd _ (List.getElem_mem hu)
  have hfold : ∀ (ps : List (ℕ × ℕ)) (acc : ℕ), acc ≤ N →
      ps.foldl (fun a p ↦
        let v1 := if p.1 == u then min a (labels.getD p.2 a) else a
        if p.2 == u then min v1 (labels.getD p.1 v1) else v1) acc ≤ N := by
    intro ps
    induction ps with
    | nil => intro acc ha; exact ha
    | cons p ps ih =>
      intro acc ha
      refine ih _ ?_
      dsimp only
      have hv1 : (if p.1 == u then min acc (labels.getD p.2 acc) else acc) ≤ N := by
        cases p.1 == u
        · exact ha
        · exact (Nat.min_le_left _ _).trans ha
      cases h2 : p.2 == u
      · exact hv1
      · exact (Nat.min_le_left _ _).trans hv1
  exact hfold pairs _ hinit

/-- `N`-fold iteration of `compMinStepNat` computing `[compRep pairs 0, ..., compRep pairs (N-1)]`.
-/
private def compRepNat (N : ℕ) (pairs : List (ℕ × ℕ)) : List ℕ :=
  (List.range N).foldl (fun labels _ ↦ compMinStepNat pairs labels) (List.range N)

private theorem compRepNat_eq {N : ℕ} (pairs : List (Fin N × Fin N)) :
    compRepNat N (pairs.map fun p ↦ (p.1.1, p.2.1)) =
      List.ofFn fun u : Fin N ↦ (compRep pairs u).1 := by
  have hiter : ∀ k : ℕ,
      (compMinStepNat (pairs.map fun p ↦ (p.1.1, p.2.1)))^[k] (List.range N) =
        List.ofFn fun u : Fin N ↦ ((compMinStep pairs)^[k] id u).1 := by
    intro k
    induction k with
    | zero => refine List.ext_getElem (by simp) fun i _ _ ↦ by simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, compMinStepNat_eq]
  have hfold : ∀ (xs : List ℕ) (init : List ℕ),
      xs.foldl (fun labels _ ↦ compMinStepNat (pairs.map fun p ↦ (p.1.1, p.2.1)) labels) init =
        (compMinStepNat (pairs.map fun p ↦ (p.1.1, p.2.1)))^[xs.length] init := by
    intro xs
    induction xs with
    | nil => intro init; rfl
    | cons _ xs ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons, ih, Function.iterate_succ_apply]
  simp only [compRepNat, hfold, List.length_range, hiter, compRep_eq_iterate]

private theorem computableInPolyTime_compMinStepNat :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × List ℕ ↦ compMinStepNat p.1 p.2)
      (encPair (encList (encPair encUnary encUnary)) (encList encUnary)) (encList encUnary) := by
  let InP := List (ℕ × ℕ) × List ℕ
  let encInP : InP ↪ List Bool :=
    encPair (encList (encPair encUnary encUnary)) (encList encUnary)
  have hp := ComputableInPolyTime.id' (encIn := encInP)
  have hlen := (ComputableInPolyTime.length_list _).comp hp.snd'
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hlen) ?_
  let InU := InP × ℕ
  let encInU : InU ↪ List Bool := encPair encInP encUnary
  have hu := ComputableInPolyTime.id' (encIn := encInU)
  let step (par : List ℕ × ℕ) (acc : ℕ) (e : ℕ × ℕ) : ℕ :=
    let v1 := if e.1 == par.2 then min acc (par.1.getD e.2 acc) else acc
    if e.2 == par.2 then min v1 (par.1.getD e.1 v1) else v1
  have hpar : ComputableInPolyTime (fun z : InU ↦ (z.1.2, z.2)) encInU
      (encPair (encList encUnary) encUnary) := hu.fst'.snd'.prod hu.snd'
  have hinit : ComputableInPolyTime (fun z : InU ↦ z.1.2.getD z.2 z.2) encInU encUnary := by
    have hopt : ComputableInPolyTime (fun z : InU ↦ z.1.2[z.2]?) encInU (encOption encUnary) :=
      ComputableInPolyTime.getElem? hu.fst'.snd' hu.snd'
    exact (ComputableInPolyTime.optionGetDWithInput hopt hu.snd').of_enc_eq fun z ↦
      congrArg encUnary (by simp [List.getD_eq_getElem?_getD])
  have hstep : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦ step q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encList encUnary) encUnary) encUnary)
        (encPair encUnary encUnary)) encUnary := by
    let Q := ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ)
    let encQ : Q ↪ List Bool :=
      encPair (encPair (encPair (encList encUnary) encUnary) encUnary)
        (encPair encUnary encUnary)
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hlbl := hq.fst'.fst'.fst'
    have husr := hq.fst'.fst'.snd'
    have hacc := hq.fst'.snd'
    have he1 := hq.snd'.fst'
    have he2 := hq.snd'.snd'
    have hopt2 : ComputableInPolyTime (fun q : Q ↦ q.1.1.1[q.2.2]?) encQ (encOption encUnary) :=
      ComputableInPolyTime.getElem? hlbl he2
    have hget2 : ComputableInPolyTime (fun q : Q ↦ q.1.1.1.getD q.2.2 q.1.2) encQ encUnary :=
      (ComputableInPolyTime.optionGetDWithInput hopt2 hacc).of_enc_eq fun _ ↦
        congrArg encUnary (by simp [List.getD_eq_getElem?_getD])
    have hv1 : ComputableInPolyTime
        (fun q : Q ↦ if q.2.1 == q.1.1.2 then min q.1.2 (q.1.1.1.getD q.2.2 q.1.2) else q.1.2)
        encQ encUnary :=
      ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq he1 husr)
        (ComputableInPolyTime.unary_min.comp (hacc.prod hget2)) hacc
    have hopt1 : ComputableInPolyTime (fun q : Q ↦ q.1.1.1[q.2.1]?) encQ (encOption encUnary) :=
      ComputableInPolyTime.getElem? hlbl he1
    have hget1 : ComputableInPolyTime
        (fun q : Q ↦
          let v1 := if q.2.1 == q.1.1.2 then min q.1.2 (q.1.1.1.getD q.2.2 q.1.2) else q.1.2
          q.1.1.1.getD q.2.1 v1) encQ encUnary :=
      (ComputableInPolyTime.optionGetDWithInput hopt1 hv1).of_enc_eq fun _ ↦
        congrArg encUnary (by simp [List.getD_eq_getElem?_getD])
    exact ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq he2 husr)
      (ComputableInPolyTime.unary_min.comp (hv1.prod hget1)) hv1
  refine ComputableInPolyTime.foldlWith hpar hu.fst'.fst' hinit hstep
    (B := fun z ↦ z.1.2.getD z.2 z.2) hinit.polyBounded fun z i _ ↦ ?_
  simp only [encUnary_apply, List.length_replicate]
  have hmono : ∀ (ps : List (ℕ × ℕ)) (a : ℕ), ps.foldl (step (z.1.2, z.2)) a ≤ a := by
    intro ps
    induction ps with
    | nil => intro a; exact le_rfl
    | cons e ps ih =>
      intro a
      refine (ih _).trans ?_
      dsimp only [step]
      have hv1 : (if e.1 == z.2 then min a (z.1.2.getD e.2 a) else a) ≤ a := by
        cases e.1 == z.2
        · exact le_rfl
        · exact Nat.min_le_left _ _
      cases h2 : e.2 == z.2
      · exact hv1
      · exact (Nat.min_le_left _ _).trans hv1
  exact hmono _ _

private theorem length_encList_encUnary_le {N : ℕ} (xs : List ℕ) (hlen : xs.length = N)
    (hbd : ∀ x ∈ xs, x ≤ N) : (encList encUnary xs).length ≤ 2 * (N + 1) ^ 2 + 2 := by
  have haux : ∀ ys : List ℕ, (∀ x ∈ ys, x ≤ N) →
      (encList encUnary ys).length ≤ ys.length * (2 * N + 2) + 2 := by
    intro ys
    induction ys with
    | nil => intro _; simp [encList_nil]
    | cons y ys ih =>
      intro hy
      have hyN : y ≤ N := hy y List.mem_cons_self
      have hys := ih fun x hx ↦ hy x (List.mem_cons_of_mem y hx)
      have hcons : (encList encUnary (y :: ys)).length ≤
          2 * (encUnary y).length + 2 + (encList encUnary ys).length := by
        simp [encList_cons, length_frame]
      simp only [encUnary_apply, List.length_replicate] at hcons
      simp only [List.length_cons]
      nlinarith
  have h := haux xs hbd
  rw [hlen] at h
  nlinarith

private theorem computableInPolyTime_compRepNat {γ : Type} {encIn : γ ↪ List Bool}
    {N : γ → ℕ} {pairs : γ → List (ℕ × ℕ)}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hpairs : ComputableInPolyTime pairs encIn (encList (encPair encUnary encUnary))) :
    ComputableInPolyTime (fun x ↦ compRepNat (N x) (pairs x)) encIn (encList encUnary) := by
  have hrange := ComputableInPolyTime.range.comp hN
  have hstep : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × List ℕ) × ℕ ↦ compMinStepNat q.1.1 q.1.2)
      (encPair (encPair (encList (encPair encUnary encUnary)) (encList encUnary)) encUnary)
      (encList encUnary) :=
    computableInPolyTime_compMinStepNat.comp
      (ComputableInPolyTime.id'
        (encIn := encPair (encPair (encList (encPair encUnary encUnary)) (encList encUnary))
          encUnary)).fst'
  have hbound_fn : ComputableInPolyTime (fun x ↦ 2 * (N x + 1) ^ 2 + 2) encIn encUnary := by
    have h1 := ComputableInPolyTime.unary_add.comp (hN.prod (ComputableInPolyTime.const 1))
    have h2 := ComputableInPolyTime.unary_mul.comp (h1.prod h1)
    have h3 := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod h2)
    exact (ComputableInPolyTime.unary_add.comp (h3.prod (ComputableInPolyTime.const 2))).of_enc_eq
      fun x ↦ congrArg encUnary (by dsimp; ring)
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encB := encList encUnary)
    (step := fun prs labels _ ↦ compMinStepNat prs labels) hpairs hrange hrange hstep
    (B := fun x ↦ 2 * (N x + 1) ^ 2 + 2) hbound_fn.polyBounded fun x i _ ↦ ?_
  have hinv : ∀ ys : List ℕ,
      let res := ys.foldl (fun labels _ ↦ compMinStepNat (pairs x) labels) (List.range (N x))
      res.length = N x ∧ ∀ v ∈ res, v ≤ N x := by
    intro ys
    induction ys with
    | nil =>
      exact ⟨List.length_range, fun v hv ↦ (List.mem_range.mp hv).le⟩
    | cons _ ys ih =>
      -- Rewrite `foldl` from the right by generalizing initial state instead.
      exact (by
        suffices hgen : ∀ (zs : List ℕ) (st : List ℕ), st.length = N x → (∀ v ∈ st, v ≤ N x) →
            (zs.foldl (fun labels _ ↦ compMinStepNat (pairs x) labels) st).length = N x ∧
            ∀ v ∈ zs.foldl (fun labels _ ↦ compMinStepNat (pairs x) labels) st, v ≤ N x from
          hgen _ (List.range (N x)) List.length_range fun v hv ↦ (List.mem_range.mp hv).le
        intro zs
        induction zs with
        | nil => intro st h1 h2; exact ⟨h1, h2⟩
        | cons _ zs ihz =>
          intro st h1 h2
          obtain ⟨h1', h2'⟩ := compMinStepNat_bounds (pairs x) st h1 h2
          exact ihz _ h1' h2')
  obtain ⟨hlen, hbd⟩ := hinv ((List.range (N x)).take i)
  exact length_encList_encUnary_le _ hlen hbd

/-- Helper computing prefix-sum offsets `[(g₀, n), (g₁, n + e₀), ...]` for active gadgets. -/
private def attachOffsets {σ σ' : FinSignature} (F : PPFamily σ σ') (n : ℕ)
    (gs : List (ℕ × List ℕ)) : List ((ℕ × List ℕ) × ℕ) :=
  let numEx (j : ℕ) : ℕ :=
    if hj : j < σ'.numRels then (F.formulas ⟨j, hj⟩).numExist else 0
  (List.range gs.length).map fun k ↦
    (gs.getD k (0, []), n + ((gs.take k).map fun g ↦ numEx g.1).sum)

/-- Deterministic multi-tape polynomial-time computability of `PaperLib.ppContract F` for every
fixed defining family `F : PPFamily σ σ'`. -/
theorem computableInPolyTime_ppContract {σ σ' : FinSignature} (F : PPFamily σ σ') :
    ComputableInPolyTime (ppContract F) (encBoolStruct σ') (encBoolStruct σ) := by
  let numEx (j : ℕ) : ℕ :=
    if hj : j < σ'.numRels then (F.formulas ⟨j, hj⟩).numExist else 0
  let actRaw (raw : ℕ × List (List Bool)) : List (ℕ × List ℕ) :=
    (List.finRange σ'.numRels).flatMap fun j ↦
      ((allTuplesNat (σ'.arity j) raw.1).filter fun xs ↦
        rawLookup false j.1 (σ'.arity j) raw xs).map fun xs ↦ (j.1, xs)
  let rawNRaw (raw : ℕ × List (List Bool)) : ℕ :=
    raw.1 + ((actRaw raw).map fun g ↦ numEx g.1).foldl (· + ·) 0
  let varAt (g : ℕ × List ℕ) (off : ℕ) (ar : ℕ) (v : ℕ) : ℕ :=
    if v < ar then g.2.getD v 0 else off + (v - ar)
  let eqsForSym (j : Fin σ'.numRels) (g : (ℕ × List ℕ) × ℕ) : List (ℕ × ℕ) :=
    if g.1.1 == j.1 then
      (F.formulas j).eqs.map fun p ↦
        (varAt g.1 g.2 (σ'.arity j) p.1.1, varAt g.1 g.2 (σ'.arity j) p.2.1)
    else []
  let eqsRaw (raw : ℕ × List (List Bool)) : List (ℕ × ℕ) :=
    (attachOffsets F raw.1 (actRaw raw)).flatMap fun g ↦
      (List.finRange σ'.numRels).flatMap fun j ↦ eqsForSym j g
  let repsRaw (raw : ℕ × List (List Bool)) : List ℕ :=
    compRepNat (rawNRaw raw) (eqsRaw raw)
  let rootsRaw (raw : ℕ × List (List Bool)) : List ℕ :=
    let reps := repsRaw raw
    (List.range (rawNRaw raw)).filter fun u ↦ reps.getD u 0 == u
  let nOut (raw : ℕ × List (List Bool)) : ℕ := (rootsRaw raw).length
  let eval (r : Fin σ.numRels) (raw : ℕ × List (List Bool)) (s : List ℕ) : Bool :=
    let reps := repsRaw raw
    let roots := rootsRaw raw
    let toNew (u : ℕ) : ℕ := roots.idxOf (reps.getD u 0)
    (attachOffsets F raw.1 (actRaw raw)).any fun g ↦
      (List.finRange σ'.numRels).any fun j ↦
        (g.1.1 == j.1) && (F.formulas j).atoms.any fun a ↦
          if h : a.rel = r then
            (List.finRange (σ.arity r)).all fun idx ↦
              toNew (varAt g.1 g.2 (σ'.arity j)
                (a.vars (Fin.cast (congrArg σ.arity h.symm) idx)).1) == s.getD idx.1 0
          else false
  -- First prove polynomial-time computability of each stage.
  let InR := ℕ × List (List Bool)
  let encInR : InR ↪ List Bool := encRaw encBool
  have hraw := ComputableInPolyTime.id' (encIn := encInR)
  have hact : ComputableInPolyTime actRaw encInR
      (encList (encPair encUnary (encList encUnary))) := by
    refine ComputableInPolyTime.flatMapConst (List.finRange σ'.numRels) fun j _ ↦ ?_
    have hfilt : ComputableInPolyTime
        (fun raw : InR ↦ (allTuplesNat (σ'.arity j) raw.1).filter fun xs ↦
          rawLookup false j.1 (σ'.arity j) raw xs)
        encInR (encList (encList encUnary)) := by
      refine ComputableInPolyTime.filterWithInput
        (computableInPolyTime_allTuplesNat hraw.fst' (σ'.arity j)) ?_
      have hp := ComputableInPolyTime.id' (encIn := encPair encInR (encList encUnary))
      exact computableInPolyTime_rawLookup false j.1 (σ'.arity j) hp.fst' hp.snd'
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hp := ComputableInPolyTime.id' (encIn := encPair encInR (encList encUnary))
    exact (ComputableInPolyTime.const j.1).prod hp.snd'
  let maxEx : ℕ := ((List.finRange σ'.numRels).map fun j ↦ (F.formulas j).numExist).foldr max 0
  have hnumEx_le : ∀ j : ℕ, numEx j ≤ maxEx := by
    intro j
    dsimp [numEx]
    split_ifs with hj
    · have hle_aux : ∀ (v : ℕ) (ls : List ℕ), v ∈ ls → v ≤ ls.foldr max 0 := by
        intro v ls hmem
        induction ls with
        | nil => cases hmem
        | cons a ls ih =>
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact Nat.le_max_left _ _
          · exact (ih htl).trans (Nat.le_max_right _ _)
      exact hle_aux _ _ (List.mem_map_of_mem (List.mem_finRange ⟨j, hj⟩))
    · exact Nat.zero_le _
  have hnumEx_pt : ComputableInPolyTime numEx encUnary encUnary := by
    let f (j : ℕ) : ℕ :=
      (((List.finRange σ'.numRels).filter fun i ↦ j == i.1).map fun i ↦
        (F.formulas i).numExist).headD 0
    have hf : ComputableInPolyTime f encUnary encUnary := by
      have hj := ComputableInPolyTime.id' (encIn := encUnary)
      have hml := ComputableInPolyTime.mapFilterConst (encB := encUnary) (List.finRange σ'.numRels)
        (fun i _ ↦ ComputableInPolyTime.unary_beq hj (ComputableInPolyTime.const i.1))
        (fun i _ ↦ ComputableInPolyTime.const (encOut := encUnary) (F.formulas i).numExist)
      exact (ComputableInPolyTime.headD 0).comp hml
    refine hf.of_enc_eq fun j ↦ ?_
    congr 1
    by_cases hj : j < σ'.numRels
    · have hflt : ((List.finRange σ'.numRels).filter fun i ↦ j == i.1) = [⟨j, hj⟩] := by
        have hmem : (⟨j, hj⟩ : Fin σ'.numRels) ∈
            (List.finRange σ'.numRels).filter (fun i ↦ j == i.1) := by simp
        have hnd : ((List.finRange σ'.numRels).filter fun i ↦ j == i.1).Nodup :=
          (List.nodup_finRange _).filter _
        cases h : (List.finRange σ'.numRels).filter (fun i ↦ j == i.1) with
        | nil => rw [h] at hmem; cases hmem
        | cons a as =>
          have hma : a ∈ (List.finRange σ'.numRels).filter (fun i ↦ j == i.1) := by
            rw [h]; exact List.mem_cons_self
          have ha : a = ⟨j, hj⟩ := Fin.ext ((beq_iff_eq.mp (List.mem_filter.mp hma).2).symm)
          cases as with
          | nil => rw [ha]
          | cons b bs =>
            have hmb : b ∈ (List.finRange σ'.numRels).filter (fun i ↦ j == i.1) := by
              rw [h]; exact List.mem_cons_of_mem a List.mem_cons_self
            have hb : b = ⟨j, hj⟩ := Fin.ext ((beq_iff_eq.mp (List.mem_filter.mp hmb).2).symm)
            rw [h, ha, hb] at hnd
            exact absurd List.mem_cons_self (List.nodup_cons.mp hnd).1
      dsimp only [f, numEx]; rw [hflt]; simp [hj]
    · have hflt : ((List.finRange σ'.numRels).filter fun i ↦ j == i.1) = [] :=
        List.filter_eq_nil_iff.mpr fun i _ ↦ by simp; omega
      dsimp only [f, numEx]; rw [hflt]; simp [hj]
  have hsum_list : ∀ {γ : Type} {encG : γ ↪ List Bool} {gs : γ → List (ℕ × List ℕ)},
      ComputableInPolyTime gs encG (encList (encPair encUnary (encList encUnary))) →
      ComputableInPolyTime (fun x ↦ ((gs x).map fun g ↦ numEx g.1).foldl (· + ·) 0)
        encG encUnary := by
    intro γ encG gs hgs
    have hexlist : ComputableInPolyTime (fun x ↦ (gs x).map fun g ↦ numEx g.1) encG
        (encList encUnary) :=
      (ComputableInPolyTime.map (hnumEx_pt.comp
        (ComputableInPolyTime.id' (encIn := encPair encUnary (encList encUnary))).fst')).comp hgs
    have hbd_pt : ComputableInPolyTime (fun x ↦ (gs x).length * maxEx) encG encUnary :=
      ComputableInPolyTime.unary_mul.comp
        (((ComputableInPolyTime.length_list _).comp hgs).prod (ComputableInPolyTime.const maxEx))
    refine ComputableInPolyTime.foldl' hexlist (ComputableInPolyTime.const 0)
      ComputableInPolyTime.unary_add hbd_pt.polyBounded fun x i hi ↦ ?_
    simp only [encUnary_apply, List.length_replicate]
    have hle : ∀ (ls : List ℕ), (∀ v ∈ ls, v ≤ maxEx) →
        ls.foldl (· + ·) 0 ≤ ls.length * maxEx := by
      intro ls hls
      rw [← List.sum_eq_foldl]
      induction ls with
      | nil => simp
      | cons a ls ih =>
        have ha := hls a List.mem_cons_self
        have htl := ih fun v hv ↦ hls v (List.mem_cons_of_mem a hv)
        simp only [List.sum_cons, List.length_cons, add_mul, one_mul]
        omega
    refine (hle _ fun v hv ↦ ?_).trans ?_
    · have hmem := List.mem_of_mem_take hv
      rcases List.mem_map.mp hmem with ⟨g, _, rfl⟩
      exact hnumEx_le g.1
    · have : (((gs x).map fun g ↦ numEx g.1).take i).length ≤ (gs x).length := by simp
      exact Nat.mul_le_mul_right maxEx this
  have hrawN : ComputableInPolyTime rawNRaw encInR encUnary :=
    ComputableInPolyTime.unary_add.comp (hraw.fst'.prod (hsum_list hact))
  have hattach : ComputableInPolyTime (fun raw : InR ↦ attachOffsets F raw.1 (actRaw raw)) encInR
      (encList (encPair (encPair encUnary (encList encUnary)) encUnary)) := by
    have hlen := (ComputableInPolyTime.length_list _).comp hact
    let InK := InR × ℕ
    let encInK : InK ↪ List Bool := encPair encInR encUnary
    have hk := ComputableInPolyTime.id' (encIn := encInK)
    have hgk := ComputableInPolyTime.listGetDWithInput (hact.comp hk.fst') hk.snd' (0, [])
    have htk := ComputableInPolyTime.listTakeWithInput (hact.comp hk.fst') hk.snd'
    have hoff := ComputableInPolyTime.unary_add.comp (hk.fst'.fst'.prod (hsum_list htk))
    have hbody : ComputableInPolyTime
        (fun p : InR × ℕ ↦ ((actRaw p.1).getD p.2 (0, []),
          p.1.1 + (((actRaw p.1).take p.2).map fun g ↦ numEx g.1).foldl (· + ·) 0))
        (encPair encInR encUnary)
        (encPair (encPair encUnary (encList encUnary)) encUnary) := hgk.prod hoff
    have hmap := ComputableInPolyTime.mapWithInput
      (f := fun (raw : InR) (k : ℕ) ↦ ((actRaw raw).getD k (0, []),
        raw.1 + (((actRaw raw).take k).map fun g ↦ numEx g.1).foldl (· + ·) 0))
      (ComputableInPolyTime.range.comp hlen) hbody
    have heq_att : ∀ raw : InR,
        (List.range (actRaw raw).length).map
          (fun k ↦ ((actRaw raw).getD k (0, []),
            raw.1 + (((actRaw raw).take k).map fun g ↦ numEx g.1).foldl (· + ·) 0)) =
        attachOffsets F raw.1 (actRaw raw) := fun raw ↦
      List.map_congr_left fun k _ ↦ Prod.ext rfl (congrArg (raw.1 + ·) (List.sum_eq_foldl.symm))
    exact hmap.of_enc_eq fun raw ↦ by dsimp only [Function.comp_apply]; rw [heq_att raw]
  let EncG := encPair (encPair encUnary (encList encUnary)) encUnary
  have hvarAt : ∀ (ar v : ℕ), ComputableInPolyTime
      (fun g : (ℕ × List ℕ) × ℕ ↦ varAt g.1 g.2 ar v) EncG encUnary := by
    intro ar v
    have hg := ComputableInPolyTime.id' (encIn := EncG)
    by_cases hv : v < ar
    · have hc := ComputableInPolyTime.listGetDWithInput hg.fst'.snd'
        (ComputableInPolyTime.const v) 0
      exact hc.of_enc_eq fun _ ↦ by simp [varAt, hv]
    · have hc := ComputableInPolyTime.unary_add.comp
        (hg.snd'.prod (ComputableInPolyTime.const (v - ar)))
      exact hc.of_enc_eq fun _ ↦ by simp [varAt, hv]
  have heqs : ComputableInPolyTime eqsRaw encInR (encList (encPair encUnary encUnary)) := by
    refine ComputableInPolyTime.flatMapWithInput hattach ?_
    have hp := ComputableInPolyTime.id' (encIn := encPair encInR EncG)
    refine ComputableInPolyTime.flatMapConst (List.finRange σ'.numRels) fun j _ ↦ ?_
    refine ComputableInPolyTime.ite
      (ComputableInPolyTime.unary_beq hp.snd'.fst'.fst' (ComputableInPolyTime.const j.1)) ?_
      (ComputableInPolyTime.const [])
    refine ComputableInPolyTime.mapConst (F.formulas j).eqs fun e _ ↦ ?_
    exact ((hvarAt (σ'.arity j) e.1.1).comp hp.snd').prod
      ((hvarAt (σ'.arity j) e.2.1).comp hp.snd')
  have hreps : ComputableInPolyTime repsRaw encInR (encList encUnary) :=
    computableInPolyTime_compRepNat hrawN heqs
  have hroots : ComputableInPolyTime rootsRaw encInR (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hrawN) ?_
    have hp := ComputableInPolyTime.id' (encIn := encPair encInR encUnary)
    have hru := ComputableInPolyTime.listGetDWithInput (hreps.comp hp.fst') hp.snd' 0
    exact ComputableInPolyTime.unary_beq hru hp.snd'
  have hnOut : ComputableInPolyTime nOut encInR encUnary :=
    (ComputableInPolyTime.length_list _).comp hroots
  refine computableInPolyTime_of_raw
    (computableInPolyTime_rawBuildStruct σ hnOut (eval := eval) fun r ↦ ?_)
    fun B' ↦ ?_
  · let InS := InR × List ℕ
    let encInS : InS ↪ List Bool := encPair encInR (encList encUnary)
    have hs := ComputableInPolyTime.id' (encIn := encInS)
    refine ComputableInPolyTime.anyWithInput (hattach.comp hs.fst') ?_
    let InSG := InS × ((ℕ × List ℕ) × ℕ)
    let encInSG : InSG ↪ List Bool := encPair encInS EncG
    have hsg := ComputableInPolyTime.id' (encIn := encInSG)
    refine ComputableInPolyTime.anyConst (List.finRange σ'.numRels) fun j _ ↦ ?_
    refine ptAnd
      (ComputableInPolyTime.unary_beq hsg.snd'.fst'.fst' (ComputableInPolyTime.const j.1)) ?_
    refine ComputableInPolyTime.anyConst (F.formulas j).atoms fun a _ ↦ ?_
    by_cases h : a.rel = r
    · simp only [h, ↓reduceDIte]
      refine ComputableInPolyTime.allConst (List.finRange (σ.arity r)) fun idx _ ↦ ?_
      have hvu := (hvarAt (σ'.arity j)
        (a.vars (Fin.cast (congrArg σ.arity h.symm) idx)).1).comp hsg.snd'
      have hrep_vu := ComputableInPolyTime.listGetDWithInput
        (hreps.comp hsg.fst'.fst') hvu 0
      have hnew := ComputableInPolyTime.idxOfWithInput (hroots.comp hsg.fst'.fst') hrep_vu
      have hsi := ComputableInPolyTime.listGetDWithInput hsg.fst'.snd'
        (ComputableInPolyTime.const idx.1) 0
      exact ComputableInPolyTime.unary_beq hnew hsi
    · simp only [h, ↓reduceDIte]; exact ComputableInPolyTime.const false
  · -- Prove exact semantic equality between the raw simulation and `toRaw (ppContract F B')`.
    have hact_eq : actRaw (toRaw B') =
        (activeGadgets B').map fun g ↦ (g.1.1, tupleToList g.2) := by
      simp only [actRaw, activeGadgets_eq, List.map_flatMap]
      refine List.flatMap_congr fun j _ ↦ ?_
      rw [allTuplesNat_eq_map, List.filter_map]
      have hflt : (allTuples (σ'.arity j) B'.numVerts).filter
          ((fun xs ↦ rawLookup false j.1 (σ'.arity j) (toRaw B') xs) ∘ tupleToList) =
        (allTuples (σ'.arity j) B'.numVerts).filter (fun t ↦ B'.struct.interp j t) :=
        List.filter_congr fun t _ ↦ by simp
      rw [toRaw_fst, hflt, List.map_map, List.map_map]; rfl
    have hnumEx_fin : ∀ j : Fin σ'.numRels, numEx j.1 = (F.formulas j).numExist :=
      fun j ↦ by dsimp only [numEx]; exact dite_eq_left j.2
    have hrawN_eq : rawNRaw (toRaw B') = rawN F B' := by
      dsimp only [rawNRaw]
      rw [hact_eq, toRaw_fst, rawN_eq, gadgetOffset_eq, List.take_length, List.map_map,
        ← List.sum_eq_foldl]
      exact congrArg (B'.numVerts + ·) (congrArg List.sum
        (List.map_congr_left fun g _ ↦ by
          dsimp only [Function.comp_apply]; exact hnumEx_fin g.1))
    have hatt_eq : attachOffsets F (toRaw B').1 (actRaw (toRaw B')) =
        (List.finRange (activeGadgets B').length).map fun idx ↦
          (((activeGadgets B')[idx].1.1, tupleToList (activeGadgets B')[idx].2),
           gadgetOffset F B' idx.1) := by
      refine List.ext_getElem (by simp [attachOffsets, hact_eq]) fun k h1 h2 ↦ ?_
      have hk : k < (activeGadgets B').length := by simpa using h2
      have hfr : k < (List.finRange (activeGadgets B').length).length := by simpa using h2
      have hfk : (List.finRange (activeGadgets B').length)[k]'hfr = ⟨k, hk⟩ := Fin.ext (by simp)
      rw [List.getElem_map]
      generalize (List.finRange (activeGadgets B').length)[k]'hfr = q at hfk; subst hfk
      simp only [attachOffsets, hact_eq, toRaw_fst, List.getElem_map, List.getElem_range,
        Fin.getElem_fin, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some,
        gadgetOffset_eq, ← List.map_take, List.map_map, Prod.mk.injEq, true_and]
      exact congrArg (B'.numVerts + ·) (congrArg List.sum
        (List.map_congr_left fun g _ ↦ by
          dsimp only [Function.comp_apply]; exact dite_eq_left g.1.2))
    have hvar_eq : ∀ (idx : Fin (activeGadgets B').length)
        (v : Fin (σ'.arity (activeGadgets B')[idx].1 +
          (F.formulas (activeGadgets B')[idx].1).numExist)),
        varAt ((activeGadgets B')[idx].1.1, tupleToList (activeGadgets B')[idx].2)
          (gadgetOffset F B' idx.1) (σ'.arity (activeGadgets B')[idx].1) v.1 =
        (gadgetVar F B' idx v).1 := by
      intro idx v
      refine Fin.addCases (fun s ↦ ?_) (fun k ↦ ?_) v
      · dsimp only [varAt]
        simp only [Fin.val_castAdd, ite_eq_left s.2, getD_tupleToList]
        exact (congrArg Fin.val (gadgetVar_castAdd F B' idx s)).symm
      · have hnot : ¬ (Fin.natAdd (σ'.arity (activeGadgets B')[idx].1) k).1 <
            σ'.arity (activeGadgets B')[idx].1 := by simp only [Fin.val_natAdd]; omega
        dsimp only [varAt]
        rw [ite_eq_right hnot, ← gadgetVar_val_of_ge F B' idx _ hnot]
    have heqs_eq : eqsRaw (toRaw B') = (rawEqPairs F B').map fun p ↦ (p.1.1, p.2.1) := by
      simp only [eqsRaw, hatt_eq, rawEqPairs_eq, List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun idx _ ↦ ?_
      let j₀ := (activeGadgets B')[idx].1
      have hsingle : ((List.finRange σ'.numRels).flatMap fun j ↦
          eqsForSym j ((j₀.1, tupleToList (activeGadgets B')[idx].2),
            gadgetOffset F B' idx.1)) =
          eqsForSym j₀ ((j₀.1, tupleToList (activeGadgets B')[idx].2),
            gadgetOffset F B' idx.1) := by
        have hsplit : ∀ ls : List (Fin σ'.numRels), ls.Nodup →
            (ls.flatMap fun j ↦
              eqsForSym j ((j₀.1, tupleToList (activeGadgets B')[idx].2),
                gadgetOffset F B' idx.1)) =
            if j₀ ∈ ls then eqsForSym j₀ ((j₀.1, tupleToList (activeGadgets B')[idx].2),
              gadgetOffset F B' idx.1) else [] := by
          intro ls
          induction ls with
          | nil => intro _; simp
          | cons a ls ih =>
            intro hnd
            obtain ⟨han, hnd'⟩ := List.nodup_cons.mp hnd
            simp only [List.flatMap_cons, ih hnd', List.mem_cons]
            by_cases ha : a = j₀
            · subst ha
              simp [han]
            · have hne : (j₀.1 == a.1) = false :=
                beq_false_of_ne fun h ↦ ha (Fin.ext h.symm)
              have hnot : ¬ j₀ = a := fun h ↦ ha h.symm
              dsimp only [eqsForSym]
              simp only [hne, Bool.false_eq_true, ↓reduceIte, List.nil_append, hnot, false_or]
        rw [hsplit _ (List.nodup_finRange _), ite_eq_left (List.mem_finRange j₀)]
      rw [hsingle]
      simp only [eqsForSym, beq_self_eq_true, ↓reduceIte, List.map_map]
      refine List.map_congr_left fun p _ ↦ ?_
      simp only [Function.comp_apply, j₀, hvar_eq idx p.1, hvar_eq idx p.2]
    have hreps_eq : repsRaw (toRaw B') =
        List.ofFn fun u : Fin (rawN F B') ↦ (compRep (rawEqPairs F B') u).1 := by
      simp only [repsRaw, hrawN_eq, heqs_eq, compRepNat_eq]
    have hroots_eq : rootsRaw (toRaw B') = (compRoots (rawEqPairs F B')).map Fin.val := by
      have hrange : List.range (rawN F B') = (List.finRange (rawN F B')).map Fin.val :=
        List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      simp only [rootsRaw, hreps_eq, hrawN_eq, hrange, List.filter_map, compRoots_eq_filter]
      congr 1
      refine List.filter_congr fun u _ ↦ ?_
      simp [List.getD_eq_getElem?_getD, u.2, Fin.ext_iff, beq_eq_decide]
    have hnOut_eq : nOut (toRaw B') = ppNewN F B' := by
      simp [nOut, hroots_eq, ppNewN_eq]
    rw [toRaw_eq (ppContract F B'), rawBuildStruct_eq, hnOut_eq]
    refine Prod.ext rfl (List.map_congr_left fun r _ ↦ ?_)
    refine (map_allTuplesNat_eq (σ.arity r) (ppNewN F B') (eval r (toRaw B'))
      ((ppContract F B').struct.interp r) fun s ↦ ?_).symm
    have htoNew_eq : ∀ u : Fin (rawN F B'),
        (rootsRaw (toRaw B')).idxOf ((repsRaw (toRaw B')).getD u.1 0) =
          (ppToNew F B' u).1 := by
      intro u
      have hget : (repsRaw (toRaw B')).getD u.1 0 = (compRep (rawEqPairs F B') u).1 := by
        simp [hreps_eq, List.getD_eq_getElem?_getD, u.2]
      rw [hget, hroots_eq, List.idxOf_map_of_injective Fin.val_injective]
      rfl
    simp only [eval, hatt_eq, ppContract_interp, List.any_map]
    refine listAny_congr rfl fun idx _ ↦ ?_
    let j₀ := (activeGadgets B')[idx].1
    simp only [Function.comp_apply]
    have hany_j : ((List.finRange σ'.numRels).any fun j ↦
        (j₀.1 == j.1) && (F.formulas j).atoms.any fun a ↦
          if h : a.rel = r then
            (List.finRange (σ.arity r)).all fun i ↦
              (rootsRaw (toRaw B')).idxOf ((repsRaw (toRaw B')).getD
                (varAt (j₀.1, tupleToList (activeGadgets B')[idx].2)
                  (gadgetOffset F B' idx.1) (σ'.arity j)
                  (a.vars (Fin.cast (congrArg σ.arity h.symm) i)).1) 0) ==
                (tupleToList s).getD i.1 0
          else false) =
        ((F.formulas j₀).atoms.any fun a ↦
          if h : a.rel = r then
            (List.finRange (σ.arity r)).all fun i ↦
              (rootsRaw (toRaw B')).idxOf ((repsRaw (toRaw B')).getD
                (varAt (j₀.1, tupleToList (activeGadgets B')[idx].2)
                  (gadgetOffset F B' idx.1) (σ'.arity j₀)
                  (a.vars (Fin.cast (congrArg σ.arity h.symm) i)).1) 0) ==
                (tupleToList s).getD i.1 0
          else false) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq]
      refine ⟨fun ⟨j, hj, ha⟩ ↦ ?_, fun ha ↦ ⟨j₀, rfl, ha⟩⟩
      have : j = j₀ := Fin.ext hj.symm
      subst this; exact ha
    rw [hany_j]
    refine listAny_congr rfl fun a _ ↦ ?_
    rw [atomMatchesTuple_eq]
    split_ifs with h
    · refine listAll_congr rfl fun i _ ↦ ?_
      rw [hvar_eq idx _, htoNew_eq, getD_tupleToList s i 0]
      simp [Fin.ext_iff, beq_eq_decide]
    · rfl

/-- **Theorem 5.1 (`thm:pp-definition`, `mpartition_arxiv.tex:436`, Jeavons 1998; Barto--Kozik
2017)**: if a finite Boolean relational `σ`-structure `A` primitive-positively defines a
`σ'`-structure `A'` on the same domain, then `CSP^{σ'}(A')` reduces in polynomial time to
`CSP^σ(A)`. -/
theorem thm_pp_definition {σ σ' : FinSignature} (A : FinRelStruct σ Bool)
    (A' : FinRelStruct σ' Bool) (hdom : A.numVerts = A'.numVerts)
    (hpp : A.struct.PPDefines (hdom ▸ A'.struct)) :
    PolyTimeReducible (encBoolStruct σ') (encBoolStruct σ) (CSP σ' A') (CSP σ A) := by
  rcases A with ⟨n, sA⟩
  rcases A' with ⟨n', sA'⟩
  dsimp only at hdom
  subst hdom
  let F : PPFamily σ σ' := ⟨fun j ↦ (hpp j).choose⟩
  have hF : IsPPDefinition sA sA' F := fun j t ↦ (hpp j).choose_spec t
  exact ⟨ppContract F, computableInPolyTime_ppContract F,
    fun B' ↦ ppContract_hom_iff sA sA' F hF B'⟩

end PPDefinitionPolyTime

/-! ### 2. From Directed Graphs (and Arity `ℓ ≥ 2`) to Many Relations (Section 5.1) -/

section BinaryToMany

/-- Target `(⋆, σ)`-structure `A_⋆` constructed from an `ℓ`-ary single-relation `⋆`-structure `H_⋆`
by extending `R` along the first `ℓ` coordinates of `R_0` and interpreting all `R_i` (`i > 0`) as
identically `⋆` (`eq:bi-many1`, `eq:bi-many2`, `mpartition_arxiv.tex:460-466,486-487`). -/
@[expose] def liftArityTarget (σ : FinSignature) (ℓ : ℕ) (hp : 1 ≤ σ.numRels)
    (hℓ : ℓ ≤ σ.arity ⟨0, hp⟩) (H : FinRelStruct (FinSignature.singleRelSig ℓ) PosetStar) :
    FinRelStruct σ PosetStar where
  numVerts := H.numVerts
  struct :=
    { interp := fun i t ↦
        if hi : i.1 = 0 then
          H.struct.interp 0 fun s : Fin ℓ ↦ t ⟨s.1, by
            have : i = ⟨0, hp⟩ := Fin.ext hi
            subst this; exact s.2.trans_le hℓ⟩
        else .star }

/-- Explicit primitive-positive definition (`eq:bi-many1`, `eq:bi-many2`,
`mpartition_arxiv.tex:461-466`): `(toCSP (liftStarToEmpty H))` pp-defines
`(toCSP (liftStarToEmpty (liftArityTarget σ ℓ hp hℓ H)))`. -/
theorem ppDefines_liftArityTarget_toCSP (σ : FinSignature) (ℓ : ℕ) (hp : 1 ≤ σ.numRels)
    (hℓ : ℓ ≤ σ.arity ⟨0, hp⟩) (H : FinRelStruct (FinSignature.singleRelSig ℓ) PosetStar) :
    (toCSP (liftStarToEmpty H)).struct.PPDefines
      (toCSP (liftStarToEmpty (liftArityTarget σ ℓ hp hℓ H))).struct := by
  intro j
  by_cases hj0 : j.1 / 2 = 0
  · let sym : Fin (cspSig (FinSignature.singleRelSig ℓ)).numRels :=
      ⟨j.1 % 2, by simp; omega⟩
    have harsym : (cspSig (FinSignature.singleRelSig ℓ)).arity sym = ℓ := rfl
    have hle : ℓ ≤ (cspSig σ).arity j := by
      have : (⟨j.1 / 2, by have := j.2; simp at this; omega⟩ : Fin σ.numRels) = ⟨0, hp⟩ :=
        Fin.ext hj0
      simpa [this] using hℓ
    let atom : PPAtom (cspSig (FinSignature.singleRelSig ℓ)) ((cspSig σ).arity j + 0) :=
      { rel := sym
        vars := fun s ↦ ⟨s.1, by have : s.1 < ℓ := s.2; omega⟩ }
    refine ⟨⟨0, [], [atom]⟩, fun t ↦ ?_⟩
    simp only [PPFormula.eval_iff, List.mem_nil_iff, false_implies, implies_true,
      List.mem_singleton, forall_eq, true_and]
    have hfin : (⟨j.1 / 2, by have := j.2; simp at this; omega⟩ : Fin σ.numRels) = ⟨0, hp⟩ :=
      Fin.ext hj0
    have hmod : sym.1 % 2 = j.1 % 2 := Nat.mod_mod _ 2
    have hs_div : sym.1 / 2 < 1 := Nat.div_lt_of_lt_mul sym.2
    have hj_div : j.1 / 2 < σ.numRels := Nat.div_lt_of_lt_mul j.2
    have hsym0 : (⟨sym.1 / 2, hs_div⟩ : Fin 1) = 0 := Fin.eq_zero _
    have heq_val : ∀ ext : Fin 0 → Fin H.numVerts,
        (toCSP (liftStarToEmpty H)).struct.interp sym (Fin.append t ext ∘ atom.vars) =
          (toCSP (liftStarToEmpty (liftArityTarget σ ℓ hp hℓ H))).struct.interp j t := by
      intro ext
      have hLHS : H.struct.interp ⟨sym.1 / 2, hs_div⟩ (Fin.append t ext ∘ atom.vars) =
          (liftArityTarget σ ℓ hp hℓ H).struct.interp ⟨j.1 / 2, hj_div⟩ t := by
        dsimp only [liftArityTarget]
        rw [hsym0, dite_eq_left hj0]
        congr 1; funext s
        have hs : s.1 < (cspSig σ).arity j := s.2.trans_le hle
        exact Fin.append_left t ext ⟨s.1, hs⟩
      let vL := (posetStarEmbedEmpty
        (H.struct.interp ⟨sym.1 / 2, hs_div⟩ (Fin.append t ext ∘ atom.vars))).toBoolPair
      let vR := (posetStarEmbedEmpty
        ((liftArityTarget σ ℓ hp hℓ H).struct.interp ⟨j.1 / 2, hj_div⟩ t)).toBoolPair
      have hv : vL = vR := by dsimp only [vL, vR]; rw [hLHS]
      change (if sym.1 % 2 = 0 then vL.1 else vL.2) = (if j.1 % 2 = 0 then vR.1 else vR.2)
      rw [hmod, hv]
    exact ⟨fun heq ↦ ⟨Fin.elim0, (heq_val Fin.elim0).trans heq⟩,
      fun ⟨ext, heq⟩ ↦ (heq_val ext).symm.trans heq⟩
  · refine ⟨⟨0, [], []⟩, fun t ↦ ?_⟩
    simp only [PPFormula.eval_iff, List.mem_nil_iff, false_implies, implies_true, and_self,
      exists_const, iff_true]
    have hj_div : j.1 / 2 < σ.numRels := Nat.div_lt_of_lt_mul j.2
    let vR := (liftArityTarget σ ℓ hp hℓ H).struct.interp ⟨j.1 / 2, hj_div⟩ t
    have hvR : vR = .star := by dsimp only [vR, liftArityTarget]; exact dite_eq_right hj0
    change (if j.1 % 2 = 0 then (posetStarEmbedEmpty vR).toBoolPair.1
      else (posetStarEmbedEmpty vR).toBoolPair.2) = true
    rw [hvR]
    have hst : (posetStarEmbedEmpty PosetStar.star).toBoolPair = (true, true) := rfl
    rw [hst]; split_ifs <;> rfl

/-- Explicit converse primitive-positive definition (`eq:many-bi`, `mpartition_arxiv.tex:468-470`):
for `H.numVerts ≥ 1` (or `σ.arity 0 = ℓ`), `(toCSP (liftStarToEmpty (liftArityTarget σ ℓ hp hℓ H)))`
also pp-defines `(toCSP (liftStarToEmpty H))`. -/
theorem ppDefines_from_liftArityTarget_toCSP (σ : FinSignature) (ℓ : ℕ) (hp : 1 ≤ σ.numRels)
    (hℓ : ℓ ≤ σ.arity ⟨0, hp⟩) (H : FinRelStruct (FinSignature.singleRelSig ℓ) PosetStar)
    (hne : 1 ≤ H.numVerts) :
    (toCSP (liftStarToEmpty (liftArityTarget σ ℓ hp hℓ H))).struct.PPDefines
      (toCSP (liftStarToEmpty H)).struct := by
  intro j
  let k₀ := σ.arity ⟨0, hp⟩
  let sym : Fin (cspSig σ).numRels := ⟨j.1 % 2, by simp; omega⟩
  have harsym : (cspSig σ).arity sym = k₀ := by
    change σ.arity ⟨(j.1 % 2) / 2, _⟩ = σ.arity ⟨0, hp⟩
    congr 1; apply Fin.ext; dsimp [sym]; omega
  have harj : (cspSig (FinSignature.singleRelSig ℓ)).arity j = ℓ := rfl
  let atom : PPAtom (cspSig σ) ((cspSig (FinSignature.singleRelSig ℓ)).arity j + (k₀ - ℓ)) :=
    { rel := sym
      vars := fun s ↦ ⟨s.1, by have : s.1 < k₀ := harsym ▸ s.2; dsimp [harj]; omega⟩ }
  refine ⟨⟨k₀ - ℓ, [], [atom]⟩, fun t ↦ ?_⟩
  simp only [PPFormula.eval_iff, List.mem_nil_iff, false_implies, implies_true,
    List.mem_singleton, forall_eq, true_and]
  have hsym_div : sym.1 / 2 = 0 := by dsimp [sym]; omega
  have hsym_mod : sym.1 % 2 = j.1 % 2 := by dsimp [sym]; omega
  have hs_div : sym.1 / 2 < σ.numRels := Nat.div_lt_of_lt_mul sym.2
  have hj_div : j.1 / 2 < 1 := Nat.div_lt_of_lt_mul j.2
  have hj0 : (⟨j.1 / 2, hj_div⟩ : Fin 1) = 0 := Fin.eq_zero _
  have heq_val : ∀ ys : Fin (k₀ - ℓ) → Fin H.numVerts,
      (toCSP (liftStarToEmpty (liftArityTarget σ ℓ hp hℓ H))).struct.interp sym
        (Fin.append t ys ∘ atom.vars) =
      (toCSP (liftStarToEmpty H)).struct.interp j t := by
    intro ys
    let xL := (liftArityTarget σ ℓ hp hℓ H).struct.interp ⟨sym.1 / 2, hs_div⟩
      (Fin.append t ys ∘ atom.vars)
    let xR := H.struct.interp ⟨j.1 / 2, hj_div⟩ t
    have hxLR : xL = xR := by
      dsimp only [xL, xR, liftArityTarget]
      rw [dite_eq_left hsym_div, hj0]
      congr 1; funext s
      have hs : s.1 < (cspSig (FinSignature.singleRelSig ℓ)).arity j := s.2
      exact Fin.append_left t ys ⟨s.1, hs⟩
    change (if sym.1 % 2 = 0 then (posetStarEmbedEmpty xL).toBoolPair.1
        else (posetStarEmbedEmpty xL).toBoolPair.2) =
      (if j.1 % 2 = 0 then (posetStarEmbedEmpty xR).toBoolPair.1
        else (posetStarEmbedEmpty xR).toBoolPair.2)
    rw [hsym_mod, hxLR]
  exact ⟨fun htrue ↦ ⟨fun _ ↦ ⟨0, hne⟩, (heq_val _).trans htrue⟩,
    fun ⟨ys, htrue⟩ ↦ (heq_val ys).symm.trans htrue⟩

/-- Forward instance reduction `G_⋆ ↦ B_⋆` from `MP_⋆^{σ_ℓ}(H_⋆)` to `MP_⋆^σ(A_⋆)`. -/
@[expose] def liftArityForward (σ : FinSignature) (ℓ : ℕ) (hp : 1 ≤ σ.numRels)
    (hℓ : ℓ ≤ σ.arity ⟨0, hp⟩) (G : FinRelStruct (FinSignature.singleRelSig ℓ) PosetStar) :
    FinRelStruct σ PosetStar where
  numVerts := G.numVerts
  struct :=
    { interp := fun i t ↦
        if hi : i.1 = 0 then
          G.struct.interp 0 fun s : Fin ℓ ↦ t ⟨s.1, by
            have : i = ⟨0, hp⟩ := Fin.ext hi
            subst this; exact s.2.trans_le hℓ⟩
        else .zero }

/-- Backward instance reduction `B_⋆ ↦ G_⋆` from `MP_⋆^σ(A_⋆)` to `MP_⋆^{σ_ℓ}(H_⋆)`, projecting
`R_0^{B_⋆}` onto its first `ℓ` coordinates via the nonempty `PosetStar`-join (equivalently
`ofCSP (ppContract F (toCSP B_⋆))`, `mpartition_arxiv.tex:478-483`). -/
@[expose] def liftArityBackward (σ : FinSignature) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hp : 1 ≤ σ.numRels)
    (hℓ : ℓ ≤ σ.arity ⟨0, hp⟩) (B : FinRelStruct σ PosetStar) :
    FinRelStruct (FinSignature.singleRelSig ℓ) PosetStar where
  numVerts := B.numVerts
  struct :=
    { interp := fun _ t ↦
        let k₀ := σ.arity ⟨0, hp⟩
        let pad (ext : Fin (k₀ - ℓ) → Fin B.numVerts) (s : Fin k₀) : Fin B.numVerts :=
          if hs : s.1 < ℓ then t ⟨s.1, hs⟩ else ext ⟨s.1 - ℓ, by omega⟩
        let dflt : Fin k₀ → Fin B.numVerts := pad (fun _ ↦ t ⟨0, hℓ1⟩)
        (allTuples (k₀ - ℓ) B.numVerts).foldl
          (fun acc ext ↦ acc ⊔ B.struct.interp ⟨0, hp⟩ (pad ext))
          (B.struct.interp ⟨0, hp⟩ dflt) }

private theorem foldl_sup_le_iff {α P : Type*} [SemilatticeSup P] (ls : List α) (f : α → P)
    (init c : P) : ls.foldl (fun acc x ↦ acc ⊔ f x) init ≤ c ↔ init ≤ c ∧ ∀ x ∈ ls, f x ≤ c := by
  induction ls generalizing init with
  | nil => simp
  | cons a ls ih =>
    simp only [List.foldl_cons, ih, sup_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

/-- Polynomial-time equivalence `MP_⋆^{σ_ℓ}(H_⋆) ≡_P MP_⋆^σ(liftArityTarget σ ℓ hp hℓ H_⋆)` for any
`ℓ ≥ 1` (in particular `ℓ = 2` and any `ℓ ≥ 2`, `mpartition_arxiv.tex:450,486-487`). -/
theorem thm_arity_to_many (σ : FinSignature) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hp : 1 ≤ σ.numRels)
    (hℓ : ℓ ≤ σ.arity ⟨0, hp⟩) :
    (ComputableInPolyTime (liftArityTarget σ ℓ hp hℓ)
      (encStar (FinSignature.singleRelSig ℓ)) (encStar σ)) ∧
    (∀ H : FinRelStruct (FinSignature.singleRelSig ℓ) PosetStar,
      PolyTimeEquiv (encStar (FinSignature.singleRelSig ℓ)) (encStar σ)
        (MPStar (FinSignature.singleRelSig ℓ) H) (MPStar σ (liftArityTarget σ ℓ hp hℓ H))) := by
  have hpt_mk : ∀ (fill : PosetStar),
      ComputableInPolyTime
        (fun G : FinRelStruct (FinSignature.singleRelSig ℓ) PosetStar ↦
          ({ numVerts := G.numVerts
             struct := { interp := fun i t ↦
               if hi : i.1 = 0 then
                 G.struct.interp 0 fun s : Fin ℓ ↦ t ⟨s.1, by
                   have : i = ⟨0, hp⟩ := Fin.ext hi; subst this; exact s.2.trans_le hℓ⟩
               else fill } } : FinRelStruct σ PosetStar))
        (encStar (FinSignature.singleRelSig ℓ)) (encStar σ) := by
    intro fill
    let mkStruct (G : FinRelStruct (FinSignature.singleRelSig ℓ) PosetStar) :
        FinRelStruct σ PosetStar :=
      { numVerts := G.numVerts
        struct := { interp := fun i t ↦
          if hi : i.1 = 0 then
            G.struct.interp 0 fun s : Fin ℓ ↦ t ⟨s.1, by
              have : i = ⟨0, hp⟩ := Fin.ext hi; subst this; exact s.2.trans_le hℓ⟩
          else fill } }
    let eval (i : Fin σ.numRels) (raw : ℕ × List (List PosetStar)) (xs : List ℕ) : PosetStar :=
      if i.1 = 0 then rawLookup .zero 0 ℓ raw (xs.take ℓ) else fill
    refine computableInPolyTime_of_raw
      (computableInPolyTime_rawBuildStruct σ
        (ComputableInPolyTime.id' (encIn := encRaw encPosetStar)).fst' (eval := eval) fun i ↦ ?_)
      fun G ↦ toRaw_eq_rawBuildStruct mkStruct (fun X ↦ (toRaw X).1)
        (fun i X xs ↦ eval i (toRaw X) xs) (fun _ ↦ rfl) (fun X i t ↦ ?_) G
    · have hp' := ComputableInPolyTime.id'
        (encIn := encPair (encRaw encPosetStar) (encList encUnary))
      by_cases hi : i.1 = 0
      · have htk := ComputableInPolyTime.listTakeWithInput hp'.snd'
          (ComputableInPolyTime.const ℓ)
        exact (computableInPolyTime_rawLookup PosetStar.zero 0 ℓ hp'.fst' htk).of_enc_eq
          fun _ ↦ by simp [eval, hi]
      · exact (ComputableInPolyTime.const (encOut := encPosetStar) fill).of_enc_eq
          fun _ ↦ by simp [eval, hi]
    · dsimp only [eval, mkStruct]
      split_ifs with hi
      · have htk : (tupleToList t).take ℓ = tupleToList (fun s : Fin ℓ ↦ t ⟨s.1, by
            have : i = ⟨0, hp⟩ := Fin.ext hi; subst this; exact s.2.trans_le hℓ⟩) := by
          have : ℓ ≤ σ.arity i := by have : i = ⟨0, hp⟩ := Fin.ext hi; subst this; exact hℓ
          refine List.ext_getElem (by simp; omega) fun s h1 h2 ↦ by
            rw [List.getElem_take, getElem_tupleToList, getElem_tupleToList]
        rw [htk]
        exact rawLookup_toRaw .zero X 0 _
      · rfl
  refine ⟨hpt_mk .star, fun H ↦ ⟨⟨liftArityForward σ ℓ hp hℓ, hpt_mk .zero, fun G ↦ ?_⟩, ?_⟩⟩
  · -- Forward correctness: `G → H ↔ liftArityForward G → liftArityTarget H`.
    constructor
    · rintro ⟨f⟩
      refine ⟨⟨f, fun i t ↦ ?_⟩⟩
      dsimp [liftArityForward, liftArityTarget]
      split_ifs with hi
      · exact f.map_rel 0 _
      · exact le_top
    · rintro ⟨f⟩
      let f0 : Fin G.numVerts → Fin H.numVerts := f
      refine ⟨⟨f0, fun r (t : Fin ℓ → Fin G.numVerts) ↦ ?_⟩⟩
      obtain rfl : r = 0 := Fin.eq_zero r
      let t' : Fin (σ.arity ⟨0, hp⟩) → Fin G.numVerts := fun s ↦
        if hs : s.1 < ℓ then t ⟨s.1, hs⟩ else t ⟨0, hℓ1⟩
      have hrel : G.struct.interp 0 (fun s : Fin ℓ ↦ t' ⟨s.1, s.2.trans_le hℓ⟩) ≤
          H.struct.interp 0 (fun s : Fin ℓ ↦ f0 (t' ⟨s.1, s.2.trans_le hℓ⟩)) :=
        f.map_rel ⟨0, hp⟩ t'
      have hsub : (fun s : Fin ℓ ↦ t' ⟨s.1, s.2.trans_le hℓ⟩) = t :=
        funext fun s ↦ dite_eq_left s.2
      have hsubf : (fun s : Fin ℓ ↦ f0 (t' ⟨s.1, s.2.trans_le hℓ⟩)) = f0 ∘ t :=
        funext fun s ↦ congrArg f0 (dite_eq_left s.2)
      rwa [hsub, hsubf] at hrel
  · -- Backward reduction: `liftArityBackward`.
    let k₀ := σ.arity ⟨0, hp⟩
    have hpt_back : ComputableInPolyTime (liftArityBackward σ ℓ hℓ1 hp hℓ)
        (encStar σ) (encStar (FinSignature.singleRelSig ℓ)) := by
      let eval (_ : Fin 1) (raw : ℕ × List (List PosetStar)) (xs : List ℕ) : PosetStar :=
        let init := rawLookup .zero 0 k₀ raw
          (xs.take ℓ ++ List.replicate (k₀ - ℓ) (xs.headD 0))
        (allTuplesNat (k₀ - ℓ) raw.1).foldl
          (fun acc ext ↦ acc ⊔ rawLookup .zero 0 k₀ raw (xs.take ℓ ++ ext)) init
      refine computableInPolyTime_of_raw
        (computableInPolyTime_rawBuildStruct (FinSignature.singleRelSig ℓ)
          (ComputableInPolyTime.id' (encIn := encRaw encPosetStar)).fst' (eval := eval) fun r ↦ ?_)
        fun B ↦ toRaw_eq_rawBuildStruct (liftArityBackward σ ℓ hℓ1 hp hℓ)
          (fun X ↦ (toRaw X).1) (fun r X xs ↦ eval r (toRaw X) xs)
          (fun _ ↦ rfl) (fun B r (t : Fin ℓ → Fin B.numVerts) ↦ ?_) B
      · let InT := (ℕ × List (List PosetStar)) × List ℕ
        let encInT : InT ↪ List Bool := encPair (encRaw encPosetStar) (encList encUnary)
        have hp' := ComputableInPolyTime.id' (encIn := encInT)
        have htk := ComputableInPolyTime.listTakeWithInput hp'.snd'
          (ComputableInPolyTime.const ℓ)
        have hhd0 : ComputableInPolyTime (fun xs : List ℕ ↦ xs.headD 0)
            (encList encUnary) encUnary := ComputableInPolyTime.headD 0
        have hhd := hhd0.comp hp'.snd'
        have hpad : ComputableInPolyTime
            (fun p : InT ↦ List.replicate (k₀ - ℓ) (p.2.headD 0)) encInT (encList encUnary) :=
          ComputableInPolyTime.replicate (ComputableInPolyTime.const (k₀ - ℓ)) hhd
        have hinit := computableInPolyTime_rawLookup PosetStar.zero 0 k₀ hp'.fst'
          (ComputableInPolyTime.listAppend' htk hpad)
        have hexts := computableInPolyTime_allTuplesNat hp'.fst'.fst' (k₀ - ℓ)
        have hstep : ComputableInPolyTime
            (fun q : (InT × PosetStar) × List ℕ ↦
              q.1.2 ⊔ rawLookup .zero 0 k₀ q.1.1.1 (q.1.1.2.take ℓ ++ q.2))
            (encPair (encPair encInT encPosetStar) (encList encUnary)) encPosetStar := by
          have hq := ComputableInPolyTime.id'
            (encIn := encPair (encPair encInT encPosetStar) (encList encUnary))
          have hlook := computableInPolyTime_rawLookup PosetStar.zero 0 k₀
            hq.fst'.fst'.fst'
            (ComputableInPolyTime.listAppend' (htk.comp hq.fst'.fst') hq.snd')
          have hsup : ComputableInPolyTime (fun z : PosetStar × PosetStar ↦ z.1 ⊔ z.2)
              (encPair encPosetStar encPosetStar) encPosetStar :=
            ComputableInPolyTime.of_finite _
          exact hsup.comp (hq.fst'.snd'.prod hlook)
        exact ComputableInPolyTime.foldlWith hp' hexts hinit hstep
          (B := fun _ ↦ 2) (ComputableInPolyTime.const 2).polyBounded
          fun _ _ _ ↦ by
            generalize (((allTuplesNat (k₀ - ℓ) _).take _).foldl _ _) = v
            cases v <;> simp
      · dsimp only [eval, liftArityBackward]
        have hpad_list : ∀ ext : Fin (k₀ - ℓ) → Fin B.numVerts,
            (tupleToList t).take ℓ ++ tupleToList ext =
              tupleToList (fun s : Fin k₀ ↦
                if hs : s.1 < ℓ then t ⟨s.1, hs⟩ else ext ⟨s.1 - ℓ, by omega⟩) := by
          intro ext
          have htk : (tupleToList t).take ℓ = tupleToList t :=
            List.take_of_length_le (by simp)
          rw [htk]
          refine List.ext_getElem (by simp; omega) fun s h1 h2 ↦ ?_
          by_cases hs : s < ℓ
          · rw [List.getElem_append_left (by simp [hs])]
            simp [hs]
          · rw [List.getElem_append_right (by simp; omega)]
            simp [hs]
        have hrep : List.replicate (k₀ - ℓ) ((tupleToList t).headD 0) =
            tupleToList (fun _ : Fin (k₀ - ℓ) ↦ t ⟨0, hℓ1⟩) := by
          have h0lt : 0 < (tupleToList t).length := by simp; omega
          have hhd : (tupleToList t).headD 0 = (t ⟨0, hℓ1⟩).1 := by
            cases htl : tupleToList t with
            | nil => simp [htl] at h0lt
            | cons a as =>
              have ha : (tupleToList t)[0]'h0lt = a := by simp [htl]
              rw [List.headD_cons, ← ha, getElem_tupleToList]
          rw [hhd]
          refine List.ext_getElem (by simp) fun _ _ _ ↦ by simp
        rw [hrep, hpad_list, rawLookup_toRaw .zero B ⟨0, hp⟩, allTuplesNat_eq_map, List.foldl_map]
        have hcongr : ∀ (ls : List (Fin (k₀ - ℓ) → Fin B.numVerts)) (acc : PosetStar),
            ls.foldl (fun a ext ↦
              a ⊔ rawLookup .zero 0 k₀ (toRaw B) ((tupleToList t).take ℓ ++ tupleToList ext)) acc =
            ls.foldl (fun a ext ↦
              a ⊔ B.struct.interp ⟨0, hp⟩ (fun s : Fin k₀ ↦
                if hs : s.1 < ℓ then t ⟨s.1, hs⟩ else ext ⟨s.1 - ℓ, by omega⟩)) acc := by
          intro ls
          induction ls with
          | nil => intro acc; rfl
          | cons e ls ih =>
            intro acc
            simp only [List.foldl_cons, hpad_list e]
            rw [rawLookup_toRaw .zero B ⟨0, hp⟩, ih]
        exact hcongr _ _
    refine ⟨liftArityBackward σ ℓ hℓ1 hp hℓ, hpt_back, fun B ↦ ?_⟩
    constructor
    · rintro ⟨f⟩
      let f0 : Fin B.numVerts → Fin H.numVerts := f
      refine ⟨⟨f0, fun r (t : Fin ℓ → Fin B.numVerts) ↦ ?_⟩⟩
      obtain rfl : r = 0 := Fin.eq_zero r
      change (allTuples (k₀ - ℓ) B.numVerts).foldl _ _ ≤ H.struct.interp 0 (f0 ∘ t)
      rw [foldl_sup_le_iff]
      have hpad : ∀ ext : Fin (k₀ - ℓ) → Fin B.numVerts,
          B.struct.interp ⟨0, hp⟩ (fun s : Fin k₀ ↦
            if hs : s.1 < ℓ then t ⟨s.1, hs⟩ else ext ⟨s.1 - ℓ, by omega⟩) ≤
          H.struct.interp 0 (f0 ∘ t) := by
        intro ext
        let pad : Fin k₀ → Fin B.numVerts := fun s ↦
          if hs : s.1 < ℓ then t ⟨s.1, hs⟩ else ext ⟨s.1 - ℓ, by omega⟩
        have hrel : B.struct.interp ⟨0, hp⟩ pad ≤
            H.struct.interp 0 (fun s : Fin ℓ ↦ f0 (pad ⟨s.1, s.2.trans_le hℓ⟩)) :=
          f.map_rel ⟨0, hp⟩ pad
        have hsub : (fun s : Fin ℓ ↦ f0 (pad ⟨s.1, s.2.trans_le hℓ⟩)) = f0 ∘ t :=
          funext fun s ↦ congrArg f0 (dite_eq_left s.2)
        rwa [hsub] at hrel
      exact ⟨hpad (fun _ ↦ t ⟨0, hℓ1⟩), fun ext _ ↦ hpad ext⟩
    · rintro ⟨f⟩
      let f0 : Fin B.numVerts → Fin H.numVerts := f
      refine ⟨⟨f0, fun i (t : Fin (σ.arity i) → Fin B.numVerts) ↦ ?_⟩⟩
      dsimp only [liftArityTarget]
      split_ifs with hi
      · have hiz : i = ⟨0, hp⟩ := Fin.ext hi
        subst hiz
        let t₀ : Fin ℓ → Fin B.numVerts := fun s ↦ t ⟨s.1, s.2.trans_le hℓ⟩
        let ext : Fin (k₀ - ℓ) → Fin B.numVerts := fun s ↦ t ⟨ℓ + s.1, by omega⟩
        have hrel := f.map_rel 0 t₀
        dsimp only [liftArityBackward] at hrel
        rw [foldl_sup_le_iff] at hrel
        have hstep := hrel.2 ext (mem_allTuples _ _ ext)
        have hteq : (fun s : Fin k₀ ↦
            if hs : s.1 < ℓ then t₀ ⟨s.1, hs⟩ else ext ⟨s.1 - ℓ, by omega⟩) = t :=
          funext fun s ↦ by
            by_cases hs : s.1 < ℓ
            · exact dite_eq_left hs
            · rw [dite_eq_right hs]
              exact congrArg t (Fin.ext (Nat.add_sub_of_le (not_lt.mp hs)))
        rwa [hteq] at hstep
      · exact le_top

/-- **Theorem 5.2 (`thm:binary-to-many`, `mpartition_arxiv.tex:450`)**: for any finite signature
`σ` with `1 ≤ σ.numRels` and `2 ≤ σ.arity 0`, for every `⋆`-graph `H_⋆` the `(⋆, σ)`-structure
`A_⋆ = liftArityTarget σ 2 hp h2 H_⋆` (constructible in polynomial time) satisfies
`MP_⋆(H_⋆) ≡_P MP_⋆^σ(A_⋆)`. -/
theorem thm_binary_to_many (σ : FinSignature) (hp : 1 ≤ σ.numRels)
    (h2 : 2 ≤ σ.arity ⟨0, hp⟩) :
    FamilyPolyTimeEmbeds
      (encStar FinSignature.dirGraphSig) (encStar FinSignature.dirGraphSig)
        MPStarGraph (fun _ ↦ True)
      (encStar σ) (encStar σ) (MPStar σ) (fun _ ↦ True) := by
  obtain ⟨hpt, heq⟩ := thm_arity_to_many σ 2 (by decide) hp h2
  exact ⟨liftArityTarget σ 2 hp h2, hpt, fun H _ ↦ ⟨trivial, heq H⟩⟩

/-- Dichotomy transfer corollary of Theorem 5.2 (`mpartition_arxiv.tex:443-444`): if `MP_⋆^σ` has a
`P`/`NP`-complete dichotomy (with `σ.numRels ≥ 1` and `σ.arity 0 ≥ 2`), then `MP_⋆` on graphs has a
`P`/`NP`-complete dichotomy. -/
theorem hasPNPDichotomy_mpStarGraph_of_many (σ : FinSignature) (hp : 1 ≤ σ.numRels)
    (h2 : 2 ≤ σ.arity ⟨0, hp⟩) (hd : HasPNPDichotomy (encStar σ) (MPStar σ)) :
    HasPNPDichotomy (encStar FinSignature.dirGraphSig) MPStarGraph :=
  (thm_binary_to_many σ hp h2).hasPNPDichotomy hd

end BinaryToMany

end Papers.arxiv_2107_13809
