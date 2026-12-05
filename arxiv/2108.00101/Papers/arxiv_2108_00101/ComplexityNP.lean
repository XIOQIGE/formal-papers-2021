module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margaret-Ellen Messinger, Spencer Yarnell,
   "The Pyro game: a slow intelligent fire", arXiv:2108.00101, https://arxiv.org/abs/2108.00101.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.ExactThreeCover.Defs
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import Papers.arxiv_2108_00101.Complexity

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.ExactThreeCover.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Nat.Choose.Basic

/-!
# Polynomial-Time Computability and $\mathrm{NP}$-Hardness of the Pyro Game

Establishes injectivity of `encodePyroInstance`, deterministic polynomial-time computability of
the bipartite X3C-to-PYRO reduction `x3cToPyro` under `(encodeExactThreeCover,
encodePyroInstance)`, polynomial-time many-one reductions from
`Computability.canonicalExactThreeCoverLanguage` to `bipartitePyroLanguage` and `pyroLanguage`,
and $\mathrm{NP}$-hardness of both `bipartitePyroLanguage` and `pyroLanguage` under
standard Lean axioms (Theorem `\ref{thm:complexity}`).

## Main declarations

- `encodePyroInstance_injective`: injectivity of the bit/unary encoding `encodePyroInstance`.
- `computableInPolyTime_x3cToPyro`: `x3cToPyro` is computable in deterministic polynomial time.
- `polyTimeManyOneReducible_x3c_bipartitePyro`: X3C reduces in polynomial time to bipartite `PYRO`.
- `polyTimeManyOneReducible_x3c_pyro`: X3C reduces in polynomial time to general `PYRO`.
- `bipartitePyroLanguage_isNPHard`: `PYRO` restricted to bipartite graphs is $\mathrm{NP}$-hard.
- `pyroLanguage_isNPHard`: `PYRO` on general graphs is $\mathrm{NP}$-hard.

## Source correspondence

- `NewFFandPyro.tex` (`arXiv:2108.00101`): $\mathrm{NP}$-hardness of `PYRO` on bipartite graphs.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_00101

open Computability

/-! ### Section 1: Injectivity of `encodePyroInstance` -/

private lemma encodeProdList_injective {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  rw [encodeProdList_apply, encodeProdList_apply] at h
  have hL := congrArg (List.filterMap Sum.getLeft?) h
  have hR := congrArg (List.filterMap Sum.getRight?) h
  simp only [List.filterMap_append, List.filterMap_map] at hL hR
  have hl : ∀ l : List αΓ, l.filterMap (Sum.getLeft? ∘ (Sum.inl : αΓ → αΓ ⊕ βΓ)) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons, Function.comp_apply, Sum.getLeft?_inl]; rw [ih]
  have hlr : ∀ l : List βΓ, l.filterMap (Sum.getLeft? ∘ (Sum.inr : βΓ → αΓ ⊕ βΓ)) = [] := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons, Function.comp_apply, Sum.getLeft?_inr]; rw [ih]
  have hr : ∀ l : List βΓ, l.filterMap (Sum.getRight? ∘ (Sum.inr : βΓ → αΓ ⊕ βΓ)) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons, Function.comp_apply, Sum.getRight?_inr]; rw [ih]
  have hrl : ∀ l : List αΓ, l.filterMap (Sum.getRight? ∘ (Sum.inl : αΓ → αΓ ⊕ βΓ)) = [] := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons, Function.comp_apply, Sum.getRight?_inl]; rw [ih]
  rw [hl, hlr, List.append_nil, hl, hlr, List.append_nil] at hL
  rw [hrl, hr, List.nil_append, hrl, hr, List.nil_append] at hR
  exact Prod.ext (ha hL) (hb hR)

private lemma unaryUnit_injective : Function.Injective unaryUnit := by
  intro a b h
  have hl := congrArg List.length h
  simpa [length_unaryUnit] using hl

/-- The bit/unary encoding `encodePyroInstance` is injective. -/
theorem encodePyroInstance_injective : Function.Injective encodePyroInstance := by
  intro I₁ I₂ h
  rw [encodePyroInstance_def, encodePyroInstance_def] at h
  exact encodeProdList_injective
    (encodeProdList_injective SimpleGraph.encodeFinGraph_injective unaryUnit_injective)
    unaryUnit_injective h

/-! ### Section 2: Local Polynomial-Time Combinators and List Helpers -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma pnat [Finite αΓ] (n : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun _ ↦ n) := computableInPolyTime_const ea unaryUnit n

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pne {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≠ g x)) :=
  (peq hf hg).not.of_eq fun x ↦ by simp

private lemma of_encode_eq {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

private lemma of_target_encode_eq {eb₁ eb₂ : β → List βΓ} {f : α → β}
    (hf : ComputableInPolyTime ea eb₁ f) (heq : ∀ y, eb₂ y = eb₁ y) :
    ComputableInPolyTime ea eb₂ f := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq (f a)] using M.outputsFun a }⟩

end LocalCombinators

private lemma map_finRange_eq_range {α : Type*} (n : ℕ) (f : Fin n → α) (g : ℕ → α)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_finRange] at hi
  simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
  exact h ⟨i, hi⟩

private lemma flatMap_eq_flatten_map {α β : Type*} (l : List α) (f : α → List β) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private lemma flatMap_finRange_eq_range {α : Type*} (n : ℕ) (f : Fin n → List α)
    (g : ℕ → List α) (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  rw [flatMap_eq_flatten_map, flatMap_eq_flatten_map, map_finRange_eq_range n f g h]

private lemma length_filter_range_lt_of_true {P : ℕ → Bool} {p N : ℕ} (hpN : p < N)
    (hP : P p = true) :
    ((List.range p).filter P).length < ((List.range N).filter P).length := by
  have h1 : ((List.range p).filter P).length + 1 = ((List.range (p + 1)).filter P).length := by
    simp [List.range_succ, List.filter_append, hP]
  have h2 : ∀ k, ((List.range (p + 1)).filter P).length ≤
      ((List.range (p + 1 + k)).filter P).length := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hstep : ((List.range (p + 1 + k)).filter P).length ≤
          ((List.range (p + 1 + k + 1)).filter P).length := by
        rw [List.range_succ, List.filter_append, List.length_append]
        exact Nat.le_add_right _ _
      exact ih.trans (by simpa [Nat.add_assoc] using hstep)
  have h3 := h2 (N - (p + 1))
  rw [show p + 1 + (N - (p + 1)) = N by omega] at h3
  omega

private lemma match_filter_range_eq_any (N : ℕ) (P Q : ℕ → Bool) (k : ℕ) :
    (match ((List.range N).filter P)[k]? with | none => false | some p => Q p) =
      (List.range N).any
        (fun p ↦ P p && decide (((List.range p).filter P).length = k) && Q p) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.range_succ, List.filter_append, List.any_append, List.any_cons, List.any_nil,
      Bool.or_false]
    cases hPN : P N
    · simp [hPN, ih]
    · simp only [List.filter_cons, hPN, List.filter_nil, ↓reduceIte, Bool.true_and]
      set L := (List.range N).filter P
      by_cases hlt : k < L.length
      · rw [List.getElem?_append_left hlt]
        have hne : decide (L.length = k) = false := by simp; omega
        simp [ih, L, hne]
      · by_cases heq : k = L.length
        · subst heq
          rw [List.getElem?_append_right le_rfl]
          simp only [Nat.sub_self, List.getElem?_cons_zero]
          have hfalse : (List.range N).any
              (fun p ↦ P p && decide (((List.range p).filter P).length = L.length) && Q p) =
              false := by
            rw [List.any_eq_false]
            intro p hp
            simp only [List.mem_range] at hp
            cases hPp : P p with
            | false => simp
            | true =>
              have hlt' := length_filter_range_lt_of_true hp hPp
              have hne : decide (((List.range p).filter P).length = L.length) = false := by
                simp only [decide_eq_false_iff_not]; exact Nat.ne_of_lt hlt'
              simp [hne]
          simp [hfalse]
        · rw [List.getElem?_append_right (by omega)]
          have hnone : ([N] : List ℕ)[k - L.length]? = none := by
            apply List.getElem?_eq_none; simp; omega
          rw [hnone]
          have hneN : decide (L.length = k) = false := by simp; omega
          have hfalse : (List.range N).any
              (fun p ↦ P p && decide (((List.range p).filter P).length = k) && Q p) = false := by
            rw [List.any_eq_false]
            intro p hp
            simp only [List.mem_range] at hp
            cases hPp : P p with
            | false => simp
            | true =>
              have hlt' : ((List.range p).filter P).length < L.length :=
                length_filter_range_lt_of_true hp hPp
              have hne : decide (((List.range p).filter P).length = k) = false := by
                simp only [decide_eq_false_iff_not]; omega
              simp [hne]
          simp [hfalse, hneN]

/-! ### Section 3: Polynomial-Time Computability of `x3cToPyro` -/

private lemma computableInPolyTime_x3cPairDisjBool :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeExactThreeCover unaryUnit) unaryUnit) encodeBool
      (fun q ↦ x3cPairDisjBool q.1.1 q.1.2 q.2) := by
  let enc1 := encodeProdList encodeExactThreeCover unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hIa : ComputableInPolyTime enc2 enc1 (fun q : (ExactThreeCoverInstance × ℕ) × ℕ ↦ q.1) :=
    pfst
  have hIb : ComputableInPolyTime enc2 enc1
      (fun q : (ExactThreeCoverInstance × ℕ) × ℕ ↦ (q.1.1, q.2)) :=
    (pfst.comp pfst).prodMk psnd
  have ha1 := hIa.comp computableInPolyTime_tripleA1
  have ha2 := hIa.comp computableInPolyTime_tripleA2
  have ha3 := hIa.comp computableInPolyTime_tripleA3
  have hb1 := hIb.comp computableInPolyTime_tripleA1
  have hb2 := hIb.comp computableInPolyTime_tripleA2
  have hb3 := hIb.comp computableInPolyTime_tripleA3
  have hcomb :=
    (pne ha1 hb1).and ((pne ha1 hb2).and ((pne ha1 hb3).and
      ((pne ha2 hb1).and ((pne ha2 hb2).and ((pne ha2 hb3).and
        ((pne ha3 hb1).and ((pne ha3 hb2).and (pne ha3 hb3))))))))
  refine hcomb.of_eq fun ⟨⟨I, a⟩, b⟩ ↦ ?_
  rw [x3cPairDisjBool_def]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Function.comp_apply]

private lemma computableInPolyTime_x3cDisjPairPred :
    ComputableInPolyTime (encodeProdList encodeExactThreeCover unaryUnit) encodeBool
      (fun p ↦ x3cDisjPairPred p.1 p.2) := by
  let enc1 := encodeProdList encodeExactThreeCover unaryUnit
  have hI : ComputableInPolyTime enc1 encodeExactThreeCover
      (fun p : ExactThreeCoverInstance × ℕ ↦ p.1) := pfst
  have hm : ComputableInPolyTime enc1 unaryUnit
      (fun p : ExactThreeCoverInstance × ℕ ↦ p.1.triples.length) :=
    hI.comp computableInPolyTime_numTriples_exactThreeCover
  have hp : ComputableInPolyTime enc1 unaryUnit (fun p : ExactThreeCoverInstance × ℕ ↦ p.2) := psnd
  have ha := pdiv hp hm
  have hb := pmod hp hm
  have hlt := plt ha hb
  have hdisj := ((hI.prodMk ha).prodMk hb).comp computableInPolyTime_x3cPairDisjBool
  exact (hlt.and hdisj).of_eq fun ⟨I, p⟩ ↦ by rw [x3cDisjPairPred_def]; rfl

private lemma computableInPolyTime_x3cDisjPairs_length :
    ComputableInPolyTime encodeExactThreeCover unaryUnit (fun I ↦ (x3cDisjPairs I).length) := by
  have hm := computableInPolyTime_numTriples_exactThreeCover
  exact ((pmul hm hm).count_lt computableInPolyTime_x3cDisjPairPred).of_eq fun I ↦ by
    rw [x3cDisjPairs_def]

private lemma computableInPolyTime_x3cNumVerts :
    ComputableInPolyTime encodeExactThreeCover unaryUnit x3cNumVerts := by
  have hq := pdiv computableInPolyTime_numElts_exactThreeCover (pnat 3)
  have hm := computableInPolyTime_numTriples_exactThreeCover
  have hq4 := pmul (pmul hq hq) (pmul hq hq)
  have hblock := pmul (pnat 9) hq4
  have hverts := padd (padd (pnat 1) (pmul hq hm))
    (pmul computableInPolyTime_x3cDisjPairs_length hblock)
  exact hverts.of_eq fun I ↦ by rw [x3cNumVerts_def]; ring

private lemma computableInPolyTime_x3cDirAdjBool :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeExactThreeCover unaryUnit) unaryUnit) encodeBool
      (fun q ↦ x3cDirAdjBool q.1.1 q.1.2 q.2) := by
  let enc1 := encodeProdList encodeExactThreeCover unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hI : ComputableInPolyTime enc2 encodeExactThreeCover
      (fun q : (ExactThreeCoverInstance × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hu : ComputableInPolyTime enc2 unaryUnit
      (fun q : (ExactThreeCoverInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hv : ComputableInPolyTime enc2 unaryUnit
      (fun q : (ExactThreeCoverInstance × ℕ) × ℕ ↦ q.2) := psnd
  have hq := pdiv (hI.comp computableInPolyTime_numElts_exactThreeCover) (pnat 3)
  have hm := hI.comp computableInPolyTime_numTriples_exactThreeCover
  have hbase := padd (pnat 1) (pmul hq hm)
  have hq4 := pmul (pmul hq hq) (pmul hq hq)
  have hblock := pmul (pnat 9) hq4
  have hcStart := padd (pnat 1) (pmul (psub hq (pnat 1)) hm)
  have hbranch0 := (ple (pnat 1) hv).and (plt hv (padd (pnat 1) hm))
  have hmid1 := ((ple (pnat 1) hv).and (plt hv hbase)).and
    (peq (padd (pdiv (psub hu (pnat 1)) hm) (pnat 1)) (pdiv (psub hv (pnat 1)) hm))
  have pfst3 : ComputableInPolyTime enc3 enc2 Prod.fst := pfst
  have hI3 : ComputableInPolyTime enc3 encodeExactThreeCover
      (fun r : ((ExactThreeCoverInstance × ℕ) × ℕ) × ℕ ↦ r.1.1.1) := pfst3.comp hI
  have hm3 : ComputableInPolyTime enc3 unaryUnit
      (fun r : ((ExactThreeCoverInstance × ℕ) × ℕ) × ℕ ↦ r.1.1.1.triples.length) :=
    pfst3.comp hm
  have hp3 : ComputableInPolyTime enc3 unaryUnit
      (fun r : ((ExactThreeCoverInstance × ℕ) × ℕ) × ℕ ↦ r.2) := psnd
  have huOff3 := psub (pfst3.comp hu) (pfst3.comp hcStart)
  have hk3 := pdiv (psub (pfst3.comp hv) (pfst3.comp hbase)) (pfst3.comp hblock)
  have hpredP := (hI3.prodMk hp3).comp computableInPolyTime_x3cDisjPairPred
  have hpredJ : ComputableInPolyTime (encodeProdList enc3 unaryUnit) encodeBool
      (fun s : (((ExactThreeCoverInstance × ℕ) × ℕ) × ℕ) × ℕ ↦
        x3cDisjPairPred s.1.1.1.1 s.2) :=
    ((pfst.comp hI3).prodMk psnd).comp computableInPolyTime_x3cDisjPairPred
  have hcnt := hp3.count_lt hpredJ
  have hQ := (peq huOff3 (pdiv hp3 hm3)).or (peq huOff3 (pmod hp3 hm3))
  have hmatch := (pmul hm hm).exists_lt ((hpredP.and (peq hcnt hk3)).and hQ)
  have hmid2 := ((ple hcStart hu).and (ple hbase hv)).and hmatch
  have hfull := ComputableInPolyTime.ite (peq hu (pnat 0)) hbranch0
    (ComputableInPolyTime.ite (plt hu hbase) (hmid1.or hmid2) (pconst (eb := encodeBool) false))
  refine hfull.of_eq fun ⟨⟨I, u⟩, v⟩ ↦ ?_
  rw [x3cDirAdjBool_def]
  dsimp only [Function.comp_apply]
  have hpow : (I.numElts / 3) * (I.numElts / 3) * ((I.numElts / 3) * (I.numElts / 3)) =
      (I.numElts / 3) ^ 4 := by ring
  by_cases hu0 : u = 0
  · simp [hu0]
  · by_cases hub : u < 1 + I.numElts / 3 * I.triples.length
    · simp only [hu0, decide_false, Bool.false_eq_true, ↓reduceIte, hub, decide_true, hpow]
      congr 1
      · apply Bool.eq_iff_iff.mpr; simp [and_assoc]
      · congr 1
        rw [x3cDisjPairs_def]
        refine Eq.trans ?_ (match_filter_range_eq_any (I.triples.length * I.triples.length)
          (x3cDisjPairPred I)
          (fun p ↦ decide (u - (1 + (I.numElts / 3 - 1) * I.triples.length) =
              p / I.triples.length ∨
            u - (1 + (I.numElts / 3 - 1) * I.triples.length) = p % I.triples.length))
          ((v - (1 + I.numElts / 3 * I.triples.length)) / (9 * (I.numElts / 3) ^ 4))).symm
        congr 1
    · simp [hu0, hub]

private lemma computableInPolyTime_x3cAdjBool :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeExactThreeCover unaryUnit) unaryUnit) encodeBool
      (fun q ↦ x3cAdjBool q.1.1 q.1.2 q.2) := by
  let enc1 := encodeProdList encodeExactThreeCover unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hswap : ComputableInPolyTime enc2 enc2
      (fun q : (ExactThreeCoverInstance × ℕ) × ℕ ↦ ((q.1.1, q.2), q.1.2)) :=
    ((pfst.comp pfst).prodMk psnd).prodMk (pfst.comp psnd)
  exact (computableInPolyTime_x3cDirAdjBool.or
    (hswap.comp computableInPolyTime_x3cDirAdjBool)).of_eq fun ⟨⟨I, u⟩, v⟩ ↦ by
      rw [x3cAdjBool_def]; rfl

private lemma computableInPolyTime_x3cToPyro_graph :
    ComputableInPolyTime encodeExactThreeCover SimpleGraph.encodeFinGraph
      (fun I ↦ (x3cToPyro I).1.1) := by
  let enc1 := encodeProdList encodeExactThreeCover unaryUnit
  have hnVerts1 : ComputableInPolyTime enc1 unaryUnit
      (fun p : ExactThreeCoverInstance × ℕ ↦ x3cNumVerts p.1) :=
    pfst.comp computableInPolyTime_x3cNumVerts
  have hrow := hnVerts1.build_bool_list computableInPolyTime_x3cAdjBool
  have hmainBits := computableInPolyTime_x3cNumVerts.build_flatMap_bool hrow
  have hcan := computableInPolyTime_isCanonical_exactThreeCover
  have hn := computableInPolyTime_numElts_exactThreeCover
  have hm := computableInPolyTime_numTriples_exactThreeCover
  have hq := pdiv hn (pnat 3)
  have hbits := ComputableInPolyTime.ite hcan.not
    (pconst (eb := id) (SimpleGraph.encodeFinGraph ⟨1, ⊥⟩))
    (ComputableInPolyTime.ite (peq hn (pnat 0))
      (pconst (eb := id) (SimpleGraph.encodeFinGraph ⟨2, ⊤⟩))
      (ComputableInPolyTime.ite (plt hm hq)
        (pconst (eb := id) (SimpleGraph.encodeFinGraph ⟨1, ⊥⟩))
        hmainBits))
  refine of_encode_eq hbits fun I ↦ ?_
  rw [x3cToPyro_def]
  by_cases hIcan : I.IsCanonical
  · by_cases hn0 : I.numElts = 0
    · simp only [hIcan, not_true_eq_false, ↓reduceIte, hn0, decide_true, Bool.not_true,
        Bool.false_eq_true]
    · by_cases hmlt : I.triples.length < I.numElts / 3
      · simp only [hIcan, not_true_eq_false, ↓reduceIte, hn0, hmlt, decide_true, Bool.not_true,
          Bool.false_eq_true, decide_false]
      · simp only [hIcan, not_true_eq_false, ↓reduceIte, hn0, hmlt, decide_true, Bool.not_true,
          Bool.false_eq_true, decide_false]
        have hq1 : 1 ≤ I.numElts / 3 := by have hdvd : 3 ∣ I.numElts := hIcan.1.1; omega
        have hmq : I.numElts / 3 ≤ I.triples.length := Nat.le_of_not_lt hmlt
        rw [SimpleGraph.encodeFinGraph_def]
        refine flatMap_finRange_eq_range (x3cNumVerts I) _ _ fun u ↦ ?_
        refine map_finRange_eq_range (x3cNumVerts I) _ _ fun v ↦ ?_
        classical
        apply Bool.eq_iff_iff.mpr
        simpa only [decide_eq_true_eq] using x3cGraph_adj_iff hq1 hmq
  · simp only [hIcan, not_false_eq_true, ↓reduceIte, decide_false, Bool.not_false]

private lemma computableInPolyTime_x3cToPyro_root :
    ComputableInPolyTime encodeExactThreeCover unaryUnit (fun I ↦ (x3cToPyro I).1.2) :=
  (pnat 0).of_eq fun I ↦ by
    rw [x3cToPyro_def]
    split_ifs <;> rfl

private lemma computableInPolyTime_x3cToPyro_thresh :
    ComputableInPolyTime encodeExactThreeCover unaryUnit (fun I ↦ (x3cToPyro I).2) := by
  have hcan := computableInPolyTime_isCanonical_exactThreeCover
  have hn := computableInPolyTime_numElts_exactThreeCover
  have hm := computableInPolyTime_numTriples_exactThreeCover
  have hq := pdiv hn (pnat 3)
  have hq4 := pmul (pmul hq hq) (pmul hq hq)
  have hchoose := pdiv (pmul hq (psub hq (pnat 1))) (pnat 2)
  have hmain := padd hq (pmul hchoose (pmul (pnat 9) hq4))
  have hthresh := ComputableInPolyTime.ite hcan.not (pnat 1)
    (ComputableInPolyTime.ite (peq hn (pnat 0)) (pnat 1)
      (ComputableInPolyTime.ite (plt hm hq) (pnat 1) hmain))
  refine hthresh.of_eq fun I ↦ ?_
  rw [x3cToPyro_def]
  by_cases hIcan : I.IsCanonical
  · by_cases hn0 : I.numElts = 0
    · simp only [hIcan, not_true_eq_false, ↓reduceIte, hn0, decide_true, Bool.not_true,
        Bool.false_eq_true]
    · by_cases hmlt : I.triples.length < I.numElts / 3
      · simp only [hIcan, not_true_eq_false, ↓reduceIte, hn0, hmlt, decide_true, Bool.not_true,
          Bool.false_eq_true, decide_false]
      · simp only [hIcan, not_true_eq_false, ↓reduceIte, hn0, hmlt, decide_true, Bool.not_true,
          Bool.false_eq_true, decide_false, Nat.choose_two_right]
        congr 2
        ring
  · simp only [hIcan, not_false_eq_true, ↓reduceIte, decide_false, Bool.not_false]

/-- The X3C-to-PYRO reduction `x3cToPyro` is computable in deterministic polynomial time under
`(encodeExactThreeCover, encodePyroInstance)`. -/
theorem computableInPolyTime_x3cToPyro :
    ComputableInPolyTime encodeExactThreeCover encodePyroInstance x3cToPyro :=
  of_target_encode_eq
    (((computableInPolyTime_x3cToPyro_graph.prodMk computableInPolyTime_x3cToPyro_root).prodMk
      computableInPolyTime_x3cToPyro_thresh).of_eq fun I ↦ by cases h : x3cToPyro I; rfl)
    encodePyroInstance_def

/-! ### Section 4: Many-One Reductions and $\mathrm{NP}$-Hardness -/

/-- `canonicalExactThreeCoverLanguage` is polynomial-time many-one reducible to
`bipartitePyroLanguage`. -/
theorem polyTimeManyOneReducible_x3c_bipartitePyro :
    PolyTimeManyOneReducible encodeExactThreeCover encodePyroInstance
      canonicalExactThreeCoverLanguage bipartitePyroLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨x3cToPyro, computableInPolyTime_x3cToPyro, fun I ↦ (x3cToPyro_mem_iff I).symm⟩

/-- `canonicalExactThreeCoverLanguage` is polynomial-time many-one reducible to
`pyroLanguage`. -/
theorem polyTimeManyOneReducible_x3c_pyro :
    PolyTimeManyOneReducible encodeExactThreeCover encodePyroInstance
      canonicalExactThreeCoverLanguage pyroLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨x3cToPyro, computableInPolyTime_x3cToPyro, fun I ↦ (x3cToPyro_mem_pyro_iff I).symm⟩

/-- `bipartitePyroLanguage` (`PYRO` restricted to bipartite graphs) is $\mathrm{NP}$-hard under
`encodePyroInstance`. -/
theorem bipartitePyroLanguage_isNPHard :
    IsNPHard encodePyroInstance bipartitePyroLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_canonicalExactThreeCover.trans
      polyTimeManyOneReducible_x3c_bipartitePyro)

/-- `pyroLanguage` (`PYRO` on general finite simple graphs) is $\mathrm{NP}$-hard under
`encodePyroInstance`. -/
theorem pyroLanguage_isNPHard :
    IsNPHard encodePyroInstance pyroLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_canonicalExactThreeCover.trans
      polyTimeManyOneReducible_x3c_pyro)

end Papers.arxiv_2108_00101
