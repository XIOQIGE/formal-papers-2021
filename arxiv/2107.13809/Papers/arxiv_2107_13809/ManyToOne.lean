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

public import Papers.arxiv_2107_13809.ArityReduction

import CslibFrontier.Foundations.Data.List.IdxOf
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Reduction from Many Relations to a Single Relation (Section 5.2)

This module formalizes Section 5.2 and Figure 1 (`mpartition_arxiv.tex:491-658`) of Barsukov and
Kanté (`arXiv:2107.13809`): the single-relation encoding `manyToOne`, Lemma 5.3, Lemma 5.4,
Theorem 5.5 (`thm_many_to_one`), and the concrete Figure 1 verification.
-/

public section

namespace Papers.arxiv_2107_13809

open PaperLib Function Turing.MultiTapeTM Cslib.Complexity

/-! ### 3. From Many Relations to One Relation (Section 5.2, `mpartition_arxiv.tex:491-658`) -/

section ManyToOne

/-- Maximum arity `k = max_i k_i` of a finite signature `σ` (`mpartition_arxiv.tex:493`). -/
@[expose] def maxArity (σ : FinSignature) : ℕ :=
  ((List.finRange σ.numRels).map σ.arity).foldr max 0

theorem arity_le_maxArity (σ : FinSignature) (i : Fin σ.numRels) :
    σ.arity i ≤ maxArity σ := by
  have hmem : σ.arity i ∈ (List.finRange σ.numRels).map σ.arity :=
    List.mem_map_of_mem (List.mem_finRange i)
  dsimp [maxArity]
  generalize (List.finRange σ.numRels).map σ.arity = ls at hmem ⊢
  induction ls with
  | nil => cases hmem
  | cons a ls ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.le_max_left _ _
    · exact (ih htl).trans (Nat.le_max_right _ _)

/-- Combined single-relation arity `K = k + p - 1` (`mpartition_arxiv.tex:493`). -/
@[expose] def tildeArity (σ : FinSignature) : ℕ :=
  maxArity σ + σ.numRels - 1

/-- Single-relation signature `σ̃ = {R}` of arity `maxArity σ + σ.numRels - 1`
(`mpartition_arxiv.tex:493`). -/
abbrev tildeSig (σ : FinSignature) : FinSignature :=
  FinSignature.singleRelSig (tildeArity σ)

/-- Test whether a tuple `t̃ : Fin (tildeArity σ) → Fin (n + 1)` belongs to the `i`-th slice of
`𝒜₁`: `(c_A, ..., c_A [i copies], t_0, ..., t_{k_i - 1} [< n], c_A, ..., c_A)`
(`mpartition_arxiv.tex:499-500`). -/
@[expose] def isSliceTuple (σ : FinSignature) (n : ℕ) (i : Fin σ.numRels)
    (t : Fin (tildeArity σ) → Fin (n + 1)) : Prop :=
  ∀ s : Fin (tildeArity σ), (t s).1 < n ↔ i.1 ≤ s.1 ∧ s.1 < i.1 + σ.arity i

instance instDecidableIsSliceTuple (σ : FinSignature) (n : ℕ) (i : Fin σ.numRels)
    (t : Fin (tildeArity σ) → Fin (n + 1)) : Decidable (isSliceTuple σ n i t) :=
  inferInstanceAs (Decidable (∀ s : Fin (tildeArity σ),
    (t s).1 < n ↔ i.1 ≤ s.1 ∧ s.1 < i.1 + σ.arity i))

/-- Embed a tuple `t : Fin (σ.arity i) → Fin n` into slice `i` of `𝒜₁`
(`eq:frombtotildeb`, `mpartition_arxiv.tex:499-503`). -/
@[expose] def embedSliceTuple (σ : FinSignature) {n : ℕ} (i : Fin σ.numRels)
    (t : Fin (σ.arity i) → Fin n) (s : Fin (tildeArity σ)) : Fin (n + 1) :=
  if h : i.1 ≤ s.1 ∧ s.1 < i.1 + σ.arity i then
    ⟨(t ⟨s.1 - i.1, by omega⟩).1, by have := (t ⟨s.1 - i.1, by omega⟩).2; omega⟩
  else Fin.last n

private theorem i_add_arity_le_tildeArity {σ : FinSignature} (i : Fin σ.numRels) :
    i.1 + σ.arity i ≤ tildeArity σ := by
  have hk := arity_le_maxArity σ i
  have hi := i.2
  dsimp [tildeArity]
  omega

private theorem isSliceTuple_embedSliceTuple {σ : FinSignature} {n : ℕ} (i : Fin σ.numRels)
    (t : Fin (σ.arity i) → Fin n) : isSliceTuple σ n i (embedSliceTuple σ i t) := by
  intro s
  dsimp [embedSliceTuple]
  split_ifs with h
  · simp [h, (t ⟨s.1 - i.1, by omega⟩).2]
  · simp [Fin.last, h]

private theorem isSliceTuple_unique {σ : FinSignature} {n : ℕ}
    (har : ∀ i : Fin σ.numRels, 1 ≤ σ.arity i) {i j : Fin σ.numRels}
    {t : Fin (tildeArity σ) → Fin (n + 1)}
    (hi : isSliceTuple σ n i t) (hj : isSliceTuple σ n j t) : i = j := by
  have hlen := i_add_arity_le_tildeArity i
  have h1 := har i
  let s : Fin (tildeArity σ) := ⟨i.1, by omega⟩
  have hlt : (t s).1 < n := (hi s).mpr ⟨le_rfl, by dsimp [s]; omega⟩
  have hjs : j.1 ≤ i.1 ∧ i.1 < j.1 + σ.arity j := (hj s).mp hlt
  have hlen' := i_add_arity_le_tildeArity j
  have h1' := har j
  let s' : Fin (tildeArity σ) := ⟨j.1, by omega⟩
  have hlt' : (t s').1 < n := (hj s').mpr ⟨le_rfl, by dsimp [s']; omega⟩
  have his : i.1 ≤ j.1 ∧ j.1 < i.1 + σ.arity i := (hi s').mp hlt'
  exact Fin.ext (by omega)

/-- Single-relation `(⋆, σ̃)`-structure `Ã = toSingleRel σ A` on `A ⊔ {c_A}` (`Fin (A.numVerts +
1)`,
with `c_A = Fin.last A.numVerts`), assigning `R_i^A(t)` on `𝒜₁`, `1` on `𝒜₂ = {(c_A, ..., c_A)}`,
and `0` on `𝒜₃ = Ã^K \ (𝒜₁ ⊔ 𝒜₂)` (`mpartition_arxiv.tex:495-506`). -/
@[expose] def toSingleRel (σ : FinSignature) (A : FinRelStruct σ PosetStar) :
    FinRelStruct (tildeSig σ) PosetStar where
  numVerts := A.numVerts + 1
  struct :=
    { interp := fun _ t ↦
        if h2 : ∀ s : Fin (tildeArity σ), t s = Fin.last A.numVerts then .one
        else
          match (List.finRange σ.numRels).find? (fun i ↦ decide (isSliceTuple σ A.numVerts i t))
          with
          | some i =>
            if hslice : isSliceTuple σ A.numVerts i t then
              A.struct.interp i fun r : Fin (σ.arity i) ↦
                let s : Fin (tildeArity σ) :=
                  ⟨i.1 + r.1, by have := i_add_arity_le_tildeArity i; omega⟩
                ⟨(t s).1, (hslice s).mpr ⟨by dsimp [s]; omega, by dsimp [s]; omega⟩⟩
            else .zero
          | none => .zero }

private theorem toSingleRel_all_last {σ : FinSignature} (A : FinRelStruct σ PosetStar) :
    (toSingleRel σ A).struct.interp 0 (fun _ ↦ Fin.last A.numVerts) = .one := by
  simp [toSingleRel]

private theorem toSingleRel_embedSlice {σ : FinSignature}
    (har : ∀ i : Fin σ.numRels, 1 ≤ σ.arity i) (A : FinRelStruct σ PosetStar)
    (i : Fin σ.numRels) (t : Fin (σ.arity i) → Fin A.numVerts) :
    (toSingleRel σ A).struct.interp 0 (embedSliceTuple σ i t) = A.struct.interp i t := by
  have hsl : isSliceTuple σ A.numVerts i (embedSliceTuple σ i t) :=
    isSliceTuple_embedSliceTuple i t
  have hnot2 : ¬ ∀ s : Fin (tildeArity σ), embedSliceTuple σ i t s = Fin.last A.numVerts := by
    intro hall
    have hlen := i_add_arity_le_tildeArity i
    have h1 := har i
    let s : Fin (tildeArity σ) := ⟨i.1, by omega⟩
    have hlt := (hsl s).mpr ⟨le_rfl, by dsimp [s]; omega⟩
    rw [hall s] at hlt
    simp [Fin.last] at hlt
  have hfind : (List.finRange σ.numRels).find?
      (fun j ↦ decide (isSliceTuple σ A.numVerts j (embedSliceTuple σ i t))) = some i := by
    cases hf : (List.finRange σ.numRels).find?
        (fun j ↦ decide (isSliceTuple σ A.numVerts j (embedSliceTuple σ i t))) with
    | none =>
      have := (List.find?_eq_none.mp hf) i (List.mem_finRange i)
      simp [hsl] at this
    | some j =>
      have hj : isSliceTuple σ A.numVerts j (embedSliceTuple σ i t) :=
        of_decide_eq_true
          (List.find?_some (p := fun k ↦ decide (isSliceTuple σ A.numVerts k _)) hf)
      rw [isSliceTuple_unique har hj hsl]
  dsimp only [toSingleRel]
  simp only [hnot2, ↓reduceDIte, hfind, hsl]
  congr 1; ext r
  dsimp [embedSliceTuple]
  have hcond : i.1 ≤ i.1 + r.1 ∧ i.1 + r.1 < i.1 + σ.arity i := ⟨by omega, by omega⟩
  simp [hcond]

private theorem toSingleRel_other {σ : FinSignature} (A : FinRelStruct σ PosetStar)
    (t : Fin (tildeArity σ) → Fin (A.numVerts + 1))
    (hnot2 : ¬ ∀ s, t s = Fin.last A.numVerts)
    (hnot1 : ∀ i : Fin σ.numRels, ¬ isSliceTuple σ A.numVerts i t) :
    (toSingleRel σ A).struct.interp 0 t = .zero := by
  have hfind : (List.finRange σ.numRels).find?
      (fun i ↦ decide (isSliceTuple σ A.numVerts i t)) = none :=
    List.find?_eq_none.mpr fun i _ ↦ by simp [hnot1 i]
  simp [toSingleRel, hnot2, hfind]

private theorem toSingleRel_diag {σ : FinSignature} (hp : 2 ≤ σ.numRels)
    (har : ∀ i : Fin σ.numRels, 1 ≤ σ.arity i) (A : FinRelStruct σ PosetStar)
    (x : Fin (A.numVerts + 1)) :
    (toSingleRel σ A).struct.interp 0 (fun _ ↦ x) =
      if x = Fin.last A.numVerts then .one else .zero := by
  have hK : 1 ≤ tildeArity σ := by
    have := arity_le_maxArity σ ⟨0, by omega⟩
    have := har ⟨0, by omega⟩
    dsimp [tildeArity]; omega
  split_ifs with hx
  · subst hx; exact toSingleRel_all_last A
  · refine toSingleRel_other A _ (fun hall ↦ hx (hall ⟨0, hK⟩)) fun i hsl ↦ ?_
    have hk := arity_le_maxArity σ i
    have hltK : σ.arity i < tildeArity σ := by dsimp [tildeArity]; omega
    have hxl : x.1 < A.numVerts := by
      have := x.2; have : x.1 ≠ A.numVerts := fun h ↦ hx (Fin.ext h); omega
    by_cases hi0 : i.1 = 0
    · let s : Fin (tildeArity σ) := ⟨σ.arity i, hltK⟩
      have := (hsl s).mp hxl
      dsimp [s] at this; omega
    · let s : Fin (tildeArity σ) := ⟨0, hK⟩
      have := (hsl s).mp hxl
      dsimp [s] at this; omega

/-- `toSingleRel σ` is computable in polynomial time by a deterministic multi-tape Turing machine.
-/
theorem computableInPolyTime_toSingleRel (σ : FinSignature) :
    ComputableInPolyTime (toSingleRel σ) (encStar σ) (encStar (tildeSig σ)) := by
  let K := tildeArity σ
  let nOut (raw : ℕ × List (List PosetStar)) : ℕ := raw.1 + 1
  let isSliceBool (n : ℕ) (i : Fin σ.numRels) (xs : List ℕ) : Bool :=
    (List.finRange K).all fun s ↦
      decide (xs.getD s.1 0 < n) == decide (i.1 ≤ s.1 ∧ s.1 < i.1 + σ.arity i)
  let eval (_ : Fin 1) (raw : ℕ × List (List PosetStar)) (xs : List ℕ) : PosetStar :=
    if (List.finRange K).all (fun s ↦ xs.getD s.1 0 == raw.1) then .one
    else
      (((List.finRange σ.numRels).filter fun i ↦ isSliceBool raw.1 i xs).map fun i ↦
        rawLookup .zero i.1 (σ.arity i) raw ((xs.drop i.1).take (σ.arity i))).headD .zero
  refine computableInPolyTime_of_raw
    (computableInPolyTime_rawBuildStruct (tildeSig σ)
      (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.id' (encIn := encRaw encPosetStar)).fst'.prod
          (ComputableInPolyTime.const 1)))
      (eval := eval) fun _ ↦ ?_)
    fun A ↦ toRaw_eq_rawBuildStruct (toSingleRel σ) (fun X ↦ nOut (toRaw X))
      (fun r X xs ↦ eval r (toRaw X) xs) (fun _ ↦ rfl)
      (fun A _ (t : Fin K → Fin (A.numVerts + 1)) ↦ ?_) A
  · let InT := (ℕ × List (List PosetStar)) × List ℕ
    let encInT : InT ↪ List Bool := encPair (encRaw encPosetStar) (encList encUnary)
    have hp := ComputableInPolyTime.id' (encIn := encInT)
    have hall2 : ComputableInPolyTime
        (fun p : InT ↦ (List.finRange K).all fun s ↦ p.2.getD s.1 0 == p.1.1) encInT encBool :=
      ComputableInPolyTime.allConst (List.finRange K) fun s _ ↦
        ComputableInPolyTime.unary_beq
          (ComputableInPolyTime.listGetDWithInput hp.snd' (ComputableInPolyTime.const s.1) 0)
          hp.fst'.fst'
    have hmlist : ComputableInPolyTime
        (fun p : InT ↦
          ((List.finRange σ.numRels).filter fun i ↦ isSliceBool p.1.1 i p.2).map fun i ↦
            rawLookup .zero i.1 (σ.arity i) p.1 ((p.2.drop i.1).take (σ.arity i)))
        encInT (encList encPosetStar) := by
      refine ComputableInPolyTime.mapFilterConst (List.finRange σ.numRels)
        (fun i _ ↦ ComputableInPolyTime.allConst (List.finRange K) fun s _ ↦ ?_)
        (fun i _ ↦ ?_)
      · have hlt := ComputableInPolyTime.unary_lt'
          (ComputableInPolyTime.listGetDWithInput hp.snd' (ComputableInPolyTime.const s.1) 0)
          hp.fst'.fst'
        have hbeq : ComputableInPolyTime (fun q : Bool × Bool ↦ q.1 == q.2)
            (encPair encBool encBool) encBool := ComputableInPolyTime.of_finite _
        exact hbeq.comp (hlt.prod (ComputableInPolyTime.const
          (decide (i.1 ≤ s.1 ∧ s.1 < i.1 + σ.arity i))))
      · have hsub := ComputableInPolyTime.listTakeWithInput
          (ComputableInPolyTime.listDropWithInput hp.snd' (ComputableInPolyTime.const i.1))
          (ComputableInPolyTime.const (σ.arity i))
        exact computableInPolyTime_rawLookup PosetStar.zero i.1 (σ.arity i) hp.fst' hsub
    have hhdS : ComputableInPolyTime (fun xs : List PosetStar ↦ xs.headD .zero)
        (encList encPosetStar) encPosetStar := ComputableInPolyTime.headD PosetStar.zero
    exact ComputableInPolyTime.ite hall2 (ComputableInPolyTime.const PosetStar.one)
      (hhdS.comp hmlist)
  · have h2iff : ((List.finRange K).all fun s ↦ (tupleToList t).getD s.1 0 == A.numVerts) =
        decide (∀ s : Fin K, t s = Fin.last A.numVerts) := by
      apply Bool.eq_iff_iff.mpr
      simp [List.all_eq_true, Fin.ext_iff, Fin.last]
    have hsl_eq : ∀ i : Fin σ.numRels,
        isSliceBool A.numVerts i (tupleToList t) = decide (isSliceTuple σ A.numVerts i t) := by
      intro i
      apply Bool.eq_iff_iff.mpr
      have hget (s : Fin (tildeArity σ)) : (tupleToList t).getD s.1 0 = (t s).1 :=
        getD_tupleToList t s 0
      dsimp only [isSliceBool, isSliceTuple, K]
      simp only [List.all_eq_true, List.mem_finRange, true_implies, hget, beq_iff_eq,
        decide_eq_decide]
      exact ⟨decide_eq_true, of_decide_eq_true⟩
    dsimp only [eval, toSingleRel]
    rw [toRaw_fst]
    by_cases h2 : ∀ s : Fin K, t s = Fin.last A.numVerts
    · rw [ite_eq_left (h2iff.trans (decide_eq_true h2)), dite_eq_left h2]
    · have h2f : ¬ ((List.finRange K).all fun s ↦ (tupleToList t).getD s.1 0 == A.numVerts) =
          true := by rw [h2iff]; simp [h2]
      rw [ite_eq_right h2f, dite_eq_right h2]
      simp only [hsl_eq]
      have hhead_find : ∀ (ls : List (Fin σ.numRels)) (p : Fin σ.numRels → Bool)
          (f : Fin σ.numRels → PosetStar),
          ((ls.filter p).map f).headD .zero =
            match ls.find? p with | some i => f i | none => .zero := by
        intro ls p f
        simp only [List.headD_eq_head?, List.head?_map, List.head?_filter]
        cases ls.find? p <;> rfl
      rw [hhead_find]
      cases hf : (List.finRange σ.numRels).find?
          (fun i ↦ decide (isSliceTuple σ A.numVerts i t)) with
      | none => rfl
      | some i =>
        have hsl : isSliceTuple σ A.numVerts i t :=
          of_decide_eq_true
            (List.find?_some (p := fun k ↦ decide (isSliceTuple σ A.numVerts k t)) hf)
        simp only [hsl, ↓reduceDIte]
        let tsub : Fin (σ.arity i) → Fin A.numVerts := fun r ↦
          let s : Fin K := ⟨i.1 + r.1, by have := i_add_arity_le_tildeArity i; dsimp [K]; omega⟩
          ⟨(t s).1, (hsl s).mpr ⟨by dsimp [s]; omega, by dsimp [s]; omega⟩⟩
        have hdt : ((tupleToList t).drop i.1).take (σ.arity i) = tupleToList tsub := by
          have := i_add_arity_le_tildeArity i
          refine List.ext_getElem (by simp; omega) fun r h1 h2 ↦ by
            simp [tsub]
        rw [hdt]
        exact rawLookup_toRaw .zero A i tsub

/-- Exact homomorphism equivalence `B → A ↔ toSingleRel σ B → toSingleRel σ A`
(`mpartition_arxiv.tex:515,521-543`). -/
theorem hom_toSingleRel_iff {σ : FinSignature} (hp : 2 ≤ σ.numRels)
    (har : ∀ i : Fin σ.numRels, 1 ≤ σ.arity i) (B A : FinRelStruct σ PosetStar) :
    Nonempty ((toSingleRel σ B).struct.Hom (toSingleRel σ A).struct) ↔
      Nonempty (B.struct.Hom A.struct) := by
  constructor
  · rintro ⟨fh⟩
    let fh0 : Fin (B.numVerts + 1) → Fin (A.numVerts + 1) := fh
    have hiff_last : ∀ x : Fin (B.numVerts + 1),
        fh0 x = Fin.last A.numVerts ↔ x = Fin.last B.numVerts := by
      intro x
      have hrel := fh.map_rel 0 (fun _ ↦ x)
      change (toSingleRel σ B).struct.interp 0 (fun _ ↦ x) ≤
        (toSingleRel σ A).struct.interp 0 (fun _ ↦ fh0 x) at hrel
      rw [toSingleRel_diag hp har B x, toSingleRel_diag hp har A (fh0 x)] at hrel
      by_cases hx : x = Fin.last B.numVerts <;> by_cases hy : fh0 x = Fin.last A.numVerts
      · exact iff_of_true hy hx
      · rw [ite_eq_left hx, ite_eq_right hy] at hrel; cases hrel
      · rw [ite_eq_right hx, ite_eq_left hy] at hrel; cases hrel
      · exact iff_of_false hy hx
    let f (v : Fin B.numVerts) : Fin A.numVerts :=
      ⟨(fh0 v.castSucc).1, by
        have hne : fh0 v.castSucc ≠ Fin.last A.numVerts :=
          (hiff_last v.castSucc).not.mpr (Fin.castSucc_ne_last v)
        have hlt : (fh0 v.castSucc).1 < A.numVerts + 1 := (fh0 v.castSucc).2
        have hnv : (fh0 v.castSucc).1 ≠ A.numVerts := fun h ↦ hne (Fin.ext h)
        omega⟩
    refine ⟨⟨f, fun i t ↦ ?_⟩⟩
    have hcomp : (fun s ↦ fh0 (embedSliceTuple σ i t s)) = embedSliceTuple σ i (f ∘ t) := by
      funext s
      dsimp [embedSliceTuple]
      split_ifs with hs
      · exact Fin.ext rfl
      · exact (hiff_last (Fin.last B.numVerts)).mpr rfl
    have hrel : (toSingleRel σ B).struct.interp 0 (embedSliceTuple σ i t) ≤
        (toSingleRel σ A).struct.interp 0 (fun s ↦ fh0 (embedSliceTuple σ i t s)) :=
      fh.map_rel 0 (embedSliceTuple σ i t)
    rwa [hcomp, toSingleRel_embedSlice har B i t, toSingleRel_embedSlice har A i (f ∘ t)] at hrel
  · rintro ⟨f⟩
    let fh (x : Fin (B.numVerts + 1)) : Fin (A.numVerts + 1) :=
      if hx : x.1 < B.numVerts then (f ⟨x.1, hx⟩).castSucc else Fin.last A.numVerts
    have hlt_iff : ∀ x : Fin (B.numVerts + 1), (fh x).1 < A.numVerts ↔ x.1 < B.numVerts := by
      intro x
      by_cases hx : x.1 < B.numVerts <;> simp [fh, hx, Fin.last]
    have hlast_iff : ∀ x : Fin (B.numVerts + 1),
        fh x = Fin.last A.numVerts ↔ x = Fin.last B.numVerts := by
      intro x
      by_cases hx : x.1 < B.numVerts
      · have h1 : x ≠ Fin.last B.numVerts := fun h ↦ by simp [h, Fin.last] at hx
        have h2 : fh x ≠ Fin.last A.numVerts := by simp [fh, hx, Fin.castSucc_ne_last]
        simp [h1, h2]
      · have h1 : x = Fin.last B.numVerts := Fin.ext (by
          have hx2 : x.1 < B.numVerts + 1 := x.2; simp only [Fin.val_last]; omega)
        exact iff_of_true (dite_eq_right hx) h1
    refine ⟨⟨fh, fun r (t : Fin (tildeArity σ) → Fin (B.numVerts + 1)) ↦ ?_⟩⟩
    obtain rfl : r = 0 := Fin.eq_zero r
    change (toSingleRel σ B).struct.interp 0 t ≤
      (toSingleRel σ A).struct.interp 0 (fun s ↦ fh (t s))
    by_cases h2 : ∀ s, t s = Fin.last B.numVerts
    · have ht : t = (fun _ ↦ Fin.last B.numVerts) := funext h2
      have hft : (fun s ↦ fh (t s)) = (fun _ ↦ Fin.last A.numVerts) :=
        funext fun s ↦ (hlast_iff (t s)).mpr (h2 s)
      rw [hft]; conv_lhs => rw [ht]
      rw [toSingleRel_all_last, toSingleRel_all_last]
    · by_cases h1 : ∃ i : Fin σ.numRels, isSliceTuple σ B.numVerts i t
      · obtain ⟨i, hsl⟩ := h1
        let tB : Fin (σ.arity i) → Fin B.numVerts := fun r ↦
          let s : Fin (tildeArity σ) := ⟨i.1 + r.1, by have := i_add_arity_le_tildeArity i; omega⟩
          ⟨(t s).1, (hsl s).mpr ⟨by dsimp [s]; omega, by dsimp [s]; omega⟩⟩
        have ht_eq : t = embedSliceTuple σ i tB := by
          funext s
          dsimp [embedSliceTuple, tB]
          split_ifs with hs
          · exact (Fin.ext (congrArg (fun q : Fin _ ↦ (t q).1)
              (Fin.ext (show i.1 + (s.1 - i.1) = s.1 by have := hs.1; omega)))).symm
          · have hge : ¬ (t s).1 < B.numVerts := (hsl s).not.mpr hs
            have hlt : (t s).1 < B.numVerts + 1 := (t s).2
            exact Fin.ext (by simp only [Fin.val_last]; omega)
        have hft_eq : (fun s ↦ fh (t s)) = embedSliceTuple σ i (f ∘ tB) := by
          rw [ht_eq]; funext s; dsimp [embedSliceTuple]
          split_ifs with hs
          · have hlt : (tB ⟨s.1 - i.1, by omega⟩).1 < B.numVerts := (tB _).2
            exact dite_eq_left hlt
          · exact dite_eq_right (Nat.lt_irrefl B.numVerts)
        rw [hft_eq]; conv_lhs => rw [ht_eq]
        rw [toSingleRel_embedSlice har B i tB, toSingleRel_embedSlice har A i (f ∘ tB)]
        exact f.map_rel i tB
      · push Not at h1
        have hnot2' : ¬ ∀ s, fh (t s) = Fin.last A.numVerts := fun hall ↦
          h2 fun s ↦ (hlast_iff (t s)).mp (hall s)
        have hnot1' : ∀ i, ¬ isSliceTuple σ A.numVerts i (fun s ↦ fh (t s)) := fun i hsl ↦
          h1 i fun s ↦ (hlt_iff (t s)).symm.trans (hsl s)
        rw [toSingleRel_other B t h2 h1, toSingleRel_other A (fun s ↦ fh (t s)) hnot2' hnot1']

/-- **Lemma 5.3 (`lem:sigmatotildesigma`, `mpartition_arxiv.tex:517`)**: for every signature `σ`
with `2 ≤ σ.numRels` and positive symbol arities, `MP_⋆^σ(A)` reduces in polynomial time to
`MP_⋆^{σ̃}(toSingleRel σ A)`. -/
theorem lem_sigmatotildesigma {σ : FinSignature} (hp : 2 ≤ σ.numRels)
    (har : ∀ i : Fin σ.numRels, 1 ≤ σ.arity i) (A : FinRelStruct σ PosetStar) :
    PolyTimeReducible (encStar σ) (encStar (tildeSig σ))
      (MPStar σ A) (MPStar (tildeSig σ) (toSingleRel σ A)) :=
  ⟨toSingleRel σ, computableInPolyTime_toSingleRel σ, fun B ↦ (hom_toSingleRel_iff hp har B A).symm⟩

/-- Empty `0`-vertex `(⋆, σ)`-structure (fixed YES instance when `∀ i, 1 ≤ σ.arity i`). -/
@[expose] def emptyStarStruct (σ : FinSignature) : FinRelStruct σ PosetStar where
  numVerts := 0
  struct := { interp := fun _ _ ↦ .zero }

private theorem emptyStarStruct_mem_mpStar {σ : FinSignature}
    (har : ∀ i : Fin σ.numRels, 1 ≤ σ.arity i) (A : FinRelStruct σ PosetStar) :
    emptyStarStruct σ ∈ MPStar σ A :=
  ⟨⟨Fin.elim0, fun i t ↦ Fin.elim0 (t ⟨0, har i⟩)⟩⟩

/-- Splice a length-`k_i` tuple `t` into a length-`(K - k_i)` tuple `cs` of `C₁`-elements at offset
`i.1` to produce an element of `𝒞_{(c_B,...,c_B, t, c_B,...,c_B)}` (`mpartition_arxiv.tex:579`). -/
@[expose] def spliceC1 (σ : FinSignature) {m : ℕ} (i : Fin σ.numRels)
    (t : Fin (σ.arity i) → Fin m) (cs : Fin (tildeArity σ - σ.arity i) → Fin m)
    (s : Fin (tildeArity σ)) : Fin m :=
  if hs1 : s.1 < i.1 then
    cs ⟨s.1, by have := i_add_arity_le_tildeArity i; omega⟩
  else if hs2 : s.1 < i.1 + σ.arity i then
    t ⟨s.1 - i.1, by omega⟩
  else
    cs ⟨s.1 - σ.arity i, by have := s.2; omega⟩

/-- Reverse instance reduction `G̃ ↦ B` from `MP_⋆^{σ̃}(toSingleRel σ A)` to `MP_⋆^σ(A)`
(`mpartition_arxiv.tex:557-635`). -/
@[expose] def fromSingleRel (σ : FinSignature) (aNonempty : Bool)
    (G : FinRelStruct (tildeSig σ) PosetStar) : FinRelStruct σ PosetStar :=
  if G.numVerts = 0 then emptyStarStruct σ
  else if (List.finRange G.numVerts).any
      (fun x ↦ decide (G.struct.interp 0 (fun _ ↦ x) = .star)) then
    allStarOne σ PosetStar
  else
    let c1 : List (Fin G.numVerts) :=
      (List.finRange G.numVerts).filter fun x ↦ decide (G.struct.interp 0 (fun _ ↦ x) = .one)
    let c0 : List (Fin G.numVerts) :=
      (List.finRange G.numVerts).filter fun x ↦ decide (G.struct.interp 0 (fun _ ↦ x) = .zero)
    match hc1 : c1 with
    | [] =>
      if aNonempty && (allTuples (tildeArity σ) G.numVerts).all
          (fun t ↦ decide (G.struct.interp 0 t = .zero)) then
        emptyStarStruct σ
      else allStarOne σ PosetStar
    | x₁ :: _ =>
      let proj (x : Fin G.numVerts) : Fin (c0.length + 1) :=
        if G.struct.interp 0 (fun _ ↦ x) = .zero then
          let idx := c0.idxOf x
          if h : idx < c0.length then ⟨idx, Nat.lt_succ_of_lt h⟩ else Fin.last c0.length
        else Fin.last c0.length
      let b2Ok : Bool := (allTuples (tildeArity σ) G.numVerts).all fun t ↦
        if ∀ s, proj (t s) = Fin.last c0.length then decide (G.struct.interp 0 t = .one)
        else true
      let b3Ok : Bool := (allTuples (tildeArity σ) G.numVerts).all fun t ↦
        if (∀ s, proj (t s) = Fin.last c0.length) ∨
            ∃ i : Fin σ.numRels, isSliceTuple σ c0.length i (proj ∘ t) then true
        else decide (G.struct.interp 0 t = .zero)
      if b2Ok && b3Ok then
        { numVerts := c0.length
          struct :=
            { interp := fun i t ↦
                let tG : Fin (σ.arity i) → Fin G.numVerts := fun r ↦ c0[t r]
                let rest := tildeArity σ - σ.arity i
                let dflt := spliceC1 σ i tG (fun _ ↦ x₁)
                (allTuples rest c1.length).foldl
                  (fun acc idx ↦
                    acc ⊔ G.struct.interp 0 (spliceC1 σ i tG (fun r ↦ c1[idx r])))
                  (G.struct.interp 0 dflt) } }
      else allStarOne σ PosetStar

private def diagValRaw (K : ℕ) (raw : ℕ × List (List PosetStar)) (x : ℕ) : PosetStar :=
  rawLookup .zero 0 K raw (List.replicate K x)

private def c1RawFn (K : ℕ) (raw : ℕ × List (List PosetStar)) : List ℕ :=
  (List.range raw.1).filter fun x ↦ diagValRaw K raw x == .one

private def c0RawFn (K : ℕ) (raw : ℕ × List (List PosetStar)) : List ℕ :=
  (List.range raw.1).filter fun x ↦ diagValRaw K raw x == .zero

private def projRawFn (K : ℕ) (raw : ℕ × List (List PosetStar)) (c0 : List ℕ) (x : ℕ) : ℕ :=
  if diagValRaw K raw x == .zero then
    let idx := c0.idxOf x
    if idx < c0.length then idx else c0.length
  else c0.length

private theorem computableInPolyTime_fromSingleRel (σ : FinSignature) (aNe : Bool) :
    ComputableInPolyTime (fromSingleRel σ aNe) (encStar (tildeSig σ)) (encStar σ) := by
    let K := tildeArity σ
    let InR := ℕ × List (List PosetStar)
    let encInR : InR ↪ List Bool := encRaw encPosetStar
    let diagVal := diagValRaw K
    let hasStar (raw : InR) : Bool :=
      (List.range raw.1).any fun x ↦ diagVal raw x == .star
    let c1Raw := c1RawFn K
    let c0Raw := c0RawFn K
    let projRaw := projRawFn K
    let isAllLast (q : ℕ) (ys : List ℕ) : Bool :=
      (List.finRange K).all fun s ↦ ys.getD s.1 0 == q
    let isSomeSlice (q : ℕ) (ys : List ℕ) : Bool :=
      (List.finRange σ.numRels).any fun i ↦
        (List.finRange K).all fun s ↦
          decide (ys.getD s.1 0 < q) == decide (i.1 ≤ s.1 ∧ s.1 < i.1 + σ.arity i)
    let b23Ok (raw : InR) : Bool :=
      let c0 := c0Raw raw
      let q := c0.length
      ((allTuplesNat K raw.1).all fun xs ↦
        let ys := xs.map (projRaw raw c0)
        if isAllLast q ys then rawLookup .zero 0 K raw xs == .one else true) &&
      ((allTuplesNat K raw.1).all fun xs ↦
        let ys := xs.map (projRaw raw c0)
        if isAllLast q ys || isSomeSlice q ys then true
        else rawLookup .zero 0 K raw xs == .zero)
    let spliceNat (i : Fin σ.numRels) (ts cs : List ℕ) : List ℕ :=
      (List.finRange K).map fun s ↦
        if s.1 < i.1 then cs.getD s.1 0
        else if s.1 < i.1 + σ.arity i then ts.getD (s.1 - i.1) 0
        else cs.getD (s.1 - σ.arity i) 0
    let mainEval (i : Fin σ.numRels) (raw : InR) (xs : List ℕ) : PosetStar :=
      let c0 := c0Raw raw
      let c1 := c1Raw raw
      let ts := xs.map fun r ↦ c0.getD r 0
      let rest := K - σ.arity i
      let init := rawLookup .zero 0 K raw (spliceNat i ts (List.replicate rest (c1.headD 0)))
      (allTuplesNat rest c1.length).foldl
        (fun acc idxs ↦
          acc ⊔ rawLookup .zero 0 K raw (spliceNat i ts (idxs.map fun r ↦ c1.getD r 0)))
        init
    let mainRaw : InR → ℕ × List (List PosetStar) :=
      rawBuildStruct σ (fun raw ↦ (c0Raw raw).length) mainEval
    let fullRaw (raw : InR) : ℕ × List (List PosetStar) :=
      if raw.1 == 0 then toRaw (emptyStarStruct σ)
      else if hasStar raw then toRaw (allStarOne σ PosetStar)
      else if (c1Raw raw).isEmpty then
        if aNe && (allTuplesNat K raw.1).all (fun xs ↦ rawLookup .zero 0 K raw xs == .zero) then
          toRaw (emptyStarStruct σ)
        else toRaw (allStarOne σ PosetStar)
      else if b23Ok raw then mainRaw raw
      else toRaw (allStarOne σ PosetStar)
    have hraw := ComputableInPolyTime.id' (encIn := encInR)
    have hdiag : ∀ {γ : Type} {encG : γ ↪ List Bool} {r : γ → InR} {x : γ → ℕ},
        ComputableInPolyTime r encG encInR →
        ComputableInPolyTime x encG encUnary →
        ComputableInPolyTime (fun z ↦ diagVal (r z) (x z)) encG encPosetStar := by
      intro γ encG r x hr hx
      have hrep := ComputableInPolyTime.replicate (ComputableInPolyTime.const K) hx
      exact computableInPolyTime_rawLookup PosetStar.zero 0 K hr hrep
    have hbeqStar : ∀ (v : PosetStar),
        ComputableInPolyTime (fun a : PosetStar ↦ a == v) encPosetStar encBool :=
      fun _ ↦ ComputableInPolyTime.of_finite _
    have hhasStar : ComputableInPolyTime hasStar encInR encBool := by
      refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp hraw.fst') ?_
      have hp' := ComputableInPolyTime.id' (encIn := encPair encInR encUnary)
      exact (hbeqStar .star).comp (hdiag hp'.fst' hp'.snd')
    have hc1 : ComputableInPolyTime c1Raw encInR (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hraw.fst') ?_
      have hp' := ComputableInPolyTime.id' (encIn := encPair encInR encUnary)
      exact (hbeqStar .one).comp (hdiag hp'.fst' hp'.snd')
    have hc0 : ComputableInPolyTime c0Raw encInR (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hraw.fst') ?_
      have hp' := ComputableInPolyTime.id' (encIn := encPair encInR encUnary)
      exact (hbeqStar .zero).comp (hdiag hp'.fst' hp'.snd')
    have hallZero : ComputableInPolyTime
        (fun raw : InR ↦ (allTuplesNat K raw.1).all fun xs ↦ rawLookup .zero 0 K raw xs == .zero)
        encInR encBool := by
      refine ComputableInPolyTime.allWithInput
        (computableInPolyTime_allTuplesNat hraw.fst' K) ?_
      have hp' := ComputableInPolyTime.id' (encIn := encPair encInR (encList encUnary))
      exact (hbeqStar .zero).comp
        (computableInPolyTime_rawLookup PosetStar.zero 0 K hp'.fst' hp'.snd')
    have hys_pt : ComputableInPolyTime
        (fun p : InR × List ℕ ↦ p.2.map (projRaw p.1 (c0Raw p.1)))
        (encPair encInR (encList encUnary)) (encList encUnary) := by
      have hp' := ComputableInPolyTime.id' (encIn := encPair encInR (encList encUnary))
      have hq := ComputableInPolyTime.id'
        (encIn := encPair (encPair encInR (encList encUnary)) encUnary)
      have hc0q := hc0.comp hq.fst'.fst'
      have hlenq : ComputableInPolyTime (fun q : (InR × List ℕ) × ℕ ↦ (c0Raw q.1.1).length)
          (encPair (encPair encInR (encList encUnary)) encUnary) encUnary :=
        (ComputableInPolyTime.length_list _).comp hc0q
      have hidx : ComputableInPolyTime (fun q : (InR × List ℕ) × ℕ ↦ (c0Raw q.1.1).idxOf q.2)
          (encPair (encPair encInR (encList encUnary)) encUnary) encUnary :=
        ComputableInPolyTime.idxOfWithInput hc0q hq.snd'
      have hcl : ComputableInPolyTime
          (fun q : (InR × List ℕ) × ℕ ↦
            if (c0Raw q.1.1).idxOf q.2 < (c0Raw q.1.1).length then (c0Raw q.1.1).idxOf q.2
            else (c0Raw q.1.1).length)
          (encPair (encPair encInR (encList encUnary)) encUnary) encUnary :=
        (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hidx hlenq) hidx hlenq).of_enc_eq
          fun q ↦ by
            by_cases h : (c0Raw q.1.1).idxOf q.2 < (c0Raw q.1.1).length <;> simp [h]
      have hbody : ComputableInPolyTime
          (fun q : (InR × List ℕ) × ℕ ↦ projRawFn K q.1.1 (c0RawFn K q.1.1) q.2)
          (encPair (encPair encInR (encList encUnary)) encUnary) encUnary :=
        (ComputableInPolyTime.ite ((hbeqStar .zero).comp (hdiag hq.fst'.fst' hq.snd'))
          hcl hlenq).of_enc_eq fun q ↦ rfl
      exact ComputableInPolyTime.mapWithInput (encIn := encPair encInR (encList encUnary))
        (encA := encUnary) (encB := encUnary)
        (f := fun p x ↦ projRawFn K p.1 (c0RawFn K p.1) x) hp'.snd' hbody
    have hisAllLast : ComputableInPolyTime
        (fun p : InR × List ℕ ↦ isAllLast (c0Raw p.1).length (p.2.map (projRaw p.1 (c0Raw p.1))))
        (encPair encInR (encList encUnary)) encBool := by
      have hp' := ComputableInPolyTime.id' (encIn := encPair encInR (encList encUnary))
      have hlen := (ComputableInPolyTime.length_list _).comp (hc0.comp hp'.fst')
      refine ComputableInPolyTime.allConst (List.finRange K) fun s _ ↦ ?_
      exact ComputableInPolyTime.unary_beq
        (ComputableInPolyTime.listGetDWithInput hys_pt (ComputableInPolyTime.const s.1) 0) hlen
    have hisSomeSlice : ComputableInPolyTime
        (fun p : InR × List ℕ ↦
          isSomeSlice (c0Raw p.1).length (p.2.map (projRaw p.1 (c0Raw p.1))))
        (encPair encInR (encList encUnary)) encBool := by
      have hp' := ComputableInPolyTime.id' (encIn := encPair encInR (encList encUnary))
      have hlen : ComputableInPolyTime (fun p : InR × List ℕ ↦ (c0Raw p.1).length)
          (encPair encInR (encList encUnary)) encUnary :=
        (ComputableInPolyTime.length_list _).comp (hc0.comp hp'.fst')
      have hbeqB : ComputableInPolyTime (fun z : Bool × Bool ↦ z.1 == z.2)
          (encPair encBool encBool) encBool := ComputableInPolyTime.of_finite _
      refine ComputableInPolyTime.anyConst (List.finRange σ.numRels) fun i _ ↦ ?_
      refine ComputableInPolyTime.allConst (List.finRange K) fun s _ ↦ ?_
      have hget : ComputableInPolyTime
          (fun p : InR × List ℕ ↦ (p.2.map (projRaw p.1 (c0Raw p.1))).getD s.1 0)
          (encPair encInR (encList encUnary)) encUnary :=
        ComputableInPolyTime.listGetDWithInput hys_pt (ComputableInPolyTime.const s.1) 0
      have hlt : ComputableInPolyTime
          (fun p : InR × List ℕ ↦ decide ((p.2.map (projRaw p.1 (c0Raw p.1))).getD s.1 0 <
            (c0Raw p.1).length))
          (encPair encInR (encList encUnary)) encBool :=
        ComputableInPolyTime.unary_lt' hget hlen
      exact hbeqB.comp (hlt.prod (ComputableInPolyTime.const
        (decide (i.1 ≤ s.1 ∧ s.1 < i.1 + σ.arity i))))
    have hb23 : ComputableInPolyTime b23Ok encInR encBool := by
      have htup := computableInPolyTime_allTuplesNat hraw.fst' K
      have hp' := ComputableInPolyTime.id' (encIn := encPair encInR (encList encUnary))
      have hlk := computableInPolyTime_rawLookup PosetStar.zero 0 K hp'.fst' hp'.snd'
      have hb2 := ComputableInPolyTime.allWithInput (encIn := encInR) (encA := encList encUnary)
        (test := fun raw xs ↦
          if isAllLast (c0Raw raw).length (xs.map (projRaw raw (c0Raw raw))) = true
          then rawLookup PosetStar.zero 0 K raw xs == PosetStar.one else true)
        htup (ComputableInPolyTime.ite hisAllLast ((hbeqStar .one).comp hlk)
          (ComputableInPolyTime.const (encOut := encBool) true))
      have hb3 := ComputableInPolyTime.allWithInput (encIn := encInR) (encA := encList encUnary)
        (test := fun raw xs ↦
          if (isAllLast (c0Raw raw).length (xs.map (projRaw raw (c0Raw raw))) ||
              isSomeSlice (c0Raw raw).length (xs.map (projRaw raw (c0Raw raw)))) = true
          then true else rawLookup PosetStar.zero 0 K raw xs == PosetStar.zero)
        htup (ComputableInPolyTime.ite (ptOr hisAllLast hisSomeSlice)
          (ComputableInPolyTime.const (encOut := encBool) true) ((hbeqStar .zero).comp hlk))
      exact ptAnd hb2 hb3
    have hsplice : ∀ {γ : Type} {encG : γ ↪ List Bool} (i : Fin σ.numRels)
        {ts cs : γ → List ℕ},
        ComputableInPolyTime ts encG (encList encUnary) →
        ComputableInPolyTime cs encG (encList encUnary) →
        ComputableInPolyTime (fun z ↦ spliceNat i (ts z) (cs z)) encG (encList encUnary) := by
      intro γ encG i ts cs hts hcs
      refine ComputableInPolyTime.mapConst (List.finRange K) fun s _ ↦ ?_
      by_cases h1 : s.1 < i.1
      · simp only [h1, ↓reduceIte]
        exact ComputableInPolyTime.listGetDWithInput hcs (ComputableInPolyTime.const s.1) 0
      · by_cases h2 : s.1 < i.1 + σ.arity i
        · simp only [h1, h2, ↓reduceIte]
          exact ComputableInPolyTime.listGetDWithInput hts
            (ComputableInPolyTime.const (s.1 - i.1)) 0
        · simp only [h1, h2, ↓reduceIte]
          exact ComputableInPolyTime.listGetDWithInput hcs
            (ComputableInPolyTime.const (s.1 - σ.arity i)) 0
    have hmain : ComputableInPolyTime mainRaw encInR (encRaw encPosetStar) := by
      refine computableInPolyTime_rawBuildStruct σ
        ((ComputableInPolyTime.length_list _).comp hc0) (eval := mainEval) fun i ↦ ?_
      let InT := InR × List ℕ
      let encInT : InT ↪ List Bool := encPair encInR (encList encUnary)
      have hp' := ComputableInPolyTime.id' (encIn := encInT)
      have hts : ComputableInPolyTime
          (fun p : InT ↦ p.2.map fun r ↦ (c0RawFn K p.1).getD r 0) encInT (encList encUnary) := by
        have hq := ComputableInPolyTime.id' (encIn := encPair encInT encUnary)
        exact ComputableInPolyTime.mapWithInput (encIn := encInT)
          (encA := encUnary) (encB := encUnary) (f := fun p r ↦ (c0RawFn K p.1).getD r 0) hp'.snd'
          (ComputableInPolyTime.listGetDWithInput (hc0.comp hq.fst'.fst') hq.snd' 0)
      have hc1p := hc1.comp hp'.fst'
      have hhdN : ComputableInPolyTime (fun xs : List ℕ ↦ xs.headD 0) (encList encUnary) encUnary :=
        ComputableInPolyTime.headD 0
      have hrep := ComputableInPolyTime.replicate
        (ComputableInPolyTime.const (K - σ.arity i)) (hhdN.comp hc1p)
      have hinit := computableInPolyTime_rawLookup PosetStar.zero 0 K hp'.fst'
        (hsplice i hts hrep)
      have hrest := computableInPolyTime_allTuplesNat
        ((ComputableInPolyTime.length_list _).comp hc1p) (K - σ.arity i)
      have hstep : ComputableInPolyTime
          (fun q : (InT × PosetStar) × List ℕ ↦
            q.1.2 ⊔ rawLookup .zero 0 K q.1.1.1
              (spliceNat i (q.1.1.2.map fun r ↦ (c0RawFn K q.1.1.1).getD r 0)
                (q.2.map fun r ↦ (c1RawFn K q.1.1.1).getD r 0)))
          (encPair (encPair encInT encPosetStar) (encList encUnary)) encPosetStar := by
        let Q := (InT × PosetStar) × List ℕ
        let encQ : Q ↪ List Bool :=
          encPair (encPair encInT encPosetStar) (encList encUnary)
        have hq := ComputableInPolyTime.id' (encIn := encQ)
        have hcs : ComputableInPolyTime
            (fun q : Q ↦ q.2.map fun r ↦ (c1RawFn K q.1.1.1).getD r 0)
            encQ (encList encUnary) := by
          have hz := ComputableInPolyTime.id' (encIn := encPair encQ encUnary)
          exact ComputableInPolyTime.mapWithInput (encIn := encQ)
            (encA := encUnary) (encB := encUnary) (f := fun q r ↦ (c1RawFn K q.1.1.1).getD r 0)
            hq.snd'
            (ComputableInPolyTime.listGetDWithInput
              (hc1.comp hz.fst'.fst'.fst'.fst') hz.snd' 0)
        have hlk := computableInPolyTime_rawLookup PosetStar.zero 0 K hq.fst'.fst'.fst'
          (hsplice i (hts.comp hq.fst'.fst') hcs)
        have hsup : ComputableInPolyTime (fun z : PosetStar × PosetStar ↦ z.1 ⊔ z.2)
            (encPair encPosetStar encPosetStar) encPosetStar :=
          ComputableInPolyTime.of_finite _
        exact hsup.comp (hq.fst'.snd'.prod hlk)
      exact ComputableInPolyTime.foldlWith hp' hrest hinit hstep
        (B := fun _ ↦ 2) (ComputableInPolyTime.const 2).polyBounded fun _ _ _ ↦ by
          generalize (((allTuplesNat (K - σ.arity i) _).take _).foldl _ _) = v
          cases v <;> simp
    have hfull : ComputableInPolyTime fullRaw encInR (encRaw encPosetStar) :=
      ComputableInPolyTime.ite
        (ComputableInPolyTime.unary_beq hraw.fst' (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.const (toRaw (emptyStarStruct σ)))
        (ComputableInPolyTime.ite hhasStar
          (ComputableInPolyTime.const (toRaw (allStarOne σ PosetStar)))
          (ComputableInPolyTime.ite
            ((ComputableInPolyTime.listIsEmpty' encUnary).comp hc1)
            (ComputableInPolyTime.ite
              (ptAnd (ComputableInPolyTime.const aNe) hallZero)
              (ComputableInPolyTime.const (toRaw (emptyStarStruct σ)))
              (ComputableInPolyTime.const (toRaw (allStarOne σ PosetStar))))
            (ComputableInPolyTime.ite hb23 hmain
              (ComputableInPolyTime.const (toRaw (allStarOne σ PosetStar))))))
    refine computableInPolyTime_of_raw hfull fun G ↦ ?_
    have hdiag_eq : ∀ x : Fin G.numVerts, diagVal (toRaw G) x.1 =
      G.struct.interp 0 (fun _ ↦ x) := by
      intro x
      have hrep : List.replicate K x.1 = tupleToList (fun _ : Fin K ↦ x) :=
        List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      dsimp [diagVal, diagValRaw]; rw [hrep]; exact rawLookup_toRaw .zero G 0 _
    have hrange : List.range G.numVerts = (List.finRange G.numVerts).map Fin.val :=
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp
    have hhasStar_eq : hasStar (toRaw G) =
        (List.finRange G.numVerts).any
          (fun x ↦ decide (G.struct.interp 0 (fun _ ↦ x) = .star)) := by
      simp only [hasStar, toRaw_fst]
      rw [hrange, List.any_map]
      exact listAny_congr rfl fun x _ ↦ by simp [hdiag_eq x, beq_eq_decide]
    let c1G := (List.finRange G.numVerts).filter
      fun x ↦ decide (G.struct.interp 0 (fun _ ↦ x) = .one)
    let c0G := (List.finRange G.numVerts).filter
      fun x ↦ decide (G.struct.interp 0 (fun _ ↦ x) = .zero)
    have hc1_eq : c1Raw (toRaw G) = c1G.map Fin.val := by
      simp only [c1Raw, c1RawFn, toRaw_fst, c1G]; rw [hrange, List.filter_map]
      congr 1; exact List.filter_congr fun x _ ↦ by simp [← hdiag_eq x, diagVal, beq_eq_decide]
    have hc0_eq : c0Raw (toRaw G) = c0G.map Fin.val := by
      simp only [c0Raw, c0RawFn, toRaw_fst, c0G]; rw [hrange, List.filter_map]
      congr 1; exact List.filter_congr fun x _ ↦ by simp [← hdiag_eq x, diagVal, beq_eq_decide]
    dsimp only [fromSingleRel, fullRaw]
    have hn0 : ((toRaw G).1 == 0) = decide (G.numVerts = 0) := by simp [toRaw_fst, beq_eq_decide]
    rw [hn0]
    by_cases hg0 : G.numVerts = 0
    · simp [hg0]
    simp only [hg0, decide_false, Bool.false_eq_true, ↓reduceIte, hhasStar_eq]
    by_cases hst : ((List.finRange G.numVerts).any
        fun x ↦ decide (G.struct.interp 0 (fun _ ↦ x) = .star)) = true
    · simp [hst]
    simp only [hst, Bool.false_eq_true, ↓reduceIte]
    change toRaw (match hc1 : c1G with | [] => _ | x₁ :: _ => _) = _
    cases hc1 : c1G with
    | nil =>
      have hemp : (c1Raw (toRaw G)).isEmpty = true := by simp [hc1_eq, hc1]
      have hallZ : ((allTuplesNat K (toRaw G).1).all
          fun xs ↦ rawLookup .zero 0 K (toRaw G) xs == .zero) =
          (allTuples K G.numVerts).all (fun t ↦ decide (G.struct.interp 0 t = .zero)) := by
        simp only [toRaw_fst]
        rw [allTuplesNat_eq_map, List.all_map]
        exact listAll_congr rfl fun t _ ↦ by
          have hrlk : rawLookup .zero 0 K (toRaw G) (tupleToList t) = G.struct.interp 0 t :=
            rawLookup_toRaw .zero G 0 t
          dsimp; rw [hrlk]; simp [beq_eq_decide]
      simp only [hemp, ↓reduceIte, hallZ]
      split_ifs <;> rfl
    | cons x₁ rest1 =>
      have hemp : (c1Raw (toRaw G)).isEmpty = false := by simp [hc1_eq, hc1]
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      let proj (x : Fin G.numVerts) : Fin (c0G.length + 1) :=
        if G.struct.interp 0 (fun _ ↦ x) = .zero then
          let idx := c0G.idxOf x
          if h : idx < c0G.length then ⟨idx, Nat.lt_succ_of_lt h⟩ else Fin.last c0G.length
        else Fin.last c0G.length
      have hproj_eq : ∀ x : Fin G.numVerts,
          projRaw (toRaw G) (c0Raw (toRaw G)) x.1 = (proj x).1 := by
        intro x
        dsimp [projRaw, projRawFn, proj]
        rw [show diagValRaw K (toRaw G) x.1 = G.struct.interp 0 (fun _ ↦ x) from hdiag_eq x,
          hc0_eq, List.idxOf_map_of_injective Fin.val_injective, List.length_map]
        by_cases hz : G.struct.interp 0 (fun _ ↦ x) = .zero
        · simp only [hz, beq_self_eq_true, ↓reduceIte]
          split_ifs <;> rfl
        · simp [hz, Fin.last]
      have hb23_eq : b23Ok (toRaw G) =
          (((allTuples K G.numVerts).all fun t ↦
            if ∀ s, proj (t s) = Fin.last c0G.length then decide (G.struct.interp 0 t = .one)
            else true) &&
           ((allTuples K G.numVerts).all fun t ↦
            if (∀ s, proj (t s) = Fin.last c0G.length) ∨
                ∃ i : Fin σ.numRels, isSliceTuple σ c0G.length i (proj ∘ t) then true
            else decide (G.struct.interp 0 t = .zero))) := by
        dsimp [b23Ok]
        have hlen0 : (c0Raw (toRaw G)).length = c0G.length := by simp [hc0_eq]
        have hrlk (t : Fin K → Fin G.numVerts) :
            rawLookup .zero 0 K (toRaw G) (tupleToList t) = G.struct.interp 0 t :=
          rawLookup_toRaw .zero G 0 t
        rw [allTuplesNat_eq_map K G.numVerts, List.all_map, List.all_map, hlen0]
        congr 1
        · refine listAll_congr rfl fun t _ ↦ ?_
          have hys : (tupleToList t).map (projRaw (toRaw G) (c0Raw (toRaw G))) =
              tupleToList (proj ∘ t) :=
            List.ext_getElem (by simp) fun s _ _ ↦ by simp [hproj_eq]
          have hal : isAllLast c0G.length (tupleToList (proj ∘ t)) =
              decide (∀ s : Fin K, proj (t s) = Fin.last c0G.length) := by
            apply Bool.eq_iff_iff.mpr; simp [isAllLast, List.all_eq_true, Fin.ext_iff, Fin.last]
          dsimp; rw [hys, hal, hrlk t]
          by_cases h : ∀ s, proj (t s) = Fin.last c0G.length <;> simp [h, beq_eq_decide]
        · refine listAll_congr rfl fun t _ ↦ ?_
          have hys : (tupleToList t).map (projRaw (toRaw G) (c0Raw (toRaw G))) =
              tupleToList (proj ∘ t) :=
            List.ext_getElem (by simp) fun s _ _ ↦ by simp [hproj_eq]
          have hal : isAllLast c0G.length (tupleToList (proj ∘ t)) =
              decide (∀ s : Fin K, proj (t s) = Fin.last c0G.length) := by
            apply Bool.eq_iff_iff.mpr; simp [isAllLast, List.all_eq_true, Fin.ext_iff, Fin.last]
          have hsl : isSomeSlice c0G.length (tupleToList (proj ∘ t)) =
              decide (∃ i : Fin σ.numRels, isSliceTuple σ c0G.length i (proj ∘ t)) := by
            have hget (s : Fin (tildeArity σ)) :
                (tupleToList (proj ∘ t)).getD s.1 0 = (proj (t s)).1 :=
              getD_tupleToList (proj ∘ t) s 0
            apply Bool.eq_iff_iff.mpr
            dsimp only [isSomeSlice, isSliceTuple, K]
            simp only [List.any_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
              true_and, hget, beq_iff_eq, decide_eq_decide]
            exact ⟨decide_eq_true, of_decide_eq_true⟩
          dsimp; rw [hys, hal, hsl, hrlk t]
          by_cases h : (∀ s, proj (t s) = Fin.last c0G.length) ∨
              ∃ i, isSliceTuple σ c0G.length i (proj ∘ t)
          · rcases h with h | h <;> simp [h]
          · obtain ⟨hn1, hn2⟩ := not_or.mp h
            simp [hn1, hn2, beq_eq_decide]
      rw [hb23_eq]
      split_ifs with hok
      · dsimp only [mainRaw]
        rw [rawBuildStruct_eq, hc0_eq, List.length_map, toRaw_eq]
        congr 1
        refine List.map_congr_left fun i _ ↦ ?_
        refine (map_allTuplesNat_eq (σ.arity i) c0G.length _ _ fun t ↦ ?_).symm
        let tG : Fin (σ.arity i) → Fin G.numVerts := fun r ↦ c0G[t r]
        have hts : ((tupleToList t).map fun r ↦ (c0G.map Fin.val).getD r 0) = tupleToList tG :=
          List.ext_getElem (by simp) fun r _ h2 ↦ by
            have hr : r < σ.arity i := by simpa using h2
            simp [tG, List.getD_eq_getElem?_getD, (t ⟨r, hr⟩).2]
        have hsp_eq : ∀ cs : Fin (K - σ.arity i) → Fin G.numVerts,
            spliceNat i (tupleToList tG) (tupleToList cs) =
              tupleToList (spliceC1 σ i tG cs) := fun cs ↦
          List.ext_getElem (by simp [spliceNat, K]) fun s h1s hs ↦ by
            have hsK : s < tildeArity σ := by simpa [K] using hs
            have hiK : i.1 + σ.arity i ≤ tildeArity σ := i_add_arity_le_tildeArity i
            have hlhs : (spliceNat i (tupleToList tG) (tupleToList cs))[s]'h1s =
                if s < i.1 then (tupleToList cs).getD s 0
                else if s < i.1 + σ.arity i then (tupleToList tG).getD (s - i.1) 0
                else (tupleToList cs).getD (s - σ.arity i) 0 := by
              simp [spliceNat]
            have hrhs : (tupleToList (spliceC1 σ i tG cs))[s]'hs =
                (spliceC1 σ i tG cs ⟨s, hsK⟩).1 := by
              have hgd := getD_tupleToList (spliceC1 σ i tG cs) ⟨s, hsK⟩ 0
              rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
                at hgd
            rw [hlhs, hrhs]
            dsimp only [spliceC1]
            split_ifs with h1 h2
            · exact getD_tupleToList cs ⟨s, by dsimp [K]; omega⟩ 0
            · exact getD_tupleToList tG ⟨s - i.1, by omega⟩ 0
            · exact getD_tupleToList cs ⟨s - σ.arity i, by dsimp [K]; omega⟩ 0
        have hhd1 : (c1Raw (toRaw G)).headD 0 = x₁.1 := by simp [hc1_eq, hc1]
        have hrep1 : List.replicate (K - σ.arity i) x₁.1 =
            tupleToList (fun _ : Fin (K - σ.arity i) ↦ x₁) :=
          List.ext_getElem (by simp) fun _ _ _ ↦ by simp
        have hlen1 : (c1Raw (toRaw G)).length = (x₁ :: rest1).length := by simp [hc1_eq, hc1]
        have hrlk (u : Fin K → Fin G.numVerts) :
            rawLookup .zero 0 K (toRaw G) (tupleToList u) = G.struct.interp 0 u :=
          rawLookup_toRaw .zero G 0 u
        have hcs_eq : ∀ idx : Fin (K - σ.arity i) → Fin (x₁ :: rest1).length,
            ((tupleToList idx).map fun r ↦ (c1Raw (toRaw G)).getD r 0) =
              tupleToList (fun r ↦ (x₁ :: rest1)[idx r]) := fun idx ↦
          List.ext_getElem (by simp) fun r h1 h2 ↦ by
            have hr : r < K - σ.arity i := by simpa using h2
            have hi2 : (idx ⟨r, hr⟩).1 < ((x₁ :: rest1).map Fin.val).length := by
              simpa using (idx ⟨r, hr⟩).2
            have h1' : r < (tupleToList idx).length := by simpa using hr
            have htr : (tupleToList idx)[r]'h1' = (idx ⟨r, hr⟩).1 := by
              have hgd : (tupleToList idx).getD r 0 = (idx ⟨r, hr⟩).1 :=
                getD_tupleToList idx ⟨r, hr⟩ 0
              rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1', Option.getD_some]
                at hgd
            have hrhs : (tupleToList (fun r ↦ (x₁ :: rest1)[idx r]))[r]'h2 =
                ((x₁ :: rest1)[idx ⟨r, hr⟩]).1 := by
              have hgd : (tupleToList (fun r ↦ (x₁ :: rest1)[idx r])).getD r 0 =
                  ((x₁ :: rest1)[idx ⟨r, hr⟩]).1 :=
                getD_tupleToList (fun r ↦ (x₁ :: rest1)[idx r]) ⟨r, hr⟩ 0
              rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
                at hgd
            rw [List.getElem_map, htr, hc1_eq, hc1, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hi2, Option.getD_some, List.getElem_map, hrhs]; rfl
        dsimp only [mainEval]
        rw [hc0_eq, hts, hhd1, hrep1, hsp_eq, hrlk, hlen1, allTuplesNat_eq_map, List.foldl_map]
        have hce : (c0G.map Fin.val).length = c0G.length := List.length_map _
        suffices hfl : ∀ (ls : List (Fin (K - σ.arity i) → Fin (x₁ :: rest1).length)) acc,
            ls.foldl (fun a idx ↦ a ⊔ rawLookup .zero 0 K (toRaw G)
              (spliceNat i (tupleToList tG)
                ((tupleToList idx).map fun r ↦ (c1Raw (toRaw G)).getD r 0))) acc =
            ls.foldl (fun a idx ↦ a ⊔ G.struct.interp 0
              (spliceC1 σ i tG fun r ↦ (x₁ :: rest1)[idx r])) acc by
          rw [hfl]
          exact (congrArg (fun c1L : List (Fin G.numVerts) ↦
            (allTuples (K - σ.arity i) c1L.length).foldl
              (fun acc idx ↦ acc ⊔ G.struct.interp 0 (spliceC1 σ i tG fun r ↦ c1L[idx r]))
              (G.struct.interp 0 (spliceC1 σ i tG (fun _ ↦ x₁)))) hc1).symm
        intro ls
        induction ls with
        | nil => intro acc; rfl
        | cons idx ls ih =>
          intro acc
          simp only [List.foldl_cons, hcs_eq idx, hsp_eq, hrlk]
          exact ih _
      · rfl

private theorem fromSingleRel_reject_of_not_ok {σ : FinSignature}
    (A : FinRelStruct σ PosetStar) (G : FinRelStruct (tildeSig σ) PosetStar)
    {q : ℕ} (proj : Fin G.numVerts → Fin (q + 1))
    (hf_last : ∀ (f : G.struct.Hom (toSingleRel σ A).struct) (x : Fin G.numVerts),
      f x = Fin.last A.numVerts ↔ proj x = Fin.last q)
    (hok : ¬ (((allTuples (tildeArity σ) G.numVerts).all fun t ↦
        if ∀ s, proj (t s) = Fin.last q then decide (G.struct.interp 0 t = .one) else true) &&
      ((allTuples (tildeArity σ) G.numVerts).all fun t ↦
        if (∀ s, proj (t s) = Fin.last q) ∨ ∃ i, isSliceTuple σ q i (proj ∘ t) then true
        else decide (G.struct.interp 0 t = .zero))) = true) :
    G ∉ MPStar (tildeSig σ) (toSingleRel σ A) := by
  rintro ⟨f⟩
  let f0 : Fin G.numVerts → Fin (A.numVerts + 1) := f
  have hle_one : ∀ a : PosetStar, a ≤ .one → a = .one := by decide
  have hle_zero : ∀ a : PosetStar, a ≤ .zero → a = .zero := by decide
  have hb2 : ((allTuples (tildeArity σ) G.numVerts).all fun t ↦
      if ∀ s, proj (t s) = Fin.last q then decide (G.struct.interp 0 t = .one) else true) =
      true := by
    rw [List.all_eq_true]; intro t _; split_ifs with h2
    · refine decide_eq_true (hle_one _ ?_)
      have hft : (fun s ↦ f0 (t s)) = fun _ ↦ Fin.last A.numVerts :=
        funext fun s ↦ (hf_last f (t s)).mpr (h2 s)
      have hr : G.struct.interp 0 t ≤ (toSingleRel σ A).struct.interp 0 (fun s ↦ f0 (t s)) :=
        f.map_rel 0 t
      rwa [hft, toSingleRel_all_last A] at hr
    · rfl
  have hb3 : ((allTuples (tildeArity σ) G.numVerts).all fun t ↦
      if (∀ s, proj (t s) = Fin.last q) ∨ ∃ i, isSliceTuple σ q i (proj ∘ t) then true
      else decide (G.struct.interp 0 t = .zero)) = true := by
    rw [List.all_eq_true]; intro t _; split_ifs with h12
    · rfl
    · obtain ⟨hn2, hn1⟩ := not_or.mp h12
      refine decide_eq_true (hle_zero _ ?_)
      have ho := toSingleRel_other A (fun s ↦ f0 (t s))
        (fun hall ↦ hn2 fun s ↦ (hf_last f (t s)).mp (hall s))
        fun i hsl ↦ hn1 ⟨i, fun s ↦ by
          have hlast := hf_last f (t s)
          have hlv : (f0 (t s)).1 = A.numVerts ↔ (proj (t s)).1 = q :=
            ⟨fun h ↦ congrArg Fin.val (hlast.mp (Fin.ext h)),
             fun h ↦ congrArg Fin.val (hlast.mpr (Fin.ext h))⟩
          have := (proj (t s)).2; have := (f0 (t s)).2
          exact (show (proj (t s)).1 < q ↔ (f0 (t s)).1 < A.numVerts by omega).trans (hsl s)⟩
      exact ho ▸ f.map_rel 0 t
  exact hok (by rw [hb2, hb3]; rfl)

/-- **Lemma 5.4 (`lem:tildesigmatosigma`, `mpartition_arxiv.tex:553`)**: for every signature `σ`
with `2 ≤ σ.numRels` and positive symbol arities and every nontrivial `(⋆, σ)`-structure `A`
(Observation 2.8), `MP_⋆^{σ̃}(toSingleRel σ A)` reduces in polynomial time to `MP_⋆^σ(A)`. -/
theorem lem_tildesigmatosigma {σ : FinSignature} (hp : 2 ≤ σ.numRels)
    (har : ∀ i : Fin σ.numRels, 1 ≤ σ.arity i) (A : FinRelStruct σ PosetStar)
    (hnt : IsNontrivialTarget A) :
    PolyTimeReducible (encStar (tildeSig σ)) (encStar σ)
      (MPStar (tildeSig σ) (toSingleRel σ A)) (MPStar σ A) := by
  let K := tildeArity σ
  have hK1 : 1 ≤ K := by
    have := arity_le_maxArity σ ⟨0, by omega⟩
    have := har ⟨0, by omega⟩
    dsimp [K, tildeArity]; omega
  let aNe : Bool := decide (0 < A.numVerts)
  have hno : allStarOne σ PosetStar ∉ MPStar σ A := (obs_trivial_star A).2.mp hnt
  have hyes : emptyStarStruct σ ∈ MPStar σ A := emptyStarStruct_mem_mpStar har A
  refine ⟨fromSingleRel σ aNe, computableInPolyTime_fromSingleRel σ aNe, fun G ↦ ?_⟩
  dsimp only [fromSingleRel]
  by_cases hg0 : G.numVerts = 0
  · simp only [hg0, ↓reduceIte]
    have hg_in : G ∈ MPStar (tildeSig σ) (toSingleRel σ A) :=
      ⟨⟨fun v ↦ (Nat.not_lt_zero v.1 (hg0 ▸ v.2)).elim, fun _ t ↦ by
        have ht := (t ⟨0, hK1⟩).2; omega⟩⟩
    exact iff_of_true hg_in hyes
  simp only [hg0, ↓reduceIte]
  by_cases hst : ((List.finRange G.numVerts).any
      fun x ↦ decide (G.struct.interp 0 (fun _ ↦ x) = .star)) = true
  · simp only [hst, ↓reduceIte]
    refine iff_of_false ?_ hno
    rintro ⟨f⟩
    simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq] at hst
    obtain ⟨x, hx⟩ := hst
    have hrel := f.map_rel 0 (fun _ ↦ x)
    change G.struct.interp 0 (fun _ ↦ x) ≤ (toSingleRel σ A).struct.interp 0 (fun _ ↦ f x) at hrel
    rw [hx, toSingleRel_diag hp har A (f x)] at hrel
    split_ifs at hrel <;> exact absurd hrel (by decide)
  simp only [hst, Bool.false_eq_true, ↓reduceIte]
  have hno_star : ∀ x : Fin G.numVerts, G.struct.interp 0 (fun _ ↦ x) ≠ .star := by
    intro x hx
    have : ((List.finRange G.numVerts).any
        fun y ↦ decide (G.struct.interp 0 (fun _ ↦ y) = .star)) = true :=
      List.any_eq_true.mpr ⟨x, List.mem_finRange x, decide_eq_true hx⟩
    exact hst this
  have h01 : ∀ x : Fin G.numVerts,
      G.struct.interp 0 (fun _ ↦ x) = .zero ∨ G.struct.interp 0 (fun _ ↦ x) = .one := by
    intro x
    have hns := hno_star x
    cases hv : G.struct.interp 0 (fun _ ↦ x)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hns hv).elim
  let c1 := (List.finRange G.numVerts).filter
    fun x ↦ decide (G.struct.interp 0 (fun _ ↦ x) = .one)
  let c0 := (List.finRange G.numVerts).filter
    fun x ↦ decide (G.struct.interp 0 (fun _ ↦ x) = .zero)
  change (G ∈ MPStar _ _) ↔ (match hc1 : c1 with | [] => _ | x₁ :: _ => _) ∈ MPStar σ A
  cases hc1 : c1 with
  | nil =>
    have hall_c0 : ∀ x : Fin G.numVerts, G.struct.interp 0 (fun _ ↦ x) = .zero := by
      intro x
      rcases h01 x with h | h
      · exact h
      · have hmem : x ∈ c1 := List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true h⟩
        rw [hc1] at hmem; cases hmem
    by_cases hcond : (aNe && (allTuples K G.numVerts).all
        fun t ↦ decide (G.struct.interp 0 t = .zero)) = true
    · rw [ite_eq_left hcond]
      simp only [aNe, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
      let a0 : Fin (A.numVerts + 1) := ⟨0, Nat.succ_pos _⟩
      refine iff_of_true ⟨⟨fun _ ↦ a0, fun r t ↦ ?_⟩⟩ hyes
      obtain rfl : r = 0 := Fin.eq_zero r
      have htz : G.struct.interp 0 t = .zero := hcond.2 t (mem_allTuples _ _ t)
      have ha0_ne : a0 ≠ Fin.last A.numVerts := fun he ↦ by
        have := congrArg Fin.val he; simp only [a0, Fin.val_last] at this; omega
      have haz : (toSingleRel σ A).struct.interp 0 (fun _ ↦ a0) = .zero := by
        rw [toSingleRel_diag hp har A a0, ite_eq_right ha0_ne]
      change G.struct.interp 0 t ≤ (toSingleRel σ A).struct.interp 0 (fun _ ↦ a0)
      rw [htz, haz]
    · rw [ite_eq_right hcond]
      refine iff_of_false ?_ hno
      rintro ⟨f⟩
      let f0 : Fin G.numVerts → Fin (A.numVerts + 1) := f
      have hfl : ∀ x : Fin G.numVerts, (f0 x).1 < A.numVerts := by
        intro x
        have hrel := f.map_rel 0 (fun _ ↦ x)
        change G.struct.interp 0 (fun _ ↦ x) ≤
          (toSingleRel σ A).struct.interp 0 (fun _ ↦ f0 x) at hrel
        rw [hall_c0 x, toSingleRel_diag hp har A (f0 x)] at hrel
        have hne : f0 x ≠ Fin.last A.numVerts := fun he ↦ by rw [ite_eq_left he] at hrel; cases hrel
        have hlt2 := (f0 x).2
        have hnv : (f0 x).1 ≠ A.numVerts := fun h ↦ hne (Fin.ext h)
        omega
      have ha_pos : 0 < A.numVerts := by
        have := hfl ⟨0, Nat.pos_of_ne_zero hg0⟩; omega
      have htz : ∀ t : Fin K → Fin G.numVerts, G.struct.interp 0 t = .zero := by
        intro t
        have hrel : G.struct.interp 0 t ≤ (toSingleRel σ A).struct.interp 0 (f0 ∘ t) :=
          f.map_rel 0 t
        have ha3 : (toSingleRel σ A).struct.interp 0 (f0 ∘ t) = .zero := by
          refine toSingleRel_other A (f0 ∘ t)
            (fun hall ↦ Nat.lt_irrefl A.numVerts (by
              have h1 := hfl (t ⟨0, hK1⟩)
              have h2 : (f0 (t ⟨0, hK1⟩)).1 = A.numVerts := congrArg Fin.val (hall ⟨0, hK1⟩)
              rwa [h2] at h1))
            fun i hsl ↦ ?_
          have hk := arity_le_maxArity σ i
          have hltK : σ.arity i < K := by dsimp [K, tildeArity]; omega
          by_cases hi0 : i.1 = 0
          · have := (hsl ⟨σ.arity i, hltK⟩).mp (hfl (t ⟨σ.arity i, hltK⟩))
            simp [hi0] at this
          · have := (hsl ⟨0, hK1⟩).mp (hfl (t ⟨0, hK1⟩))
            simp at this; omega
        rw [ha3] at hrel
        exact (show ∀ a : PosetStar, a ≤ .zero → a = .zero by decide) _ hrel
      have : (aNe && (allTuples K G.numVerts).all
          fun t ↦ decide (G.struct.interp 0 t = .zero)) = true := by
        simp [aNe, ha_pos, List.all_eq_true, htz]
      exact hcond this
  | cons x₁ rest1 =>
    let proj (x : Fin G.numVerts) : Fin (c0.length + 1) :=
      if G.struct.interp 0 (fun _ ↦ x) = .zero then
        let idx := c0.idxOf x
        if h : idx < c0.length then ⟨idx, Nat.lt_succ_of_lt h⟩ else Fin.last c0.length
      else Fin.last c0.length
    have hnd0 : c0.Nodup := (List.nodup_finRange _).filter _
    have hproj_c0 : ∀ r : Fin c0.length, proj c0[r] = r.castSucc := by
      intro r
      have hmem : c0[r] ∈ c0 := List.getElem_mem r.2
      have hz : G.struct.interp 0 (fun _ ↦ c0[r]) = .zero :=
        of_decide_eq_true (List.mem_filter.mp hmem).2
      have hidx : c0.idxOf c0[r] = r.1 := hnd0.idxOf_getElem r.1 r.2
      simp only [proj, hz, ↓reduceIte, hidx, r.2, ↓reduceDIte]; rfl
    have hproj_lt : ∀ x : Fin G.numVerts,
        (proj x).1 < c0.length ↔ G.struct.interp 0 (fun _ ↦ x) = .zero := by
      intro x
      by_cases hz : G.struct.interp 0 (fun _ ↦ x) = .zero
      · have hmem : x ∈ c0 := List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hz⟩
        have hlt : c0.idxOf x < c0.length := List.idxOf_lt_length_iff.mpr hmem
        simp [proj, hz, hlt]
      · simp [proj, hz, Fin.last]
    have hproj_get : ∀ x : Fin G.numVerts, (h : (proj x).1 < c0.length) →
        c0[(proj x).1]'h = x := by
      intro x h
      have hz := (hproj_lt x).mp h
      have hmem : x ∈ c0 := List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hz⟩
      have hlt : c0.idxOf x < c0.length := List.idxOf_lt_length_iff.mpr hmem
      have hpv : (proj x).1 = c0.idxOf x := by simp [proj, hz, hlt]
      simp [hpv, List.getElem_idxOf hlt]
    have hproj_last : ∀ x : Fin G.numVerts,
        proj x = Fin.last c0.length ↔ G.struct.interp 0 (fun _ ↦ x) = .one := by
      intro x
      rcases h01 x with hz | ho
      · have hlt := (hproj_lt x).mpr hz
        simp [hz, Fin.ext_iff, Fin.last]; omega
      · simp [proj, ho]
    have hf_last : ∀ (f : G.struct.Hom (toSingleRel σ A).struct) (x : Fin G.numVerts),
        (f x : Fin (A.numVerts + 1)) = Fin.last A.numVerts ↔ proj x = Fin.last c0.length := by
      intro f x
      let fx : Fin (A.numVerts + 1) := f x
      rw [hproj_last x]
      have hrel := f.map_rel 0 (fun _ ↦ x)
      change G.struct.interp 0 (fun _ ↦ x) ≤
        (toSingleRel σ A).struct.interp 0 (fun _ ↦ fx) at hrel
      rw [toSingleRel_diag hp har A fx] at hrel
      rcases h01 x with hz | ho <;> by_cases hfA : fx = Fin.last A.numVerts
      · rw [hz, ite_eq_left hfA] at hrel; cases hrel
      · exact iff_of_false hfA (by rw [hz]; decide)
      · exact iff_of_true hfA ho
      · rw [ho, ite_eq_right hfA] at hrel; cases hrel
    have hmem_c1 : ∀ y ∈ x₁ :: rest1, G.struct.interp 0 (fun _ ↦ y) = .one := fun y hy ↦ by
      have hy' : y ∈ c1 := hc1 ▸ hy
      exact of_decide_eq_true (List.mem_filter.mp hy').2
    have hc1_iff : ∀ y : Fin G.numVerts,
        y ∈ x₁ :: rest1 ↔ G.struct.interp 0 (fun _ ↦ y) = .one := fun y ↦ by
      rw [← hc1]; simp [c1]
    have foldl_sup_le_iff : ∀ {α : Type} (l : List α) (fn : α → PosetStar)
        (init b : PosetStar),
        l.foldl (fun acc x ↦ acc ⊔ fn x) init ≤ b ↔ init ≤ b ∧ ∀ x ∈ l, fn x ≤ b := by
      intro α l fn init b
      induction l generalizing init with
      | nil => simp
      | cons a as ih =>
        simp only [List.foldl_cons, ih, sup_le_iff, List.mem_cons, forall_eq_or_imp]; tauto
    dsimp only
    let b2Ok : Bool := (allTuples K G.numVerts).all fun t ↦
      if ∀ s, proj (t s) = Fin.last c0.length then decide (G.struct.interp 0 t = .one)
      else true
    let b3Ok : Bool := (allTuples K G.numVerts).all fun t ↦
      if (∀ s, proj (t s) = Fin.last c0.length) ∨
          ∃ i : Fin σ.numRels, isSliceTuple σ c0.length i (proj ∘ t) then true
      else decide (G.struct.interp 0 t = .zero)
    let B : FinRelStruct σ PosetStar :=
      { numVerts := c0.length
        struct :=
          { interp := fun i t ↦
              let tG : Fin (σ.arity i) → Fin G.numVerts := fun r ↦ c0[t r]
              let rest := K - σ.arity i
              let dflt := spliceC1 σ i tG (fun _ ↦ x₁)
              (allTuples rest c1.length).foldl
                (fun acc idx ↦
                  acc ⊔ G.struct.interp 0 (spliceC1 σ i tG (fun r ↦ c1[idx r])))
                (G.struct.interp 0 dflt) } }
    have hB_interp : ∀ (i : Fin σ.numRels) (t : Fin (σ.arity i) → Fin c0.length),
        B.struct.interp i t =
          (allTuples (K - σ.arity i) (x₁ :: rest1).length).foldl
            (fun acc idx ↦
              acc ⊔ G.struct.interp 0 (spliceC1 σ i (fun r ↦ c0[t r])
                fun r ↦ (x₁ :: rest1)[idx r]))
            (G.struct.interp 0 (spliceC1 σ i (fun r ↦ c0[t r]) (fun _ ↦ x₁))) := by
      intro i t
      exact congrArg (fun c1L : List (Fin G.numVerts) ↦
        (allTuples (K - σ.arity i) c1L.length).foldl
          (fun acc idx ↦
            acc ⊔ G.struct.interp 0 (spliceC1 σ i (fun r ↦ c0[t r]) fun r ↦ c1L[idx r]))
          (G.struct.interp 0 (spliceC1 σ i (fun r ↦ c0[t r]) (fun _ ↦ x₁)))) hc1
    change (G ∈ MPStar (tildeSig σ) (toSingleRel σ A)) ↔
      (if (b2Ok && b3Ok) = true then B else allStarOne σ PosetStar) ∈ MPStar σ A
    by_cases hok : (b2Ok && b3Ok) = true
    · rw [ite_eq_left hok]
      simp only [b2Ok, b3Ok, Bool.and_eq_true, List.all_eq_true] at hok
      obtain ⟨hb2, hb3⟩ := hok
      constructor
      · -- `G → toSingleRel σ A ⟹ B → A`.
        rintro ⟨f⟩
        let f0 : Fin G.numVerts → Fin (A.numVerts + 1) := f
        let g (r : Fin c0.length) : Fin A.numVerts :=
          ⟨(f0 c0[r]).1, by
            have hne : f0 c0[r] ≠ Fin.last A.numVerts :=
              (hf_last f c0[r]).not.mpr (by rw [hproj_c0]; exact Fin.castSucc_ne_last r)
            have hlt : (f0 c0[r]).1 < A.numVerts + 1 := (f0 c0[r]).2
            have hnv : (f0 c0[r]).1 ≠ A.numVerts := fun h ↦ hne (Fin.ext h)
            omega⟩
        refine ⟨⟨g, fun i t ↦ ?_⟩⟩
        change B.struct.interp i t ≤ A.struct.interp i (g ∘ t)
        rw [hB_interp, foldl_sup_le_iff]
        have hsp : ∀ cs : Fin (K - σ.arity i) → Fin G.numVerts,
            (∀ r, G.struct.interp 0 (fun _ ↦ cs r) = .one) →
            G.struct.interp 0 (spliceC1 σ i (fun r ↦ c0[t r]) cs) ≤ A.struct.interp i (g ∘ t) := by
          intro cs hcs
          have hcomp : (fun s ↦ f0 (spliceC1 σ i (fun r ↦ c0[t r]) cs s)) =
              embedSliceTuple σ i (g ∘ t) := by
            funext s
            dsimp [spliceC1, embedSliceTuple]
            by_cases hs1 : s.1 < i.1
            · have hn : ¬ (i.1 ≤ s.1 ∧ s.1 < i.1 + σ.arity i) := by omega
              rw [dite_eq_left hs1, dite_eq_right hn]
              exact (hf_last f _).mpr ((hproj_last _).mpr (hcs _))
            · by_cases hs2 : s.1 < i.1 + σ.arity i
              · have hy : i.1 ≤ s.1 ∧ s.1 < i.1 + σ.arity i := ⟨by omega, hs2⟩
                rw [dite_eq_right hs1, dite_eq_left hs2, dite_eq_left hy]
                exact Fin.ext rfl
              · have hn : ¬ (i.1 ≤ s.1 ∧ s.1 < i.1 + σ.arity i) := by omega
                rw [dite_eq_right hs1, dite_eq_right hs2, dite_eq_right hn]
                exact (hf_last f _).mpr ((hproj_last _).mpr (hcs _))
          have hrel : G.struct.interp 0 (spliceC1 σ i (fun r ↦ c0[t r]) cs) ≤
              (toSingleRel σ A).struct.interp 0
                (fun s ↦ f0 (spliceC1 σ i (fun r ↦ c0[t r]) cs s)) :=
            f.map_rel 0 (spliceC1 σ i (fun r ↦ c0[t r]) cs)
          rwa [hcomp, toSingleRel_embedSlice har A i (g ∘ t)] at hrel
        exact ⟨hsp _ fun _ ↦ hmem_c1 x₁ List.mem_cons_self,
          fun idx _ ↦ hsp _ fun r ↦ hmem_c1 _ (List.getElem_mem (idx r).2)⟩
      · -- `B → A ⟹ G → toSingleRel σ A` (via `G → toSingleRel σ B → toSingleRel σ A`).
        rintro ⟨g⟩
        obtain ⟨gh⟩ := (hom_toSingleRel_iff hp har B A).mpr ⟨g⟩
        refine ⟨gh.comp ⟨proj, fun r (t : Fin K → Fin G.numVerts) ↦ ?_⟩⟩
        obtain rfl : r = 0 := Fin.eq_zero r
        change G.struct.interp 0 t ≤ (toSingleRel σ B).struct.interp 0 (fun s ↦ proj (t s))
        by_cases h2 : ∀ s, proj (t s) = Fin.last c0.length
        · have hpt' : (fun s : Fin K ↦ (proj (t s) : Fin (B.numVerts + 1))) =
              (fun _ ↦ Fin.last B.numVerts) := funext h2
          rw [hpt', toSingleRel_all_last]
          have hone := hb2 t (mem_allTuples _ _ t)
          rw [ite_eq_left h2, decide_eq_true_eq] at hone
          rw [hone]
        · by_cases h1 : ∃ i : Fin σ.numRels, isSliceTuple σ c0.length i (proj ∘ t)
          · obtain ⟨i, hsl⟩ := h1
            let tB : Fin (σ.arity i) → Fin B.numVerts := fun r ↦
              let s : Fin K :=
                ⟨i.1 + r.1, by have := i_add_arity_le_tildeArity i; dsimp [K]; omega⟩
              ⟨(proj (t s)).1, (hsl s).mpr ⟨by dsimp [s]; omega, by dsimp [s]; omega⟩⟩
            have hpt_eq : (fun s : Fin K ↦ (proj (t s) : Fin (B.numVerts + 1))) =
                embedSliceTuple σ i tB := by
              funext s; dsimp [embedSliceTuple, tB]
              split_ifs with hs
              · exact (Fin.ext (congrArg (fun q : Fin _ ↦ (proj (t q)).1)
                  (Fin.ext (show i.1 + (s.1 - i.1) = s.1 by have := hs.1; omega)))).symm
              · have hge : ¬ (proj (t s)).1 < c0.length := (hsl s).not.mpr hs
                have hlt : (proj (t s)).1 < c0.length + 1 := (proj (t s)).2
                exact Fin.ext (by simp only [B, Fin.val_last]; omega)
            rw [hpt_eq, toSingleRel_embedSlice har B i tB, hB_interp]
            -- Factor `t = spliceC1 σ i (fun r ↦ c0[tB r]) (fun r ↦ (x₁ :: rest1)[idx r])`.
            let csVal (r : Fin (K - σ.arity i)) : Fin G.numVerts :=
              if hr : r.1 < i.1 then
                t ⟨r.1, by have := i_add_arity_le_tildeArity i; dsimp [K]; omega⟩
              else t ⟨r.1 + σ.arity i, by have := r.2; omega⟩
            have hcs_one : ∀ r, csVal r ∈ x₁ :: rest1 := by
              intro r
              rw [hc1_iff, ← hproj_last]
              dsimp [csVal]
              split_ifs with hr
              · have hs1 : r.1 < K := by have := i_add_arity_le_tildeArity i; dsimp [K]; omega
                have hn : ¬ (proj (t ⟨r.1, hs1⟩)).1 < c0.length :=
                  (hsl ⟨r.1, hs1⟩).not.mpr (by dsimp; omega)
                have hlt2 := (proj (t ⟨r.1, hs1⟩)).2
                exact Fin.ext (by simp only [Fin.val_last]; omega)
              · have hs2 : r.1 + σ.arity i < K := by have := r.2; omega
                have hn : ¬ (proj (t ⟨r.1 + σ.arity i, hs2⟩)).1 < c0.length :=
                  (hsl ⟨r.1 + σ.arity i, hs2⟩).not.mpr (by dsimp; omega)
                have hlt2 := (proj (t ⟨r.1 + σ.arity i, hs2⟩)).2
                exact Fin.ext (by simp only [Fin.val_last]; omega)
            let idx (r : Fin (K - σ.arity i)) : Fin (x₁ :: rest1).length :=
              ⟨(x₁ :: rest1).idxOf (csVal r), List.idxOf_lt_length_iff.mpr (hcs_one r)⟩
            have ht_sp : spliceC1 σ i (fun r ↦ c0[tB r]) (fun r ↦ (x₁ :: rest1)[idx r]) = t := by
              funext s
              dsimp [spliceC1]
              split_ifs with hs1 hs2
              · dsimp [idx]
                rw [List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hcs_one _))]
                simp [csVal, hs1]
              · dsimp [tB]
                have hget := hproj_get (t ⟨i.1 + (s.1 - i.1), by omega⟩)
                  ((hsl ⟨i.1 + (s.1 - i.1), by omega⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩)
                have hseq : (⟨i.1 + (s.1 - i.1), by omega⟩ : Fin K) = s :=
                  Fin.ext (by dsimp; omega)
                simpa [hseq] using hget
              · dsimp [idx]
                rw [List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hcs_one _))]
                have hnr : ¬ (s.1 - σ.arity i) < i.1 := by omega
                have hseq : (s.1 - σ.arity i) + σ.arity i = s.1 := by omega
                simp [csVal, hnr, hseq]
            have hle_fold : ∀ (ls : List (Fin (K - σ.arity i) → Fin (x₁ :: rest1).length))
                (init : PosetStar), idx ∈ ls →
                G.struct.interp 0 (spliceC1 σ i (fun r ↦ c0[tB r])
                  fun r ↦ (x₁ :: rest1)[idx r]) ≤
                ls.foldl (fun a id' ↦ a ⊔ G.struct.interp 0
                  (spliceC1 σ i (fun r ↦ c0[tB r]) fun r ↦ (x₁ :: rest1)[id' r])) init := by
              intro ls init hmem
              have := (foldl_sup_le_iff ls
                (fun id' ↦ G.struct.interp 0 (spliceC1 σ i (fun r ↦ c0[tB r])
                  fun r ↦ (x₁ :: rest1)[id' r])) init
                (ls.foldl (fun a id' ↦ a ⊔ G.struct.interp 0
                  (spliceC1 σ i (fun r ↦ c0[tB r]) fun r ↦ (x₁ :: rest1)[id' r])) init)).mp le_rfl
              exact this.2 idx hmem
            have := hle_fold (allTuples (K - σ.arity i) (x₁ :: rest1).length)
              (G.struct.interp 0 (spliceC1 σ i (fun r ↦ c0[tB r]) (fun _ ↦ x₁)))
              (mem_allTuples _ _ idx)
            rwa [ht_sp] at this
          · have hpt3 := toSingleRel_other B (fun s ↦ proj (t s)) h2 (fun i hsl ↦ h1 ⟨i, hsl⟩)
            have hgt0 := hb3 t (mem_allTuples _ _ t)
            have hnot : ¬ ((∀ s, proj (t s) = Fin.last c0.length) ∨
                ∃ i, isSliceTuple σ c0.length i (proj ∘ t)) := by tauto
            rw [ite_eq_right hnot, decide_eq_true_eq] at hgt0
            rw [hpt3, hgt0]
    · -- Either `b2Ok` or `b3Ok` failed, so `G ↛ toSingleRel σ A`.
      rw [ite_eq_right hok]
      exact iff_of_false (fromSingleRel_reject_of_not_ok A G proj hf_last hok) hno

/-- Problem-level polynomial-time equivalence `MP_⋆^σ(A) ≡_P MP_⋆^{σ̃}(toSingleRel σ A)` for
`2 ≤ σ.numRels`, `∀ i, 1 ≤ σ.arity i`, and nontrivial target `A`
(`mpartition_arxiv.tex:517,553,638`). -/
theorem polyTimeEquiv_many_to_one {σ : FinSignature} (hp : 2 ≤ σ.numRels)
    (har : ∀ i : Fin σ.numRels, 1 ≤ σ.arity i) (A : FinRelStruct σ PosetStar)
    (hnt : IsNontrivialTarget A) :
    PolyTimeEquiv (encStar σ) (encStar (tildeSig σ))
      (MPStar σ A) (MPStar (tildeSig σ) (toSingleRel σ A)) :=
  ⟨lem_sigmatotildesigma hp har A, lem_tildesigmatosigma hp har A hnt⟩

/-- Single-symbol identity recast `FinRelStruct σ PosetStar ≃ FinRelStruct (tildeSig σ) PosetStar`
when `σ.numRels = 1`. -/
private def singleSymRecast {σ : FinSignature} (hp1 : σ.numRels = 1)
    (A : FinRelStruct σ PosetStar) : FinRelStruct (tildeSig σ) PosetStar where
  numVerts := A.numVerts
  struct :=
    { interp := fun _ t ↦
        A.struct.interp ⟨0, by omega⟩ (t ∘ Fin.cast (by
          have hl : List.finRange σ.numRels = [⟨0, by omega⟩] := by
            refine List.ext_getElem (by simp [hp1]) fun i h1 _ ↦ ?_
            have hi : i = 0 := by simp [hp1] at h1; omega
            subst hi; simp
          simp [tildeArity, maxArity, hl, hp1])) }

/-- **Theorem 5.5 (`thm:manytoone`, `mpartition_arxiv.tex:638-640`)**: for every finite signature
`σ` with `1 ≤ σ.numRels` and positive symbol arities (`∀ i, 1 ≤ σ.arity i`), if the single-relation
class `MP_⋆^{σ̃}` (where `σ̃ = {R}` has arity `maxArity σ + σ.numRels - 1`) has a `P`/`NP`-complete
dichotomy, then `MP_⋆^σ` has a `P`/`NP`-complete dichotomy. -/
theorem thm_manytoone {σ : FinSignature} (hp : 1 ≤ σ.numRels)
    (har : ∀ i : Fin σ.numRels, 1 ≤ σ.arity i)
    (hd : HasPNPDichotomy (encStar (tildeSig σ)) (MPStar (tildeSig σ))) :
    HasPNPDichotomy (encStar σ) (MPStar σ) := by
  intro A _
  by_cases hnt : IsNontrivialTarget A
  · by_cases hp2 : 2 ≤ σ.numRels
    · have heq := polyTimeEquiv_many_to_one hp2 har A hnt
      exact (hd (toSingleRel σ A) trivial).imp
        heq.mem_P_iff.mpr (polyTimeEquiv_npComplete_iff heq).mpr
    · have hp1 : σ.numRels = 1 := by omega
      have har_eq : σ.arity ⟨0, by omega⟩ = tildeArity σ := by
        have hl : List.finRange σ.numRels = [⟨0, by omega⟩] := by
          refine List.ext_getElem (by simp [hp1]) fun i h1 _ ↦ by
            have hi : i = 0 := by simp [hp1] at h1; omega
            subst hi; simp
        simp [tildeArity, maxArity, hl, hp1]
      have hmap_cast : ∀ {n k₁ k₂ : ℕ} (hk : k₁ = k₂)
          (fn : (Fin k₁ → Fin n) → PosetStar),
          (allTuples k₂ n).map (fun t ↦ fn (t ∘ Fin.cast hk)) = (allTuples k₁ n).map fn := by
        intro n k₁ k₂ hk fn; subst hk; rfl
      have hraw_eq : ∀ G : FinRelStruct σ PosetStar,
          toRaw (singleSymRecast hp1 G) = toRaw G := by
        intro G
        have hl1 : List.finRange σ.numRels = [⟨0, by omega⟩] := by
          refine List.ext_getElem (by simp [hp1]) fun i h1 _ ↦ by
            have hi : i = 0 := by simp [hp1] at h1; omega
            subst hi; simp
        simp only [toRaw_eq, singleSymRecast, tildeSig, hl1, List.finRange_succ,
          List.finRange_zero, List.map_cons, List.map_nil, FinSignature.singleRelSig_numRels,
          FinSignature.singleRelSig_arity, Prod.mk.injEq, true_and, List.cons.injEq, and_true]
        exact hmap_cast har_eq (G.struct.interp ⟨0, by omega⟩)
      let inv (G' : FinRelStruct (tildeSig σ) PosetStar) : FinRelStruct σ PosetStar :=
        { numVerts := G'.numVerts
          struct := { interp := fun i t ↦
            G'.struct.interp 0 (t ∘ Fin.cast (by
              have : i = ⟨0, by omega⟩ := Fin.ext (by omega)
              subst this; exact har_eq.symm)) } }
      have hinv_raw : ∀ G', toRaw (inv G') = toRaw G' := by
        intro G'
        have hl1 : List.finRange σ.numRels = [⟨0, by omega⟩] := by
          refine List.ext_getElem (by simp [hp1]) fun i h1 _ ↦ by
            have hi : i = 0 := by simp [hp1] at h1; omega
            subst hi; simp
        simp only [toRaw_eq, inv, tildeSig, hl1, List.finRange_succ, List.finRange_zero,
          List.map_cons, List.map_nil, FinSignature.singleRelSig_numRels,
          FinSignature.singleRelSig_arity, Prod.mk.injEq, true_and, List.cons.injEq, and_true]
        exact hmap_cast har_eq.symm (G'.struct.interp 0)
      have heq : PolyTimeEquiv (encStar σ) (encStar (tildeSig σ))
          (MPStar σ A) (MPStar (tildeSig σ) (singleSymRecast hp1 A)) :=
        ⟨⟨singleSymRecast hp1, computableInPolyTime_of_raw ComputableInPolyTime.id' hraw_eq,
          fun B ↦ ⟨fun ⟨f⟩ ↦ ⟨⟨f, fun _ t ↦ f.map_rel _ _⟩⟩,
            fun ⟨f⟩ ↦ ⟨⟨f, fun i t ↦ by
              have : i = ⟨0, by omega⟩ := Fin.ext (by omega)
              subst this
              simpa [singleSymRecast, Function.comp_def] using
                f.map_rel 0 (t ∘ Fin.cast har_eq.symm)⟩⟩⟩⟩,
         ⟨inv, computableInPolyTime_of_raw ComputableInPolyTime.id' hinv_raw,
          fun B' ↦ ⟨fun ⟨f⟩ ↦ ⟨⟨f, fun i t ↦ by
              have : i = ⟨0, by omega⟩ := Fin.ext (by omega)
              subst this
              simpa [inv, singleSymRecast, Function.comp_def] using
                f.map_rel 0 (t ∘ Fin.cast har_eq.symm)⟩⟩,
            fun ⟨f⟩ ↦ ⟨⟨f, fun r t ↦ by
              obtain rfl : r = 0 := Fin.eq_zero r
              simpa [inv, singleSymRecast, Function.comp_def] using
                f.map_rel ⟨0, by omega⟩ (t ∘ Fin.cast har_eq)⟩⟩⟩⟩⟩
      exact (hd (singleSymRecast hp1 A) trivial).imp
        heq.mem_P_iff.mpr (polyTimeEquiv_npComplete_iff heq).mpr
  · -- Trivial target (`HasUniversalStarVertex A`): `MPStar σ A = Set.univ ∈ P`!
    rw [not_isNontrivialTarget_iff] at hnt
    refine Or.inl ?_
    rw [(obs_trivial_star A).1 hnt |>.2]
    exact univ_mem_P

/-- **Figure 1 (`fig:aritiesdiagram`, `mpartition_arxiv.tex:651-658`)**: for any finite signature
`σ` with `1 ≤ σ.numRels` and `∀ i, 2 ≤ σ.arity i`, a `P`/`NP`-complete dichotomy for the
single-relation matrix partition family `MP^{σ̃}` implies `P`/`NP`-complete dichotomies for all five
other classes in Figure 1: `MP_⋆^{σ̃}`, `MP_⋆^σ`, `MP^σ`, `MP_⋆`, and `MP`. -/
theorem fig_arities_dichotomy_chain {σ : FinSignature} (hp : 1 ≤ σ.numRels)
    (har : ∀ i : Fin σ.numRels, 2 ≤ σ.arity i)
    (hd : HasPNPDichotomy (enc01 (tildeSig σ)) (MP (tildeSig σ))) :
    HasPNPDichotomy (encStar (tildeSig σ)) (MPStar (tildeSig σ)) ∧
    HasPNPDichotomy (encStar σ) (MPStar σ) ∧
    HasPNPDichotomy (enc01 σ) (MP σ) ∧
    HasPNPDichotomy (encStar FinSignature.dirGraphSig) MPStarGraph ∧
    HasPNPDichotomy (enc01 FinSignature.dirGraphSig) MPGraph := by
  have hK2 : ∀ r : Fin (tildeSig σ).numRels, 2 ≤ (tildeSig σ).arity r := fun _ ↦ by
    have := arity_le_maxArity σ ⟨0, hp⟩
    have := har ⟨0, hp⟩
    dsimp [tildeSig, tildeArity]; omega
  have h1 : HasPNPDichotomy (encStar (tildeSig σ)) (MPStar (tildeSig σ)) :=
    (hasPNPDichotomy_mp_iff_mpStar hK2).mp hd
  have h2 : HasPNPDichotomy (encStar σ) (MPStar σ) :=
    thm_manytoone hp (fun i ↦ (by decide : 1 ≤ 2).trans (har i)) h1
  have h3 : HasPNPDichotomy (enc01 σ) (MP σ) :=
    (hasPNPDichotomy_mp_iff_mpStar har).mpr h2
  have h4 : HasPNPDichotomy (encStar FinSignature.dirGraphSig) MPStarGraph :=
    hasPNPDichotomy_mpStarGraph_of_many σ hp (har ⟨0, hp⟩) h2
  have h5 : HasPNPDichotomy (enc01 FinSignature.dirGraphSig) MPGraph :=
    (hasPNPDichotomy_mp_iff_mpStar (fun _ ↦ le_rfl)).mpr h4
  exact ⟨h1, h2, h3, h4, h5⟩

end ManyToOne

end Papers.arxiv_2107_13809
