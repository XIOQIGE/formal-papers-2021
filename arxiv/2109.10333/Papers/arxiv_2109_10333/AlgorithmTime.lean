module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, Valia Mitsou, "Fine-grained
   Meta-Theorems for Vertex Integrity", arXiv:2109.10333, https://arxiv.org/abs/2109.10333, DOI:
   https://doi.org/10.46298/lmcs-20(4:18)2024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10333.Algorithms
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Kernelization Certificates and Theorems `thmFOalg` and `thmMSOalg`

This module proves that `foKernel` and `msoKernel` run in polynomial time on multi-tape Turing
machines (completing Lemmas `lem:FOkernel` and `lem:MSOkernel`), and composes them with
`PrenexMSO.computableInO_evalPrenex` to establish Theorems `thmFOalg` and `thmMSOalg` of Lampis
and Mitsou, *Fine-grained Meta-Theorems for Vertex Integrity* (`arXiv:2109.10333`, LMCS 2024,
`vimeta.tex:473-482`).

## Main results

* `computableInPolyTime_foKernel`: `foKernel` is computable in polynomial time (`lem:FOkernel`).
* `computableInPolyTime_msoKernel`: `msoKernel` is computable in polynomial time (`lem:MSOkernel`).
* `thmFOalg`: FO model checking in time
  `O((2 ^ (C * k ^ 2) * (q + 1)) ^ q * (|φ| + 1) ^ D + (|(G, S, φ)| + 1) ^ E)`
  (and `O((2 ^ (C * k ^ 2) * (q + 1)) ^ q + (|(G, S, φ)| + 1) ^ E)` whenever `|φ| ≤ 2 ^ (C₀ * q)`).
* `thmMSOalg`: MSO model checking in time
  `O((2 ^ (2 ^ (C * (k ^ 2 + k * q₂))) * (q₁ + 1)) ^ q₁ * (|φ| + 1) ^ D + (|(G, S, φ)| + 1) ^ E)`.
-/

public section

namespace Papers.arxiv_2109_10333

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PaperLib.SimpleGraph Triplet MSOFormula PrenexMSO

/-! ### Polynomial-Time Certificates for `components`, `foKernel`, and `msoKernel` -/

private theorem computableInPolyTime_modelCheckInstance_equiv :
    ComputableInPolyTime modelCheckInstanceEquiv encModelCheckInstance
      (encPair encGraph (encPair (encList encNat) encPrenexMSO)) :=
  of_eq fun _ => rfl

private theorem computableInPolyTime_graph_to_pair :
    ComputableInPolyTime (fun G : Graph => (G.vertices, G.edges)) encGraph
      (encPair (encList encNat) (encList (encPair encNat encNat))) :=
  of_eq fun _ => rfl

private theorem computableInPolyTime_graph_mk :
    ComputableInPolyTime (fun p : List ℕ × List (ℕ × ℕ) => Graph.mk p.1 p.2)
      (encPair (encList encNat) (encList (encPair encNat encNat))) encGraph :=
  of_eq fun _ => rfl

private theorem computableInPolyTime_graph_vertices :
    ComputableInPolyTime Graph.vertices encGraph (encList encNat) :=
  (fst (encList encNat) (encList (encPair encNat encNat))).comp computableInPolyTime_graph_to_pair

private theorem length_encList_mono_sublist_local {α : Type*} {enc : α ↪ List Bool}
    {l₁ l₂ : List α} (h : l₁.Sublist l₂) : (encList enc l₁).length ≤ (encList enc l₂).length := by
  rw [length_encList, length_encList]
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega

private theorem length_encList_le_mul_local {α : Type*} (enc : α ↪ List Bool) (l : List α) (b : ℕ)
    (h : ∀ x ∈ l, (enc x).length ≤ b) :
    (encList enc l).length ≤ l.length * (2 * b + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := h a (by simp)
    have hxs := ih (fun x hx => h x (by simp [hx]))
    nlinarith

private theorem length_distinctVertices_le_vertices (G : Graph) :
    G.distinctVertices.length ≤ G.vertices.length := by
  rw [Graph.length_distinctVertices]
  exact List.toFinset_card_le G.vertices

@[fun_prop]
theorem computableInPolyTime_modelCheckInstance_graph :
    ComputableInPolyTime ModelCheckInstance.graph encModelCheckInstance encGraph :=
  (fst encGraph (encPair (encList encNat) encPrenexMSO)).comp
    computableInPolyTime_modelCheckInstance_equiv

@[fun_prop]
theorem computableInPolyTime_modelCheckInstance_sep :
    ComputableInPolyTime ModelCheckInstance.sep encModelCheckInstance (encList encNat) :=
  ((fst (encList encNat) encPrenexMSO).comp
    (snd encGraph (encPair (encList encNat) encPrenexMSO))).comp
    computableInPolyTime_modelCheckInstance_equiv

@[fun_prop]
theorem computableInPolyTime_modelCheckInstance_formula :
    ComputableInPolyTime ModelCheckInstance.formula encModelCheckInstance encPrenexMSO :=
  ((snd (encList encNat) encPrenexMSO).comp
    (snd encGraph (encPair (encList encNat) encPrenexMSO))).comp
    computableInPolyTime_modelCheckInstance_equiv

/-- `remVerts` is polynomial-time. -/
theorem computableInPolyTime_remVerts :
    ComputableInPolyTime (fun p : Graph × List ℕ => remVerts p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  simp only [remVerts_eq]
  let encIn := encPair encGraph (encList encNat)
  have hdv := Graph.computableInPolyTime_distinctVertices.comp (fst encGraph (encList encNat))
  exact filterWith (encIn := encIn) (encP := encList encNat) (encA := encNat)
    (test := fun q : List ℕ × ℕ => !(decide (q.2 ∈ q.1)))
    (par := Prod.snd) (list := fun p => p.1.distinctVertices)
    (bool_not.comp (decide_mem (fst (encList encNat) encNat) (snd (encList encNat) encNat)))
    (snd _ _) hdv

/-- `sepVerts` is polynomial-time. -/
theorem computableInPolyTime_sepVerts :
    ComputableInPolyTime (fun p : Graph × List ℕ => sepVerts p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  simp only [sepVerts_eq]
  let encIn := encPair encGraph (encList encNat)
  have hdv := Graph.computableInPolyTime_distinctVertices.comp (fst encGraph (encList encNat))
  exact filterWith (encIn := encIn) (encP := encList encNat) (encA := encNat)
    (test := fun q : List ℕ × ℕ => decide (q.2 ∈ q.1))
    (par := Prod.snd) (list := fun p => p.1.distinctVertices)
    (decide_mem (fst (encList encNat) encNat) (snd (encList encNat) encNat))
    (snd _ _) hdv

/-- `reachStep` is polynomial-time. -/
private theorem computableInPolyTime_reachStep :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => reachStep p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat) := by
  simp only [reachStep_eq]
  let encIn := encPair (encPair encGraph (encList encNat)) (encList encNat)
  let encP := encPair encGraph (encList encNat)
  have htest : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × ℕ =>
        decide (q.2 ∈ q.1.2) || q.1.2.any fun w => q.1.1.adjBool w q.2)
      (encPair encP encNat) encBool := by
    let encQ := encPair encP encNat
    have hmem :=
      decide_mem ((snd encGraph (encList encNat)).comp (fst encP encNat)) (snd encP encNat)
    have hany := anyWith (encIn := encQ) (encP := encPair encGraph encNat) (encA := encNat)
      (test := fun r : (Graph × ℕ) × ℕ => r.1.1.adjBool r.2 r.1.2)
      (par := fun q : (Graph × List ℕ) × ℕ => (q.1.1, q.2))
      (list := fun q => q.1.2)
      (Graph.computableInPolyTime_adjBool_comp
        ((fst encGraph encNat).comp (fst _ _)) (snd _ _) ((snd encGraph encNat).comp (fst _ _)))
      (((fst encGraph (encList encNat)).comp (fst _ _)).prod (snd _ _))
      ((snd encGraph (encList encNat)).comp (fst _ _))
    exact bool_or.comp (hmem.prod hany)
  exact filterWith (encIn := encIn) (encP := encP) (encA := encNat)
    (test := fun q : (Graph × List ℕ) × ℕ =>
      decide (q.2 ∈ q.1.2) || q.1.2.any fun w => q.1.1.adjBool w q.2)
    (par := fun p : (Graph × List ℕ) × List ℕ => (p.1.1, p.2))
    (list := fun p => p.1.2)
    htest
    (((fst encGraph (encList encNat)).comp (fst _ _)).prod (snd _ _))
    ((snd encGraph (encList encNat)).comp (fst _ _))

/-- `reachFrom` is polynomial-time. -/
theorem computableInPolyTime_reachFrom :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => reachFrom p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
  simp only [reachFrom_eq]
  let encP := encPair encGraph (encList encNat)
  let encIn := encPair encP encNat
  have hR : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2)
      encIn (encList encNat) := (snd encGraph (encList encNat)).comp (fst _ _)
  have hlist : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => List.range p.1.2.length)
      encIn (encList encUnary) :=
    range.comp ((length_list encNat).comp hR)
  have hinit : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ => p.1.2.filter fun v => v == p.2) encIn (encList encNat) :=
    filterWith (encIn := encIn) (encP := encNat) (encA := encNat)
      (test := fun q : ℕ × ℕ => q.2 == q.1)
      (par := Prod.snd) (list := fun p => p.1.2)
      (beq (snd encNat encNat) (fst encNat encNat)) (snd _ _) hR
  exact foldlWith (encIn := encIn) (encP := encP) (encA := encUnary)
    (encL := encList encUnary) (encB := encList encNat)
    (par := Prod.fst) (list := fun p => List.range p.1.2.length)
    (init := fun p => p.1.2.filter fun v => v == p.2)
    (step := fun par C _ => reachStep par.1 par.2 C)
    (fst _ _) hlist hinit
    (computableInPolyTime_reachStep.comp (fst _ _))
    (B := fun p => (encList encNat p.1.2).length)
    hR.polyBounded_length
    (by
      intro p i _
      have hsub : (((List.range p.1.2.length).take i).foldl
          (fun C _ => reachStep p.1.1 p.1.2 C)
          (p.1.2.filter fun v => v == p.2)).Sublist p.1.2 := by
        suffices ∀ (l : List ℕ) (C : List ℕ), C.Sublist p.1.2 →
            (l.foldl (fun acc _ => reachStep p.1.1 p.1.2 acc) C).Sublist p.1.2 from
          this _ _ List.filter_sublist
        intro l
        induction l with
        | nil => intro C hC; exact hC
        | cons _ ls ih => intro C _; exact ih _ List.filter_sublist
      exact length_encList_mono_sublist_local hsub)

/-- `components` is polynomial-time. -/
theorem computableInPolyTime_components :
    ComputableInPolyTime (fun p : Graph × List ℕ => components p.1 p.2)
      (encPair encGraph (encList encNat)) (encList (encList encNat)) := by
  simp only [components_eq]
  let encIn := encPair encGraph (encList encNat)
  let encP := encPair encGraph (encList encNat)
  have hR := computableInPolyTime_remVerts
  have htest : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × ℕ => (reachFrom q.1.1 q.1.2 q.2).head? == some q.2)
      (encPair encP encNat) encBool := by
    have hhd := (head? encNat).comp computableInPolyTime_reachFrom
    have hsm := (optionSome encNat).comp (snd encP encNat)
    exact beq hhd hsm
  have hreps := filterWith (encIn := encIn) (encP := encP) (encA := encNat)
    (test := fun q : (Graph × List ℕ) × ℕ => (reachFrom q.1.1 q.1.2 q.2).head? == some q.2)
    (par := fun p => (p.1, remVerts p.1 p.2))
    (list := fun p => remVerts p.1 p.2)
    htest ((fst _ _).prod hR) hR
  exact mapWith (encIn := encIn) (encP := encP) (encA := encNat) (encB := encList encNat)
    (f := fun q : (Graph × List ℕ) × ℕ => reachFrom q.1.1 q.1.2 q.2)
    (par := fun p => (p.1, remVerts p.1 p.2))
    (list := fun p => (remVerts p.1 p.2).filter fun u =>
      (reachFrom p.1 (remVerts p.1 p.2) u).head? == some u)
    computableInPolyTime_reachFrom ((fst _ _).prod hR) hreps

/-- `sepBudget` is polynomial-time into `encUnary`. -/
theorem computableInPolyTime_sepBudget :
    ComputableInPolyTime (fun p : Graph × List ℕ => sepBudget p.1 p.2)
      (encPair encGraph (encList encNat)) encUnary := by
  simp only [sepBudget_eq]
  let encIn := encPair encGraph (encList encNat)
  have hS := (length_list encNat).comp computableInPolyTime_sepVerts
  have hcomps := computableInPolyTime_components
  have hmax := foldl' (encIn := encIn) (encA := encList encNat) (encB := encUnary)
    (encL := encList (encList encNat))
    hcomps (const 0)
    (unary_max.comp ((fst encUnary (encList encNat)).prod
      ((length_list encNat).comp (snd encUnary (encList encNat)))))
    (B := fun p => p.1.vertices.length)
    (((length_list encNat).comp (computableInPolyTime_graph_vertices.comp (fst _ _))).polyBounded)
    (by
      intro p i _
      simp only [encUnary_apply, List.length_replicate]
      suffices ∀ (l : List (List ℕ)) (m : ℕ),
          (∀ C ∈ l, C.length ≤ p.1.vertices.length) →
          m ≤ p.1.vertices.length →
          l.foldl (fun a b => max a b.length) m ≤ p.1.vertices.length by
        refine this _ 0 (fun C hC => ?_) (Nat.zero_le _)
        have hC' : C ∈ components p.1 p.2 := (List.take_sublist i _).subset hC
        have hsub := (components_mem_props p.1 p.2 hC').1
        calc C.length ≤ (remVerts p.1 p.2).length := hsub.length_le
          _ ≤ p.1.distinctVertices.length := List.length_filter_le _ _
          _ ≤ p.1.vertices.length := length_distinctVertices_le_vertices p.1
      intro l
      induction l with
      | nil => intro m _ hm; exact hm
      | cons C cs ih =>
        intro m hall hm
        exact ih (max m C.length) (fun X hX => hall X (by simp [hX]))
          (max_le hm (hall C (by simp))))
  exact unary_add.comp (hS.prod hmax)

/-- `compSig` is polynomial-time. -/
theorem computableInPolyTime_compSig :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => compSig p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) (encList encNat))
      (encList (encPair (encList encBool) (encList encBool))) := by
  simp only [compSig_eq]
  let encIn := encPair (encPair encGraph (encList encNat)) (encList encNat)
  have hrow : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × List ℕ) × ℕ =>
        (q.1.1.2.map (q.1.1.1.adjBool q.2), q.1.2.map (q.1.1.1.adjBool q.2)))
      (encPair encIn encNat) (encPair (encList encBool) (encList encBool)) := by
    let encQ := encPair encIn encNat
    have hm1 := mapWith (encIn := encQ) (encP := encPair encGraph encNat) (encA := encNat)
      (encB := encBool)
      (f := fun r : (Graph × ℕ) × ℕ => r.1.1.adjBool r.1.2 r.2)
      (par := fun q : ((Graph × List ℕ) × List ℕ) × ℕ => (q.1.1.1, q.2))
      (list := fun q => q.1.1.2)
      (Graph.computableInPolyTime_adjBool_comp
        ((fst encGraph encNat).comp (fst _ _)) ((snd encGraph encNat).comp (fst _ _)) (snd _ _))
      ((((fst encGraph (encList encNat)).comp (fst _ _)).comp (fst _ _)).prod (snd _ _))
      (((snd encGraph (encList encNat)).comp (fst _ _)).comp (fst _ _))
    have hm2 := mapWith (encIn := encQ) (encP := encPair encGraph encNat) (encA := encNat)
      (encB := encBool)
      (f := fun r : (Graph × ℕ) × ℕ => r.1.1.adjBool r.1.2 r.2)
      (par := fun q : ((Graph × List ℕ) × List ℕ) × ℕ => (q.1.1.1, q.2))
      (list := fun q => q.1.2)
      (Graph.computableInPolyTime_adjBool_comp
        ((fst encGraph encNat).comp (fst _ _)) ((snd encGraph encNat).comp (fst _ _)) (snd _ _))
      ((((fst encGraph (encList encNat)).comp (fst _ _)).comp (fst _ _)).prod (snd _ _))
      ((snd _ _).comp (fst _ _))
    exact hm1.prod hm2
  exact mapWith (encIn := encIn) (encP := encIn) (encA := encNat)
    (encB := encPair (encList encBool) (encList encBool))
    (f := fun q => (q.1.1.2.map (q.1.1.1.adjBool q.2), q.1.2.map (q.1.1.1.adjBool q.2)))
    (par := id) (list := Prod.snd) hrow id' (snd _ _)

/-- `keepPerSig` is polynomial-time. -/
theorem computableInPolyTime_keepPerSig :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × List (List ℕ)) × ℕ => keepPerSig p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat)) (encList (encList encNat))) encUnary)
      (encList (encList encNat)) := by
  simp only [keepPerSig_eq]
  let encGS := encPair encGraph (encList encNat)
  let encP := encPair encGS (encList (encList encNat))
  let encIn := encPair encP encUnary
  have hzip := (zipIdx (encList encNat)).comp
    ((snd encGS (encList (encList encNat))).comp (fst encP encUnary))
  have htest : ComputableInPolyTime
      (fun q : (((Graph × List ℕ) × List (List ℕ)) × ℕ) × (List ℕ × ℕ) =>
        decide (((q.1.1.2.take q.2.2).countP fun C' =>
          compSig q.1.1.1.1 q.1.1.1.2 C' == compSig q.1.1.1.1 q.1.1.1.2 q.2.1) < q.1.2))
      (encPair encIn (encPair (encList encNat) encUnary)) encBool := by
    let encQ := encPair encIn (encPair (encList encNat) encUnary)
    have hGS : ComputableInPolyTime (fun q => q.1.1.1) encQ encGS :=
      ((fst encGS _).comp (fst encP encUnary)).comp (fst _ _)
    have hComps : ComputableInPolyTime (fun q => q.1.1.2) encQ (encList (encList encNat)) :=
      ((snd encGS _).comp (fst encP encUnary)).comp (fst _ _)
    have hCap : ComputableInPolyTime (fun q => q.1.2) encQ encUnary :=
      (snd encP encUnary).comp (fst _ _)
    have hC : ComputableInPolyTime (fun q => q.2.1) encQ (encList encNat) :=
      (fst (encList encNat) encUnary).comp (snd _ _)
    have hIdx : ComputableInPolyTime (fun q => q.2.2) encQ encUnary :=
      (snd (encList encNat) encUnary).comp (snd _ _)
    have htake : ComputableInPolyTime (fun q => q.1.1.2.take q.2.2) encQ
        (encList (encList encNat)) :=
      (takeUnary (encList encNat)).comp (hComps.prod hIdx)
    have hsigC : ComputableInPolyTime (fun q => compSig q.1.1.1.1 q.1.1.1.2 q.2.1) encQ
        (encList (encPair (encList encBool) (encList encBool))) :=
      computableInPolyTime_compSig.comp (hGS.prod hC)
    have hcnt := countPWith (encIn := encQ)
      (encP := encPair encGS (encList (encPair (encList encBool) (encList encBool))))
      (encA := encList encNat) (encL := encList (encList encNat))
      (test := fun r => compSig r.1.1.1 r.1.1.2 r.2 == r.1.2)
      (par := fun q => (q.1.1.1, compSig q.1.1.1.1 q.1.1.1.2 q.2.1))
      (list := fun q => q.1.1.2.take q.2.2)
      (beq (computableInPolyTime_compSig.comp
        (((fst _ _).comp (fst _ _)).prod (snd _ _)))
        ((snd _ _).comp (fst _ _)))
      (hGS.prod hsigC) htake
    exact unary_lt.comp (hcnt.prod hCap)
  have hfilt := filterWith (encIn := encIn) (encP := encIn)
    (encA := encPair (encList encNat) encUnary)
    (test := fun q => decide (((q.1.1.2.take q.2.2).countP fun C' =>
      compSig q.1.1.1.1 q.1.1.1.2 C' == compSig q.1.1.1.1 q.1.1.1.2 q.2.1) < q.1.2))
    (par := id) (list := fun p => p.1.2.zipIdx)
    htest id' hzip
  exact (map (encA := encPair (encList encNat) encUnary) (encB := encList encNat)
    (fst (encList encNat) encUnary)).comp hfilt

/-- `relabelInduced` is polynomial-time. -/
theorem computableInPolyTime_relabelInduced :
    ComputableInPolyTime (fun p : Graph × List ℕ => relabelInduced p.1 p.2)
      (encPair encGraph (encList encNat)) encGraph := by
  simp only [relabelInduced_eq]
  let encIn := encPair encGraph (encList encNat)
  have hlen : ComputableInPolyTime (fun p : Graph × List ℕ => p.2.length) encIn encUnary :=
    (length_list encNat).comp (snd _ _)
  have hrng_u : ComputableInPolyTime (fun p : Graph × List ℕ => List.range p.2.length)
      encIn (encList encUnary) := range.comp hlen
  have hrng_b : ComputableInPolyTime (fun p : Graph × List ℕ => List.range p.2.length)
      encIn (encList encNat) := by
    have h := mapWithInput (f := fun (_ : Graph × List ℕ) (a : ℕ) => a)
      hrng_u (unary_to_binary.comp (snd encIn encUnary))
    simpa only [List.map_id'] using h
  have hinner : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × ℕ =>
        ((List.range q.1.2.length).filter fun j =>
          q.1.1.adjBool (q.1.2.getD q.2 0) (q.1.2.getD j 0)).map fun j => (q.2, j))
      (encPair encIn encUnary) (encList (encPair encNat encNat)) := by
    let encQ := encPair encIn encUnary
    have htest : ComputableInPolyTime
        (fun r : ((Graph × List ℕ) × ℕ) × ℕ =>
          r.1.1.1.adjBool (r.1.1.2.getD r.1.2 0) (r.1.1.2.getD r.2 0))
        (encPair encQ encUnary) encBool := by
      have hG : ComputableInPolyTime (fun r : ((Graph × List ℕ) × ℕ) × ℕ => r.1.1.1)
          (encPair encQ encUnary) encGraph :=
        ((fst encGraph (encList encNat)).comp (fst encIn encUnary)).comp (fst encQ encUnary)
      have hV : ComputableInPolyTime (fun r : ((Graph × List ℕ) × ℕ) × ℕ => r.1.1.2)
          (encPair encQ encUnary) (encList encNat) :=
        ((snd encGraph (encList encNat)).comp (fst encIn encUnary)).comp (fst encQ encUnary)
      have hi : ComputableInPolyTime (fun r : ((Graph × List ℕ) × ℕ) × ℕ => r.1.2)
          (encPair encQ encUnary) encUnary :=
        (snd encIn encUnary).comp (fst encQ encUnary)
      have hj := snd encQ encUnary
      have hVi := (listGetD (encA := encNat) (encL := encList encNat) 0).comp (hV.prod hi)
      have hVj := (listGetD (encA := encNat) (encL := encList encNat) 0).comp (hV.prod hj)
      exact Graph.computableInPolyTime_adjBool_comp hG hVi hVj
    have hfilt := filterWith (encIn := encQ) (encP := encQ) (encA := encUnary)
      (test := fun r => r.1.1.1.adjBool (r.1.1.2.getD r.1.2 0) (r.1.1.2.getD r.2 0))
      (par := id) (list := fun q => List.range q.1.2.length)
      htest id' (hrng_u.comp (fst _ _))
    exact mapWith (encIn := encQ) (encP := encUnary) (encA := encUnary)
      (encB := encPair encNat encNat)
      (f := fun r : ℕ × ℕ => (r.1, r.2))
      (par := fun q : (Graph × List ℕ) × ℕ => q.2)
      (list := fun q => (List.range q.1.2.length).filter fun j =>
        q.1.1.adjBool (q.1.2.getD q.2 0) (q.1.2.getD j 0))
      ((unary_to_binary.comp (fst _ _)).prod (unary_to_binary.comp (snd _ _)))
      (snd _ _) hfilt
  have hedges := flatMapWith (encIn := encIn) (encP := encIn) (encA := encUnary)
    (encB := encPair encNat encNat)
    (f := fun q => ((List.range q.1.2.length).filter fun j =>
      q.1.1.adjBool (q.1.2.getD q.2 0) (q.1.2.getD j 0)).map fun j => (q.2, j))
    (par := id) (list := fun p => List.range p.2.length)
    hinner id' hrng_u
  exact computableInPolyTime_graph_mk.comp (hrng_b.prod hedges)

private theorem computableInPolyTime_foKernelKept :
    ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        keepPerSig p.1.1 (sepVerts p.1.1 p.1.2) (components p.1.1 p.1.2) p.2)
      (encPair (encPair encGraph (encList encNat)) encUnary) (encList (encList encNat)) := by
  let encGS := encPair encGraph (encList encNat)
  let encIn := encPair encGS encUnary
  have hG : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.1) encIn encGraph :=
    (fst encGraph (encList encNat)).comp (fst encGS encUnary)
  have hS' : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => sepVerts p.1.1 p.1.2)
      encIn (encList encNat) :=
    computableInPolyTime_sepVerts.comp (fst encGS encUnary)
  have hcomps : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => components p.1.1 p.1.2)
      encIn (encList (encList encNat)) :=
    computableInPolyTime_components.comp (fst encGS encUnary)
  have h1 : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ => (p.1.1, sepVerts p.1.1 p.1.2))
      encIn encGS := hG.prod hS'
  have h2 : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        ((p.1.1, sepVerts p.1.1 p.1.2), components p.1.1 p.1.2))
      encIn (encPair encGS (encList (encList encNat))) := h1.prod hcomps
  have h3 : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        (((p.1.1, sepVerts p.1.1 p.1.2), components p.1.1 p.1.2), p.2))
      encIn (encPair (encPair encGS (encList (encList encNat))) encUnary) :=
    h2.prod (snd encGS encUnary)
  have hres := computableInPolyTime_keepPerSig.comp h3
  simpa only [Function.comp_def] using hres

private theorem computableInPolyTime_foKernelVerts :
    ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        sepVerts p.1.1 p.1.2 ++
          (keepPerSig p.1.1 (sepVerts p.1.1 p.1.2) (components p.1.1 p.1.2) p.2).flatten)
      (encPair (encPair encGraph (encList encNat)) encUnary) (encList encNat) := by
  let encGS := encPair encGraph (encList encNat)
  let encIn := encPair encGS encUnary
  have hS' : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => sepVerts p.1.1 p.1.2)
      encIn (encList encNat) :=
    computableInPolyTime_sepVerts.comp' (fst encGS encUnary)
  have hflat : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        (keepPerSig p.1.1 (sepVerts p.1.1 p.1.2) (components p.1.1 p.1.2) p.2).flatten)
      encIn (encList encNat) := (flatten encNat).comp' computableInPolyTime_foKernelKept
  exact (listAppend encNat).comp' (hS'.prod hflat)

/-- **Lemma `lem:FOkernel` (Polynomial-time certificate)**: `foKernel` runs in polynomial time. -/
theorem computableInPolyTime_foKernel :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => foKernel p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encUnary) encGraph := by
  let encGS := encPair encGraph (encList encNat)
  have hG : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.1)
      (encPair encGS encUnary) encGraph :=
    (fst encGraph (encList encNat)).comp' (fst encGS encUnary)
  exact (computableInPolyTime_relabelInduced.comp'
    (hG.prod computableInPolyTime_foKernelVerts)).of_enc_eq fun _ => rfl

/-- **Lemma `lem:MSOkernel` (Polynomial-time certificate)**: `msoKernel` runs in polynomial time
when `k, q₁, q₂` are given in unary (e.g. `k = sepBudget G S`, `q₁ = φ.foCount`,
`q₂ = φ.msoCount`). -/
theorem computableInPolyTime_msoKernel :
    ComputableInPolyTime
      (fun p : (Graph × List ℕ) × (ℕ × ℕ × ℕ) =>
        msoKernel p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encGraph (encList encNat))
        (encPair encUnary (encPair encUnary encUnary)))
      encGraph := by
  let encGS := encPair encGraph (encList encNat)
  let encU2 := encPair encUnary encUnary
  let encU3 := encPair encUnary encU2
  let encIn := encPair encGS encU3
  have hk : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ × ℕ × ℕ => p.2.1) encIn encUnary :=
    (fst encUnary encU2).comp' (snd encGS encU3)
  have hq1 : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ × ℕ × ℕ => p.2.2.1)
      encIn encUnary :=
    ((fst encUnary encUnary).comp' (snd encUnary encU2)).comp' (snd encGS encU3)
  have hq2 : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ × ℕ × ℕ => p.2.2.2)
      encIn encUnary :=
    ((snd encUnary encUnary).comp' (snd encUnary encU2)).comp' (snd encGS encU3)
  have hpow := binary_two_pow.comp' (unary_mul.comp' (hk.prod hq2))
  have hprod := binary_mul.comp' (hpow.prod (unary_to_binary.comp' hq1))
  have hVlen : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ × ℕ × ℕ => p.1.1.distinctVertices.length) encIn encUnary :=
    (length_list encNat).comp'
      (Graph.computableInPolyTime_distinctVertices.comp'
        ((fst encGraph (encList encNat)).comp' (fst encGS encU3)))
  have hcap : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ × ℕ × ℕ =>
        min (2 ^ (p.2.1 * p.2.2.2) * p.2.2.1) p.1.1.distinctVertices.length) encIn encUnary :=
    (binary_min_unary.comp' (hVlen.prod hprod)).of_enc_eq fun p =>
      congrArg encUnary (min_comm _ _)
  have hres := computableInPolyTime_foKernel.comp' ((fst encGS encU3).prod hcap)
  simpa only [msoKernel_eq, foKernel_eq] using hres

/-! ### Encoding Length Bound of `relabelInduced` (Purely in Terms of `N' = V'.length`) -/

/-- The encoded length of `relabelInduced G V'` is bounded by a fixed polynomial in
`N' = V'.length`, completely independent of `|G|`. -/
theorem length_encGraph_relabelInduced_le (G : Graph) (V' : List ℕ) :
    (encGraph (relabelInduced G V')).length ≤
      8 * (V'.length + 1) ^ 3 + 20 := by
  have hnum : ∀ i < V'.length, (encNat i).length ≤ V'.length := by
    intro i hi
    have hlt : i < 2 ^ V'.length := hi.trans Nat.lt_two_pow_self
    simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le.mpr hlt
  have hV_len : (encList encNat (List.range V'.length)).length ≤
      V'.length * (2 * V'.length + 1) := by
    have := length_encList_le_mul_local encNat (List.range V'.length) V'.length
      (fun i hi => hnum i (List.mem_range.mp hi))
    simpa using this
  have hE_count : (relabelInduced G V').edges.length ≤ V'.length * V'.length := by
    simp only [relabelInduced_eq]
    rw [List.length_flatMap]
    calc ((List.range V'.length).map fun i =>
            (((List.range V'.length).filter fun j =>
              G.adjBool (V'.getD i 0) (V'.getD j 0)).map fun j => (i, j)).length).sum
        ≤ ((List.range V'.length).map fun _ => V'.length).sum := by
          refine List.sum_le_sum fun i _ => ?_
          rw [List.length_map]
          exact (List.length_filter_le _ _).trans (by simp)
      _ = V'.length * V'.length := by simp [List.sum_replicate, smul_eq_mul]
  have hE_elem : ∀ e ∈ (relabelInduced G V').edges,
      (encPair encNat encNat e).length ≤ 3 * V'.length + 1 := by
    intro e he
    simp only [relabelInduced_eq, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filter] at he
    obtain ⟨i, hi, j, ⟨hj, -⟩, rfl⟩ := he
    have hi' := hnum i hi
    have hj' := hnum j hj
    simp only [length_encPair]
    omega
  have hE_len : (encList (encPair encNat encNat) (relabelInduced G V').edges).length ≤
      (V'.length * V'.length) * (2 * (3 * V'.length + 1) + 1) := by
    have h1 := length_encList_le_mul_local (encPair encNat encNat)
      (relabelInduced G V').edges (3 * V'.length + 1) hE_elem
    exact h1.trans (Nat.mul_le_mul_right _ hE_count)
  have hG_len : (encGraph (relabelInduced G V')).length =
      2 * (encList encNat (relabelInduced G V').vertices).length + 1 +
        (encList (encPair encNat encNat) (relabelInduced G V').edges).length := by
    simp [encGraph_apply, encGraphFields]
  rw [hG_len]
  change 2 * (encList encNat (List.range V'.length)).length + 1 +
    (encList (encPair encNat encNat) (relabelInduced G V').edges).length ≤ _
  nlinarith

/-! ### Theorems `thmFOalg` and `thmMSOalg` (`vimeta.tex:473-482`) -/

/-- Arithmetic helper bounding `(2 * a + 1 + b + 1) ^ D` cleanly without unfolding large terms. -/
private theorem encPair_add_one_pow_le (a b D : ℕ) :
    (((2 * a + 1 + b : ℕ) : ℝ) + 1) ^ D ≤
      (2 : ℝ) ^ (2 * D) * ((a : ℝ) + 1) ^ D * ((b : ℝ) + 1) ^ D := by
  have ha : (1 : ℝ) ≤ (a : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have hb : (1 : ℝ) ≤ (b : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) b]
  have h1 : (((2 * a + 1 + b : ℕ) : ℝ) + 1) ≤ 4 * ((a : ℝ) + 1) * ((b : ℝ) + 1) := by
    push_cast; nlinarith
  calc (((2 * a + 1 + b : ℕ) : ℝ) + 1) ^ D
      ≤ (4 * ((a : ℝ) + 1) * ((b : ℝ) + 1)) ^ D := by gcongr
    _ = (4 : ℝ) ^ D * ((a : ℝ) + 1) ^ D * ((b : ℝ) + 1) ^ D := by rw [mul_pow, mul_pow]
    _ = (2 : ℝ) ^ (2 * D) * ((a : ℝ) + 1) ^ D * ((b : ℝ) + 1) ^ D := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]

private theorem succ_le_two_pow_of_pos : ∀ n : ℕ, 1 ≤ n → n + 1 ≤ 2 ^ n
  | 0, h => by omega
  | 1, _ => by norm_num
  | n + 2, _ => by
    have ih := succ_le_two_pow_of_pos (n + 1) (by omega)
    have h2 : 2 ≤ 2 ^ (n + 1) :=
      (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]; linarith

/-- Arithmetic absorption lemma: for any fixed degree `D` and `q ≥ 1`,
`(N + 1)^q * (8*(N+1)^3 + 21)^D` with `N ≤ k + 2^(k^2) * q * k` is absorbed into
`(2 ^ ((14 * D + 4) * (k^2 + 1)) * (q + 1)) ^ q`. -/
private theorem fo_poly_absorb (D k q : ℕ) (hq : 1 ≤ q) :
    ((k + 2 ^ (k ^ 2) * q * k + 1 : ℕ) : ℝ) ^ q *
      (((8 * (k + 2 ^ (k ^ 2) * q * k + 1) ^ 3 + 20 : ℕ) : ℝ) + 1) ^ D ≤
      ((2 : ℝ) ^ ((14 * D + 4) * (k ^ 2 + 1)) * (q + 1)) ^ q := by
  have hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ (k ^ 2) := by
    have : k ≤ 2 ^ (k ^ 2) := by
      calc k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
        _ ≤ 2 ^ (k ^ 2) := le_of_lt Nat.lt_two_pow_self
    exact_mod_cast this
  have hN_le : ((k + 2 ^ (k ^ 2) * q * k + 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (2 * (k ^ 2 + 1)) * (q + 1) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k ^ 2) := by exact_mod_cast Nat.one_le_two_pow
    have h2 : (2 : ℝ) ^ (2 * (k ^ 2 + 1)) = 4 * (2 : ℝ) ^ (k ^ 2) * (2 : ℝ) ^ (k ^ 2) := by
      rw [show 2 * (k ^ 2 + 1) = k ^ 2 + k ^ 2 + 2 by ring, pow_add, pow_add]
      norm_num; ring
    have hqk : (2 : ℝ) ^ (k ^ 2) * (q : ℝ) * (k : ℝ) ≤
        (2 : ℝ) ^ (k ^ 2) * (2 : ℝ) ^ (k ^ 2) * (q : ℝ) := by
      calc (2 : ℝ) ^ (k ^ 2) * (q : ℝ) * (k : ℝ)
          ≤ (2 : ℝ) ^ (k ^ 2) * (q : ℝ) * (2 : ℝ) ^ (k ^ 2) := by gcongr
        _ = (2 : ℝ) ^ (k ^ 2) * (2 : ℝ) ^ (k ^ 2) * (q : ℝ) := by ring
    push_cast
    rw [h2]
    nlinarith [hk_pow, h1, Nat.cast_nonneg (α := ℝ) q, hqk]
  have hM_le : (((8 * (k + 2 ^ (k ^ 2) * q * k + 1) ^ 3 + 20 : ℕ) : ℝ) + 1) ≤
      (2 : ℝ) ^ 5 * ((k + 2 ^ (k ^ 2) * q * k + 1 : ℕ) : ℝ) ^ 3 := by
    have h1 : (1 : ℝ) ≤ ((k + 2 ^ (k ^ 2) * q * k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos _
    have h3 : (1 : ℝ) ≤ ((k + 2 ^ (k ^ 2) * q * k + 1 : ℕ) : ℝ) ^ 3 := one_le_pow₀ h1
    push_cast at h3 ⊢
    linarith
  have hq_pow : ((q : ℝ) + 1) ≤ (2 : ℝ) ^ q := by
    exact_mod_cast succ_le_two_pow_of_pos q hq
  have hB : ((k + 2 ^ (k ^ 2) * q * k + 1 : ℕ) : ℝ) ^ (3 * D) ≤
      ((2 : ℝ) ^ (6 * D * (k ^ 2 + 1) + 3 * D)) ^ q := by
    calc ((k + 2 ^ (k ^ 2) * q * k + 1 : ℕ) : ℝ) ^ (3 * D)
        ≤ ((2 : ℝ) ^ (2 * (k ^ 2 + 1)) * (q + 1)) ^ (3 * D) := by gcongr
      _ = ((2 : ℝ) ^ (2 * (k ^ 2 + 1))) ^ (3 * D) * ((q : ℝ) + 1) ^ (3 * D) := by rw [mul_pow]
      _ ≤ ((2 : ℝ) ^ (2 * (k ^ 2 + 1))) ^ (3 * D) * ((2 : ℝ) ^ q) ^ (3 * D) := by gcongr
      _ = (2 : ℝ) ^ (6 * D * (k ^ 2 + 1)) * ((2 : ℝ) ^ (3 * D)) ^ q := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm q (3 * D)]
          ring_nf
      _ ≤ ((2 : ℝ) ^ (6 * D * (k ^ 2 + 1))) ^ q * ((2 : ℝ) ^ (3 * D)) ^ q := by
          gcongr
          exact le_self_pow₀ (by exact_mod_cast Nat.one_le_two_pow) (by omega)
      _ = ((2 : ℝ) ^ (6 * D * (k ^ 2 + 1) + 3 * D)) ^ q := by rw [← mul_pow, ← pow_add]
  have h25D : ((2 : ℝ) ^ 5) ^ D ≤ ((2 : ℝ) ^ (5 * D)) ^ q := by
    rw [← pow_mul]
    exact le_self_pow₀ (by exact_mod_cast Nat.one_le_two_pow) (by omega)
  have hexp_le : 2 * (k ^ 2 + 1) + (5 * D + (6 * D * (k ^ 2 + 1) + 3 * D)) ≤
      (14 * D + 4) * (k ^ 2 + 1) := by
    nlinarith
  calc ((k + 2 ^ (k ^ 2) * q * k + 1 : ℕ) : ℝ) ^ q *
        (((8 * (k + 2 ^ (k ^ 2) * q * k + 1) ^ 3 + 20 : ℕ) : ℝ) + 1) ^ D
      ≤ ((2 : ℝ) ^ (2 * (k ^ 2 + 1)) * (q + 1)) ^ q *
        ((2 : ℝ) ^ 5 * ((k + 2 ^ (k ^ 2) * q * k + 1 : ℕ) : ℝ) ^ 3) ^ D := by gcongr
    _ = ((2 : ℝ) ^ (2 * (k ^ 2 + 1)) * (q + 1)) ^ q *
        (((2 : ℝ) ^ 5) ^ D * ((k + 2 ^ (k ^ 2) * q * k + 1 : ℕ) : ℝ) ^ (3 * D)) := by
          congr 1; rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ ((2 : ℝ) ^ (2 * (k ^ 2 + 1)) * (q + 1)) ^ q *
        (((2 : ℝ) ^ (5 * D)) ^ q * ((2 : ℝ) ^ (6 * D * (k ^ 2 + 1) + 3 * D)) ^ q) := by gcongr
    _ = ((2 : ℝ) ^ (2 * (k ^ 2 + 1) + (5 * D + (6 * D * (k ^ 2 + 1) + 3 * D))) * (q + 1)) ^ q := by
          rw [← mul_pow, ← mul_pow]; congr 1
          rw [pow_add, pow_add]; ring
    _ ≤ ((2 : ℝ) ^ ((14 * D + 4) * (k ^ 2 + 1)) * (q + 1)) ^ q := by
          gcongr
          norm_num

/-- **Theorem `thmFOalg`** (`vimeta.tex:473-476`):
FO model checking on `(G, S, φ)` with vertex-integrity separator budget `k = sepBudget G S`
and `q = φ.foCount` quantifiers is decidable in time
`O((2 ^ (C * (k ^ 2 + 1)) * (q + 1)) ^ q * (|φ| + 1) ^ D + (|(G, S, φ)| + 1) ^ E)`.
In particular, whenever `|φ| ≤ 2 ^ (C₀ * q)` (e.g., any fixed FO sentence or `|φ| = poly(q)`),
the factor `(|φ| + 1) ^ D` is absorbed into `(2 ^ (O(k^2)) * (q + 1)) ^ q`, matching
`(2^{O(k^2)} · q)^q + poly(|G|)` verbatim. -/
theorem thmFOalg :
    ∃ C D E : ℕ,
      DecidableInTimeO FOModelChecking encModelCheckInstance
        fun x =>
          ((2 : ℝ) ^ (C * ((sepBudget x.graph x.sep) ^ 2 + 1)) *
            ((x.formula.foCount : ℝ) + 1)) ^ x.formula.foCount *
            (((encPrenexMSO x.formula).length : ℝ) + 1) ^ D +
          (((encModelCheckInstance x).length : ℝ) + 1) ^ E := by
  obtain ⟨D, hEval⟩ := PrenexMSO.computableInO_evalPrenex
  have hisFO : ComputableInPolyTime (fun x : ModelCheckInstance => x.formula.isFO)
      encModelCheckInstance encBool := by
    simp only [isFO_eq_all]
    have hqs := computableInPolyTime_prenexMSO_quantifiers.comp
      computableInPolyTime_modelCheckInstance_formula
    exact allWith (encIn := encModelCheckInstance) (encP := encPrenexQuant)
      (encA := encPrenexQuant)
      (test := fun q : PrenexQuant × PrenexQuant => !q.2.isSet)
      (par := fun _ : ModelCheckInstance => (default : PrenexQuant))
      (list := fun x => x.formula.quantifiers)
      (bool_not.comp (computableInPolyTime_prenexQuant_isSet.comp (snd _ _)))
      (const default) hqs
  have hkern : ComputableInPolyTime
      (fun x : ModelCheckInstance =>
        (foKernel x.graph x.sep x.formula.foCount, x.formula))
      encModelCheckInstance (encPair encGraph encPrenexMSO) :=
    (computableInPolyTime_foKernel.comp
      ((computableInPolyTime_modelCheckInstance_graph.prod
        computableInPolyTime_modelCheckInstance_sep).prod
        (computableInPolyTime_foCount.comp computableInPolyTime_modelCheckInstance_formula))).prod
      computableInPolyTime_modelCheckInstance_formula
  obtain ⟨dK, _, hKdeg⟩ := hkern.exists_degree
  obtain ⟨dF, _, hFdeg⟩ := hisFO.exists_degree
  have hdec := hFdeg.inO.ite (hEval.comp hKdeg.inO) (ComputableInO.const false)
  have hcorr : ∀ x : ModelCheckInstance, x ∈ FOModelChecking ↔
      (if x.formula.isFO then
        evalPrenex (foKernel x.graph x.sep x.formula.foCount) x.formula else false) = true := by
    intro x
    simp only [mem_foModelChecking_iff]
    by_cases hfo : x.formula.isFO = true
    · simp only [hfo, ite_true, true_and]
      rw [evalPrenex_eq_true_iff]
      exact (foKernel_models_iff (validSeparator_sepBudget x.graph x.sep)
        (isFO_toMSO x.formula hfo) (by rw [foQuantifiers_toMSO])).symm
    · simp [hfo]
  let E := max (max dF dK) (4 * D) + 2
  refine ⟨14 * D + 4, D, E,
    (DecidableInTimeO.of_computableInO hdec hcorr
      (T := fun x => (4 * (2 : ℝ) ^ (2 * D) * (29 : ℝ) ^ D + 4) *
        (((2 : ℝ) ^ ((14 * D + 4) * ((sepBudget x.graph x.sep) ^ 2 + 1)) *
          ((x.formula.foCount : ℝ) + 1)) ^ x.formula.foCount *
          (((encPrenexMSO x.formula).length : ℝ) + 1) ^ D +
        (((encModelCheckInstance x).length : ℝ) + 1) ^ E))
      fun x => ?_).mono ⌈4 * (2 : ℝ) ^ (2 * D) * (29 : ℝ) ^ D + 4⌉₊
      (fun x => le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
        (Nat.cast_nonneg _))
      (fun _ => by positivity)⟩
  set k := sepBudget x.graph x.sep
  set q := x.formula.foCount
  set L := (encModelCheckInstance x).length
  set Lφ := (encPrenexMSO x.formula).length
  set G' := foKernel x.graph x.sep q
  have hLφ_le : Lφ ≤ L := by
    have hL : L = 2 * (encGraph x.graph).length + 1 +
        (2 * (encList encNat x.sep).length + 1 + Lφ) := by
      simp [L, Lφ, encModelCheckInstance_apply]
    omega
  have hL_pow : ((L : ℝ) + 1) ^ dF + ((L : ℝ) + 1) ^ dK ≤ 2 * ((L : ℝ) + 1) ^ E := by
    have h1 : ((L : ℝ) + 1) ^ dF ≤ ((L : ℝ) + 1) ^ E :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) L]) (by omega)
    have h2 : ((L : ℝ) + 1) ^ dK ≤ ((L : ℝ) + 1) ^ E :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) L]) (by omega)
    linarith
  split_ifs with hfo
  · have hmso0 : x.formula.msoCount = 0 := by
      have := (isFO_toMSO x.formula hfo).msoQuantifiers_eq_zero
      rwa [msoQuantifiers_toMSO] at this
    have htr : totalRounds G'.distinctVertices.length x.formula.quantifiers.reverse =
        G'.distinctVertices.length ^ q := by
      rw [totalRounds_eq, List.countP_reverse, List.countP_reverse]
      change G'.distinctVertices.length ^ q *
        2 ^ (G'.distinctVertices.length * x.formula.msoCount) = _
      simp [hmso0]
    have hN'_le_V : G'.distinctVertices.length ≤ G'.vertices.length :=
      length_distinctVertices_le_vertices G'
    have hN'_le_k : G'.vertices.length ≤ k + 2 ^ (k ^ 2) * q * k :=
      foKernel_size_le (validSeparator_sepBudget x.graph x.sep) q
    have hG'_len : (encGraph G').length ≤ 8 * (k + 2 ^ (k ^ 2) * q * k + 1) ^ 3 + 20 := by
      have h1 := length_encGraph_relabelInduced_le x.graph
        (sepVerts x.graph x.sep ++ (keepPerSig x.graph (sepVerts x.graph x.sep)
          (components x.graph x.sep) q).flatten)
      have h2 : (sepVerts x.graph x.sep ++ (keepPerSig x.graph (sepVerts x.graph x.sep)
          (components x.graph x.sep) q).flatten).length = G'.vertices.length := by
        simp [G', foKernel_eq, relabelInduced_eq]
      rw [h2] at h1
      exact h1.trans (by gcongr)
    have hpair_pow : (((encPair encGraph encPrenexMSO (G', x.formula)).length : ℝ) + 1) ^ D ≤
        (2 : ℝ) ^ (2 * D) * (((encGraph G').length : ℝ) + 1) ^ D * ((Lφ : ℝ) + 1) ^ D := by
      rw [length_encPair]
      exact encPair_add_one_pow_le (encGraph G').length Lφ D
    dsimp only [Function.comp_apply]
    rw [htr]
    by_cases hq0 : q = 0
    · have hk_le_L : k ≤ L := by
        have hS : (sepVerts x.graph x.sep).length ≤ x.graph.distinctVertices.length :=
          List.length_filter_le _ _
        have hV : x.graph.distinctVertices.length ≤ x.graph.vertices.length :=
          length_distinctVertices_le_vertices x.graph
        have hG : x.graph.vertices.length ≤ (encGraph x.graph).length :=
          x.graph.length_vertices_le_encGraph
        have hGL : (encGraph x.graph).length ≤ L := by
          have hL : L = 2 * (encGraph x.graph).length + 1 +
              (2 * (encList encNat x.sep).length + 1 + Lφ) := by
            simp [L, Lφ, encModelCheckInstance_apply]
          omega
        have hk_le_V : k ≤ x.graph.distinctVertices.length := by
          have hmax_le : ∀ C ∈ components x.graph x.sep,
              (sepVerts x.graph x.sep).length + C.length ≤ x.graph.distinctVertices.length := by
            intro C hC
            have hC_sub := (components_mem_props x.graph x.sep hC).1
            have hR_le : C.length ≤ (remVerts x.graph x.sep).length := hC_sub.length_le
            have hsum_le : (sepVerts x.graph x.sep).length + (remVerts x.graph x.sep).length =
                x.graph.distinctVertices.length := by
              simp only [sepVerts_eq, remVerts_eq]
              have hfn : ∀ l : List ℕ,
                  (l.filter fun v => decide (v ∈ x.sep)).length +
                    (l.filter fun v => !(v ∈ x.sep)).length = l.length := by
                intro l
                induction l with
                | nil => simp
                | cons a as ih => by_cases h : a ∈ x.sep <;> simp [h] <;> omega
              exact hfn x.graph.distinctVertices
            omega
          suffices ∀ (l : List (List ℕ)) (m : ℕ),
              (∀ C ∈ l, (sepVerts x.graph x.sep).length + C.length ≤
                x.graph.distinctVertices.length) →
              (sepVerts x.graph x.sep).length + m ≤ x.graph.distinctVertices.length →
              (sepVerts x.graph x.sep).length + l.foldl (fun a b => max a b.length) m ≤
                x.graph.distinctVertices.length from
            this (components x.graph x.sep) 0 hmax_le (by omega)
          intro l; induction l with
          | nil => intro m _ hm; exact hm
          | cons C cs ih =>
            intro m hall hm
            refine ih (max m C.length) (fun X hX => hall X (by simp [hX])) ?_
            have hC := hall C (by simp)
            rcases max_cases m C.length with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
        omega
      have hG'_small : (encGraph G').length ≤ 8 * (L + 1) ^ 3 + 20 := by
        have : k + 2 ^ (k ^ 2) * q * k ≤ L := by simp [hq0, hk_le_L]
        exact hG'_len.trans (by gcongr)
      have hterm_le :
          (((G'.distinctVertices.length ^ q + 1) *
            ((encPair encGraph encPrenexMSO (G', x.formula)).length + 1) ^ D : ℕ) : ℝ) ≤
            2 * (2 : ℝ) ^ (2 * D) * (29 : ℝ) ^ D * ((L : ℝ) + 1) ^ E := by
        have hq1 : ((G'.distinctVertices.length ^ q + 1 : ℕ) : ℝ) = 2 := by simp [hq0]
        rw [Nat.cast_mul, Nat.cast_pow, hq1,
          show (((encPair encGraph encPrenexMSO (G', x.formula)).length + 1 : ℕ) : ℝ) =
            ((encPair encGraph encPrenexMSO (G', x.formula)).length : ℝ) + 1 by push_cast; rfl]
        have hA : (((encGraph G').length : ℝ) + 1) ≤ 29 * ((L : ℝ) + 1) ^ 3 := by
          have h1 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 3 :=
            one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L])
          have h2 : (((encGraph G').length : ℝ) + 1) ≤ 8 * ((L : ℝ) + 1) ^ 3 + 21 := by
            exact_mod_cast (by omega : (encGraph G').length + 1 ≤ 8 * (L + 1) ^ 3 + 21)
          linarith
        have hB : ((Lφ : ℝ) + 1) ^ D ≤ ((L : ℝ) + 1) ^ D := by gcongr
        have hC : (((L : ℝ) + 1) ^ 3) ^ D * ((L : ℝ) + 1) ^ D ≤ ((L : ℝ) + 1) ^ E := by
          rw [← pow_mul, ← pow_add]
          exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) L]) (by omega)
        calc (2 : ℝ) * (((encPair encGraph encPrenexMSO (G', x.formula)).length : ℝ) + 1) ^ D
            ≤ 2 * ((2 : ℝ) ^ (2 * D) * (((encGraph G').length : ℝ) + 1) ^ D *
                ((Lφ : ℝ) + 1) ^ D) := by gcongr
          _ ≤ 2 * ((2 : ℝ) ^ (2 * D) * (29 * ((L : ℝ) + 1) ^ 3) ^ D * ((L : ℝ) + 1) ^ D) := by
                gcongr
          _ = 2 * (2 : ℝ) ^ (2 * D) * (29 : ℝ) ^ D *
                ((((L : ℝ) + 1) ^ 3) ^ D * ((L : ℝ) + 1) ^ D) := by rw [mul_pow]; ring
          _ ≤ 2 * (2 : ℝ) ^ (2 * D) * (29 : ℝ) ^ D * ((L : ℝ) + 1) ^ E := by gcongr
      have hpos : (0 : ℝ) ≤
          ((2 : ℝ) ^ ((14 * D + 4) * (k ^ 2 + 1)) * ((q : ℝ) + 1)) ^ q * ((Lφ : ℝ) + 1) ^ D := by
        positivity
      have h29ge : (1 : ℝ) ≤ (29 : ℝ) ^ D := one_le_pow₀ (by norm_num)
      have h2Dpos : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * D) := by positivity
      have hcF : (((L + 1) ^ dF : ℕ) : ℝ) = ((L : ℝ) + 1) ^ dF := by push_cast; rfl
      have hcK : (((L + 1) ^ dK : ℕ) : ℝ) = ((L : ℝ) + 1) ^ dK := by push_cast; rfl
      have hLE0 : (0 : ℝ) ≤ ((L : ℝ) + 1) ^ E := by positivity
      have hscale : 2 * (2 : ℝ) ^ (2 * D) * (29 : ℝ) ^ D * ((L : ℝ) + 1) ^ E +
          2 * ((L : ℝ) + 1) ^ E ≤
          (4 * (2 : ℝ) ^ (2 * D) * (29 : ℝ) ^ D + 4) * ((L : ℝ) + 1) ^ E := by
        have hc : 2 * (2 : ℝ) ^ (2 * D) * (29 : ℝ) ^ D + 2 ≤
            4 * (2 : ℝ) ^ (2 * D) * (29 : ℝ) ^ D + 4 := by
          have : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * D) * (29 : ℝ) ^ D := by positivity
          linarith
        nlinarith
      have hnonneg : (0 : ℝ) ≤ (4 * (2 : ℝ) ^ (2 * D) * (29 : ℝ) ^ D + 4) *
          (((2 : ℝ) ^ ((14 * D + 4) * (k ^ 2 + 1)) * ((q : ℝ) + 1)) ^ q * ((Lφ : ℝ) + 1) ^ D) := by
        positivity
      rw [Nat.cast_add, Nat.cast_add, hcF, hcK]
      linarith
    · have hq1 : 1 ≤ q := by omega
      have habs := fo_poly_absorb D k q hq1
      have h1 : ((G'.distinctVertices.length ^ q + 1 : ℕ) : ℝ) ≤
          2 * ((k + 2 ^ (k ^ 2) * q * k + 1 : ℕ) : ℝ) ^ q := by
        have hle : G'.distinctVertices.length ≤ k + 2 ^ (k ^ 2) * q * k := hN'_le_V.trans hN'_le_k
        have hpow : (G'.distinctVertices.length : ℝ) ^ q ≤
            ((k + 2 ^ (k ^ 2) * q * k + 1 : ℕ) : ℝ) ^ q := by
          gcongr; exact_mod_cast (hle.trans (Nat.le_succ _))
        have hge1 : (1 : ℝ) ≤ ((k + 2 ^ (k ^ 2) * q * k + 1 : ℕ) : ℝ) ^ q :=
          one_le_pow₀ (by exact_mod_cast Nat.succ_pos _)
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
        linarith
      have h2 : (((encGraph G').length : ℝ) + 1) ^ D ≤
          (((8 * (k + 2 ^ (k ^ 2) * q * k + 1) ^ 3 + 20 : ℕ) : ℝ) + 1) ^ D := by
        gcongr
      have hprod :
          (((G'.distinctVertices.length ^ q + 1) *
            ((encPair encGraph encPrenexMSO (G', x.formula)).length + 1) ^ D : ℕ) : ℝ) ≤
            2 * (2 : ℝ) ^ (2 * D) *
              (((2 : ℝ) ^ ((14 * D + 4) * (k ^ 2 + 1)) * ((q : ℝ) + 1)) ^ q *
                ((Lφ : ℝ) + 1) ^ D) := by
        rw [Nat.cast_mul, Nat.cast_pow,
          show (((encPair encGraph encPrenexMSO (G', x.formula)).length + 1 : ℕ) : ℝ) =
            ((encPair encGraph encPrenexMSO (G', x.formula)).length : ℝ) + 1 by push_cast; rfl]
        calc ((G'.distinctVertices.length ^ q + 1 : ℕ) : ℝ) *
              (((encPair encGraph encPrenexMSO (G', x.formula)).length : ℝ) + 1) ^ D
            ≤ (2 * ((k + 2 ^ (k ^ 2) * q * k + 1 : ℕ) : ℝ) ^ q) *
              ((2 : ℝ) ^ (2 * D) * (((encGraph G').length : ℝ) + 1) ^ D * ((Lφ : ℝ) + 1) ^ D) := by
                gcongr
          _ ≤ (2 * ((k + 2 ^ (k ^ 2) * q * k + 1 : ℕ) : ℝ) ^ q) *
              ((2 : ℝ) ^ (2 * D) *
                (((8 * (k + 2 ^ (k ^ 2) * q * k + 1) ^ 3 + 20 : ℕ) : ℝ) + 1) ^ D *
                ((Lφ : ℝ) + 1) ^ D) := by gcongr
          _ = 2 * (2 : ℝ) ^ (2 * D) *
              ((((k + 2 ^ (k ^ 2) * q * k + 1 : ℕ) : ℝ) ^ q *
                (((8 * (k + 2 ^ (k ^ 2) * q * k + 1) ^ 3 + 20 : ℕ) : ℝ) + 1) ^ D) *
                ((Lφ : ℝ) + 1) ^ D) := by ring
          _ ≤ 2 * (2 : ℝ) ^ (2 * D) *
              (((2 : ℝ) ^ ((14 * D + 4) * (k ^ 2 + 1)) * ((q : ℝ) + 1)) ^ q *
                ((Lφ : ℝ) + 1) ^ D) := by gcongr
      have h29ge : (1 : ℝ) ≤ (29 : ℝ) ^ D := one_le_pow₀ (by norm_num)
      have hpos : (0 : ℝ) ≤
          ((2 : ℝ) ^ ((14 * D + 4) * (k ^ 2 + 1)) * ((q : ℝ) + 1)) ^ q * ((Lφ : ℝ) + 1) ^ D := by
        positivity
      have h2Dpos : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * D) := by positivity
      have hcF : (((L + 1) ^ dF : ℕ) : ℝ) = ((L : ℝ) + 1) ^ dF := by push_cast; rfl
      have hcK : (((L + 1) ^ dK : ℕ) : ℝ) = ((L : ℝ) + 1) ^ dK := by push_cast; rfl
      have hLE0 : (0 : ℝ) ≤ ((L : ℝ) + 1) ^ E := by positivity
      have h29mul : (2 : ℝ) ^ (2 * D) ≤ (2 : ℝ) ^ (2 * D) * (29 : ℝ) ^ D :=
        le_mul_of_one_le_right h2Dpos h29ge
      have hcoeff : 2 * (2 : ℝ) ^ (2 * D) ≤ 4 * (2 : ℝ) ^ (2 * D) * (29 : ℝ) ^ D + 4 := by
        linarith
      have hscale1 : 2 * (2 : ℝ) ^ (2 * D) *
            (((2 : ℝ) ^ ((14 * D + 4) * (k ^ 2 + 1)) * ((q : ℝ) + 1)) ^ q * ((Lφ : ℝ) + 1) ^ D) ≤
          (4 * (2 : ℝ) ^ (2 * D) * (29 : ℝ) ^ D + 4) *
            (((2 : ℝ) ^ ((14 * D + 4) * (k ^ 2 + 1)) * ((q : ℝ) + 1)) ^ q * ((Lφ : ℝ) + 1) ^ D) :=
        mul_le_mul_of_nonneg_right hcoeff hpos
      have hscale2 : 2 * ((L : ℝ) + 1) ^ E ≤
          (4 * (2 : ℝ) ^ (2 * D) * (29 : ℝ) ^ D + 4) * ((L : ℝ) + 1) ^ E :=
        mul_le_mul_of_nonneg_right (by linarith) hLE0
      rw [Nat.cast_add, Nat.cast_add, hcF, hcK]
      linarith
  · have hLge1 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ E :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L])
    have hLdF : ((L : ℝ) + 1) ^ dF ≤ ((L : ℝ) + 1) ^ E :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) L]) (by omega)
    have hnonneg : (0 : ℝ) ≤ (4 * (2 : ℝ) ^ (2 * D) * (29 : ℝ) ^ D + 4) *
        (((2 : ℝ) ^ ((14 * D + 4) * (k ^ 2 + 1)) * ((q : ℝ) + 1)) ^ q * ((Lφ : ℝ) + 1) ^ D) := by
      positivity
    have h29ge : (1 : ℝ) ≤ (29 : ℝ) ^ D := one_le_pow₀ (by norm_num)
    have h2Dpos : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * D) := by positivity
    have h29mul : (2 : ℝ) ^ (2 * D) ≤ (2 : ℝ) ^ (2 * D) * (29 : ℝ) ^ D :=
      le_mul_of_one_le_right h2Dpos h29ge
    have hscale2 : 2 * ((L : ℝ) + 1) ^ E ≤
        (4 * (2 : ℝ) ^ (2 * D) * (29 : ℝ) ^ D + 4) * ((L : ℝ) + 1) ^ E :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hL1 : (L : ℝ) ≤ ((L : ℝ) + 1) ^ E :=
      (by linarith : (L : ℝ) ≤ (L : ℝ) + 1).trans
        (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L]) (by omega))
    have hcF : (((L + 1) ^ dF : ℕ) : ℝ) = ((L : ℝ) + 1) ^ dF := by push_cast; rfl
    rw [Nat.cast_add, hcF]
    linarith

/-- Arithmetic absorption lemma for `thmMSOalg`, factored out with plain `ℕ` arguments to avoid
unfolding `msoKernel` during arithmetic simplification. -/
private theorem mso_poly_absorb (D k q₁ q₂ N_d N_v L_G : ℕ)
    (hd : N_d ≤ N_v) (hv : N_v ≤ k + 2 ^ (k ^ 2 + k * q₂) * q₁ * k)
    (hL : L_G ≤ 8 * (N_v + 1) ^ 3 + 20) :
    ((N_d ^ q₁ * 2 ^ (N_d * q₂) + 1 : ℕ) : ℝ) * (((L_G : ℝ) + 1) ^ D) ≤
      2 * (((2 : ℝ) ^ (2 ^ ((14 * D + 8) * (k ^ 2 + k * q₂ + 1))) *
        ((q₁ : ℝ) + 1)) ^ (max q₁ 1)) := by
  set m := k ^ 2 + k * q₂ + 1
  set q₁' := max q₁ 1
  set C := 14 * D + 8
  have hq₁'_pos : 1 ≤ q₁' := le_max_right _ _
  have hq₁'_ne : q₁' ≠ 0 := by omega
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  have hN1_le : ((N_v + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * m) * ((q₁ : ℝ) + 1) := by
    have hk_pow : k ≤ 2 ^ (k ^ 2 + k * q₂) := by
      calc k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
        _ ≤ k ^ 2 + k * q₂ := Nat.le_add_right _ _
        _ ≤ 2 ^ (k ^ 2 + k * q₂) := le_of_lt Nat.lt_two_pow_self
    have h1 : N_v + 1 ≤ 2 ^ (2 * m) * (q₁ + 1) := by
      have h2m : 2 ^ (2 * m) = 4 * 2 ^ (k ^ 2 + k * q₂) * 2 ^ (k ^ 2 + k * q₂) := by
        rw [show 2 * m = (k ^ 2 + k * q₂) + (k ^ 2 + k * q₂) + 2 by dsimp [m]; ring,
          pow_add, pow_add]
        norm_num; ring
      have hp1 : 1 ≤ 2 ^ (k ^ 2 + k * q₂) := Nat.one_le_two_pow
      have hmul : 2 ^ (k ^ 2 + k * q₂) * q₁ * k ≤
          2 ^ (k ^ 2 + k * q₂) * 2 ^ (k ^ 2 + k * q₂) * q₁ := by
        calc 2 ^ (k ^ 2 + k * q₂) * q₁ * k
            ≤ 2 ^ (k ^ 2 + k * q₂) * q₁ * 2 ^ (k ^ 2 + k * q₂) :=
              Nat.mul_le_mul_left _ hk_pow
          _ = 2 ^ (k ^ 2 + k * q₂) * 2 ^ (k ^ 2 + k * q₂) * q₁ := by ring
      rw [h2m]
      nlinarith [hv, hk_pow, hp1, hmul]
    exact_mod_cast h1
  have hq1_pow : ((q₁ : ℝ) + 1) ≤ (2 : ℝ) ^ q₁' := by
    have hle : q₁ + 1 ≤ 2 ^ q₁' :=
      (Nat.add_le_add_right (le_max_left _ _) 1).trans (succ_le_two_pow_of_pos q₁' hq₁'_pos)
    exact_mod_cast hle
  have hNq2_le : N_d * q₂ ≤ 2 ^ (4 * m) * q₁' := by
    by_cases hk0 : k = 0
    · have hV0 : N_v = 0 := by rw [hk0] at hv; simpa using hv
      have : N_d = 0 := by omega
      simp [this]
    · have hk1 : 1 ≤ k := by omega
      have hq2_le : q₂ ≤ 2 ^ (k * q₂) :=
        (Nat.le_mul_of_pos_left q₂ hk1).trans (le_of_lt Nat.lt_two_pow_self)
      have hq2_le_m : q₂ ≤ 2 ^ m :=
        hq2_le.trans (Nat.pow_le_pow_right (by norm_num) (by dsimp [m]; omega))
      have hN_nat : N_d ≤ 2 ^ (2 * m) * (q₁ + 1) := by
        have h1 : (N_d : ℝ) ≤ (2 : ℝ) ^ (2 * m) * ((q₁ : ℝ) + 1) :=
          (show (N_d : ℝ) ≤ ((N_v + 1 : ℕ) : ℝ) by exact_mod_cast (hd.trans (Nat.le_succ _))).trans
            hN1_le
        exact_mod_cast h1
      have hq1_le2 : q₁ + 1 ≤ 2 * q₁' := by dsimp [q₁']; omega
      have h4m : 2 ^ (4 * m) = 2 ^ (2 * m) * 2 ^ m * 2 ^ m := by
        rw [show 4 * m = 2 * m + m + m by ring, pow_add, pow_add]
      have h2m_ge : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm_pos
      have hmul : N_d * q₂ ≤ (2 ^ (2 * m) * (2 * q₁')) * 2 ^ m :=
        Nat.mul_le_mul (hN_nat.trans (Nat.mul_le_mul_left _ hq1_le2)) hq2_le_m
      have hmul2 : (2 ^ (2 * m) * (2 * q₁')) * 2 ^ m ≤ 2 ^ (4 * m) * q₁' := by
        rw [h4m]
        have : 2 ^ (2 * m) * 2 ^ m * 2 * q₁' ≤ 2 ^ (2 * m) * 2 ^ m * 2 ^ m * q₁' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2m_ge)
        linarith
      exact hmul.trans hmul2
  have htr_le : ((N_d ^ q₁ * 2 ^ (N_d * q₂) + 1 : ℕ) : ℝ) ≤
      2 * (((N_v + 1 : ℕ) : ℝ) ^ q₁' * (2 : ℝ) ^ (2 ^ (4 * m) * q₁')) := by
    have h1 : (N_d : ℝ) ^ q₁ ≤ ((N_v + 1 : ℕ) : ℝ) ^ q₁' := by
      calc (N_d : ℝ) ^ q₁
          ≤ ((N_v + 1 : ℕ) : ℝ) ^ q₁ := by
            gcongr; exact_mod_cast (hd.trans (Nat.le_succ _))
        _ ≤ ((N_v + 1 : ℕ) : ℝ) ^ q₁' :=
            pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos _) (le_max_left _ _)
    have h2 : (2 : ℝ) ^ (N_d * q₂) ≤ (2 : ℝ) ^ (2 ^ (4 * m) * q₁') := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hNq2_le
    have h3 : (1 : ℝ) ≤ ((N_v + 1 : ℕ) : ℝ) ^ q₁' * (2 : ℝ) ^ (2 ^ (4 * m) * q₁') :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast Nat.succ_pos _))
        (by exact_mod_cast Nat.one_le_two_pow)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith
  have hM_le : ((L_G : ℝ) + 1) ≤ (2 : ℝ) ^ 5 * ((N_v + 1 : ℕ) : ℝ) ^ 3 := by
    have h1 : (1 : ℝ) ≤ ((N_v + 1 : ℕ) : ℝ) ^ 3 :=
      one_le_pow₀ (by exact_mod_cast Nat.succ_pos _)
    have h2 : ((L_G : ℝ) + 1) ≤ 8 * ((N_v + 1 : ℕ) : ℝ) ^ 3 + 21 := by
      exact_mod_cast (by omega : L_G + 1 ≤ 8 * (N_v + 1) ^ 3 + 21)
    linarith
  have hpow_abs : (((N_v + 1 : ℕ) : ℝ) ^ (3 * D)) ≤
      ((2 : ℝ) ^ ((6 * D + 3 * D) * m)) ^ q₁' := by
    calc ((N_v + 1 : ℕ) : ℝ) ^ (3 * D)
        ≤ ((2 : ℝ) ^ (2 * m) * ((q₁ : ℝ) + 1)) ^ (3 * D) := by gcongr
      _ = ((2 : ℝ) ^ (2 * m)) ^ (3 * D) * ((q₁ : ℝ) + 1) ^ (3 * D) := by rw [mul_pow]
      _ ≤ ((2 : ℝ) ^ (2 * m)) ^ (3 * D) * ((2 : ℝ) ^ q₁') ^ (3 * D) := by gcongr
      _ = (2 : ℝ) ^ (6 * D * m) * ((2 : ℝ) ^ (3 * D)) ^ q₁' := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm q₁' (3 * D)]; ring_nf
      _ ≤ ((2 : ℝ) ^ (6 * D * m)) ^ q₁' * ((2 : ℝ) ^ (3 * D * m)) ^ q₁' := by
          refine mul_le_mul
            (le_self_pow₀ (by exact_mod_cast Nat.one_le_two_pow) hq₁'_ne)
            (pow_le_pow_left₀ (by positivity)
              (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right (3 * D) hm_pos)) q₁')
            (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ ((6 * D + 3 * D) * m)) ^ q₁' := by
          rw [← mul_pow, ← pow_add]; ring_nf
  have h25D : ((2 : ℝ) ^ 5) ^ D ≤ ((2 : ℝ) ^ (5 * D * m)) ^ q₁' := by
    rw [← pow_mul]
    calc (2 : ℝ) ^ (5 * D) ≤ (2 : ℝ) ^ (5 * D * m) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ hm_pos)
      _ ≤ ((2 : ℝ) ^ (5 * D * m)) ^ q₁' :=
          le_self_pow₀ (by exact_mod_cast Nat.one_le_two_pow) hq₁'_ne
  have hexp_sum : 2 ^ (4 * m) + (2 * m + 5 * D * m + (6 * D + 3 * D) * m) ≤ 2 ^ (C * m) := by
    have hlin : 2 * m + 5 * D * m + (6 * D + 3 * D) * m = (14 * D + 2) * m := by ring
    rw [hlin]
    have h1 : (14 * D + 2) * m ≤ 2 ^ ((14 * D + 2) * m) := le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ (4 * m) ≤ 2 ^ ((14 * D + 7) * m) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have h3 : 2 ^ ((14 * D + 2) * m) ≤ 2 ^ ((14 * D + 7) * m) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have h4 : 2 ^ ((14 * D + 7) * m) + 2 ^ ((14 * D + 7) * m) =
        2 ^ ((14 * D + 7) * m + 1) := by
      rw [pow_succ]; ring
    have h5 : (14 * D + 7) * m + 1 ≤ C * m := by
      dsimp [C]; nlinarith [hm_pos]
    calc 2 ^ (4 * m) + (14 * D + 2) * m
        ≤ 2 ^ ((14 * D + 7) * m) + 2 ^ ((14 * D + 7) * m) := by omega
      _ = 2 ^ ((14 * D + 7) * m + 1) := h4
      _ ≤ 2 ^ (C * m) := Nat.pow_le_pow_right (by norm_num) h5
  calc ((N_d ^ q₁ * 2 ^ (N_d * q₂) + 1 : ℕ) : ℝ) * (((L_G : ℝ) + 1) ^ D)
      ≤ (2 * (((N_v + 1 : ℕ) : ℝ) ^ q₁' * (2 : ℝ) ^ (2 ^ (4 * m) * q₁'))) *
        ((2 : ℝ) ^ 5 * ((N_v + 1 : ℕ) : ℝ) ^ 3) ^ D := by gcongr
    _ = 2 * ((((N_v + 1 : ℕ) : ℝ) ^ q₁' * ((2 : ℝ) ^ (2 ^ (4 * m))) ^ q₁') *
        (((2 : ℝ) ^ 5) ^ D * ((N_v + 1 : ℕ) : ℝ) ^ (3 * D))) := by
          rw [mul_pow, ← pow_mul ((N_v + 1 : ℕ) : ℝ), ← pow_mul (2 : ℝ)]; ring
    _ ≤ 2 * ((((2 : ℝ) ^ (2 * m) * ((q₁ : ℝ) + 1)) ^ q₁' * ((2 : ℝ) ^ (2 ^ (4 * m))) ^ q₁') *
        (((2 : ℝ) ^ (5 * D * m)) ^ q₁' * ((2 : ℝ) ^ ((6 * D + 3 * D) * m)) ^ q₁')) := by gcongr
    _ = 2 * (((2 : ℝ) ^ (2 ^ (4 * m) + (2 * m + 5 * D * m + (6 * D + 3 * D) * m)) *
        ((q₁ : ℝ) + 1)) ^ q₁') := by
          rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1
          rw [pow_add, pow_add, pow_add]; ring
    _ ≤ 2 * (((2 : ℝ) ^ (2 ^ (C * m)) * ((q₁ : ℝ) + 1)) ^ q₁') := by
          gcongr; norm_num

/-- **Theorem `thmMSOalg`** (`vimeta.tex:478-482`):
MSO model checking on `(G, S, φ)` with vertex-integrity separator budget `k = sepBudget G S`,
`q₁ = φ.foCount` vertex quantifiers, and `q₂ = φ.msoCount` set quantifiers is decidable in time
`O((2^(2^(C*(k^2+k*q₂+1))) * (q₁+1))^(max q₁ 1) * (|φ|+1)^D + (|(G, S, φ)|+1)^E)`. -/
theorem thmMSOalg :
    ∃ C D E : ℕ,
      DecidableInTimeO MSOModelChecking encModelCheckInstance
        fun x =>
          ((2 : ℝ) ^ (2 ^ (C * ((sepBudget x.graph x.sep) ^ 2 +
            (sepBudget x.graph x.sep) * x.formula.msoCount + 1))) *
            ((x.formula.foCount : ℝ) + 1)) ^ (max x.formula.foCount 1) *
            (((encPrenexMSO x.formula).length : ℝ) + 1) ^ D +
          (((encModelCheckInstance x).length : ℝ) + 1) ^ E := by
  obtain ⟨D, hEval⟩ := PrenexMSO.computableInO_evalPrenex
  have hkern : ComputableInPolyTime
      (fun x : ModelCheckInstance =>
        (msoKernel x.graph x.sep (sepBudget x.graph x.sep) x.formula.foCount x.formula.msoCount,
          x.formula))
      encModelCheckInstance (encPair encGraph encPrenexMSO) := by
    have hGS := computableInPolyTime_modelCheckInstance_graph.prod
      computableInPolyTime_modelCheckInstance_sep
    have hk := computableInPolyTime_sepBudget.comp hGS
    have hq1 := computableInPolyTime_foCount.comp computableInPolyTime_modelCheckInstance_formula
    have hq2 := computableInPolyTime_msoCount.comp computableInPolyTime_modelCheckInstance_formula
    exact (computableInPolyTime_msoKernel.comp (hGS.prod (hk.prod (hq1.prod hq2)))).prod
      computableInPolyTime_modelCheckInstance_formula
  obtain ⟨dK, _, hKdeg⟩ := hkern.exists_degree
  have hdec := hEval.comp hKdeg.inO
  have hcorr : ∀ x : ModelCheckInstance, x ∈ MSOModelChecking ↔
      evalPrenex (msoKernel x.graph x.sep (sepBudget x.graph x.sep)
        x.formula.foCount x.formula.msoCount) x.formula = true := by
    intro x
    simp only [mem_msoModelChecking_iff]
    rw [evalPrenex_eq_true_iff]
    exact (msoKernel_models_iff (validSeparator_sepBudget x.graph x.sep)
      (by rw [foQuantifiers_toMSO]) (by rw [msoQuantifiers_toMSO])).symm
  let C := 14 * D + 8
  let E := max dK (4 * D) + 2
  refine ⟨C, D, E,
    (DecidableInTimeO.of_computableInO hdec hcorr
      (T := fun x => (4 * (2 : ℝ) ^ (2 * D) * (29 : ℝ) ^ D + 4) *
        (((2 : ℝ) ^ (2 ^ (C * ((sepBudget x.graph x.sep) ^ 2 +
          (sepBudget x.graph x.sep) * x.formula.msoCount + 1))) *
          ((x.formula.foCount : ℝ) + 1)) ^ (max x.formula.foCount 1) *
          (((encPrenexMSO x.formula).length : ℝ) + 1) ^ D +
        (((encModelCheckInstance x).length : ℝ) + 1) ^ E))
      fun x => ?_).mono ⌈4 * (2 : ℝ) ^ (2 * D) * (29 : ℝ) ^ D + 4⌉₊
      (fun x => le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
        (Nat.cast_nonneg _))
      (fun _ => by positivity)⟩
  set k := sepBudget x.graph x.sep
  set q₁ := x.formula.foCount
  set q₂ := x.formula.msoCount
  set L := (encModelCheckInstance x).length
  set Lφ := (encPrenexMSO x.formula).length
  set G' := msoKernel x.graph x.sep k q₁ q₂
  set m := k ^ 2 + k * q₂ + 1
  set q₁' := max q₁ 1
  have hN'_le_V : G'.distinctVertices.length ≤ G'.vertices.length :=
    length_distinctVertices_le_vertices G'
  have hN'_le : G'.vertices.length ≤ k + 2 ^ (k ^ 2 + k * q₂) * q₁ * k :=
    msoKernel_size_le (validSeparator_sepBudget x.graph x.sep) q₁ q₂
  have htr : totalRounds G'.distinctVertices.length x.formula.quantifiers.reverse =
      G'.distinctVertices.length ^ q₁ * 2 ^ (G'.distinctVertices.length * q₂) := by
    rw [totalRounds_eq, List.countP_reverse, List.countP_reverse]; rfl
  have hG'_len : (encGraph G').length ≤ 8 * (G'.vertices.length + 1) ^ 3 + 20 := by
    let cap := min (2 ^ (k * q₂) * q₁) x.graph.distinctVertices.length
    have h1 := length_encGraph_relabelInduced_le x.graph
      (sepVerts x.graph x.sep ++ (keepPerSig x.graph (sepVerts x.graph x.sep)
        (components x.graph x.sep) cap).flatten)
    have h2 : (sepVerts x.graph x.sep ++ (keepPerSig x.graph (sepVerts x.graph x.sep)
        (components x.graph x.sep) cap).flatten).length = G'.vertices.length := by
      simp [G', msoKernel_eq, relabelInduced_eq, cap]
    rwa [h2] at h1
  have hpair_pow : (((encPair encGraph encPrenexMSO (G', x.formula)).length : ℝ) + 1) ^ D ≤
      (2 : ℝ) ^ (2 * D) * (((encGraph G').length : ℝ) + 1) ^ D * ((Lφ : ℝ) + 1) ^ D := by
    rw [length_encPair]
    exact encPair_add_one_pow_le (encGraph G').length Lφ D
  have hmain_bound := mso_poly_absorb D k q₁ q₂ G'.distinctVertices.length G'.vertices.length
    (encGraph G').length hN'_le_V hN'_le hG'_len
  have hLdK : ((L : ℝ) + 1) ^ dK ≤ ((L : ℝ) + 1) ^ E :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) L]) (by omega)
  have h29ge : (1 : ℝ) ≤ (29 : ℝ) ^ D := one_le_pow₀ (by norm_num)
  have hpos : (0 : ℝ) ≤
      ((2 : ℝ) ^ (2 ^ (C * m)) * ((q₁ : ℝ) + 1)) ^ q₁' * ((Lφ : ℝ) + 1) ^ D := by
    positivity
  have h2Dpos : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * D) := by positivity
  simp only [htr]
  have hcomb :
      (((G'.distinctVertices.length ^ q₁ * 2 ^ (G'.distinctVertices.length * q₂) + 1) *
        ((encPair encGraph encPrenexMSO (G', x.formula)).length + 1) ^ D : ℕ) : ℝ) ≤
        2 * (2 : ℝ) ^ (2 * D) *
          (((2 : ℝ) ^ (2 ^ (C * m)) * ((q₁ : ℝ) + 1)) ^ q₁' * ((Lφ : ℝ) + 1) ^ D) := by
    rw [Nat.cast_mul, Nat.cast_pow,
      show (((encPair encGraph encPrenexMSO (G', x.formula)).length + 1 : ℕ) : ℝ) =
        ((encPair encGraph encPrenexMSO (G', x.formula)).length : ℝ) + 1 by push_cast; rfl]
    calc ((G'.distinctVertices.length ^ q₁ * 2 ^ (G'.distinctVertices.length * q₂) + 1 : ℕ) : ℝ) *
          (((encPair encGraph encPrenexMSO (G', x.formula)).length : ℝ) + 1) ^ D
        ≤ ((G'.distinctVertices.length ^ q₁ * 2 ^ (G'.distinctVertices.length * q₂) + 1 : ℕ) : ℝ) *
          ((2 : ℝ) ^ (2 * D) * (((encGraph G').length : ℝ) + 1) ^ D * ((Lφ : ℝ) + 1) ^ D) := by
            gcongr
      _ = (2 : ℝ) ^ (2 * D) *
          ((((G'.distinctVertices.length ^ q₁ *
              2 ^ (G'.distinctVertices.length * q₂) + 1 : ℕ) : ℝ) *
            (((encGraph G').length : ℝ) + 1) ^ D) * ((Lφ : ℝ) + 1) ^ D) := by ring
      _ ≤ (2 : ℝ) ^ (2 * D) *
          ((2 * (((2 : ℝ) ^ (2 ^ (C * m)) * ((q₁ : ℝ) + 1)) ^ q₁')) * ((Lφ : ℝ) + 1) ^ D) := by
            gcongr
      _ = 2 * (2 : ℝ) ^ (2 * D) *
          (((2 : ℝ) ^ (2 ^ (C * m)) * ((q₁ : ℝ) + 1)) ^ q₁' * ((Lφ : ℝ) + 1) ^ D) := by ring
  have hcK : (((L + 1) ^ dK : ℕ) : ℝ) = ((L : ℝ) + 1) ^ dK := by push_cast; rfl
  have hcoeff : 2 * (2 : ℝ) ^ (2 * D) ≤ 4 * (2 : ℝ) ^ (2 * D) * (29 : ℝ) ^ D + 4 := by
    nlinarith [h29ge, h2Dpos]
  have hscale1 : 2 * (2 : ℝ) ^ (2 * D) *
        (((2 : ℝ) ^ (2 ^ (C * m)) * ((q₁ : ℝ) + 1)) ^ q₁' * ((Lφ : ℝ) + 1) ^ D) ≤
      (4 * (2 : ℝ) ^ (2 * D) * (29 : ℝ) ^ D + 4) *
        (((2 : ℝ) ^ (2 ^ (C * m)) * ((q₁ : ℝ) + 1)) ^ q₁' * ((Lφ : ℝ) + 1) ^ D) :=
    mul_le_mul_of_nonneg_right hcoeff hpos
  have hscale2 : ((L : ℝ) + 1) ^ E ≤
      (4 * (2 : ℝ) ^ (2 * D) * (29 : ℝ) ^ D + 4) * ((L : ℝ) + 1) ^ E :=
    le_mul_of_one_le_left (by positivity) (by nlinarith [h29ge, h2Dpos])
  rw [Nat.cast_add, hcK]
  linarith

end Papers.arxiv_2109_10333
