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

public import Papers.arxiv_2109_08316.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Finite Game Instances, Transducer Codes, and Decision Problems

This module defines concrete finite representations and polynomial-time encodings for parity,
Büchi, and reachability game instances (`FinGameInstance`) and `k`-transducer certificates
(`TransducerCode`), together with the decision problems studied in Sections 3 and 4 of
`arXiv:2109.08316` (`main.tex`).

## Main definitions

* `Papers.arxiv_2109_08316.FinGameInstance`: table representation of a finite alternating parity
  game paired with a transducer-state bound `k`.
* `Papers.arxiv_2109_08316.encFinGameInstance`: canonical bit-string encoding of
  `FinGameInstance` (with dimensions and `k` in unary, transitions and colors in binary).
* `Papers.arxiv_2109_08316.FinGameInstance.WellFormed`,
  `Papers.arxiv_2109_08316.FinGameInstance.toParityGame`: structural validity and conversion to
  a genuine `ParityGame (Fin n₁) (Fin n₂) (Fin nΣ) (Fin nΓ)`.
* `Papers.arxiv_2109_08316.TransducerCode`, `Papers.arxiv_2109_08316.encTransducerCode`,
  `Papers.arxiv_2109_08316.decoderTransducerCode`: bit-string encoding and polynomial-time
  total decoder for `k`-transducers.
* `Papers.arxiv_2109_08316.BoundedEnvSynthesisReach`, `BoundedEnvSynthesisBuchi`,
  `BoundedEnvSynthesisParity`: Problem Statement 1 (`main.tex:313-315`).
* `Papers.arxiv_2109_08316.KTransducerLiveParity`, `KTransducerLiveBuchi`,
  `KTransducerLiveReach`: `k`-transducer liveness decision problems (`def:klive`, Theorems 2 and 4).
-/

public section

namespace Papers.arxiv_2109_08316

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Finite Game Instances and Encoding -/

/-- A concrete finite parity game paired with a transducer state bound `k : ℕ`. Vertex and action
spaces are `Fin numV₁`, `Fin numV₂`, `Fin numSigma`, `Fin numGamma`; transitions and colors are
stored as tables `e₁`, `e₂`, `color₁`, `color₂`. -/
@[ext]
structure FinGameInstance where
  /-- Number of `P₁` vertices `|V₁|`. -/
  numV₁ : ℕ
  /-- Number of `P₂` vertices `|V₂|`. -/
  numV₂ : ℕ
  /-- Size of `P₁`'s action alphabet `|Σ|`. -/
  numSigma : ℕ
  /-- Size of `P₂`'s action alphabet `|Γ|`. -/
  numGamma : ℕ
  /-- Initial `P₁` vertex index `ι < numV₁`. -/
  init : ℕ
  /-- Transition table for `E₁ : V₁ × Σ → V₂`. -/
  e₁ : List (List ℕ)
  /-- Transition table for `E₂ : V₂ × Γ → V₁`. -/
  e₂ : List (List ℕ)
  /-- Coloring table for `V₁`. -/
  color₁ : List ℕ
  /-- Coloring table for `V₂`. -/
  color₂ : List ℕ
  /-- Environment transducer state bound `k`. -/
  k : ℕ
  deriving DecidableEq

/-- The four dimension fields `(numV₁, numV₂, numSigma, numGamma)`. -/
abbrev FinGameDims := (ℕ × ℕ) × (ℕ × ℕ)

/-- The four table fields `(e₁, e₂, color₁, color₂)`. -/
abbrev FinGameTables := (List (List ℕ) × List (List ℕ)) × (List ℕ × List ℕ)

/-- The non-dimension fields `((init, k), tables)`. -/
abbrev FinGameRest := (ℕ × ℕ) × FinGameTables

/-- The nested tuple carrier underlying `encFinGameInstance`. -/
abbrev FinGameTuple := FinGameDims × FinGameRest

/-- Encoding of `FinGameDims`: all four sizes in unary. -/
def encFinGameDims : FinGameDims ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encUnary encUnary)

/-- Encoding of `FinGameTables`: transition tables and coloring lists in binary. -/
def encFinGameTables : FinGameTables ↪ List Bool :=
  encPair (encPair (encList (encList encNat)) (encList (encList encNat)))
    (encPair (encList encNat) (encList encNat))

/-- Encoding of `FinGameRest`: `(init, k)` and transition/color tables. -/
def encFinGameRest : FinGameRest ↪ List Bool :=
  encPair (encPair encNat encUnary) encFinGameTables

/-- Encoding of `FinGameTuple`: dimensions and `k` in unary; `init`, transitions, and colors in
binary. -/
def encFinGameTuple : FinGameTuple ↪ List Bool :=
  encPair encFinGameDims encFinGameRest

namespace FinGameInstance

/-- Convert a `FinGameInstance` to its tuple representation. -/
@[expose]
def toTuple (g : FinGameInstance) : FinGameTuple :=
  (((g.numV₁, g.numV₂), (g.numSigma, g.numGamma)),
    ((g.init, g.k), ((g.e₁, g.e₂), (g.color₁, g.color₂))))

/-- Reconstruct a `FinGameInstance` from its tuple representation. -/
@[expose]
def ofTuple (t : FinGameTuple) : FinGameInstance where
  numV₁ := t.1.1.1
  numV₂ := t.1.1.2
  numSigma := t.1.2.1
  numGamma := t.1.2.2
  init := t.2.1.1
  k := t.2.1.2
  e₁ := t.2.2.1.1
  e₂ := t.2.2.1.2
  color₁ := t.2.2.2.1
  color₂ := t.2.2.2.2

@[simp]
theorem ofTuple_toTuple (g : FinGameInstance) : ofTuple g.toTuple = g := rfl

@[simp]
theorem toTuple_ofTuple (t : FinGameTuple) : (ofTuple t).toTuple = t := rfl

/-- Structural well-formedness of a finite game instance: all vertex/action sets are nonempty,
`init < numV₁`, and all table dimensions and transition targets are in bounds. -/
structure WellFormed (g : FinGameInstance) : Prop where
  /-- `V₁` is nonempty. -/
  numV₁_pos : 0 < g.numV₁
  /-- `V₂` is nonempty. -/
  numV₂_pos : 0 < g.numV₂
  /-- `Σ` is nonempty. -/
  numSigma_pos : 0 < g.numSigma
  /-- `Γ` is nonempty. -/
  numGamma_pos : 0 < g.numGamma
  /-- The initial vertex lies in `V₁`. -/
  init_lt : g.init < g.numV₁
  /-- `e₁` has one row per `P₁` vertex. -/
  e₁_length : g.e₁.length = g.numV₁
  /-- Every row of `e₁` has length `|Σ|` with entries in `V₂`. -/
  e₁_rows : ∀ r ∈ g.e₁, r.length = g.numSigma ∧ ∀ v ∈ r, v < g.numV₂
  /-- `e₂` has one row per `P₂` vertex. -/
  e₂_length : g.e₂.length = g.numV₂
  /-- Every row of `e₂` has length `|Γ|` with entries in `V₁`. -/
  e₂_rows : ∀ r ∈ g.e₂, r.length = g.numGamma ∧ ∀ u ∈ r, u < g.numV₁
  /-- `color₁` has one entry per `P₁` vertex. -/
  color₁_length : g.color₁.length = g.numV₁
  /-- `color₂` has one entry per `P₂` vertex. -/
  color₂_length : g.color₂.length = g.numV₂

/-- Computable Boolean checker for `FinGameInstance.WellFormed`. -/
def wellFormedBool (g : FinGameInstance) : Bool :=
  decide (0 < g.numV₁) &&
  decide (0 < g.numV₂) &&
  decide (0 < g.numSigma) &&
  decide (0 < g.numGamma) &&
  decide (g.init < g.numV₁) &&
  decide (g.e₁.length = g.numV₁) &&
  g.e₁.all (fun r => decide (r.length = g.numSigma) && r.all (fun v => decide (v < g.numV₂))) &&
  decide (g.e₂.length = g.numV₂) &&
  g.e₂.all (fun r => decide (r.length = g.numGamma) && r.all (fun u => decide (u < g.numV₁))) &&
  decide (g.color₁.length = g.numV₁) &&
  decide (g.color₂.length = g.numV₂)

theorem wellFormedBool_eq_true_iff (g : FinGameInstance) :
    g.wellFormedBool = true ↔ g.WellFormed := by
  simp only [wellFormedBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.numV₁_pos, h.numV₂_pos⟩, h.numSigma_pos⟩, h.numGamma_pos⟩, h.init_lt⟩,
      h.e₁_length⟩, h.e₁_rows⟩, h.e₂_length⟩, h.e₂_rows⟩, h.color₁_length⟩, h.color₂_length⟩

/-- Convert a well-formed `FinGameInstance` into a genuine `ParityGame`. -/
def toParityGame (g : FinGameInstance) (h : g.WellFormed) :
    ParityGame (Fin g.numV₁) (Fin g.numV₂) (Fin g.numSigma) (Fin g.numGamma) where
  e₁ u a :=
    have hu : u.val < g.e₁.length := h.e₁_length.symm ▸ u.isLt
    have hrow : g.e₁[u.val]'hu ∈ g.e₁ := List.getElem_mem hu
    have ha : a.val < (g.e₁[u.val]'hu).length := (h.e₁_rows _ hrow).1.symm ▸ a.isLt
    ⟨(g.e₁[u.val]'hu)[a.val]'ha, (h.e₁_rows _ hrow).2 _ (List.getElem_mem ha)⟩
  e₂ v b :=
    have hv : v.val < g.e₂.length := h.e₂_length.symm ▸ v.isLt
    have hrow : g.e₂[v.val]'hv ∈ g.e₂ := List.getElem_mem hv
    have hb : b.val < (g.e₂[v.val]'hv).length := (h.e₂_rows _ hrow).1.symm ▸ b.isLt
    ⟨(g.e₂[v.val]'hv)[b.val]'hb, (h.e₂_rows _ hrow).2 _ (List.getElem_mem hb)⟩
  init := ⟨g.init, h.init_lt⟩
  color₁ u := g.color₁[u.val]'(h.color₁_length.symm ▸ u.isLt)
  color₂ v := g.color₂[v.val]'(h.color₂_length.symm ▸ v.isLt)

@[simp]
theorem toParityGame_e₁_val (g : FinGameInstance) (h : g.WellFormed)
    (u : Fin g.numV₁) (a : Fin g.numSigma) :
    ((g.toParityGame h).e₁ u a).val = (g.e₁.getD u.val []).getD a.val 0 := by
  simp only [toParityGame]
  have hu : u.val < g.e₁.length := h.e₁_length.symm ▸ u.isLt
  have hrow : g.e₁[u.val]'hu ∈ g.e₁ := List.getElem_mem hu
  have ha : a.val < (g.e₁[u.val]'hu).length := (h.e₁_rows _ hrow).1.symm ▸ a.isLt
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, List.getElem?_eq_getElem ha]

@[simp]
theorem toParityGame_e₂_val (g : FinGameInstance) (h : g.WellFormed)
    (v : Fin g.numV₂) (b : Fin g.numGamma) :
    ((g.toParityGame h).e₂ v b).val = (g.e₂.getD v.val []).getD b.val 0 := by
  simp only [toParityGame]
  have hv : v.val < g.e₂.length := h.e₂_length.symm ▸ v.isLt
  have hrow : g.e₂[v.val]'hv ∈ g.e₂ := List.getElem_mem hv
  have hb : b.val < (g.e₂[v.val]'hv).length := (h.e₂_rows _ hrow).1.symm ▸ b.isLt
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, List.getElem?_eq_getElem hb]

@[simp]
theorem toParityGame_init_val (g : FinGameInstance) (h : g.WellFormed) :
    (g.toParityGame h).init.val = g.init := by rfl

@[simp]
theorem toParityGame_color₁ (g : FinGameInstance) (h : g.WellFormed) (u : Fin g.numV₁) :
    (g.toParityGame h).color₁ u = g.color₁.getD u.val 0 := by
  simp only [toParityGame]
  have hu : u.val < g.color₁.length := h.color₁_length.symm ▸ u.isLt
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]

@[simp]
theorem toParityGame_color₂ (g : FinGameInstance) (h : g.WellFormed) (v : Fin g.numV₂) :
    (g.toParityGame h).color₂ v = g.color₂.getD v.val 0 := by
  simp only [toParityGame]
  have hv : v.val < g.color₂.length := h.color₂_length.symm ▸ v.isLt
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]

/-- Boolean check for whether a well-formed game instance is a Büchi game (`color ∈ {1, 2}`). -/
def isBuchiBool (g : FinGameInstance) : Bool :=
  g.color₁.all (fun c => decide (c = 1) || decide (c = 2)) &&
  g.color₂.all (fun c => decide (c = 1) || decide (c = 2))

theorem isBuchiBool_eq_true_iff (g : FinGameInstance) (h : g.WellFormed) :
    g.isBuchiBool = true ↔ (g.toParityGame h).IsBuchiGame := by
  rw [ParityGame.isBuchiGame_iff]
  simp only [isBuchiBool, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun u => h1 _ (List.getElem_mem (h.color₁_length.symm ▸ u.isLt)),
      fun v => h2 _ (List.getElem_mem (h.color₂_length.symm ▸ v.isLt))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact h1 ⟨i, h.color₁_length ▸ hi⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact h2 ⟨i, h.color₂_length ▸ hi⟩

end FinGameInstance

/-- Canonical encoding `FinGameInstance ↪ List Bool`. -/
def encFinGameInstance : FinGameInstance ↪ List Bool :=
  ⟨fun g => encFinGameTuple g.toTuple, fun _ _ h => by
    have ht := encFinGameTuple.injective h
    simpa using congrArg FinGameInstance.ofTuple ht⟩

@[simp]
theorem encFinGameInstance_apply (g : FinGameInstance) :
    encFinGameInstance g = encFinGameTuple g.toTuple := by
  unfold encFinGameInstance
  rfl

section FinGamePolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem computableInPolyTime_unfoldTuple :
    ComputableInPolyTime (id : FinGameTuple → FinGameTuple) encFinGameTuple
      (encPair encFinGameDims encFinGameRest) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_foldTuple :
    ComputableInPolyTime (id : FinGameTuple → FinGameTuple)
      (encPair encFinGameDims encFinGameRest) encFinGameTuple :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_unfoldDims :
    ComputableInPolyTime (id : FinGameDims → FinGameDims) encFinGameDims
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_foldDims :
    ComputableInPolyTime (id : FinGameDims → FinGameDims)
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encFinGameDims :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_unfoldRest :
    ComputableInPolyTime (id : FinGameRest → FinGameRest) encFinGameRest
      (encPair (encPair encNat encUnary) encFinGameTables) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_foldRest :
    ComputableInPolyTime (id : FinGameRest → FinGameRest)
      (encPair (encPair encNat encUnary) encFinGameTables) encFinGameRest :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_unfoldTables :
    ComputableInPolyTime (id : FinGameTables → FinGameTables) encFinGameTables
      (encPair (encPair (encList (encList encNat)) (encList (encList encNat)))
        (encPair (encList encNat) (encList encNat))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_foldTables :
    ComputableInPolyTime (id : FinGameTables → FinGameTables)
      (encPair (encPair (encList (encList encNat)) (encList (encList encNat)))
        (encPair (encList encNat) (encList encNat))) encFinGameTables :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- `FinGameInstance.toTuple` is polynomial-time (identity on encoded words). -/
@[fun_prop]
theorem computableInPolyTime_toTuple :
    ComputableInPolyTime FinGameInstance.toTuple encFinGameInstance encFinGameTuple :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- `FinGameInstance.ofTuple` is polynomial-time (identity on encoded words). -/
@[fun_prop]
theorem computableInPolyTime_ofTuple :
    ComputableInPolyTime FinGameInstance.ofTuple encFinGameTuple encFinGameInstance :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_dims {f : γ → FinGameInstance}
    (hf : ComputableInPolyTime f encIn encFinGameInstance) :
    ComputableInPolyTime (fun x => (f x).toTuple.1) encIn
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) :=
  computableInPolyTime_unfoldDims.comp'
    ((computableInPolyTime_unfoldTuple.comp' (computableInPolyTime_toTuple.comp' hf)).fst')

private theorem computableInPolyTime_rest {f : γ → FinGameInstance}
    (hf : ComputableInPolyTime f encIn encFinGameInstance) :
    ComputableInPolyTime (fun x => (f x).toTuple.2) encIn
      (encPair (encPair encNat encUnary) encFinGameTables) :=
  computableInPolyTime_unfoldRest.comp'
    ((computableInPolyTime_unfoldTuple.comp' (computableInPolyTime_toTuple.comp' hf)).snd')

private theorem computableInPolyTime_tables {f : γ → FinGameInstance}
    (hf : ComputableInPolyTime f encIn encFinGameInstance) :
    ComputableInPolyTime (fun x => (f x).toTuple.2.2) encIn
      (encPair (encPair (encList (encList encNat)) (encList (encList encNat)))
        (encPair (encList encNat) (encList encNat))) :=
  computableInPolyTime_unfoldTables.comp' ((computableInPolyTime_rest hf).snd')

@[fun_prop]
theorem computableInPolyTime_numV₁ {f : γ → FinGameInstance}
    (hf : ComputableInPolyTime f encIn encFinGameInstance) :
    ComputableInPolyTime (fun x => (f x).numV₁) encIn encUnary :=
  (computableInPolyTime_dims hf).fst'.fst'

@[fun_prop]
theorem computableInPolyTime_numV₂ {f : γ → FinGameInstance}
    (hf : ComputableInPolyTime f encIn encFinGameInstance) :
    ComputableInPolyTime (fun x => (f x).numV₂) encIn encUnary :=
  (computableInPolyTime_dims hf).fst'.snd'

@[fun_prop]
theorem computableInPolyTime_numSigma {f : γ → FinGameInstance}
    (hf : ComputableInPolyTime f encIn encFinGameInstance) :
    ComputableInPolyTime (fun x => (f x).numSigma) encIn encUnary :=
  (computableInPolyTime_dims hf).snd'.fst'

@[fun_prop]
theorem computableInPolyTime_numGamma {f : γ → FinGameInstance}
    (hf : ComputableInPolyTime f encIn encFinGameInstance) :
    ComputableInPolyTime (fun x => (f x).numGamma) encIn encUnary :=
  (computableInPolyTime_dims hf).snd'.snd'

@[fun_prop]
theorem computableInPolyTime_init {f : γ → FinGameInstance}
    (hf : ComputableInPolyTime f encIn encFinGameInstance) :
    ComputableInPolyTime (fun x => (f x).init) encIn encNat :=
  (computableInPolyTime_rest hf).fst'.fst'

@[fun_prop]
theorem computableInPolyTime_k {f : γ → FinGameInstance}
    (hf : ComputableInPolyTime f encIn encFinGameInstance) :
    ComputableInPolyTime (fun x => (f x).k) encIn encUnary :=
  (computableInPolyTime_rest hf).fst'.snd'

@[fun_prop]
theorem computableInPolyTime_e₁ {f : γ → FinGameInstance}
    (hf : ComputableInPolyTime f encIn encFinGameInstance) :
    ComputableInPolyTime (fun x => (f x).e₁) encIn (encList (encList encNat)) :=
  (computableInPolyTime_tables hf).fst'.fst'

@[fun_prop]
theorem computableInPolyTime_e₂ {f : γ → FinGameInstance}
    (hf : ComputableInPolyTime f encIn encFinGameInstance) :
    ComputableInPolyTime (fun x => (f x).e₂) encIn (encList (encList encNat)) :=
  (computableInPolyTime_tables hf).fst'.snd'

@[fun_prop]
theorem computableInPolyTime_color₁ {f : γ → FinGameInstance}
    (hf : ComputableInPolyTime f encIn encFinGameInstance) :
    ComputableInPolyTime (fun x => (f x).color₁) encIn (encList encNat) :=
  (computableInPolyTime_tables hf).snd'.fst'

@[fun_prop]
theorem computableInPolyTime_color₂ {f : γ → FinGameInstance}
    (hf : ComputableInPolyTime f encIn encFinGameInstance) :
    ComputableInPolyTime (fun x => (f x).color₂) encIn (encList encNat) :=
  (computableInPolyTime_tables hf).snd'.snd'

/-- Constructing a `FinGameInstance` from polynomial-time components is polynomial-time. -/
theorem computableInPolyTime_mkFinGameInstance
    {n₁ n₂ nS nG init k : γ → ℕ}
    {e₁ e₂ : γ → List (List ℕ)} {c₁ c₂ : γ → List ℕ}
    (hn₁ : ComputableInPolyTime n₁ encIn encUnary)
    (hn₂ : ComputableInPolyTime n₂ encIn encUnary)
    (hnS : ComputableInPolyTime nS encIn encUnary)
    (hnG : ComputableInPolyTime nG encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encNat)
    (he₁ : ComputableInPolyTime e₁ encIn (encList (encList encNat)))
    (he₂ : ComputableInPolyTime e₂ encIn (encList (encList encNat)))
    (hc₁ : ComputableInPolyTime c₁ encIn (encList encNat))
    (hc₂ : ComputableInPolyTime c₂ encIn (encList encNat))
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime
      (fun x => FinGameInstance.mk (n₁ x) (n₂ x) (nS x) (nG x) (init x)
        (e₁ x) (e₂ x) (c₁ x) (c₂ x) (k x))
      encIn encFinGameInstance := by
  have h12 : ComputableInPolyTime (fun x => ((n₁ x, n₂ x), (nS x, nG x))) encIn encFinGameDims :=
    computableInPolyTime_foldDims.comp' ((hn₁.prod hn₂).prod (hnS.prod hnG))
  have h45 : ComputableInPolyTime (fun x => ((e₁ x, e₂ x), (c₁ x, c₂ x))) encIn
      encFinGameTables :=
    computableInPolyTime_foldTables.comp' ((he₁.prod he₂).prod (hc₁.prod hc₂))
  have h345 : ComputableInPolyTime (fun x => ((init x, k x), ((e₁ x, e₂ x), (c₁ x, c₂ x)))) encIn
      encFinGameRest :=
    computableInPolyTime_foldRest.comp' ((hinit.prod hk).prod h45)
  have htup : ComputableInPolyTime
      (fun x => (((n₁ x, n₂ x), (nS x, nG x)), ((init x, k x), ((e₁ x, e₂ x), (c₁ x, c₂ x)))))
      encIn encFinGameTuple :=
    computableInPolyTime_foldTuple.comp' (h12.prod h345)
  have hres := computableInPolyTime_ofTuple.comp' htup
  have hfn : (fun x => FinGameInstance.ofTuple
      (((n₁ x, n₂ x), (nS x, nG x)), ((init x, k x), ((e₁ x, e₂ x), (c₁ x, c₂ x))))) =
      (fun x => FinGameInstance.mk (n₁ x) (n₂ x) (nS x) (nG x) (init x)
        (e₁ x) (e₂ x) (c₁ x) (c₂ x) (k x)) := by
    funext x
    rfl
  rwa [hfn] at hres

/-- Checking `FinGameInstance.wellFormedBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_wellFormedBool :
    ComputableInPolyTime FinGameInstance.wellFormedBool encFinGameInstance encBool := by
  have h1 : ComputableInPolyTime (fun g : FinGameInstance => decide (0 < g.numV₁))
      encFinGameInstance encBool :=
    unary_lt' (const 0) (computableInPolyTime_numV₁ id')
  have h2 : ComputableInPolyTime (fun g : FinGameInstance => decide (0 < g.numV₂))
      encFinGameInstance encBool :=
    unary_lt' (const 0) (computableInPolyTime_numV₂ id')
  have h3 : ComputableInPolyTime (fun g : FinGameInstance => decide (0 < g.numSigma))
      encFinGameInstance encBool :=
    unary_lt' (const 0) (computableInPolyTime_numSigma id')
  have h4 : ComputableInPolyTime (fun g : FinGameInstance => decide (0 < g.numGamma))
      encFinGameInstance encBool :=
    unary_lt' (const 0) (computableInPolyTime_numGamma id')
  have h5 : ComputableInPolyTime (fun g : FinGameInstance => decide (g.init < g.numV₁))
      encFinGameInstance encBool :=
    binary_lt' (computableInPolyTime_init id')
      (unary_to_binary.comp (computableInPolyTime_numV₁ id'))
  have h6 : ComputableInPolyTime (fun g : FinGameInstance => decide (g.e₁.length = g.numV₁))
      encFinGameInstance encBool :=
    decide_eq' ((length (enc := encList encNat)).comp
      (computableInPolyTime_e₁ id')) (computableInPolyTime_numV₁ id')
  have h7 : ComputableInPolyTime
      (fun g : FinGameInstance =>
        g.e₁.all (fun r => decide (r.length = g.numSigma) && r.all (fun v => decide (v < g.numV₂))))
      encFinGameInstance encBool := by
    refine allWithInput (encA := encList encNat) (computableInPolyTime_e₁ id') ?_
    have hlen : ComputableInPolyTime
        (fun p : FinGameInstance × List ℕ => decide (p.2.length = p.1.numSigma))
        (encPair encFinGameInstance (encList encNat)) encBool :=
      decide_eq' ((length (enc := encNat)).comp (snd _ _))
        (computableInPolyTime_numSigma (fst _ _))
    have hall : ComputableInPolyTime
        (fun p : FinGameInstance × List ℕ => p.2.all (fun v => decide (v < p.1.numV₂)))
        (encPair encFinGameInstance (encList encNat)) encBool := by
      refine allWithInput (encA := encNat) (snd encFinGameInstance (encList encNat)) ?_
      have hV2 : ComputableInPolyTime
          (fun q : (FinGameInstance × List ℕ) × ℕ => q.1.1.numV₂)
          (encPair (encPair encFinGameInstance (encList encNat)) encNat) encNat :=
        unary_to_binary.comp (computableInPolyTime_numV₂ ((fst _ _).comp (fst _ _)))
      exact binary_lt' (snd _ _) hV2
    exact bool_and' hlen hall
  have h8 : ComputableInPolyTime (fun g : FinGameInstance => decide (g.e₂.length = g.numV₂))
      encFinGameInstance encBool :=
    decide_eq' ((length (enc := encList encNat)).comp
      (computableInPolyTime_e₂ id')) (computableInPolyTime_numV₂ id')
  have h9 : ComputableInPolyTime
      (fun g : FinGameInstance =>
        g.e₂.all (fun r => decide (r.length = g.numGamma) && r.all (fun u => decide (u < g.numV₁))))
      encFinGameInstance encBool := by
    refine allWithInput (encA := encList encNat) (computableInPolyTime_e₂ id') ?_
    have hlen : ComputableInPolyTime
        (fun p : FinGameInstance × List ℕ => decide (p.2.length = p.1.numGamma))
        (encPair encFinGameInstance (encList encNat)) encBool :=
      decide_eq' ((length (enc := encNat)).comp (snd _ _))
        (computableInPolyTime_numGamma (fst _ _))
    have hall : ComputableInPolyTime
        (fun p : FinGameInstance × List ℕ => p.2.all (fun u => decide (u < p.1.numV₁)))
        (encPair encFinGameInstance (encList encNat)) encBool := by
      refine allWithInput (encA := encNat) (snd encFinGameInstance (encList encNat)) ?_
      have hV1 : ComputableInPolyTime
          (fun q : (FinGameInstance × List ℕ) × ℕ => q.1.1.numV₁)
          (encPair (encPair encFinGameInstance (encList encNat)) encNat) encNat :=
        unary_to_binary.comp (computableInPolyTime_numV₁ ((fst _ _).comp (fst _ _)))
      exact binary_lt' (snd _ _) hV1
    exact bool_and' hlen hall
  have h10 : ComputableInPolyTime (fun g : FinGameInstance => decide (g.color₁.length = g.numV₁))
      encFinGameInstance encBool :=
    decide_eq' ((length (enc := encNat)).comp
      (computableInPolyTime_color₁ id')) (computableInPolyTime_numV₁ id')
  have h11 : ComputableInPolyTime (fun g : FinGameInstance => decide (g.color₂.length = g.numV₂))
      encFinGameInstance encBool :=
    decide_eq' ((length (enc := encNat)).comp
      (computableInPolyTime_color₂ id')) (computableInPolyTime_numV₂ id')
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (bool_and' (bool_and' (bool_and' (bool_and' h1 h2) h3) h4) h5) h6) h7) h8) h9) h10) h11

/-- Checking `FinGameInstance.isBuchiBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isBuchiBool :
    ComputableInPolyTime FinGameInstance.isBuchiBool encFinGameInstance encBool := by
  have hpred : ComputableInPolyTime (fun c : ℕ => decide (c = 1) || decide (c = 2))
      encNat encBool := by
    have h1 : ComputableInPolyTime (fun c : ℕ => decide (c = 1)) encNat encBool :=
      decide_eq' id' (const 1)
    have h2 : ComputableInPolyTime (fun c : ℕ => decide (c = 2)) encNat encBool :=
      decide_eq' id' (const 2)
    exact bool_or' h1 h2
  have hc1 : ComputableInPolyTime
      (fun g : FinGameInstance => g.color₁.all (fun c => decide (c = 1) || decide (c = 2)))
      encFinGameInstance encBool :=
    allWithInput (encA := encNat) (computableInPolyTime_color₁ id')
      (hpred.comp (snd encFinGameInstance encNat))
  have hc2 : ComputableInPolyTime
      (fun g : FinGameInstance => g.color₂.all (fun c => decide (c = 1) || decide (c = 2)))
      encFinGameInstance encBool :=
    allWithInput (encA := encNat) (computableInPolyTime_color₂ id')
      (hpred.comp (snd encFinGameInstance encNat))
  exact bool_and' hc1 hc2

/-- The unary fields `numV₁`, `numV₂`, `numSigma`, `numGamma`, `k` are each bounded by the
encoded length of the game instance. -/
theorem dims_le_encLength (g : FinGameInstance) :
    g.numV₁ ≤ (encFinGameInstance g).length ∧
    g.numV₂ ≤ (encFinGameInstance g).length ∧
    g.numSigma ≤ (encFinGameInstance g).length ∧
    g.numGamma ≤ (encFinGameInstance g).length ∧
    g.k ≤ (encFinGameInstance g).length := by
  simp only [encFinGameInstance_apply, encFinGameTuple, encFinGameDims, encFinGameRest,
    FinGameInstance.toTuple, length_encPair, encUnary_apply, List.length_replicate]
  omega

end FinGamePolyTime

/-! ### Transducer Codes, Encoding, and Decoder -/

/-- Concrete table representation of a `k`-transducer on `Fin k` for complexity certificates and
stateful controllers. -/
@[ext]
structure TransducerCode where
  /-- Initial state index `s < k`. -/
  start : ℕ
  /-- Output label table `L : Fin k → Fin numSigma`. -/
  labels : List ℕ
  /-- Transition table `η : Fin k × Fin numGamma → Fin k`. -/
  trans : List (List ℕ)
  deriving DecidableEq

/-- The tuple carrier underlying `encTransducerCode`. -/
abbrev TransducerTuple := ℕ × (List ℕ × List (List ℕ))

/-- Encoding of `TransducerTuple` using binary naturals and framed lists. -/
abbrev encTransducerTuple : TransducerTuple ↪ List Bool :=
  encPair encNat (encPair (encList encNat) (encList (encList encNat)))

namespace TransducerCode

/-- Convert a `TransducerCode` to its tuple representation. -/
@[expose]
def toTuple (tw : TransducerCode) : TransducerTuple := (tw.start, (tw.labels, tw.trans))

/-- Reconstruct a `TransducerCode` from its tuple representation. -/
@[expose]
def ofTuple (t : TransducerTuple) : TransducerCode := ⟨t.1, t.2.1, t.2.2⟩

@[simp]
theorem ofTuple_toTuple (tw : TransducerCode) : ofTuple tw.toTuple = tw := rfl

@[simp]
theorem toTuple_ofTuple (t : TransducerTuple) : (ofTuple t).toTuple = t := rfl

/-- The empty transducer code has bit-string encoding length `2`. -/
theorem encTransducerCode_empty_length :
    (encTransducerTuple (TransducerCode.mk 0 [] []).toTuple).length = 2 := by
  decide

/-- Structural validity of a `TransducerCode` for alphabet sizes `(numSigma, numGamma)` and
state count `k`. -/
structure ValidFor (tw : TransducerCode) (numSigma numGamma k : ℕ) : Prop where
  /-- `k` is positive. -/
  k_pos : 0 < k
  /-- The initial state is in bounds. -/
  start_lt : tw.start < k
  /-- The label table has `k` entries. -/
  labels_length : tw.labels.length = k
  /-- Every label lies in `Fin numSigma`. -/
  labels_lt : ∀ a ∈ tw.labels, a < numSigma
  /-- The transition table has `k` rows. -/
  trans_length : tw.trans.length = k
  /-- Every transition row has `numGamma` entries in `Fin k`. -/
  trans_rows : ∀ r ∈ tw.trans, r.length = numGamma ∧ ∀ q ∈ r, q < k

/-- Computable Boolean checker for `TransducerCode.ValidFor`. -/
def validForBool (tw : TransducerCode) (numSigma numGamma k : ℕ) : Bool :=
  decide (0 < k) &&
  decide (tw.start < k) &&
  decide (tw.labels.length = k) &&
  tw.labels.all (fun a => decide (a < numSigma)) &&
  decide (tw.trans.length = k) &&
  tw.trans.all (fun r => decide (r.length = numGamma) && r.all (fun q => decide (q < k)))

theorem validForBool_eq_true_iff (tw : TransducerCode) (numSigma numGamma k : ℕ) :
    tw.validForBool numSigma numGamma k = true ↔ tw.ValidFor numSigma numGamma k := by
  simp only [validForBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · intro h
    exact ⟨⟨⟨⟨⟨h.k_pos, h.start_lt⟩, h.labels_length⟩, h.labels_lt⟩, h.trans_length⟩, h.trans_rows⟩

/-- Decode a valid `TransducerCode` into a `KTransducer (Fin numSigma) (Fin numGamma) k`. -/
def toKTransducer (tw : TransducerCode) {numSigma numGamma k : ℕ}
    (h : tw.ValidFor numSigma numGamma k) : KTransducer (Fin numSigma) (Fin numGamma) k where
  start := ⟨tw.start, h.start_lt⟩
  tr m b :=
    have hm : m.val < tw.trans.length := h.trans_length.symm ▸ m.isLt
    have hrow : tw.trans[m.val]'hm ∈ tw.trans := List.getElem_mem hm
    have hb : b.val < (tw.trans[m.val]'hm).length := (h.trans_rows _ hrow).1.symm ▸ b.isLt
    ⟨(tw.trans[m.val]'hm)[b.val]'hb, (h.trans_rows _ hrow).2 _ (List.getElem_mem hb)⟩
  label m :=
    have hm : m.val < tw.labels.length := h.labels_length.symm ▸ m.isLt
    ⟨tw.labels[m.val]'hm, h.labels_lt _ (List.getElem_mem hm)⟩

@[simp]
theorem toKTransducer_start_val (tw : TransducerCode) {numSigma numGamma k : ℕ}
    (h : tw.ValidFor numSigma numGamma k) :
    (tw.toKTransducer h).start.val = tw.start := by rfl

@[simp]
theorem toKTransducer_label_val (tw : TransducerCode) {numSigma numGamma k : ℕ}
    (h : tw.ValidFor numSigma numGamma k) (m : Fin k) :
    ((tw.toKTransducer h).label m).val = tw.labels.getD m.val 0 := by
  simp only [toKTransducer]
  have hm : m.val < tw.labels.length := h.labels_length.symm ▸ m.isLt
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]

@[simp]
theorem toKTransducer_tr_val (tw : TransducerCode) {numSigma numGamma k : ℕ}
    (h : tw.ValidFor numSigma numGamma k) (m : Fin k) (b : Fin numGamma) :
    ((tw.toKTransducer h).tr m b).val = (tw.trans.getD m.val []).getD b.val 0 := by
  simp only [toKTransducer]
  have hm : m.val < tw.trans.length := h.trans_length.symm ▸ m.isLt
  have hrow : tw.trans[m.val]'hm ∈ tw.trans := List.getElem_mem hm
  have hb : b.val < (tw.trans[m.val]'hm).length := (h.trans_rows _ hrow).1.symm ▸ b.isLt
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, List.getElem?_eq_getElem hb]

/-- Serialize a `KTransducer (Fin numSigma) (Fin numGamma) k` into a `TransducerCode`. -/
def ofKTransducer {numSigma numGamma k : ℕ} (T : KTransducer (Fin numSigma) (Fin numGamma) k) :
    TransducerCode where
  start := T.start.val
  labels := (List.finRange k).map fun m => (T.label m).val
  trans := (List.finRange k).map fun m => (List.finRange numGamma).map fun b => (T.tr m b).val

theorem validFor_ofKTransducer {numSigma numGamma k : ℕ}
    (T : KTransducer (Fin numSigma) (Fin numGamma) k) :
    (ofKTransducer T).ValidFor numSigma numGamma k where
  k_pos := Fin.pos T.start
  start_lt := T.start.isLt
  labels_length := by simp [ofKTransducer]
  labels_lt a ha := by
    simp only [ofKTransducer, List.mem_map] at ha
    obtain ⟨m, _, rfl⟩ := ha
    exact (T.label m).isLt
  trans_length := by simp [ofKTransducer]
  trans_rows r hr := by
    simp only [ofKTransducer, List.mem_map] at hr
    obtain ⟨m, _, rfl⟩ := hr
    refine ⟨by simp, fun q hq => ?_⟩
    simp only [List.mem_map] at hq
    obtain ⟨b, _, rfl⟩ := hq
    exact (T.tr m b).isLt

theorem toKTransducer_ofKTransducer {numSigma numGamma k : ℕ}
    (T : KTransducer (Fin numSigma) (Fin numGamma) k) :
    (ofKTransducer T).toKTransducer (validFor_ofKTransducer T) = T := by
  ext m b
  · simp [toKTransducer, ofKTransducer]
  · simp [toKTransducer, ofKTransducer]
  · simp [toKTransducer, ofKTransducer]

end TransducerCode

/-- Canonical bit-string encoding `TransducerCode ↪ List Bool`. -/
@[expose]
def encTransducerCode : TransducerCode ↪ List Bool :=
  ⟨fun tw => encTransducerTuple tw.toTuple, fun _ _ h => by
    have ht := encTransducerTuple.injective h
    simpa using congrArg TransducerCode.ofTuple ht⟩

@[simp]
theorem encTransducerCode_apply (tw : TransducerCode) :
    encTransducerCode tw = encTransducerTuple tw.toTuple := rfl

/-- Total polynomial-time decoder for `encTransducerCode`. -/
def decoderTransducerCode : Decoder encTransducerCode :=
  (Decoder.pair Decoder.nat
    (Decoder.pair (Decoder.list Decoder.nat) (Decoder.list (Decoder.list Decoder.nat)))).map
    TransducerCode.ofTuple TransducerCode.toTuple (fun _ => rfl) (fun _ => rfl)

section TransducerPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop]
theorem computableInPolyTime_twToTuple :
    ComputableInPolyTime TransducerCode.toTuple encTransducerCode encTransducerTuple :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_twOfTuple :
    ComputableInPolyTime TransducerCode.ofTuple encTransducerTuple encTransducerCode :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_twStart {f : γ → TransducerCode}
    (hf : ComputableInPolyTime f encIn encTransducerCode) :
    ComputableInPolyTime (fun x => (f x).start) encIn encNat :=
  (computableInPolyTime_twToTuple.comp hf).fst'

@[fun_prop]
theorem computableInPolyTime_twLabels {f : γ → TransducerCode}
    (hf : ComputableInPolyTime f encIn encTransducerCode) :
    ComputableInPolyTime (fun x => (f x).labels) encIn (encList encNat) :=
  (computableInPolyTime_twToTuple.comp hf).snd'.fst'

@[fun_prop]
theorem computableInPolyTime_twTrans {f : γ → TransducerCode}
    (hf : ComputableInPolyTime f encIn encTransducerCode) :
    ComputableInPolyTime (fun x => (f x).trans) encIn (encList (encList encNat)) :=
  (computableInPolyTime_twToTuple.comp hf).snd'.snd'

/-- Constructing a `TransducerCode` from polynomial-time components is polynomial-time. -/
theorem computableInPolyTime_mkTransducerCode
    {s : γ → ℕ} {ls : γ → List ℕ} {tr : γ → List (List ℕ)}
    (hs : ComputableInPolyTime s encIn encNat)
    (hls : ComputableInPolyTime ls encIn (encList encNat))
    (htr : ComputableInPolyTime tr encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun x => TransducerCode.mk (s x) (ls x) (tr x))
      encIn encTransducerCode := by
  have hres := computableInPolyTime_twOfTuple.comp' (hs.prod (hls.prod htr))
  have hfn : (fun x => TransducerCode.ofTuple (s x, (ls x, tr x))) =
      (fun x => TransducerCode.mk (s x) (ls x) (tr x)) := by funext x; rfl
  rwa [hfn] at hres

/-- Checking `TransducerCode.validForBool` against a `FinGameInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_validForBool :
    ComputableInPolyTime
      (fun p : FinGameInstance × TransducerCode =>
        p.2.validForBool p.1.numSigma p.1.numGamma p.1.k)
      (encPair encFinGameInstance encTransducerCode) encBool := by
  let encP := encPair encFinGameInstance encTransducerCode
  have hk_u : ComputableInPolyTime (fun p : FinGameInstance × TransducerCode => p.1.k)
      encP encUnary := computableInPolyTime_k (fst _ _)
  have hk_b : ComputableInPolyTime (fun p : FinGameInstance × TransducerCode => p.1.k)
      encP encNat := unary_to_binary.comp hk_u
  have h1 : ComputableInPolyTime (fun p : FinGameInstance × TransducerCode => decide (0 < p.1.k))
      encP encBool := unary_lt' (const 0) hk_u
  have h2 : ComputableInPolyTime
      (fun p : FinGameInstance × TransducerCode => decide (p.2.start < p.1.k))
      encP encBool := binary_lt' (computableInPolyTime_twStart (snd _ _)) hk_b
  have h3 : ComputableInPolyTime
      (fun p : FinGameInstance × TransducerCode => decide (p.2.labels.length = p.1.k))
      encP encBool :=
    decide_eq' ((length (enc := encNat)).comp
      (computableInPolyTime_twLabels (snd _ _))) hk_u
  have h4 : ComputableInPolyTime
      (fun p : FinGameInstance × TransducerCode =>
        p.2.labels.all (fun a => decide (a < p.1.numSigma)))
      encP encBool := by
    refine allWithInput (encA := encNat) (computableInPolyTime_twLabels (snd _ _)) ?_
    have hS : ComputableInPolyTime
        (fun q : (FinGameInstance × TransducerCode) × ℕ => q.1.1.numSigma)
        (encPair encP encNat) encNat :=
      unary_to_binary.comp (computableInPolyTime_numSigma ((fst _ _).comp (fst _ _)))
    exact binary_lt' (snd _ _) hS
  have h5 : ComputableInPolyTime
      (fun p : FinGameInstance × TransducerCode => decide (p.2.trans.length = p.1.k))
      encP encBool :=
    decide_eq' ((length (enc := encList encNat)).comp
      (computableInPolyTime_twTrans (snd _ _))) hk_u
  have h6 : ComputableInPolyTime
      (fun p : FinGameInstance × TransducerCode =>
        p.2.trans.all (fun r => decide (r.length = p.1.numGamma) &&
          r.all (fun q => decide (q < p.1.k))))
      encP encBool := by
    refine allWithInput (encA := encList encNat) (computableInPolyTime_twTrans (snd _ _)) ?_
    have hlen : ComputableInPolyTime
        (fun q : (FinGameInstance × TransducerCode) × List ℕ =>
          decide (q.2.length = q.1.1.numGamma))
        (encPair encP (encList encNat)) encBool :=
      decide_eq' ((length (enc := encNat)).comp (snd _ _))
        (computableInPolyTime_numGamma ((fst _ _).comp (fst _ _)))
    have hall : ComputableInPolyTime
        (fun q : (FinGameInstance × TransducerCode) × List ℕ =>
          q.2.all (fun s => decide (s < q.1.1.k)))
        (encPair encP (encList encNat)) encBool := by
      refine allWithInput (encA := encNat) (snd encP (encList encNat)) ?_
      have hk' : ComputableInPolyTime
          (fun r : ((FinGameInstance × TransducerCode) × List ℕ) × ℕ => r.1.1.1.k)
          (encPair (encPair encP (encList encNat)) encNat) encNat :=
        unary_to_binary.comp
          (computableInPolyTime_k ((fst _ _).comp ((fst _ _).comp (fst _ _))))
      exact binary_lt' (snd _ _) hk'
    exact bool_and' hlen hall
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' h1 h2) h3) h4) h5) h6

/-- Polynomial bound on the encoded bit-length of any valid `TransducerCode`. -/
theorem length_encTransducerCode_le {tw : TransducerCode} {nS nG k : ℕ}
    (h : tw.ValidFor nS nG k) :
    (encTransducerCode tw).length ≤
      2 * (k + 1) + 2 * (k * (2 * nS + 1) + 1) +
        (k * (2 * (nG * (2 * k + 1)) + 1) + 1) := by
  have hbits_le : ∀ n : ℕ, (encNat n).length ≤ n := fun n => by
    simp only [encNat_apply]
    have := Nat.size_eq_bits_len n
    have hle : n.size ≤ n := by
      cases n with
      | zero => simp
      | succ m => exact Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  have hlist_nat_le : ∀ (l : List ℕ) (B : ℕ), (∀ x ∈ l, x ≤ B) →
      (encList encNat l).length ≤ l.length * (2 * B + 1) := by
    intro l B hB
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [encList_cons, List.length_append, length_frame, List.length_cons]
      have ha : (encNat a).length ≤ B := (hbits_le a).trans (hB a (by simp))
      have hl := ih (fun x hx => hB x (by simp [hx]))
      nlinarith
  have hlabels : (encList encNat tw.labels).length ≤ k * (2 * nS + 1) := by
    have := hlist_nat_le tw.labels nS (fun a ha => (h.labels_lt a ha).le)
    rwa [h.labels_length] at this
  have htrans : (encList (encList encNat) tw.trans).length ≤
      k * (2 * (nG * (2 * k + 1)) + 1) := by
    have haux : ∀ (ls : List (List ℕ)),
        (∀ r ∈ ls, r.length = nG ∧ ∀ q ∈ r, q < k) →
        (encList (encList encNat) ls).length ≤ ls.length * (2 * (nG * (2 * k + 1)) + 1) := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons r ls ih =>
        simp only [encList_cons, List.length_append, length_frame, List.length_cons]
        have hr := hls r (by simp)
        have hrlen : (encList encNat r).length ≤ nG * (2 * k + 1) := by
          have := hlist_nat_le r k (fun q hq => (hr.2 q hq).le)
          rwa [hr.1] at this
        have hrest := ih (fun r' hr' => hls r' (by simp [hr']))
        nlinarith
    have := haux tw.trans h.trans_rows
    rwa [h.trans_length] at this
  have hstart : (encNat tw.start).length ≤ k := (hbits_le tw.start).trans h.start_lt.le
  simp only [encTransducerCode_apply, encTransducerTuple, TransducerCode.toTuple, length_encPair]
  omega

end TransducerPolyTime

/-! ### Decision Problems (Problem Statement 1 and Definition 5) -/

/-- Problem Statement 1 (`main.tex:313-315`) for reachability games: well-formed Büchi/reachability
instances where `P₂` has a winning reachability strategy against every `k`-transducer. -/
def BoundedEnvSynthesisReach : Set FinGameInstance :=
  { g | ∃ h : g.WellFormed, (g.toParityGame h).IsBuchiGame ∧
    (g.toParityGame h).P2WinsAgainstKReach g.k }

/-- Problem Statement 1 (`main.tex:313-315`) for Büchi games. -/
def BoundedEnvSynthesisBuchi : Set FinGameInstance :=
  { g | ∃ h : g.WellFormed, (g.toParityGame h).IsBuchiGame ∧
    (g.toParityGame h).P2WinsAgainstKBuchi g.k }

/-- Problem Statement 1 (`main.tex:313-315`) for parity games. -/
def BoundedEnvSynthesisParity : Set FinGameInstance :=
  { g | ∃ h : g.WellFormed, (g.toParityGame h).P2WinsAgainstKParity g.k }

/-- The `k`-transducer liveness decision problem for parity games (`def:klive`, Theorem 2). -/
def KTransducerLiveParity : Set FinGameInstance :=
  { g | ∃ h : g.WellFormed, (g.toParityGame h).IsKTransducerLiveParity g.k }

/-- The `k`-transducer liveness decision problem for Büchi games (`def:klive`, Theorem 4). -/
def KTransducerLiveBuchi : Set FinGameInstance :=
  { g | ∃ h : g.WellFormed, (g.toParityGame h).IsBuchiGame ∧
    (g.toParityGame h).IsKTransducerLiveBuchi g.k }

/-- The `k`-transducer liveness decision problem for reachability games (`def:klive`, Theorem 2
remark at `main.tex:614`). -/
def KTransducerLiveReach : Set FinGameInstance :=
  { g | ∃ h : g.WellFormed, (g.toParityGame h).IsBuchiGame ∧
    (g.toParityGame h).IsKTransducerLiveReach g.k }

/-- Membership characterization for `BoundedEnvSynthesisReach`. -/
theorem mem_boundedEnvSynthesisReach_iff (g : FinGameInstance) :
    g ∈ BoundedEnvSynthesisReach ↔
      ∃ h : g.WellFormed, (g.toParityGame h).IsBuchiGame ∧
        (g.toParityGame h).P2WinsAgainstKReach g.k := Iff.rfl

/-- Membership characterization for `BoundedEnvSynthesisBuchi`. -/
theorem mem_boundedEnvSynthesisBuchi_iff (g : FinGameInstance) :
    g ∈ BoundedEnvSynthesisBuchi ↔
      ∃ h : g.WellFormed, (g.toParityGame h).IsBuchiGame ∧
        (g.toParityGame h).P2WinsAgainstKBuchi g.k := Iff.rfl

/-- Membership characterization for `BoundedEnvSynthesisParity`. -/
theorem mem_boundedEnvSynthesisParity_iff (g : FinGameInstance) :
    g ∈ BoundedEnvSynthesisParity ↔
      ∃ h : g.WellFormed, (g.toParityGame h).P2WinsAgainstKParity g.k := Iff.rfl

/-- Membership characterization for `KTransducerLiveParity`. -/
theorem mem_kTransducerLiveParity_iff (g : FinGameInstance) :
    g ∈ KTransducerLiveParity ↔
      ∃ h : g.WellFormed, (g.toParityGame h).IsKTransducerLiveParity g.k := Iff.rfl

/-- Membership characterization for `KTransducerLiveBuchi`. -/
theorem mem_kTransducerLiveBuchi_iff (g : FinGameInstance) :
    g ∈ KTransducerLiveBuchi ↔
      ∃ h : g.WellFormed, (g.toParityGame h).IsBuchiGame ∧
        (g.toParityGame h).IsKTransducerLiveBuchi g.k := Iff.rfl

/-- Membership characterization for `KTransducerLiveReach`. -/
theorem mem_kTransducerLiveReach_iff (g : FinGameInstance) :
    g ∈ KTransducerLiveReach ↔
      ∃ h : g.WellFormed, (g.toParityGame h).IsBuchiGame ∧
        (g.toParityGame h).IsKTransducerLiveReach g.k := Iff.rfl

end Papers.arxiv_2109_08316
