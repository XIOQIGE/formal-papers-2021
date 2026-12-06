module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06267.CliqueWidthDP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Section 6 (Verifier): Tokenized Postorder Encoding & Irredundancy/Threshold Check

This module provides the tokenized postorder encoding and polynomial-time irredundancy and
threshold verifier used by `CliqueWidth.lean` (`Theorem 6`):

* **Tokenized postorder encoding (`CwTok`, `cwPostorder`, `encCwHarmlessSet`)**: injective
  postorder serialization of `c`-expressions paired with binary thresholds and target `k`.
* **Polynomial-time irredundancy & threshold validator (`checkCwIrredAndThresholds`)**: single
  stack fold over `cwPostorder` checking `CwIrredundant` and `1 ≤ t(v) ≤ d(v)`, with
  `computableInPolyTime_checkCwIrredAndThresholds`.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph Turing.MultiTapeTM Cslib.Complexity

/-! ### Tokenized postorder encoding of clique-width expressions -/

section PostorderEncoding

/-- Postorder instruction token for a `c`-expression. -/
inductive CwTok (c : ℕ) where
  | empty : CwTok c
  | vertex (l : Fin c) : CwTok c
  | union : CwTok c
  | join (src dst : Fin c) : CwTok c
  | relabel (src dst : Fin c) : CwTok c
  deriving DecidableEq

/-- Canonical natural-number code for a `CwTok c` instruction. -/
@[expose] def cwTokToNat {c : ℕ} : CwTok c → ℕ
  | .empty => 0
  | .vertex l => 1 + l.val
  | .union => 1 + c
  | .join s d => 2 + c + s.val * c + d.val
  | .relabel s d => 2 + c + c * c + s.val * c + d.val

theorem cwTokToNat_injective (c : ℕ) : Function.Injective (@cwTokToNat c) := by
  intro x y h
  cases x with
  | empty =>
    cases y with
    | empty => rfl
    | vertex l => simp [cwTokToNat] at h; omega
    | union => simp [cwTokToNat] at h; omega
    | join s d => simp [cwTokToNat] at h; nlinarith
    | relabel s d => simp [cwTokToNat] at h; nlinarith
  | vertex lx =>
    cases y with
    | empty => simp [cwTokToNat] at h
    | vertex ly =>
      simp only [cwTokToNat, Nat.add_left_cancel_iff] at h
      exact congrArg CwTok.vertex (Fin.ext h)
    | union => simp [cwTokToNat] at h; have := lx.isLt; omega
    | join s d => simp [cwTokToNat] at h; have := lx.isLt; have := s.isLt; nlinarith
    | relabel s d => simp [cwTokToNat] at h; have := lx.isLt; have := s.isLt; nlinarith
  | union =>
    cases y with
    | empty => simp [cwTokToNat] at h
    | vertex ly => simp [cwTokToNat] at h; have := ly.isLt; omega
    | union => rfl
    | join s d => simp [cwTokToNat] at h; nlinarith
    | relabel s d => simp [cwTokToNat] at h; nlinarith
  | join sx dx =>
    cases y with
    | empty => simp [cwTokToNat] at h
    | vertex ly => simp [cwTokToNat] at h; have := ly.isLt; nlinarith
    | union => simp [cwTokToNat] at h; nlinarith
    | join sy dy =>
      simp only [cwTokToNat] at h
      have hsub : sx.val * c + dx.val = sy.val * c + dy.val := by omega
      have hdiv : (c * sx.val + dx.val) / c = (c * sy.val + dy.val) / c := by
        simpa [Nat.mul_comm] using congrArg (· / c) hsub
      have hmod : (c * sx.val + dx.val) % c = (c * sy.val + dy.val) % c := by
        simpa [Nat.mul_comm] using congrArg (· % c) hsub
      have hc0 : 0 < c := Nat.pos_of_ne_zero fun h0 => by subst h0; exact sx.elim0
      rw [Nat.mul_add_div hc0, Nat.mul_add_div hc0,
        Nat.div_eq_of_lt dx.isLt, Nat.div_eq_of_lt dy.isLt] at hdiv
      rw [Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt dx.isLt, Nat.mod_eq_of_lt dy.isLt] at hmod
      exact congrArg₂ CwTok.join (Fin.ext (by omega)) (Fin.ext hmod)
    | relabel sy dy =>
      simp only [cwTokToNat] at h
      have hlt1 : sx.val * c + dx.val < c * c := by
        have hx := sx.isLt; have hdx := dx.isLt
        nlinarith [Nat.succ_le_of_lt hx]
      nlinarith
  | relabel sx dx =>
    cases y with
    | empty => simp [cwTokToNat] at h
    | vertex ly => simp [cwTokToNat] at h; have := ly.isLt; nlinarith
    | union => simp [cwTokToNat] at h; nlinarith
    | join sy dy =>
      simp only [cwTokToNat] at h
      have hlt1 : sy.val * c + dy.val < c * c := by
        have hy := sy.isLt; have hdy := dy.isLt
        nlinarith [Nat.succ_le_of_lt hy]
      nlinarith
    | relabel sy dy =>
      simp only [cwTokToNat] at h
      have hsub : sx.val * c + dx.val = sy.val * c + dy.val := by omega
      have hdiv : (c * sx.val + dx.val) / c = (c * sy.val + dy.val) / c := by
        simpa [Nat.mul_comm] using congrArg (· / c) hsub
      have hmod : (c * sx.val + dx.val) % c = (c * sy.val + dy.val) % c := by
        simpa [Nat.mul_comm] using congrArg (· % c) hsub
      have hc0 : 0 < c := Nat.pos_of_ne_zero fun h0 => by subst h0; exact sx.elim0
      rw [Nat.mul_add_div hc0, Nat.mul_add_div hc0,
        Nat.div_eq_of_lt dx.isLt, Nat.div_eq_of_lt dy.isLt] at hdiv
      rw [Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt dx.isLt, Nat.mod_eq_of_lt dy.isLt] at hmod
      exact congrArg₂ CwTok.relabel (Fin.ext (by omega)) (Fin.ext hmod)

instance instFiniteCwTok (c : ℕ) : Finite (CwTok c) := by
  refine Finite.of_injective (fun t : CwTok c =>
      (⟨cwTokToNat t, ?_⟩ : Fin (2 + c + 2 * c * c)))
    (fun a b h => cwTokToNat_injective c (congrArg Fin.val h))
  cases t with
  | empty => simp [cwTokToNat]
  | vertex l =>
    have := l.isLt; have h0 := Nat.zero_le (2 * c * c)
    simp only [cwTokToNat]; omega
  | union =>
    have h0 := Nat.zero_le (2 * c * c)
    simp only [cwTokToNat]; omega
  | join s d =>
    have hs := s.isLt; have hd := d.isLt
    simp only [cwTokToNat]; nlinarith [Nat.succ_le_of_lt hs]
  | relabel s d =>
    have hs := s.isLt; have hd := d.isLt
    simp only [cwTokToNat]; nlinarith [Nat.succ_le_of_lt hs]

/-- Binary encoding of `CwTok c` as `encUnary (cwTokToNat tok)`. -/
def encCwTok (c : ℕ) : CwTok c ↪ List Bool :=
  ⟨fun t => encUnary (cwTokToNat t), fun _ _ h => cwTokToNat_injective c (encUnary.injective h)⟩

/-- Postorder serialization of a `CwExpr c`. -/
@[expose] def cwPostorder {c : ℕ} : CwExpr c → List (CwTok c)
  | .empty => [.empty]
  | .vertex l => [.vertex l]
  | .union e₁ e₂ => cwPostorder e₁ ++ cwPostorder e₂ ++ [.union]
  | .join s d _ e => cwPostorder e ++ [.join s d]
  | .relabel s d _ e => cwPostorder e ++ [.relabel s d]

theorem cwPostorder_length {c : ℕ} (e : CwExpr c) :
    (cwPostorder e).length = cwNodeCount e := by
  induction e with
  | empty => rfl
  | vertex _ => rfl
  | union e₁ e₂ ih₁ ih₂ => simp [cwPostorder, cwNodeCount_union, ih₁, ih₂]; omega
  | join _ _ _ e ih => simp [cwPostorder, cwNodeCount_join, ih]; omega
  | relabel _ _ _ e ih => simp [cwPostorder, cwNodeCount_relabel, ih]; omega
private def cwParseStep {c : ℕ} (stk : Option (List (CwExpr c))) (tok : CwTok c) :
    Option (List (CwExpr c)) :=
  match stk, tok with
  | some xs, .empty => some (.empty :: xs)
  | some xs, .vertex l => some (.vertex l :: xs)
  | some (e₂ :: e₁ :: xs), .union => some (.union e₁ e₂ :: xs)
  | some (e :: xs), .join s d =>
      if h : s ≠ d then some (.join s d h e :: xs) else none
  | some (e :: xs), .relabel s d =>
      if h : s ≠ d then some (.relabel s d h e :: xs) else none
  | _, _ => none
private lemma cwParseStep_foldl {c : ℕ} (e : CwExpr c) (xs : List (CwExpr c))
    (rest : List (CwTok c)) :
    (cwPostorder e ++ rest).foldl cwParseStep (some xs) =
      rest.foldl cwParseStep (some (e :: xs)) := by
  induction e generalizing xs rest with
  | empty => rfl
  | vertex _ => rfl
  | union e₁ e₂ ih₁ ih₂ =>
    rw [cwPostorder, List.append_assoc, List.append_assoc, ih₁, ih₂]
    rfl
  | join s d hne e ih =>
    rw [cwPostorder, List.append_assoc, ih]
    simp [cwParseStep, hne]
  | relabel s d hne e ih =>
    rw [cwPostorder, List.append_assoc, ih]
    simp [cwParseStep, hne]

theorem cwPostorder_injective (c : ℕ) : Function.Injective (@cwPostorder c) := by
  intro e₁ e₂ h
  have hfold := congrArg (fun l => l.foldl cwParseStep (some [])) h
  have h1 := cwParseStep_foldl e₁ [] []
  have h2 := cwParseStep_foldl e₂ [] []
  simp only [List.append_nil] at h1 h2
  rw [h1, h2] at hfold
  injection hfold with hlist
  injection hlist

/-- Canonical DFS vertex index `cwVertexIdx e v < cwVertexCount e`. -/
@[expose] def cwVertexIdx {c : ℕ} : (e : CwExpr c) → e.Vertex → ℕ
  | .vertex _, _ => 0
  | .union e₁ _, .inl u => cwVertexIdx e₁ u
  | .union e₁ e₂, .inr v => cwVertexCount e₁ + cwVertexIdx e₂ v
  | .join _ _ _ e, v => cwVertexIdx e v
  | .relabel _ _ _ e, v => cwVertexIdx e v

theorem cwVertexIdx_lt {c : ℕ} : ∀ (e : CwExpr c) (v : e.Vertex),
    cwVertexIdx e v < cwVertexCount e
  | .vertex _, _ => by simp [cwVertexIdx, cwVertexCount]
  | .union e₁ e₂, .inl u => by
    simp only [cwVertexIdx, cwVertexCount]
    exact Nat.lt_of_lt_of_le (cwVertexIdx_lt e₁ u) (Nat.le_add_right _ _)
  | .union e₁ e₂, .inr v => by
    simp only [cwVertexIdx, cwVertexCount]
    exact Nat.add_lt_add_left (cwVertexIdx_lt e₂ v) _
  | .join _ _ _ e, v => cwVertexIdx_lt e v
  | .relabel _ _ _ e, v => cwVertexIdx_lt e v

theorem cwVertexIdx_injective {c : ℕ} : ∀ (e : CwExpr c), Function.Injective (cwVertexIdx e)
  | .empty => fun x _ _ => x.elim
  | .vertex _ => fun ⟨⟩ ⟨⟩ _ => rfl
  | .union e₁ e₂ => fun x y h => by
    rcases x with u₁ | u₂ <;> rcases y with v₁ | v₂
    · exact congrArg Sum.inl (cwVertexIdx_injective e₁ h)
    · have := cwVertexIdx_lt e₁ u₁; simp only [cwVertexIdx] at h; omega
    · have := cwVertexIdx_lt e₁ v₁; simp only [cwVertexIdx] at h; omega
    · exact congrArg Sum.inr (cwVertexIdx_injective e₂ (by simpa [cwVertexIdx] using h))
  | .join _ _ _ e => cwVertexIdx_injective e
  | .relabel _ _ _ e => cwVertexIdx_injective e

/-- An instance of the Harmless Set problem given directly as an irredundant `c`-expression `expr`,
thresholds `thresholds` ordered by DFS vertex index, and target size `k`. -/
@[ext]
structure CwHarmlessSetInstance (c : ℕ) where
  /-- The irredundant `c`-expression representing the input graph. -/
  expr : CwExpr c
  /-- Vertex thresholds indexed in DFS preorder. -/
  thresholds : List ℕ
  /-- Target harmless set size `k`. -/
  k : ℕ

/-- Binary encoding of `CwHarmlessSetInstance c` via its postorder token stream. -/
def encCwHarmlessSet (c : ℕ) : CwHarmlessSetInstance c ↪ List Bool :=
  let encTup := encPair (encList (encCwTok c)) (encPair (encList encNat) encNat)
  ⟨fun x => encTup (cwPostorder x.expr, (x.thresholds, x.k)), fun x y h => by
    have h' := encTup.injective h
    rcases x with ⟨ex, tx, kx⟩
    rcases y with ⟨ey, ty, ky⟩
    simp only [Prod.mk.injEq] at h'
    obtain ⟨he, rfl, rfl⟩ := h'
    rw [cwPostorder_injective c he]⟩

/-- Threshold assigned to vertex `v : x.expr.Vertex`. -/
@[expose] def CwHarmlessSetInstance.thresholdOf {c : ℕ} (x : CwHarmlessSetInstance c)
    (v : x.expr.Vertex) : ℕ :=
  x.thresholds.getD (cwVertexIdx x.expr v) 0

/-- Valid input condition matching Section 1 (`main.tex:187`) on the vertices of `x.expr`. -/
@[expose] def CwHarmlessSetInstance.ValidThresholds {c : ℕ}
    (x : CwHarmlessSetInstance c) : Prop :=
  x.thresholds.length = cwVertexCount x.expr ∧
    ∀ v : x.expr.Vertex, 1 ≤ x.thresholdOf v ∧ x.thresholdOf v ≤ x.expr.graph.degree v

/-- Decision language `CwHarmlessSet c` for bounded clique-width `c`. -/
@[expose] def CwHarmlessSet (c : ℕ) : Set (CwHarmlessSetInstance c) :=
  {x | CwIrredundant x.expr ∧ x.ValidThresholds ∧ HasHarmlessSet x.expr.graph x.thresholdOf x.k}

end PostorderEncoding

/-! ### Encoding length helpers and token dispatcher -/

section EncodingHelpers

theorem list_length_le_encList {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, encList_cons, List.length_append, length_frame]
    omega

theorem length_encList_le_mul {α : Type*} (enc : α ↪ List Bool) (l : List α) (B : ℕ)
    (hB : ∀ a ∈ l, (enc a).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 2) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hB a (List.mem_cons_self ..)
    have hl := ih fun b hb => hB b (List.mem_cons_of_mem _ hb)
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    nlinarith

/-- Map a `CwTok c` token uniformly into `(kind, arg₁, arg₂) : ℕ × ℕ × ℕ`. -/
@[expose] def cwTokCode {c : ℕ} : CwTok c → ℕ × ℕ × ℕ
  | .empty => (0, 0, 0)
  | .vertex l => (1, l.val, 0)
  | .union => (2, 0, 0)
  | .join s d => (3, s.val, d.val)
  | .relabel s d => (4, s.val, d.val)

theorem computableInPolyTime_cwTokCode (c : ℕ) :
    ComputableInPolyTime (@cwTokCode c) (encCwTok c)
      (encPair encUnary (encPair encUnary encUnary)) :=
  ComputableInPolyTime.of_finite _
private theorem cwTok_polyTime_unpack (c : ℕ) :
    ComputableInPolyTime
      (fun x : CwHarmlessSetInstance c => (cwPostorder x.expr, (x.thresholds, x.k)))
      (encCwHarmlessSet c)
      (encPair (encList (encCwTok c)) (encPair (encList encNat) encNat)) :=
  (ComputableInPolyTime.id' (encIn := encCwHarmlessSet c)).of_enc_eq fun _ => rfl

theorem cwTok_polyTime_postorder (c : ℕ) :
    ComputableInPolyTime (fun x : CwHarmlessSetInstance c => cwPostorder x.expr)
      (encCwHarmlessSet c) (encList (encCwTok c)) :=
  (ComputableInPolyTime.fst _ _).comp (cwTok_polyTime_unpack c)

theorem cwTok_polyTime_thresholds (c : ℕ) :
    ComputableInPolyTime (fun x : CwHarmlessSetInstance c => x.thresholds)
      (encCwHarmlessSet c) (encList encNat) :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
    (cwTok_polyTime_unpack c)

theorem cwTok_polyTime_k (c : ℕ) :
    ComputableInPolyTime (fun x : CwHarmlessSetInstance c => x.k)
      (encCwHarmlessSet c) encNat :=
  ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp
    (cwTok_polyTime_unpack c)

theorem cwPostorder_len_le_enc (c : ℕ) (x : CwHarmlessSetInstance c) :
    (cwPostorder x.expr).length ≤ (encCwHarmlessSet c x).length := by
  refine (list_length_le_encList (encCwTok c) (cwPostorder x.expr)).trans ?_
  change _ ≤ (encPair (encList (encCwTok c)) (encPair (encList encNat) encNat)
    (cwPostorder x.expr, (x.thresholds, x.k))).length
  simp only [length_encPair]; omega

theorem thresholds_len_le_enc (c : ℕ) (x : CwHarmlessSetInstance c) :
    x.thresholds.length ≤ (encCwHarmlessSet c x).length := by
  refine (list_length_le_encList encNat x.thresholds).trans ?_
  change _ ≤ (encPair (encList (encCwTok c)) (encPair (encList encNat) encNat)
    (cwPostorder x.expr, (x.thresholds, x.k))).length
  simp only [length_encPair]; omega

end EncodingHelpers

/-! ### Polynomial-time irredundancy and threshold validation -/

section IrredAndThresholdsCheck

/-- Summary triple `(labels, degrees, adjacency matrix)` for an evaluated expression. -/
abbrev CwSummary := List ℕ × List ℕ × List (List Bool)
/-- Evaluator state `(ok, stack)` tracking irredundancy and vertex summaries. -/
abbrev CwCheckState := Bool × List CwSummary
private def encCwSummary : CwSummary ↪ List Bool :=
  encPair (encList encUnary) (encPair (encList encUnary) (encList (encList encBool)))
private def encCwCheckState : CwCheckState ↪ List Bool :=
  encPair encBool (encList encCwSummary)
/-- Stack step for `.empty`: pushes an empty summary. -/
@[expose] def cwCheckEmpty (stk : List CwSummary) : CwCheckState :=
  (true, ([], [], []) :: stk)
/-- Stack step for `.vertex l`: pushes a singleton vertex summary with label `l`. -/
@[expose] def cwCheckVertex (l : ℕ) (stk : List CwSummary) : CwCheckState :=
  (true, ([l], [0], [[false]]) :: stk)
/-- Stack step for `.union`: merges the top two vertex summaries on `stk`. -/
@[expose] def cwCheckUnion (stk : List CwSummary) : CwCheckState :=
  if stk.isEmpty || stk.tail.isEmpty then (false, stk)
  else
    let s₂ := stk.headD ([], [], [])
    let s₁ := stk.tail.headD ([], [], [])
    let rest := stk.tail.tail
    let n₁ := s₁.1.length
    let n₂ := s₂.1.length
    let labs := s₁.1 ++ s₂.1
    let degs := s₁.2.1 ++ s₂.2.1
    let adj₁ := s₁.2.2.map fun row => row ++ List.replicate n₂ false
    let adj₂ := s₂.2.2.map fun row => List.replicate n₁ false ++ row
    (true, (labs, degs, adj₁ ++ adj₂) :: rest)
/-- Stack step for `.relabel src dst`: renames label `src` to `dst` in top summary. -/
@[expose] def cwCheckRelabel (src dst : ℕ) (stk : List CwSummary) : CwCheckState :=
  if (src == dst) || stk.isEmpty then (false, stk)
  else
    let s := stk.headD ([], [], [])
    let labs' := s.1.map fun a => if a == src then dst else a
    (true, (labs', s.2.1, s.2.2) :: stk.tail)
/-- Stack step for `.join src dst`: checks irredundancy and adds cross edges. -/
@[expose] def cwCheckJoin (src dst : ℕ) (stk : List CwSummary) : CwCheckState :=
  if (src == dst) || stk.isEmpty then (false, stk)
  else
    let s := stk.headD ([], [], [])
    let n := s.1.length
    let irred := (List.range n).all fun u =>
      (List.range n).all fun v =>
        !(s.1.getD u 0 == src && s.1.getD v 0 == dst) || !(s.2.2.getD u []).getD v false
    if !irred then (false, stk)
    else
      let cntS := s.1.countP fun a => a == src
      let cntD := s.1.countP fun a => a == dst
      let degs' := (List.range n).map fun u =>
        min (s.2.1.getD u 0 +
          (if s.1.getD u 0 == src then cntD else if s.1.getD u 0 == dst then cntS else 0)) n
      let adj' := (List.range n).map fun u =>
        (List.range n).map fun v =>
          (s.2.2.getD u []).getD v false ||
            (s.1.getD u 0 == src && s.1.getD v 0 == dst) ||
            (s.1.getD u 0 == dst && s.1.getD v 0 == src)
      (true, (s.1, degs', adj') :: stk.tail)
/-- Dispatch one encoded token `(op, a, b)` on `CwCheckState`. -/
@[expose] def cwCheckStepCode (st : CwCheckState) (code : ℕ × ℕ × ℕ) : CwCheckState :=
  if !st.1 then st
  else if code.1 == 0 then cwCheckEmpty st.2
  else if code.1 == 1 then cwCheckVertex code.2.1 st.2
  else if code.1 == 2 then cwCheckUnion st.2
  else if code.1 == 3 then cwCheckJoin code.2.1 code.2.2 st.2
  else cwCheckRelabel code.2.1 code.2.2 st.2
/-- Apply one `CwTok c` token step to `CwCheckState`. -/
@[expose] def cwCheckStep {c : ℕ} (st : CwCheckState) (tok : CwTok c) : CwCheckState :=
  cwCheckStepCode st (cwTokCode tok)
private def summaryOf {c : ℕ} : CwExpr c → CwSummary
  | .empty => ([], [], [])
  | .vertex l => ([l.val], [0], [[false]])
  | .union e₁ e₂ =>
    let s₁ := summaryOf e₁
    let s₂ := summaryOf e₂
    (s₁.1 ++ s₂.1, s₁.2.1 ++ s₂.2.1,
      (s₁.2.2.map fun row => row ++ List.replicate s₂.1.length false) ++
      (s₂.2.2.map fun row => List.replicate s₁.1.length false ++ row))
  | .relabel src dst _ e =>
    let s := summaryOf e
    (s.1.map fun a => if a == src.val then dst.val else a, s.2.1, s.2.2)
  | .join src dst _ e =>
    let s := summaryOf e
    let n := s.1.length
    let cntS := s.1.countP fun a => a == src.val
    let cntD := s.1.countP fun a => a == dst.val
    (s.1,
      (List.range n).map fun u =>
        min (s.2.1.getD u 0 +
          (if s.1.getD u 0 == src.val then cntD
           else if s.1.getD u 0 == dst.val then cntS else 0)) n,
      (List.range n).map fun u =>
        (List.range n).map fun v =>
          (s.2.2.getD u []).getD v false ||
            (s.1.getD u 0 == src.val && s.1.getD v 0 == dst.val) ||
            (s.1.getD u 0 == dst.val && s.1.getD v 0 == src.val))
private lemma cwCheckStep_false {c : ℕ} (stk : List CwSummary) (tok : CwTok c) :
    cwCheckStep (false, stk) tok = (false, stk) := by
  simp [cwCheckStep, cwCheckStepCode]
private lemma cwCheckFold_false {c : ℕ} (l : List (CwTok c)) (stk : List CwSummary) :
    l.foldl cwCheckStep (false, stk) = (false, stk) := by
  induction l generalizing stk with
  | nil => rfl
  | cons a t ih => simp [List.foldl_cons, cwCheckStep_false, ih]
private lemma summaryOf_lengths {c : ℕ} : ∀ e : CwExpr c,
    let s := summaryOf e
    s.1.length = cwVertexCount e ∧
    s.2.1.length = cwVertexCount e ∧
    s.2.2.length = cwVertexCount e ∧
    ∀ row ∈ s.2.2, row.length = cwVertexCount e
  | .empty => by simp [summaryOf, cwVertexCount_empty]
  | .vertex _ => by simp [summaryOf, cwVertexCount_vertex]
  | .union e₁ e₂ => by
    have h₁ := summaryOf_lengths e₁
    have h₂ := summaryOf_lengths e₂
    simp only [summaryOf, cwVertexCount_union, List.length_append, List.length_map]
    refine ⟨by omega, by omega, by omega, fun row hr => ?_⟩
    simp only [List.mem_append, List.mem_map] at hr
    rcases hr with ⟨r₁, hr₁, rfl⟩ | ⟨r₂, hr₂, rfl⟩
    · simp [h₁.2.2.2 r₁ hr₁]; omega
    · simp [h₂.2.2.2 r₂ hr₂]; omega
  | .relabel _ _ _ e => by
    have h := summaryOf_lengths e
    simpa [summaryOf, cwVertexCount_relabel] using h
  | .join _ _ _ e => by
    have h := summaryOf_lengths e
    simp only [summaryOf, cwVertexCount_join, h.1, List.length_map, List.length_range]
    refine ⟨trivial, trivial, trivial, fun row hr => ?_⟩
    simp only [List.mem_map, List.mem_range] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp
private lemma getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD, List.getElem?_eq_getElem hi]
private lemma getD_append_left_lt {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [getD_eq_getElem l₁ d hi, getD_eq_getElem (l₁ ++ l₂) d (by simp; omega),
    List.getElem_append_left hi]
private lemma getD_append_right_le {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (h1 : l₁.length ≤ i) (h2 : i < l₁.length + l₂.length) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  have hi2 : i - l₁.length < l₂.length := by omega
  rw [getD_eq_getElem (l₁ ++ l₂) d (by simp; omega), getD_eq_getElem l₂ d hi2,
    List.getElem_append_right h1]

theorem cwVertexIdx_surjective {c : ℕ} : ∀ (e : CwExpr c) (i : ℕ),
    i < cwVertexCount e → ∃ v : e.Vertex, cwVertexIdx e v = i
  | .empty, _, hi => by simp [cwVertexCount] at hi
  | .vertex _, _, hi => ⟨(), by simp [cwVertexCount] at hi; simp [cwVertexIdx, hi]⟩
  | .union e₁ e₂, i, hi => by
    simp only [cwVertexCount] at hi
    by_cases h1 : i < cwVertexCount e₁
    · obtain ⟨u, hu⟩ := cwVertexIdx_surjective e₁ i h1
      exact ⟨.inl u, hu⟩
    · obtain ⟨v, hv⟩ := cwVertexIdx_surjective e₂ (i - cwVertexCount e₁) (by omega)
      exact ⟨.inr v, by simp only [cwVertexIdx]; omega⟩
  | .join _ _ _ e, i, hi => cwVertexIdx_surjective e i hi
  | .relabel _ _ _ e, i, hi => cwVertexIdx_surjective e i hi
private lemma deg_join_add {c : ℕ} {e : CwExpr c} {src dst : Fin c} (hne : src ≠ dst)
    (hirr : CwIrredundant (CwExpr.join src dst hne e)) (v : e.Vertex) :
    (CwExpr.join src dst hne e).graph.degree v =
      e.graph.degree v +
        if e.label v = src then (Finset.univ.filter fun w : e.Vertex => e.label w = dst).card
        else if e.label v = dst then (Finset.univ.filter fun w : e.Vertex => e.label w = src).card
        else 0 := by
  classical
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  have hno := hirr.2
  have hun : (CwExpr.join src dst hne e).graph.neighborFinset v =
      e.graph.neighborFinset v ∪ Finset.univ.filter (fun w =>
        (e.label v = src ∧ e.label w = dst) ∨ (e.label v = dst ∧ e.label w = src)) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, CwExpr.graph_join_adj]
  have hdisj : Disjoint (e.graph.neighborFinset v) (Finset.univ.filter fun w =>
      (e.label v = src ∧ e.label w = dst) ∨ (e.label v = dst ∧ e.label w = src)) := by
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rw [SimpleGraph.mem_neighborFinset] at hw₁
    rw [Finset.mem_filter] at hw₂
    rcases hw₂.2 with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · exact hno v w hv hw hw₁
    · exact hno w v hw hv hw₁.symm
  rw [hun, Finset.card_union_of_disjoint hdisj]
  congr 1
  by_cases hs : e.label v = src
  · have hf : Finset.univ.filter (fun w : e.Vertex =>
        (e.label v = src ∧ e.label w = dst) ∨ (e.label v = dst ∧ e.label w = src)) =
        Finset.univ.filter (fun w : e.Vertex => e.label w = dst) := by
      refine Finset.filter_congr fun w _ => ?_
      constructor
      · rintro (⟨_, hw⟩ | ⟨h1, _⟩)
        · exact hw
        · exact absurd (hs.symm.trans h1) hne
      · intro hw; exact Or.inl ⟨hs, hw⟩
    rw [hf]; simp only [hs, ↓reduceIte]
  · by_cases hd : e.label v = dst
    · have hf : Finset.univ.filter (fun w : e.Vertex =>
          (e.label v = src ∧ e.label w = dst) ∨ (e.label v = dst ∧ e.label w = src)) =
          Finset.univ.filter (fun w : e.Vertex => e.label w = src) := by
        refine Finset.filter_congr fun w _ => ?_
        constructor
        · rintro (⟨h1, _⟩ | ⟨_, hw⟩)
          · exact absurd h1 hs
          · exact hw
        · intro hw; exact Or.inr ⟨hd, hw⟩
      rw [hf]; simp only [hd, hne.symm, ↓reduceIte]
    · simp only [hs, hd, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> contradiction
private lemma summaryOf_spec {c : ℕ} : ∀ (e : CwExpr c),
    (∀ v : e.Vertex, (summaryOf e).1.getD (cwVertexIdx e v) 0 = (e.label v).val) ∧
    (∀ u v : e.Vertex,
      ((summaryOf e).2.2.getD (cwVertexIdx e u) []).getD (cwVertexIdx e v) false =
        decide (e.graph.Adj u v)) ∧
    (CwIrredundant e →
      ∀ v : e.Vertex, (summaryOf e).2.1.getD (cwVertexIdx e v) 0 = e.graph.degree v)
  | .empty => ⟨fun v => v.elim, fun u => u.elim, fun _ v => v.elim⟩
  | .vertex l => by
    refine ⟨fun v => by cases v; rfl, fun u v => ?_, fun _ v => ?_⟩
    · cases u; cases v; simp [summaryOf, cwVertexIdx, CwExpr.graph, CwExpr.adjRel]
    · cases v
      have hdeg : (CwExpr.vertex l).graph.degree () = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw; exact hw
      rw [hdeg]; simp [summaryOf, cwVertexIdx]
  | .union e₁ e₂ => by
    obtain ⟨hl₁, ha₁, hd₁⟩ := summaryOf_spec e₁
    obtain ⟨hl₂, ha₂, hd₂⟩ := summaryOf_spec e₂
    have hlen₁ := summaryOf_lengths e₁
    have hlen₂ := summaryOf_lengths e₂
    refine ⟨fun v => ?_, fun u v => ?_, fun hirr v => ?_⟩
    · rcases v with u | v
      · simp only [summaryOf, cwVertexIdx, CwExpr.label_union_inl]
        rw [getD_append_left_lt _ _ 0 (by rw [hlen₁.1]; exact cwVertexIdx_lt e₁ u)]
        exact hl₁ u
      · simp only [summaryOf, cwVertexIdx, CwExpr.label_union_inr]
        rw [getD_append_right_le _ _ 0 (by rw [hlen₁.1]; exact Nat.le_add_right _ _)
          (by rw [hlen₁.1, hlen₂.1]; exact Nat.add_lt_add_left (cwVertexIdx_lt e₂ v) _),
          hlen₁.1, Nat.add_sub_cancel_left]
        exact hl₂ v
    · rcases u with u₁ | u₂ <;> rcases v with v₁ | v₂
      · simp only [summaryOf, cwVertexIdx, CwExpr.graph_union, sum_adj]
        have hu1 := cwVertexIdx_lt e₁ u₁
        have hv1 := cwVertexIdx_lt e₁ v₁
        have hrlen := hlen₁.2.2.2 _ (List.getElem_mem (by rw [hlen₁.2.2.1]; exact hu1))
        rw [← getD_eq_getElem _ [] (by rw [hlen₁.2.2.1]; exact hu1)] at hrlen
        rw [getD_append_left_lt _ _ [] (by rw [List.length_map, hlen₁.2.2.1]; exact hu1),
          getD_eq_getElem _ [] (by rw [List.length_map, hlen₁.2.2.1]; exact hu1),
          List.getElem_map, ← getD_eq_getElem _ [] (by rw [hlen₁.2.2.1]; exact hu1),
          getD_append_left_lt _ _ false (by rw [hrlen]; exact hv1)]
        exact ha₁ u₁ v₁
      · simp only [summaryOf, cwVertexIdx, CwExpr.graph_union, sum_adj, decide_false]
        have hu := cwVertexIdx_lt e₁ u₁; have hv := cwVertexIdx_lt e₂ v₂
        rw [getD_append_left_lt _ _ [] (by simp [hlen₁.2.2.1, hu]),
          getD_eq_getElem _ [] (by simp [hlen₁.2.2.1, hu]), List.getElem_map]
        have hrlen := hlen₁.2.2.2 _ (List.getElem_mem (by rw [hlen₁.2.2.1]; exact hu))
        rw [getD_append_right_le _ _ false (by rw [hrlen]; exact Nat.le_add_right _ _)
          (by rw [hrlen, List.length_replicate, hlen₂.1]; omega),
          hrlen, Nat.add_sub_cancel_left,
          getD_eq_getElem _ false (by rw [List.length_replicate, hlen₂.1]; exact hv),
          List.getElem_replicate]
      · simp only [summaryOf, cwVertexIdx, CwExpr.graph_union, sum_adj, decide_false]
        have hu := cwVertexIdx_lt e₂ u₂; have hv := cwVertexIdx_lt e₁ v₁
        rw [getD_append_right_le _ _ [] (by simp [hlen₁.2.2.1])
            (by simp [hlen₁.2.2.1, hlen₂.2.2.1, hu]),
          List.length_map, hlen₁.2.2.1, Nat.add_sub_cancel_left,
          getD_eq_getElem _ [] (by simp [hlen₂.2.2.1, hu]), List.getElem_map,
          getD_append_left_lt _ _ false (by simp [hlen₁.1, hv]),
          getD_eq_getElem _ false (by simp [hlen₁.1, hv]), List.getElem_replicate]
      · simp only [summaryOf, cwVertexIdx, CwExpr.graph_union, sum_adj]
        have hu := cwVertexIdx_lt e₂ u₂; have hv := cwVertexIdx_lt e₂ v₂
        rw [getD_append_right_le _ _ [] (by simp [hlen₁.2.2.1])
            (by simp [hlen₁.2.2.1, hlen₂.2.2.1, hu]),
          List.length_map, hlen₁.2.2.1, Nat.add_sub_cancel_left,
          getD_eq_getElem _ [] (by simp [hlen₂.2.2.1, hu]), List.getElem_map,
          getD_append_right_le _ _ false
            (by rw [List.length_replicate, hlen₁.1]; exact Nat.le_add_right _ _)
            (by rw [List.length_replicate, hlen₁.1,
                hlen₂.2.2.2 _ (List.getElem_mem (by rw [hlen₂.2.2.1]; exact hu))]; omega),
          List.length_replicate, hlen₁.1, Nat.add_sub_cancel_left,
          ← getD_eq_getElem _ [] (by rw [hlen₂.2.2.1]; exact hu)]
        exact ha₂ u₂ v₂
    · rcases v with u | v
      · simp only [summaryOf, cwVertexIdx]
        rw [getD_append_left_lt _ _ 0 (by rw [hlen₁.2.1]; exact cwVertexIdx_lt e₁ u), hd₁ hirr.1 u]
        simp only [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun w _ => .inl w) (fun w hw => by simpa using hw)
          (fun _ _ _ _ h => Sum.inl_injective h) fun w hw => ?_
        rcases w with a | b
        · exact ⟨a, by simpa using hw, rfl⟩
        · simp at hw
      · simp only [summaryOf, cwVertexIdx]
        rw [getD_append_right_le _ _ 0 (by rw [hlen₁.2.1]; exact Nat.le_add_right _ _)
          (by rw [hlen₁.2.1, hlen₂.2.1]; exact Nat.add_lt_add_left (cwVertexIdx_lt e₂ v) _),
          hlen₁.2.1, Nat.add_sub_cancel_left, hd₂ hirr.2 v]
        simp only [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun w _ => .inr w) (fun w hw => by simpa using hw)
          (fun _ _ _ _ h => Sum.inr_injective h) fun w hw => ?_
        rcases w with a | b
        · simp at hw
        · exact ⟨b, by simpa using hw, rfl⟩
  | .relabel src dst hne e => by
    obtain ⟨hl, ha, hd⟩ := summaryOf_spec e
    have hlen := summaryOf_lengths e
    refine ⟨fun v => ?_, ha, hd⟩
    simp only [summaryOf, cwVertexIdx, CwExpr.label_relabel]
    rw [getD_eq_getElem _ 0 (by rw [List.length_map, hlen.1]; exact cwVertexIdx_lt e v),
      List.getElem_map, ← getD_eq_getElem _ 0 (by rw [hlen.1]; exact cwVertexIdx_lt e v), hl v]
    by_cases hv : e.label v = src
    · simp [hv]
    · simp [hv, Fin.val_inj]
  | .join src dst hne e => by
    obtain ⟨hl, ha, hd⟩ := summaryOf_spec e
    have hlen := summaryOf_lengths e
    have hcount : ∀ l : Fin c,
        ((summaryOf e).1.countP fun a => a == l.val) =
          (Finset.univ.filter fun w : e.Vertex => e.label w = l).card := by
      classical
      intro l
      rw [List.countP_eq_length_filter]
      have hlen_range : ((List.range (cwVertexCount e)).filter fun i =>
            ((summaryOf e).1.getD i 0 == l.val)).length =
          ((summaryOf e).1.filter fun a => a == l.val).length := by
        have hmap : (summaryOf e).1 = (List.range (cwVertexCount e)).map
            fun i => (summaryOf e).1.getD i 0 := by
          apply List.ext_getElem (by simp [hlen.1])
          intro i hi₁ hi₂
          simp only [List.length_map, List.length_range] at hi₂
          simp only [List.getElem_map, List.getElem_range]
          exact (getD_eq_getElem _ 0 hi₁).symm
        conv_rhs => rw [hmap, List.filter_map, List.length_map]
        rfl
      rw [← hlen_range, ← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
      symm
      refine Finset.card_bij (fun w _ => cwVertexIdx e w) (fun w hw => ?_)
        (fun _ _ _ _ h => cwVertexIdx_injective e h) (fun i hi => ?_)
      · rw [List.mem_toFinset, List.mem_filter, List.mem_range]
        refine ⟨cwVertexIdx_lt e w, ?_⟩
        rw [Finset.mem_filter] at hw
        simp only [beq_iff_eq, hl w, hw.2]
      · rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hi
        obtain ⟨w, rfl⟩ := cwVertexIdx_surjective e i hi.1
        refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩, rfl⟩
        have hlv := hl w
        simp only [beq_iff_eq] at hi
        exact Fin.ext (hlv.symm.trans hi.2)
    refine ⟨hl, fun u v => ?_, fun hirr v => ?_⟩
    · simp only [summaryOf, cwVertexIdx, CwExpr.graph_join_adj, hlen.1]
      have hu := cwVertexIdx_lt e u; have hv := cwVertexIdx_lt e v
      rw [getD_eq_getElem _ [] (by simp [hu])]
      simp only [List.getElem_map, List.getElem_range]
      rw [getD_eq_getElem _ false (by simp [hv])]
      simp only [List.getElem_map, List.getElem_range, ha u v, hl u, hl v]
      by_cases hadj : e.graph.Adj u v
      · simp [hadj]
      · have hb : ∀ a b : Fin c, (a.val == b.val) = decide (a = b) := fun a b => by
          rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, Fin.ext_iff]
        simp [hadj, Bool.decide_or, Bool.decide_and, hb]
    · simp only [summaryOf, cwVertexIdx, hlen.1]
      have hv := cwVertexIdx_lt e v
      have hdeg_le : (CwExpr.join src dst hne e).graph.degree v ≤ cwVertexCount e := by
        have hlt := (CwExpr.join src dst hne e).graph.degree_lt_card_verts v
        rw [card_cwExprVertex_eq_cwVertexCount] at hlt
        exact hlt.le
      rw [getD_eq_getElem _ 0 (by simp [hv])]
      simp only [List.getElem_map, List.getElem_range, hd hirr.1 v, hl v, hcount src, hcount dst,
        Fin.val_inj, beq_iff_eq, ← deg_join_add hne hirr v]
      exact Nat.min_eq_left hdeg_le
private lemma cwCheckFold_spec {c : ℕ} : ∀ (e : CwExpr c) (ok : Bool) (stk : List CwSummary),
    ((cwPostorder e).foldl cwCheckStep (ok, stk)).1 = (ok && decide (CwIrredundant e)) ∧
      (ok = true → CwIrredundant e →
        (cwPostorder e).foldl cwCheckStep (true, stk) = (true, summaryOf e :: stk))
  | .empty, ok, stk => by
    cases ok
    · simp [cwPostorder, cwCheckStep, cwCheckStepCode, cwCheckEmpty, cwTokCode]
    · have h1 : decide (CwIrredundant (.empty : CwExpr c)) = true := decide_eq_true trivial
      refine ⟨?_, fun _ _ => ?_⟩
      · simp [cwPostorder, cwCheckStep, cwCheckStepCode, cwCheckEmpty, cwTokCode, h1]
      · simp [cwPostorder, cwCheckStep, cwCheckStepCode, cwCheckEmpty, cwTokCode, summaryOf]
  | .vertex l, ok, stk => by
    cases ok
    · simp [cwPostorder, cwCheckStep, cwCheckStepCode, cwCheckVertex, cwTokCode]
    · have h1 : decide (CwIrredundant (CwExpr.vertex l)) = true := decide_eq_true trivial
      refine ⟨?_, fun _ _ => ?_⟩
      · simp [cwPostorder, cwCheckStep, cwCheckStepCode, cwCheckVertex, cwTokCode, h1]
      · simp [cwPostorder, cwCheckStep, cwCheckStepCode, cwCheckVertex, cwTokCode, summaryOf]
  | .union e₁ e₂, ok, stk => by
    have ih₁ := cwCheckFold_spec e₁ ok stk
    cases hok : ok
    · simp [cwPostorder, List.append_assoc, List.foldl_append, cwCheckFold_false, cwCheckStep_false]
    · simp only [cwPostorder, List.append_assoc, List.foldl_append]
      simp only [hok, Bool.true_and] at ih₁
      by_cases hi₁ : CwIrredundant e₁
      · rw [ih₁.2 trivial hi₁]
        have ih₂ := cwCheckFold_spec e₂ true (summaryOf e₁ :: stk)
        by_cases hi₂ : CwIrredundant e₂
        · rw [ih₂.2 rfl hi₂]
          simp [cwCheckStep, cwCheckStepCode, cwCheckUnion, cwTokCode, summaryOf,
            cwIrredundant_union, hi₁, hi₂]
        · have hf : ((cwPostorder e₂).foldl cwCheckStep (true, summaryOf e₁ :: stk)).1 =
              false := by simpa [hi₂] using ih₂.1
          cases hres : (cwPostorder e₂).foldl cwCheckStep (true, summaryOf e₁ :: stk) with
          | mk b stk' =>
            simp only [hres] at hf; subst hf
            simp [cwCheckStep_false, cwIrredundant_union, hi₁, hi₂]
      · have hf : ((cwPostorder e₁).foldl cwCheckStep (true, stk)).1 = false := by
          simpa [hi₁] using ih₁.1
        cases hres : (cwPostorder e₁).foldl cwCheckStep (true, stk) with
        | mk b stk' =>
          simp only [hres] at hf; subst hf
          rw [cwCheckFold_false, List.foldl_cons, cwCheckStep_false]
          simp [cwIrredundant_union, hi₁]
  | .relabel src dst hne e, ok, stk => by
    have ih := cwCheckFold_spec e ok stk
    cases hok : ok
    · simp [cwPostorder, List.foldl_append, cwCheckFold_false, cwCheckStep_false]
    · simp only [cwPostorder, List.foldl_append]
      by_cases hirr : CwIrredundant e
      · simp only [hok] at ih
        rw [ih.2 trivial hirr]
        have hne_val : (src.val == dst.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hne)
        simp [cwCheckStep, cwCheckStepCode, cwCheckRelabel, cwTokCode, hne_val, summaryOf,
          cwIrredundant_relabel, hirr]
      · have hf : ((cwPostorder e).foldl cwCheckStep (true, stk)).1 = false := by
          simpa [hok, hirr] using ih.1
        cases hres : (cwPostorder e).foldl cwCheckStep (true, stk) with
        | mk b stk' =>
          simp only [hres] at hf; subst hf; simp [cwCheckStep_false, cwIrredundant_relabel, hirr]
  | .join src dst hne e, ok, stk => by
    have ih := cwCheckFold_spec e ok stk
    cases hok : ok
    · simp [cwPostorder, List.foldl_append, cwCheckFold_false, cwCheckStep_false]
    · simp only [cwPostorder, List.foldl_append]
      by_cases hirr : CwIrredundant e
      · simp only [hok] at ih
        rw [ih.2 trivial hirr]
        have hne_val : (src.val == dst.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hne)
        have hirred_iff :
            ((List.range (summaryOf e).1.length).all fun u =>
              (List.range (summaryOf e).1.length).all fun v =>
                !((summaryOf e).1.getD u 0 == src.val &&
                  (summaryOf e).1.getD v 0 == dst.val) ||
                !((summaryOf e).2.2.getD u []).getD v false) = true ↔
              (∀ u v : e.Vertex, e.label u = src → e.label v = dst → ¬ e.graph.Adj u v) := by
          have hlen := (summaryOf_lengths e).1
          obtain ⟨hl, ha, _⟩ := summaryOf_spec e
          simp only [hlen, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
            Bool.and_eq_false_iff]
          constructor
          · intro h u v hu hv
            have hi := h (cwVertexIdx e u) (cwVertexIdx_lt e u)
              (cwVertexIdx e v) (cwVertexIdx_lt e v)
            rw [hl u, hl v, ha u v, hu, hv] at hi
            rcases hi with (h1 | h2) | h3
            · simp at h1
            · simp at h2
            · simp only [decide_eq_false_iff_not] at h3; exact h3
          · intro h u hu v hv
            obtain ⟨u', rfl⟩ := cwVertexIdx_surjective e u hu
            obtain ⟨v', rfl⟩ := cwVertexIdx_surjective e v hv
            rw [hl u', hl v', ha u' v']
            by_cases hus : (e.label u').val = src.val
            · by_cases hvd : (e.label v').val = dst.val
              · right; simp [h u' v' (Fin.ext hus) (Fin.ext hvd)]
              · left; right; exact beq_false_of_ne hvd
            · left; left; exact beq_false_of_ne hus
        have hstep_j : cwCheckStep (true, summaryOf e :: stk) (.join src dst) =
            cwCheckJoin src.val dst.val (summaryOf e :: stk) := by
          simp [cwCheckStep, cwCheckStepCode, cwTokCode]
        simp only [List.foldl_cons, List.foldl_nil, hstep_j]
        unfold cwCheckJoin
        simp only [hne_val, Bool.false_or, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.headD_cons, List.tail_cons]
        by_cases hirr_j : ∀ u v : e.Vertex, e.label u = src → e.label v = dst → ¬ e.graph.Adj u v
        · have hirred_t := hirred_iff.mpr hirr_j
          simp only [hirred_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
            cwIrredundant_join_iff, hirr, true_and]
          refine ⟨(decide_eq_true hirr_j).symm, fun _ _ => ?_⟩
          simp [summaryOf]
        · have hirred_f : ((List.range (summaryOf e).1.length).all fun u =>
              (List.range (summaryOf e).1.length).all fun v =>
                !((summaryOf e).1.getD u 0 == src.val &&
                  (summaryOf e).1.getD v 0 == dst.val) ||
                !((summaryOf e).2.2.getD u []).getD v false) = false :=
            Bool.eq_false_iff.mpr fun h => hirr_j (hirred_iff.mp h)
          simp only [hirred_f, Bool.not_false, ↓reduceIte, Bool.true_and, cwIrredundant_join_iff,
            hirr_j, and_false, decide_false, true_and, false_implies, implies_true]
      · have hf : ((cwPostorder e).foldl cwCheckStep (true, stk)).1 = false := by
          simpa [hok, hirr] using ih.1
        cases hres : (cwPostorder e).foldl cwCheckStep (true, stk) with
        | mk b stk' =>
          simp only [hres] at hf; subst hf; simp [cwCheckStep_false, cwIrredundant_join_iff, hirr]

/-- Executable verifier checking `CwIrredundant x.expr ∧ x.ValidThresholds`. -/
@[expose] def checkCwIrredAndThresholds {c : ℕ} (x : CwHarmlessSetInstance c) : Bool :=
  let res := (cwPostorder x.expr).foldl cwCheckStep (true, [])
  if res.1 && (res.2.length == 1) then
    let s := res.2.headD ([], [], [])
    let n := s.2.1.length
    (x.thresholds.length == n) &&
      (List.range n).all fun i =>
        let tCap := min (n + 1) (x.thresholds.getD i 0)
        decide (1 ≤ tCap) && decide (tCap ≤ s.2.1.getD i 0)
  else false

theorem checkCwIrredAndThresholds_eq_true_iff {c : ℕ} (x : CwHarmlessSetInstance c) :
    checkCwIrredAndThresholds x = true ↔ CwIrredundant x.expr ∧ x.ValidThresholds := by
  unfold checkCwIrredAndThresholds
  have hfold := cwCheckFold_spec x.expr true []
  simp only [Bool.true_and] at hfold
  by_cases hirr : CwIrredundant x.expr
  · rw [hfold.2 trivial hirr]
    simp only [List.length_cons, List.length_nil, Nat.zero_add, beq_self_eq_true, Bool.and_self,
      ↓reduceIte, List.headD_cons]
    have hlen := (summaryOf_lengths x.expr).2.1
    have hd := (summaryOf_spec x.expr).2.2 hirr
    simp only [hlen]
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨hlen_eq, hvalid⟩
      refine ⟨hirr, hlen_eq, fun v => ?_⟩
      have hv := hvalid (cwVertexIdx x.expr v) (cwVertexIdx_lt x.expr v)
      rw [hd v] at hv
      have hdeg_le : x.expr.graph.degree v < cwVertexCount x.expr + 1 := by
        have hlt := SimpleGraph.degree_lt_card_verts (G := x.expr.graph) (v := v)
        rw [card_cwExprVertex_eq_cwVertexCount] at hlt
        omega
      change 1 ≤ min (cwVertexCount x.expr + 1) (x.thresholdOf v) ∧
        min (cwVertexCount x.expr + 1) (x.thresholdOf v) ≤ x.expr.graph.degree v at hv
      omega
    · rintro ⟨_, hlen_eq, hvalid⟩
      refine ⟨hlen_eq, fun i hi => ?_⟩
      obtain ⟨v, rfl⟩ := cwVertexIdx_surjective x.expr i hi
      rw [hd v]
      have hv := hvalid v
      change 1 ≤ x.thresholdOf v ∧ x.thresholdOf v ≤ x.expr.graph.degree v at hv
      have hdeg_le : x.expr.graph.degree v < cwVertexCount x.expr + 1 := by
        have hlt := SimpleGraph.degree_lt_card_verts (G := x.expr.graph) (v := v)
        rw [card_cwExprVertex_eq_cwVertexCount] at hlt
        omega
      change 1 ≤ min (cwVertexCount x.expr + 1) (x.thresholdOf v) ∧
        min (cwVertexCount x.expr + 1) (x.thresholdOf v) ≤ x.expr.graph.degree v
      omega
  · have hf : ((cwPostorder x.expr).foldl cwCheckStep (true, [])).1 = false := by
      simpa [hirr] using hfold.1
    simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h; simp at h
    · rintro ⟨h, _⟩; exact hirr h
private theorem computableInPolyTime_cwCheckUnion :
    ComputableInPolyTime cwCheckUnion (encList encCwSummary) encCwCheckState := by
  unfold cwCheckUnion
  have hstk : ComputableInPolyTime (id : List CwSummary → List CwSummary)
      (encList encCwSummary) (encList encCwSummary) := ComputableInPolyTime.id'
  have hempty : ComputableInPolyTime (fun stk : List CwSummary => stk.isEmpty || stk.tail.isEmpty)
      (encList encCwSummary) encBool := by fun_prop
  have hs2 : ComputableInPolyTime (fun stk : List CwSummary => stk.headD ([], [], []))
      (encList encCwSummary) encCwSummary := by fun_prop
  have hs1 : ComputableInPolyTime (fun stk : List CwSummary => stk.tail.headD ([], [], []))
      (encList encCwSummary) encCwSummary := by fun_prop
  have hrest : ComputableInPolyTime (fun stk : List CwSummary => stk.tail.tail)
      (encList encCwSummary) (encList encCwSummary) := by fun_prop
  have hn1 : ComputableInPolyTime
      (fun stk : List CwSummary => (stk.tail.headD ([], [], [])).1.length)
      (encList encCwSummary) encUnary := by fun_prop
  have hn2 : ComputableInPolyTime (fun stk : List CwSummary => (stk.headD ([], [], [])).1.length)
      (encList encCwSummary) encUnary := by fun_prop
  have hlabs := (ComputableInPolyTime.listAppend encUnary).comp
    (((ComputableInPolyTime.fst _ _).comp hs1).prod ((ComputableInPolyTime.fst _ _).comp hs2))
  have hdegs := (ComputableInPolyTime.listAppend encUnary).comp
    (((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hs1)).prod
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hs2)))
  have hadj1 : ComputableInPolyTime
      (fun stk : List CwSummary => (stk.tail.headD ([], [], [])).2.2.map fun row =>
        row ++ List.replicate (stk.headD ([], [], [])).1.length false)
      (encList encCwSummary) (encList (encList encBool)) := by
    refine ComputableInPolyTime.mapWithInput (encA := encList encBool)
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hs1)) ?_
    have hrow := ComputableInPolyTime.snd (encList encCwSummary) (encList encBool)
    have hrep := ComputableInPolyTime.replicate
      (hn2.comp (ComputableInPolyTime.fst (encList encCwSummary) (encList encBool)))
      (ComputableInPolyTime.const (encOut := encBool) false)
    exact (ComputableInPolyTime.listAppend encBool).comp (hrow.prod hrep)
  have hadj2 : ComputableInPolyTime
      (fun stk : List CwSummary => (stk.headD ([], [], [])).2.2.map fun row =>
        List.replicate (stk.tail.headD ([], [], [])).1.length false ++ row)
      (encList encCwSummary) (encList (encList encBool)) := by
    refine ComputableInPolyTime.mapWithInput (encA := encList encBool)
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hs2)) ?_
    have hrow := ComputableInPolyTime.snd (encList encCwSummary) (encList encBool)
    have hrep := ComputableInPolyTime.replicate
      (hn1.comp (ComputableInPolyTime.fst (encList encCwSummary) (encList encBool)))
      (ComputableInPolyTime.const (encOut := encBool) false)
    exact (ComputableInPolyTime.listAppend encBool).comp (hrep.prod hrow)
  have hadj := (ComputableInPolyTime.listAppend (encList encBool)).comp (hadj1.prod hadj2)
  have hsum := (hlabs.prod (hdegs.prod hadj)).of_enc_eq (encD := encCwSummary) fun _ => rfl
  have hok := ((ComputableInPolyTime.const true).prod
    ((ComputableInPolyTime.cons encCwSummary).comp (hsum.prod hrest))).of_enc_eq
      (encD := encCwCheckState) fun _ => rfl
  have hfail : ComputableInPolyTime (fun stk : List CwSummary => (false, stk))
      (encList encCwSummary) encCwCheckState :=
    ((ComputableInPolyTime.const false).prod hstk).of_enc_eq fun _ => rfl
  exact hempty.ite' hfail hok
private theorem computableInPolyTime_cwCheckRelabel :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List CwSummary => cwCheckRelabel p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encCwSummary)) encCwCheckState := by
  unfold cwCheckRelabel
  let encIn := encPair (encPair encUnary encUnary) (encList encCwSummary)
  have hsrc : ComputableInPolyTime (fun p : (ℕ × ℕ) × List CwSummary => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hdst : ComputableInPolyTime (fun p : (ℕ × ℕ) × List CwSummary => p.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hstk : ComputableInPolyTime (fun p : (ℕ × ℕ) × List CwSummary => p.2)
      encIn (encList encCwSummary) := ComputableInPolyTime.snd _ _
  have hbad : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List CwSummary => (p.1.1 == p.1.2) || p.2.isEmpty) encIn encBool := by
    fun_prop
  have hs := (ComputableInPolyTime.headD (encA := encCwSummary) ([], [], [])).comp hstk
  have hlabs' : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List CwSummary =>
        (p.2.headD ([], [], [])).1.map fun a => if a == p.1.1 then p.1.2 else a)
      encIn (encList encUnary) := by
    refine ComputableInPolyTime.mapWithInput ((ComputableInPolyTime.fst _ _).comp hs) ?_
    have hq1 := ComputableInPolyTime.fst encIn encUnary
    have ha := ComputableInPolyTime.snd encIn encUnary
    exact (ComputableInPolyTime.unary_beq ha (hsrc.comp hq1)).ite' (hdst.comp hq1) ha
  have hsnd := (ComputableInPolyTime.snd _ _).comp hs
  have hsum := (hlabs'.prod hsnd).of_enc_eq (encD := encCwSummary) fun _ => rfl
  have htail := (ComputableInPolyTime.listTail encCwSummary).comp hstk
  have hres := ((ComputableInPolyTime.const true).prod
    ((ComputableInPolyTime.cons encCwSummary).comp (hsum.prod htail))).of_enc_eq
      (encD := encCwCheckState) fun _ => rfl
  have hfail : ComputableInPolyTime (fun p : (ℕ × ℕ) × List CwSummary => (false, p.2))
      encIn encCwCheckState :=
    ((ComputableInPolyTime.const false).prod hstk).of_enc_eq fun _ => rfl
  exact hbad.ite' hfail hres
private theorem computableInPolyTime_cwCheckJoin :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List CwSummary => cwCheckJoin p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encCwSummary)) encCwCheckState := by
  unfold cwCheckJoin
  let encIn := encPair (encPair encUnary encUnary) (encList encCwSummary)
  have hsrc : ComputableInPolyTime (fun p : (ℕ × ℕ) × List CwSummary => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hdst : ComputableInPolyTime (fun p : (ℕ × ℕ) × List CwSummary => p.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hstk : ComputableInPolyTime (fun p : (ℕ × ℕ) × List CwSummary => p.2)
      encIn (encList encCwSummary) := ComputableInPolyTime.snd _ _
  have hbad : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List CwSummary => (p.1.1 == p.1.2) || p.2.isEmpty) encIn encBool := by
    fun_prop
  have hs := (ComputableInPolyTime.headD (encA := encCwSummary) ([], [], [])).comp hstk
  have hlabL : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List CwSummary => (p.2.headD ([], [], [])).1) encIn (encList encUnary) :=
    (ComputableInPolyTime.fst _ _).comp hs
  have hdegL : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List CwSummary => (p.2.headD ([], [], [])).2.1)
      encIn (encList encUnary) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hs)
  have hadjL : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List CwSummary => (p.2.headD ([], [], [])).2.2)
      encIn (encList (encList encBool)) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hs)
  have hn : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List CwSummary => (p.2.headD ([], [], [])).1.length) encIn encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp hlabL
  have hirred : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List CwSummary =>
        (List.range (p.2.headD ([], [], [])).1.length).all fun u =>
          (List.range (p.2.headD ([], [], [])).1.length).all fun v =>
            !((p.2.headD ([], [], [])).1.getD u 0 == p.1.1 &&
              (p.2.headD ([], [], [])).1.getD v 0 == p.1.2) ||
            !((p.2.headD ([], [], [])).2.2.getD u []).getD v false)
      encIn encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hn)
      (ComputableInPolyTime.allWithInput
        (ComputableInPolyTime.range.comp (hn.comp (ComputableInPolyTime.fst encIn encUnary))) ?_)
    have hp := (ComputableInPolyTime.fst encIn encUnary).comp
      (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary)
    have hu := (ComputableInPolyTime.snd encIn encUnary).comp
      (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary)
    have hv := ComputableInPolyTime.snd (encPair encIn encUnary) encUnary
    have hlu := ComputableInPolyTime.listGetDWithInput (hlabL.comp hp) hu 0
    have hlv := ComputableInPolyTime.listGetDWithInput (hlabL.comp hp) hv 0
    have hadjuv := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput (hadjL.comp hp) hu []) hv false
    have hb1 := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_beq hlu (hsrc.comp hp))
      (ComputableInPolyTime.unary_beq hlv (hdst.comp hp))
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hb1)
      (ComputableInPolyTime.bool_not.comp hadjuv)
  have hcntS : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List CwSummary =>
        (p.2.headD ([], [], [])).1.countP fun a => a == p.1.1) encIn encUnary := by
    refine ComputableInPolyTime.countPWithInput hlabL ?_
    exact ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd _ _)
      (hsrc.comp (ComputableInPolyTime.fst _ _))
  have hcntD : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List CwSummary =>
        (p.2.headD ([], [], [])).1.countP fun a => a == p.1.2) encIn encUnary := by
    refine ComputableInPolyTime.countPWithInput hlabL ?_
    exact ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd _ _)
      (hdst.comp (ComputableInPolyTime.fst _ _))
  have hdegs' : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List CwSummary =>
        (List.range (p.2.headD ([], [], [])).1.length).map fun u =>
          min ((p.2.headD ([], [], [])).2.1.getD u 0 +
            (if (p.2.headD ([], [], [])).1.getD u 0 == p.1.1 then
               (p.2.headD ([], [], [])).1.countP fun a => a == p.1.2
             else if (p.2.headD ([], [], [])).1.getD u 0 == p.1.2 then
               (p.2.headD ([], [], [])).1.countP fun a => a == p.1.1
             else 0))
            (p.2.headD ([], [], [])).1.length)
      encIn (encList encUnary) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn) ?_
    have hp := ComputableInPolyTime.fst encIn encUnary
    have hu := ComputableInPolyTime.snd encIn encUnary
    have hdu := ComputableInPolyTime.listGetDWithInput (hdegL.comp hp) hu 0
    have hlu := ComputableInPolyTime.listGetDWithInput (hlabL.comp hp) hu 0
    have hcs := hcntS.comp hp
    have hcd := hcntD.comp hp
    have hadd_branch := (ComputableInPolyTime.unary_beq hlu (hsrc.comp hp)).ite' hcd
      ((ComputableInPolyTime.unary_beq hlu (hdst.comp hp)).ite' hcs
        (ComputableInPolyTime.const 0))
    exact ComputableInPolyTime.unary_min.comp
      ((ComputableInPolyTime.unary_add' hdu hadd_branch).prod (hn.comp hp))
  have hadj' : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List CwSummary =>
        (List.range (p.2.headD ([], [], [])).1.length).map fun u =>
          (List.range (p.2.headD ([], [], [])).1.length).map fun v =>
            ((p.2.headD ([], [], [])).2.2.getD u []).getD v false ||
              ((p.2.headD ([], [], [])).1.getD u 0 == p.1.1 &&
                (p.2.headD ([], [], [])).1.getD v 0 == p.1.2) ||
              ((p.2.headD ([], [], [])).1.getD u 0 == p.1.2 &&
                (p.2.headD ([], [], [])).1.getD v 0 == p.1.1))
      encIn (encList (encList encBool)) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn)
      (ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp (hn.comp (ComputableInPolyTime.fst encIn encUnary))) ?_)
    have hp := (ComputableInPolyTime.fst encIn encUnary).comp
      (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary)
    have hu := (ComputableInPolyTime.snd encIn encUnary).comp
      (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary)
    have hv := ComputableInPolyTime.snd (encPair encIn encUnary) encUnary
    have hlu := ComputableInPolyTime.listGetDWithInput (hlabL.comp hp) hu 0
    have hlv := ComputableInPolyTime.listGetDWithInput (hlabL.comp hp) hv 0
    have hadjuv := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput (hadjL.comp hp) hu []) hv false
    have hsd := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_beq hlu (hsrc.comp hp))
      (ComputableInPolyTime.unary_beq hlv (hdst.comp hp))
    have hds := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_beq hlu (hdst.comp hp))
      (ComputableInPolyTime.unary_beq hlv (hsrc.comp hp))
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' hadjuv hsd) hds
  have hsum := (hlabL.prod (hdegs'.prod hadj')).of_enc_eq (encD := encCwSummary) fun _ => rfl
  have htail := (ComputableInPolyTime.listTail encCwSummary).comp hstk
  have hok := ((ComputableInPolyTime.const true).prod
    ((ComputableInPolyTime.cons encCwSummary).comp (hsum.prod htail))).of_enc_eq
      (encD := encCwCheckState) fun _ => rfl
  have hfail : ComputableInPolyTime (fun p : (ℕ × ℕ) × List CwSummary => (false, p.2))
      encIn encCwCheckState :=
    ((ComputableInPolyTime.const false).prod hstk).of_enc_eq fun _ => rfl
  exact hbad.ite' hfail ((ComputableInPolyTime.bool_not.comp hirred).ite' hfail hok)

private theorem computableInPolyTime_cwCheckStep (c : ℕ) :
    ComputableInPolyTime (fun p : CwCheckState × CwTok c => cwCheckStep p.1 p.2)
      (encPair encCwCheckState (encCwTok c)) encCwCheckState := by
  have hmap : ComputableInPolyTime
      (fun p : CwCheckState × CwTok c => (p.1, cwTokCode p.2))
      (encPair encCwCheckState (encCwTok c))
      (encPair encCwCheckState (encPair encUnary (encPair encUnary encUnary))) :=
    (ComputableInPolyTime.fst _ _).prod
      ((computableInPolyTime_cwTokCode c).comp (ComputableInPolyTime.snd _ _))
  have hcode : ComputableInPolyTime
      (fun p : CwCheckState × (ℕ × ℕ × ℕ) => cwCheckStepCode p.1 p.2)
      (encPair encCwCheckState (encPair encUnary (encPair encUnary encUnary)))
      encCwCheckState := by
    unfold cwCheckStepCode
    let encIn := encPair encCwCheckState (encPair encUnary (encPair encUnary encUnary))
    have hst : ComputableInPolyTime (fun p : CwCheckState × (ℕ × ℕ × ℕ) => p.1)
        encIn encCwCheckState := ComputableInPolyTime.fst _ _
    have hok : ComputableInPolyTime (fun p : CwCheckState × (ℕ × ℕ × ℕ) => p.1.1) encIn encBool :=
      (ComputableInPolyTime.fst _ _).comp hst
    have hstk : ComputableInPolyTime (fun p : CwCheckState × (ℕ × ℕ × ℕ) => p.1.2)
        encIn (encList encCwSummary) := (ComputableInPolyTime.snd _ _).comp hst
    have hk : ComputableInPolyTime (fun p : CwCheckState × (ℕ × ℕ × ℕ) => p.2.1) encIn encUnary :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have ha : ComputableInPolyTime (fun p : CwCheckState × (ℕ × ℕ × ℕ) => p.2.2.1) encIn encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have hb : ComputableInPolyTime (fun p : CwCheckState × (ℕ × ℕ × ℕ) => p.2.2.2) encIn encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have h0 : ComputableInPolyTime (fun p : CwCheckState × (ℕ × ℕ × ℕ) => cwCheckEmpty p.1.2)
        encIn encCwCheckState := by
      unfold cwCheckEmpty
      have hitem : ComputableInPolyTime (fun _ : CwCheckState × (ℕ × ℕ × ℕ) =>
          (([], [], []) : CwSummary)) encIn encCwSummary := ComputableInPolyTime.const ([], [], [])
      exact ((ComputableInPolyTime.const true).prod
        ((ComputableInPolyTime.cons encCwSummary).comp (hitem.prod hstk))).of_enc_eq
          fun _ => rfl
    have h1 : ComputableInPolyTime
        (fun p : CwCheckState × (ℕ × ℕ × ℕ) => cwCheckVertex p.2.2.1 p.1.2)
        encIn encCwCheckState := by
      unfold cwCheckVertex
      have hlab : ComputableInPolyTime (fun p : CwCheckState × (ℕ × ℕ × ℕ) => [p.2.2.1])
          encIn (encList encUnary) :=
        (ComputableInPolyTime.cons encUnary).comp (ha.prod (ComputableInPolyTime.const []))
      have hsum : ComputableInPolyTime (fun p : CwCheckState × (ℕ × ℕ × ℕ) =>
          (([p.2.2.1], [0], [[false]]) : CwSummary)) encIn encCwSummary :=
        (hlab.prod (ComputableInPolyTime.const ([0], [[false]]))).of_enc_eq fun _ => rfl
      exact ((ComputableInPolyTime.const true).prod
        ((ComputableInPolyTime.cons encCwSummary).comp (hsum.prod hstk))).of_enc_eq fun _ => rfl
    have h2 : ComputableInPolyTime (fun p : CwCheckState × (ℕ × ℕ × ℕ) => cwCheckUnion p.1.2)
        encIn encCwCheckState := computableInPolyTime_cwCheckUnion.comp hstk
    have h3 : ComputableInPolyTime
        (fun p : CwCheckState × (ℕ × ℕ × ℕ) => cwCheckJoin p.2.2.1 p.2.2.2 p.1.2)
        encIn encCwCheckState :=
      computableInPolyTime_cwCheckJoin.comp ((ha.prod hb).prod hstk)
    have h4 : ComputableInPolyTime
        (fun p : CwCheckState × (ℕ × ℕ × ℕ) => cwCheckRelabel p.2.2.1 p.2.2.2 p.1.2)
        encIn encCwCheckState :=
      computableInPolyTime_cwCheckRelabel.comp ((ha.prod hb).prod hstk)
    exact (ComputableInPolyTime.bool_not.comp hok).ite' hst
      ((ComputableInPolyTime.unary_beq hk (ComputableInPolyTime.const 0)).ite' h0
        ((ComputableInPolyTime.unary_beq hk (ComputableInPolyTime.const 1)).ite' h1
          ((ComputableInPolyTime.unary_beq hk (ComputableInPolyTime.const 2)).ite' h2
            ((ComputableInPolyTime.unary_beq hk (ComputableInPolyTime.const 3)).ite' h3 h4))))
  exact hcode.comp hmap

private def cwCheckInv (c : ℕ) (consumed : List (CwTok c)) (st : CwCheckState) : Prop :=
  st.2.length ≤ consumed.length ∧
  (st.2.map fun s => s.1.length).sum ≤ consumed.length ∧
  ∀ s ∈ st.2,
    s.2.1.length = s.1.length ∧
    s.2.2.length = s.1.length ∧
    (∀ row ∈ s.2.2, row.length = s.1.length) ∧
    (∀ a ∈ s.1, a ≤ c) ∧
    (∀ d ∈ s.2.1, d ≤ consumed.length)

private lemma cwCheckInv_mono {c : ℕ} {l₁ l₂ : List (CwTok c)} {st : CwCheckState}
    (hlen : l₁.length ≤ l₂.length) (h : cwCheckInv c l₁ st) : cwCheckInv c l₂ st := by
  refine ⟨h.1.trans hlen, h.2.1.trans hlen, fun s hs => ?_⟩
  have := h.2.2 s hs
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, fun d hd => (this.2.2.2.2 d hd).trans hlen⟩

private lemma cwCheckInv_preserve {c : ℕ} (consumed : List (CwTok c)) (st : CwCheckState)
    (tok : CwTok c) (h : cwCheckInv c consumed st) :
    cwCheckInv c (consumed ++ [tok]) (cwCheckStep st tok) := by
  have hlen : consumed.length ≤ (consumed ++ [tok]).length := by simp
  have hmono := cwCheckInv_mono hlen h
  rcases st with ⟨ok, stk⟩
  cases ok
  · simpa [cwCheckStep_false] using hmono
  · cases tok with
    | empty =>
      have hstep : cwCheckStep (true, stk) (.empty : CwTok c) = cwCheckEmpty stk := by
        simp [cwCheckStep, cwCheckStepCode, cwTokCode]
      rw [hstep]; unfold cwCheckEmpty
      have h1 := h.1; have h2 := h.2.1; dsimp only at h1 h2
      refine ⟨by simp; omega, by simp; omega, fun s hs' => ?_⟩
      rcases List.mem_cons.mp hs' with rfl | hs
      · simp
      · exact hmono.2.2 s hs
    | vertex l =>
      have hstep : cwCheckStep (true, stk) (.vertex l : CwTok c) = cwCheckVertex l.val stk := by
        simp [cwCheckStep, cwCheckStepCode, cwTokCode]
      rw [hstep]; unfold cwCheckVertex
      have h1 := h.1; have h2 := h.2.1; dsimp only at h1 h2
      refine ⟨by simp; omega, by simp; omega, fun s hs' => ?_⟩
      rcases List.mem_cons.mp hs' with rfl | hs
      · refine ⟨rfl, rfl, by simp, ?_, ?_⟩
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          subst ha; exact l.isLt.le
        · intro d hd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          omega
      · exact hmono.2.2 s hs
    | union =>
      have hstep : cwCheckStep (true, stk) (.union : CwTok c) = cwCheckUnion stk := by
        simp [cwCheckStep, cwCheckStepCode, cwTokCode]
      rw [hstep]; unfold cwCheckUnion
      split_ifs with hemp
      · exact hmono
      · have hne1 : stk ≠ [] := by intro h0; simp [h0] at hemp
        have hne2 : stk.tail ≠ [] := by intro h0; simp [h0] at hemp
        rcases stk with _ | ⟨s₂, rest⟩
        · exact (hne1 rfl).elim
        · rcases rest with _ | ⟨s₁, rest'⟩
          · simp at hne2
          · have hs2 := h.2.2 s₂ (List.mem_cons_self ..)
            have hs1 := h.2.2 s₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            simp only [List.headD_cons, List.tail_cons] at h ⊢
            have h1 := h.1; have h2 := h.2.1
            simp only [List.length_cons, List.map_cons, List.sum_cons] at h1 h2
            refine ⟨by simp; omega, by simp [List.length_append]; omega, fun s hs' => ?_⟩
            rcases List.mem_cons.mp hs' with rfl | hsr
            · refine ⟨by simp [hs1.1, hs2.1], by simp [hs1.2.1, hs2.2.1], fun row hr => ?_,
                fun a ha => ?_, fun d hd => ?_⟩
              · simp only [List.mem_append, List.mem_map] at hr
                rcases hr with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
                · simp [hs1.2.2.1 r hr]
                · simp [hs2.2.2.1 r hr]
              · rcases List.mem_append.mp ha with ha1 | ha2
                · exact hs1.2.2.2.1 a ha1
                · exact hs2.2.2.2.1 a ha2
              · rcases List.mem_append.mp hd with hd1 | hd2
                · exact (hs1.2.2.2.2 d hd1).trans (by simp)
                · exact (hs2.2.2.2.2 d hd2).trans (by simp)
            · exact hmono.2.2 s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hsr))
    | relabel src dst =>
      have hstep : cwCheckStep (true, stk) (.relabel src dst : CwTok c) =
          cwCheckRelabel src.val dst.val stk := by
        simp [cwCheckStep, cwCheckStepCode, cwTokCode]
      rw [hstep]; unfold cwCheckRelabel
      split_ifs with hemp
      · exact hmono
      · rcases stk with _ | ⟨s, rest⟩
        · simp at hemp
        · have hs := h.2.2 s (List.mem_cons_self ..)
          simp only [List.headD_cons, List.tail_cons] at h ⊢
          have h1 := h.1; have h2 := h.2.1
          simp only [List.length_cons, List.map_cons, List.sum_cons] at h1 h2
          refine ⟨by simp; omega, by simp; omega, fun s' hs' => ?_⟩
          rcases List.mem_cons.mp hs' with rfl | hsr
          · refine ⟨by simp [hs.1], by simp [hs.2.1], fun row hr => by simp [hs.2.2.1 row hr],
              fun a ha => ?_, fun d hd => ?_⟩
            · simp only [List.mem_map] at ha
              obtain ⟨a₀, ha₀, rfl⟩ := ha
              split_ifs
              · exact dst.isLt.le
              · exact hs.2.2.2.1 a₀ ha₀
            · exact (hs.2.2.2.2 d hd).trans (by simp)
          · exact hmono.2.2 s' (List.mem_cons_of_mem _ hsr)
    | join src dst =>
      have hstep : cwCheckStep (true, stk) (.join src dst : CwTok c) =
          cwCheckJoin src.val dst.val stk := by
        simp [cwCheckStep, cwCheckStepCode, cwTokCode]
      rw [hstep]; dsimp only [cwCheckJoin]
      split_ifs with hbad hirr
      · exact hmono
      · exact hmono
      · rcases stk with _ | ⟨s, rest⟩
        · simp at hbad
        · have hs := h.2.2 s (List.mem_cons_self ..)
          simp only [List.headD_cons, List.tail_cons]
          have h1 := h.1; have h2 := h.2.1
          simp only [List.length_cons, List.map_cons, List.sum_cons] at h1 h2
          refine ⟨by simp; omega, by simp; omega, fun s' hs' => ?_⟩
          rcases List.mem_cons.mp hs' with rfl | hsr
          · refine ⟨by simp, by simp, fun row hr => ?_, hs.2.2.2.1, fun d hd => ?_⟩
            · simp only [List.mem_map, List.mem_range] at hr
              obtain ⟨_, _, rfl⟩ := hr
              simp
            · simp only [List.mem_map, List.mem_range] at hd
              obtain ⟨_, _, rfl⟩ := hd
              have : s.1.length ≤ (consumed ++ [CwTok.join src dst]).length := by
                simp; omega
              exact (Nat.min_le_right _ _).trans this
          · exact hmono.2.2 s' (List.mem_cons_of_mem _ hsr)

private lemma cwCheckInv_size_bound {c : ℕ} {x : CwHarmlessSetInstance c}
    {consumed : List (CwTok c)} {st : CwCheckState}
    (hpref : consumed <+: cwPostorder x.expr) (hinv : cwCheckInv c consumed st) :
    (encCwCheckState st).length ≤
      4 + 2 * (((encCwHarmlessSet c x).length + 1) * (4 * c + 12) +
        ((encCwHarmlessSet c x).length + 1) * (4 * (encCwHarmlessSet c x).length + 4) +
        ((encCwHarmlessSet c x).length + 1) ^ 2 * 8 +
        ((encCwHarmlessSet c x).length + 1) * 4) := by
  let L := (encCwHarmlessSet c x).length
  have hcon_le : consumed.length ≤ L := hpref.length_le.trans (cwPostorder_len_le_enc c x)
  have hsum_le : (st.2.map fun s => s.1.length).sum ≤ L := hinv.2.1.trans hcon_le
  have hlen_le : st.2.length ≤ L := hinv.1.trans hcon_le
  have hsum_sq : (st.2.map fun s => s.1.length * s.1.length).sum ≤ L ^ 2 := by
    have hgen : ∀ l : List ℕ, (l.map fun k => k * k).sum ≤ l.sum * l.sum := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        calc a * a + (t.map fun k => k * k).sum ≤ a * a + t.sum * t.sum := Nat.add_le_add_left ih _
          _ ≤ (a + t.sum) * (a + t.sum) := by ring_nf; omega
    have hmap : (st.2.map fun s => s.1.length * s.1.length) =
        (st.2.map fun s => s.1.length).map fun k => k * k := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    exact (hgen _).trans (by rw [pow_two]; exact Nat.mul_le_mul hsum_le hsum_le)
  have hs_le : ∀ s ∈ st.2, (encCwSummary s).length ≤
      s.1.length * (4 * c + 4) + s.1.length * (4 * L + 4) +
        s.1.length * s.1.length * 8 + s.1.length * 2 + 4 := by
    intro s hs
    obtain ⟨hd1, hd2, hrow, hlab, hdeg⟩ := hinv.2.2 s hs
    have h1 := length_encList_le_mul encUnary s.1 c (fun a ha => by
      simp only [encUnary_apply, List.length_replicate]; exact hlab a ha)
    have h2 := length_encList_le_mul encUnary s.2.1 L (fun d hd => by
      simp only [encUnary_apply, List.length_replicate]; exact (hdeg d hd).trans hcon_le)
    rw [hd1] at h2
    have h3 : (encList (encList encBool) s.2.2).length ≤ s.1.length * (8 * s.1.length + 2) := by
      have hrow_le : ∀ row ∈ s.2.2, (encList encBool row).length ≤ 4 * s.1.length := by
        intro row hr
        have h' := length_encList_le_mul encBool row 1 (fun _ _ => Nat.le_refl 1)
        rw [hrow row hr] at h'
        omega
      have h3' := length_encList_le_mul (encList encBool) s.2.2 (4 * s.1.length) hrow_le
      rw [hd2] at h3'
      calc (encList (encList encBool) s.2.2).length
          ≤ s.1.length * (2 * (4 * s.1.length) + 2) := h3'
        _ = s.1.length * (8 * s.1.length + 2) := by ring
    change (encPair (encList encUnary) (encPair (encList encUnary) (encList (encList encBool)))
      s).length ≤ _
    rw [length_encPair, length_encPair]
    nlinarith
  have hlist_sum : ∀ (l : List CwSummary) (f : CwSummary → ℕ),
      (∀ s ∈ l, (encCwSummary s).length ≤ f s) →
      (encList encCwSummary l).length ≤ 2 * (l.map f).sum + 2 * l.length := by
    intro l f hf
    induction l with
    | nil => simp
    | cons a t ih =>
      have ha := hf a (List.mem_cons_self ..)
      have ht := ih fun s hs => hf s (List.mem_cons_of_mem _ hs)
      simp only [encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons,
        List.length_cons]
      omega
  have htot := hlist_sum st.2
    (fun s => s.1.length * (4 * c + 4) + s.1.length * (4 * L + 4) +
      s.1.length * s.1.length * 8 + s.1.length * 2 + 4) hs_le
  have hmap_sum :
      (st.2.map fun s => s.1.length * (4 * c + 4) + s.1.length * (4 * L + 4) +
        s.1.length * s.1.length * 8 + s.1.length * 2 + 4).sum ≤
      L * (4 * c + 4) + L * (4 * L + 4) + L ^ 2 * 8 + L * 2 + 4 * L := by
    have hsplit : ∀ l : List CwSummary,
        (l.map fun s => s.1.length * (4 * c + 4) + s.1.length * (4 * L + 4) +
          s.1.length * s.1.length * 8 + s.1.length * 2 + 4).sum =
        (l.map fun s => s.1.length).sum * (4 * c + 4) +
          (l.map fun s => s.1.length).sum * (4 * L + 4) +
          (l.map fun s => s.1.length * s.1.length).sum * 8 +
          (l.map fun s => s.1.length).sum * 2 + 4 * l.length := by
      intro l; induction l with | nil => simp | cons a t ih => simp [ih]; ring
    rw [hsplit st.2]
    nlinarith [hsum_le, hsum_sq, hlen_le]
  change (encPair encBool (encList encCwSummary) st).length ≤ _
  rw [length_encPair]
  have hb : (encBool st.1).length = 1 := by cases st.1 <;> rfl
  nlinarith [htot, hmap_sum, hlen_le, hb]

theorem computableInPolyTime_checkCwIrredAndThresholds (c : ℕ) :
    ComputableInPolyTime (@checkCwIrredAndThresholds c) (encCwHarmlessSet c) encBool := by
  have hS : PolyBounded (fun x : CwHarmlessSetInstance c => (encCwHarmlessSet c x).length)
      (fun x => (encCwHarmlessSet c x).length) := PolyBounded.self
  have hL1 := hS.add (.const 1)
  have ht1 := hL1.mul (.const (4 * c + 12))
  have ht2 := hL1.mul (((PolyBounded.const 4).mul hS).add (.const 4))
  have ht3 := (hL1.pow 2).mul (.const 8)
  have ht4 := hL1.mul (.const 4)
  have hsize :=
    (PolyBounded.const 4).add ((PolyBounded.const 2).mul (((ht1.add ht2).add ht3).add ht4))
  have hfold_spec := ComputableInPolyTime.foldl_spec
    (cwTok_polyTime_postorder c) (ComputableInPolyTime.const (true, []))
    (computableInPolyTime_cwCheckStep c)
    (fun x consumed st => cwCheckInv c consumed st)
    (fun x => by simp [cwCheckInv])
    (fun x consumed st tok _ hinv => cwCheckInv_preserve consumed st tok hinv)
    hsize
    (fun x consumed st hpref hinv => cwCheckInv_size_bound hpref hinv)
  have hres := hfold_spec.1
  unfold checkCwIrredAndThresholds
  have hcond : ComputableInPolyTime
      (fun x : CwHarmlessSetInstance c =>
        ((cwPostorder x.expr).foldl cwCheckStep (true, [])).1 &&
          (((cwPostorder x.expr).foldl cwCheckStep (true, [])).2.length == 1))
      (encCwHarmlessSet c) encBool := by fun_prop
  have hs : ComputableInPolyTime
      (fun x : CwHarmlessSetInstance c =>
        ((cwPostorder x.expr).foldl cwCheckStep (true, [])).2.headD ([], [], []))
      (encCwHarmlessSet c) encCwSummary := by fun_prop
  have hdegs : ComputableInPolyTime
      (fun x : CwHarmlessSetInstance c =>
        (((cwPostorder x.expr).foldl cwCheckStep (true, [])).2.headD ([], [], [])).2.1)
      (encCwHarmlessSet c) (encList encUnary) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hs)
  have hn : ComputableInPolyTime
      (fun x : CwHarmlessSetInstance c =>
        (((cwPostorder x.expr).foldl cwCheckStep (true, [])).2.headD ([], [], [])).2.1.length)
      (encCwHarmlessSet c) encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp hdegs
  have hlen_t : ComputableInPolyTime
      (fun x : CwHarmlessSetInstance c => x.thresholds.length)
      (encCwHarmlessSet c) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp (cwTok_polyTime_thresholds c)
  have hall : ComputableInPolyTime
      (fun x : CwHarmlessSetInstance c =>
        (List.range (((cwPostorder x.expr).foldl cwCheckStep (true, [])).2.headD
          ([], [], [])).2.1.length).all fun i =>
          let tCap := min ((((cwPostorder x.expr).foldl cwCheckStep (true, [])).2.headD
            ([], [], [])).2.1.length + 1) (x.thresholds.getD i 0)
          decide (1 ≤ tCap) &&
            decide (tCap ≤ (((cwPostorder x.expr).foldl cwCheckStep (true, [])).2.headD
              ([], [], [])).2.1.getD i 0))
      (encCwHarmlessSet c) encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hn) ?_
    have hx := ComputableInPolyTime.fst (encCwHarmlessSet c) encUnary
    have hi := ComputableInPolyTime.snd (encCwHarmlessSet c) encUnary
    have hti := ComputableInPolyTime.listGetDWithInput ((cwTok_polyTime_thresholds c).comp hx) hi 0
    have hdi := ComputableInPolyTime.listGetDWithInput (hdegs.comp hx) hi 0
    have hn1 := ComputableInPolyTime.unary_add' (hn.comp hx) (ComputableInPolyTime.const 1)
    have htCap := ComputableInPolyTime.binary_min_unary' hn1 hti
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1) htCap)
      (ComputableInPolyTime.unary_le' htCap hdi)
  exact hcond.ite'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_beq hlen_t hn) hall)
    (ComputableInPolyTime.const false)

end IrredAndThresholdsCheck

end Papers.arxiv_2111_06267
