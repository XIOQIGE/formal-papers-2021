module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sravanthi Chede, Anil Shukla, "Extending
   Merge Resolution to a Family of Proof Systems", arXiv:2112.11044,
   https://arxiv.org/abs/2112.11044. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11044.EFregeRelabel
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.3 Equivalence Theorem (`eFrege+∀red` vs. `MRes-T`/`MRes-R`)

This module completes the proof-complexity equivalence of Section 5.3 of `arXiv:2112.11044`
(`samplepaper.tex:804-913`):

1. **Converse implication (`efregeAllRed_polySimulates_mresT_of_efrege_polyBounded`)**: if
   propositional `eFrege` is polynomially bounded, then every `#`-union consistency formula
   `d^u_a → d^u_b → (v^u_a ↔ v^u_b)` admits a polynomial-size propositional `eFrege` certificate
   via a Tseitin gate-CNF encoding (`gateCNF`), yielding a polynomial-size `eFrege+∀red`
   simulation of `MRes-T` through `theorem_simulation_certified`.
2. **Exact unconditional equivalences**:
   - `efregeAllRed_polySimulates_mresT_iff_efrege_polyBounded`:
     `EFregeAllRedPolySimulatesMResT ↔ PropositionalEFregePolyBounded`.
   - `efregeAllRed_polySimulates_mresR_iff_efrege_polyBounded`:
     `EFregeAllRedPolySimulatesMResR ↔ PropositionalEFregePolyBounded`.

## Main results

- `Papers.arxiv_2112_11044.efregeAllRed_polySimulates_mresT_of_efrege_polyBounded`
- `Papers.arxiv_2112_11044.efregeAllRed_polySimulates_mresT_iff_efrege_polyBounded`
- `Papers.arxiv_2112_11044.efregeAllRed_polySimulates_mresR_iff_efrege_polyBounded`
-/

public section

namespace Papers.arxiv_2112_11044

open Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula

universe u v

/-! ### Part 1: Gate-CNF Encoding and Converse Direction -/

section ConverseDirection

private theorem subst_bot {W W' : Type*} (f : W → Formula W') :
    (⊥ : Formula W).subst f = ⊥ := rfl

/-- Universal Frege size bound `K` for deriving each of the 9 gate-CNF clause schemas directly
from its corresponding two-bit biconditional extension axiom. -/
private abbrev GateClauseBounds (K : ℕ) : Prop :=
  (∀ {W : Type} {Γ : List (Formula W)} (z : Formula W),
    propIff z ⊥ ∈ Γ → DerivableInSize Γ (.imp z ⊥) K) ∧
  (∀ {W : Type} {Γ : List (Formula W)} (z : Formula W),
    propIff z ⊤ ∈ Γ → DerivableInSize Γ (.imp (Proposition.neg z) ⊥) K) ∧
  (∀ {W : Type} {Γ : List (Formula W)} (z a b : Formula W),
    propIff z (.or a b) ∈ Γ →
    DerivableInSize Γ (imps [z, Proposition.neg a, Proposition.neg b] ⊥) K ∧
    DerivableInSize Γ (imps [Proposition.neg z, a] ⊥) K ∧
    DerivableInSize Γ (imps [Proposition.neg z, b] ⊥) K) ∧
  (∀ {W : Type} {Γ : List (Formula W)} (z s a b : Formula W),
    propIff z (.or (.and s b) (.and (Proposition.neg s) a)) ∈ Γ →
    DerivableInSize Γ (imps [z, s, Proposition.neg b] ⊥) K ∧
    DerivableInSize Γ (imps [z, Proposition.neg s, Proposition.neg a] ⊥) K ∧
    DerivableInSize Γ (imps [Proposition.neg z, s, b] ⊥) K ∧
    DerivableInSize Γ (imps [Proposition.neg z, Proposition.neg s, a] ⊥) K)

private theorem exists_gate_clause_bound : ∃ K : ℕ, GateClauseBounds K := by
  let a0 : Formula (Fin 4) := .atom 0
  let a1 : Formula (Fin 4) := .atom 1
  let a2 : Formula (Fin 4) := .atom 2
  let a3 : Formula (Fin 4) := .atom 3
  let vec4 : ∀ {W : Type}, Formula W → Formula W → Formula W → Formula W → Fin 4 → Formula W :=
    fun x0 x1 x2 x3 i ↦
      match i with
      | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
  have ht1 : ∃ n, DerivableInSize ([] : List (Formula (Fin 4)))
      (.imp (propIff a0 ⊥) (.imp a0 ⊥)) n :=
    frege_complete_tautology _ fun σ ↦ by cases h0 : σ 0 <;> simp [a0, h0]
  have ht2 : ∃ n, DerivableInSize ([] : List (Formula (Fin 4)))
      (.imp (propIff a0 ⊤) (.imp (Proposition.neg a0) ⊥)) n :=
    frege_complete_tautology _ fun σ ↦ by cases h0 : σ 0 <;> simp [a0, h0]
  have ht3 : ∃ n, DerivableInSize ([] : List (Formula (Fin 4)))
      (.imp (propIff a0 (.or a1 a2)) (imps [a0, Proposition.neg a1, Proposition.neg a2] ⊥)) n :=
    frege_complete_tautology _ fun σ ↦ by
      cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;>
        simp [a0, a1, a2, imps, h0, h1, h2]
  have ht4 : ∃ n, DerivableInSize ([] : List (Formula (Fin 4)))
      (.imp (propIff a0 (.or a1 a2)) (imps [Proposition.neg a0, a1] ⊥)) n :=
    frege_complete_tautology _ fun σ ↦ by
      cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;>
        simp [a0, a1, a2, imps, h0, h1, h2]
  have ht5 : ∃ n, DerivableInSize ([] : List (Formula (Fin 4)))
      (.imp (propIff a0 (.or a1 a2)) (imps [Proposition.neg a0, a2] ⊥)) n :=
    frege_complete_tautology _ fun σ ↦ by
      cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;>
        simp [a0, a1, a2, imps, h0, h1, h2]
  have ht6 : ∃ n, DerivableInSize ([] : List (Formula (Fin 4)))
      (.imp (propIff a0 (.or (.and a1 a3) (.and (Proposition.neg a1) a2)))
        (imps [a0, a1, Proposition.neg a3] ⊥)) n :=
    frege_complete_tautology _ fun σ ↦ by
      cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;> cases h3 : σ 3 <;>
        simp [a0, a1, a2, a3, imps, h0, h1, h2, h3]
  have ht7 : ∃ n, DerivableInSize ([] : List (Formula (Fin 4)))
      (.imp (propIff a0 (.or (.and a1 a3) (.and (Proposition.neg a1) a2)))
        (imps [a0, Proposition.neg a1, Proposition.neg a2] ⊥)) n :=
    frege_complete_tautology _ fun σ ↦ by
      cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;> cases h3 : σ 3 <;>
        simp [a0, a1, a2, a3, imps, h0, h1, h2, h3]
  have ht8 : ∃ n, DerivableInSize ([] : List (Formula (Fin 4)))
      (.imp (propIff a0 (.or (.and a1 a3) (.and (Proposition.neg a1) a2)))
        (imps [Proposition.neg a0, a1, a3] ⊥)) n :=
    frege_complete_tautology _ fun σ ↦ by
      cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;> cases h3 : σ 3 <;>
        simp [a0, a1, a2, a3, imps, h0, h1, h2, h3]
  have ht9 : ∃ n, DerivableInSize ([] : List (Formula (Fin 4)))
      (.imp (propIff a0 (.or (.and a1 a3) (.and (Proposition.neg a1) a2)))
        (imps [Proposition.neg a0, Proposition.neg a1, a2] ⊥)) n :=
    frege_complete_tautology _ fun σ ↦ by
      cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;> cases h3 : σ 3 <;>
        simp [a0, a1, a2, a3, imps, h0, h1, h2, h3]
  obtain ⟨n1, h1⟩ := ht1; obtain ⟨n2, h2⟩ := ht2; obtain ⟨n3, h3⟩ := ht3
  obtain ⟨n4, h4⟩ := ht4; obtain ⟨n5, h5⟩ := ht5; obtain ⟨n6, h6⟩ := ht6
  obtain ⟨n7, h7⟩ := ht7; obtain ⟨n8, h8⟩ := ht8; obtain ⟨n9, h9⟩ := ht9
  let K := n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + 2
  have inst4 : ∀ {W : Type} {Γ : List (Formula W)} {φ ψ : Formula (Fin 4)} {m : ℕ},
      DerivableInSize [] (.imp φ ψ) m → m + 2 ≤ K →
      ∀ (f : Fin 4 → Formula W), φ.subst f ∈ Γ → DerivableInSize Γ (ψ.subst f) K := by
    intro W Γ φ ψ m hd hle f hmem
    have hs := derivMonoHyp (derivSubst hd f) (List.nil_subset Γ)
    simp only [subst_imp] at hs
    exact (hs.mp (.hyp hmem)).mono (by omega)
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · intro W Γ z hz
    exact inst4 h1 (by omega) (vec4 z ⊥ ⊥ ⊥) hz
  · intro W Γ z hz
    exact inst4 h2 (by omega) (vec4 z ⊥ ⊥ ⊥) hz
  · intro W Γ z a b hmem
    exact ⟨inst4 h3 (by omega) (vec4 z a b ⊥) hmem,
      inst4 h4 (by omega) (vec4 z a b ⊥) hmem,
      inst4 h5 (by omega) (vec4 z a b ⊥) hmem⟩
  · intro W Γ z s a b hmem
    exact ⟨inst4 h6 (by omega) (vec4 z s a b) hmem,
      inst4 h7 (by omega) (vec4 z s a b) hmem,
      inst4 h8 (by omega) (vec4 z s a b) hmem,
      inst4 h9 (by omega) (vec4 z s a b) hmem⟩

/-- Embedding original variable `x : Fin n` into `Fin (n + M)`. -/
private def origFin (n M : ℕ) (x : Fin n) : Fin (n + M) := ⟨x.1, by omega⟩

/-- Embedding two-bit extension index `k < M` into `Fin (n + M)`. -/
private def extFin (n M k : ℕ) (hk : k < M) : Fin (n + M) := ⟨n + k, by omega⟩

/-- Decode `Fin (n + M)` back to `Formula (Fin n ⊕ ℕ)`, mapping unused original variables outside
`Φ.prefixVars` to `⊥` so that every original atom belongs to `Φ.prefixVars`. -/
private def decodeFin {n : ℕ} (Φ : PCNF (Fin n)) (M : ℕ) (i : Fin (n + M)) :
    Formula (Fin n ⊕ ℕ) :=
  if h : i.1 < n then
    if (⟨i.1, h⟩ : Fin n) ∈ Φ.prefixVars then .atom (.inl ⟨i.1, h⟩) else ⊥
  else
    .atom (.inr (i.1 - n))

private theorem decodeFin_orig {n : ℕ} (Φ : PCNF (Fin n)) (M : ℕ) {x : Fin n}
    (hx : x ∈ Φ.prefixVars) :
    decodeFin Φ M (origFin n M x) = .atom (.inl x) := by
  simp [decodeFin, origFin, x.2, hx]

private theorem decodeFin_ext {n : ℕ} (Φ : PCNF (Fin n)) (M k : ℕ) (hk : k < M) :
    decodeFin Φ M (extFin n M k hk) = .atom (.inr k) := by
  have hnot : ¬ n + k < n := by omega
  simp [decodeFin, extFin, hnot]

/-- CNF clauses encoding the two-bit `(d, v)` gate for a single `TNode` at `(ui, i)`. -/
private def nodeGateClauses (n r m : ℕ) (ui : Fin r) (i : Fin m) :
    TNode (Fin n) → List (Clause (Fin (n + 2 * r * m)))
  | .leaf none =>
    let di := extFin n (2 * r * m) (defVarIdx r ui.1 i.1) (defVarIdx_lt ui.2 i.2)
    let vi := extFin n (2 * r * m) (valVarIdx r ui.1 i.1) (valVarIdx_lt ui.2 i.2)
    [[(di, false)], [(vi, false)]]
  | .leaf (some false) =>
    let di := extFin n (2 * r * m) (defVarIdx r ui.1 i.1) (defVarIdx_lt ui.2 i.2)
    let vi := extFin n (2 * r * m) (valVarIdx r ui.1 i.1) (valVarIdx_lt ui.2 i.2)
    [[(di, true)], [(vi, false)]]
  | .leaf (some true) =>
    let di := extFin n (2 * r * m) (defVarIdx r ui.1 i.1) (defVarIdx_lt ui.2 i.2)
    let vi := extFin n (2 * r * m) (valVarIdx r ui.1 i.1) (valVarIdx_lt ui.2 i.2)
    [[(di, true)], [(vi, true)]]
  | .ite x a b =>
    if ha : a < m then
      if hb : b < m then
        let xi := origFin n (2 * r * m) x
        let di := extFin n (2 * r * m) (defVarIdx r ui.1 i.1) (defVarIdx_lt ui.2 i.2)
        let da := extFin n (2 * r * m) (defVarIdx r ui.1 a) (defVarIdx_lt ui.2 ha)
        let db := extFin n (2 * r * m) (defVarIdx r ui.1 b) (defVarIdx_lt ui.2 hb)
        let vi := extFin n (2 * r * m) (valVarIdx r ui.1 i.1) (valVarIdx_lt ui.2 i.2)
        let va := extFin n (2 * r * m) (valVarIdx r ui.1 a) (valVarIdx_lt ui.2 ha)
        let vb := extFin n (2 * r * m) (valVarIdx r ui.1 b) (valVarIdx_lt ui.2 hb)
        [[(di, false), (xi, false), (db, true)],
         [(di, false), (xi, true), (da, true)],
         [(di, true), (xi, false), (db, false)],
         [(di, true), (xi, true), (da, false)],
         [(vi, false), (xi, false), (vb, true)],
         [(vi, false), (xi, true), (va, true)],
         [(vi, true), (xi, false), (vb, false)],
         [(vi, true), (xi, true), (va, false)]]
      else []
    else []
  | .union a b =>
    if ha : a < m then
      if hb : b < m then
        let di := extFin n (2 * r * m) (defVarIdx r ui.1 i.1) (defVarIdx_lt ui.2 i.2)
        let da := extFin n (2 * r * m) (defVarIdx r ui.1 a) (defVarIdx_lt ui.2 ha)
        let db := extFin n (2 * r * m) (defVarIdx r ui.1 b) (defVarIdx_lt ui.2 hb)
        let vi := extFin n (2 * r * m) (valVarIdx r ui.1 i.1) (valVarIdx_lt ui.2 i.2)
        let va := extFin n (2 * r * m) (valVarIdx r ui.1 a) (valVarIdx_lt ui.2 ha)
        let vb := extFin n (2 * r * m) (valVarIdx r ui.1 b) (valVarIdx_lt ui.2 hb)
        [[(di, false), (da, true), (db, true)],
         [(di, true), (da, false)],
         [(di, true), (db, false)],
         [(vi, false), (da, false), (va, true)],
         [(vi, false), (da, true), (vb, true)],
         [(vi, true), (da, false), (va, false)],
         [(vi, true), (da, true), (vb, false)]]
      else []
    else []

/-- Full CNF encoding all two-bit extension axioms of `buildTwoBitExts Φ steps`. -/
private def gateCNF {n : ℕ} (Φ : PCNF (Fin n)) (steps : List (MResStep (Fin n))) :
    CNF (Fin (n + 2 * (univList Φ).length * steps.length)) :=
  let U := univList Φ
  (List.finRange steps.length).flatMap fun i ↦
    (List.finRange U.length).flatMap fun ui ↦
      nodeGateClauses n U.length steps.length ui i
        (stepToTNode Φ (U[ui.1]'ui.2) i.1 (steps[i.1]'i.2))

private theorem nodeGateClauses_size_le (n r m : ℕ) (ui : Fin r) (i : Fin m) (nd : TNode (Fin n)) :
    (nodeGateClauses n r m ui i nd).length ≤ 8 ∧
    ((nodeGateClauses n r m ui i nd).map List.length).sum ≤ 24 := by
  cases nd with
  | leaf c => rcases c with _ | (_ | _) <;> simp [nodeGateClauses]
  | ite x a b => simp only [nodeGateClauses]; split_ifs <;> simp
  | union a b => simp only [nodeGateClauses]; split_ifs <;> simp

private theorem cnfSize_gateCNF_le {n : ℕ} (Φ : PCNF (Fin n)) (steps : List (MResStep (Fin n))) :
    (gateCNF Φ steps).length ≤ 8 * (univList Φ).length * steps.length ∧
    cnfSize (gateCNF Φ steps) ≤ 32 * (univList Φ).length * steps.length + 1 := by
  let U := univList Φ
  have hInner : ∀ i : Fin steps.length,
      ((List.finRange U.length).flatMap fun ui ↦
        nodeGateClauses n U.length steps.length ui i
          (stepToTNode Φ (U[ui.1]'ui.2) i.1 (steps[i.1]'i.2))).length ≤ 8 * U.length ∧
      ((((List.finRange U.length).flatMap fun ui ↦
        nodeGateClauses n U.length steps.length ui i
          (stepToTNode Φ (U[ui.1]'ui.2) i.1 (steps[i.1]'i.2))).map List.length).sum) ≤
        24 * U.length := by
    intro i
    have hrec : ∀ (ls : List (Fin U.length)),
        (ls.flatMap fun ui ↦ nodeGateClauses n U.length steps.length ui i
          (stepToTNode Φ (U[ui.1]'ui.2) i.1 (steps[i.1]'i.2))).length ≤ 8 * ls.length ∧
        (((ls.flatMap fun ui ↦ nodeGateClauses n U.length steps.length ui i
          (stepToTNode Φ (U[ui.1]'ui.2) i.1 (steps[i.1]'i.2))).map List.length).sum) ≤
          24 * ls.length := by
      intro ls
      induction ls with
      | nil => simp
      | cons ui ls ih =>
        have hnd := nodeGateClauses_size_le n U.length steps.length ui i
          (stepToTNode Φ (U[ui.1]'ui.2) i.1 (steps[i.1]'i.2))
        simp only [List.flatMap_cons, List.length_append, List.map_append, List.sum_append,
          List.length_cons]
        omega
    simpa [List.length_finRange] using hrec (List.finRange U.length)
  have hOuter : ∀ (ls : List (Fin steps.length)),
      (ls.flatMap fun i ↦ (List.finRange U.length).flatMap fun ui ↦
        nodeGateClauses n U.length steps.length ui i
          (stepToTNode Φ (U[ui.1]'ui.2) i.1 (steps[i.1]'i.2))).length ≤
        8 * U.length * ls.length ∧
      (((ls.flatMap fun i ↦ (List.finRange U.length).flatMap fun ui ↦
        nodeGateClauses n U.length steps.length ui i
          (stepToTNode Φ (U[ui.1]'ui.2) i.1 (steps[i.1]'i.2))).map List.length).sum) ≤
        24 * U.length * ls.length := by
    intro ls
    induction ls with
    | nil => simp
    | cons i ls ih =>
      have hi := hInner i
      simp only [List.flatMap_cons, List.length_append, List.map_append, List.sum_append,
        List.length_cons]
      constructor <;> nlinarith
  obtain ⟨h1, h2⟩ := hOuter (List.finRange steps.length)
  simp only [List.length_finRange] at h1 h2
  refine ⟨h1, ?_⟩
  simp only [cnfSize_eq_sum_add, gateCNF]
  nlinarith

/-- Any satisfying assignment of `gateCNF Φ steps` satisfies every two-bit extension axiom in
`buildTwoBitExts Φ steps`. -/
private theorem eval_twoBitExts_of_gateCNF {n : ℕ} {Φ : PCNF (Fin n)}
    {steps : List (MResStep (Fin n))}
    (α : Fin (n + 2 * (univList Φ).length * steps.length) → Bool)
    (hsat : (gateCNF Φ steps).eval α = true) :
    let r := (univList Φ).length
    let m := steps.length
    let σ : Fin n ⊕ ℕ → Bool := fun w ↦
      match w with
      | .inl x => α (origFin n (2 * r * m) x)
      | .inr k => if hk : k < 2 * r * m then α (extFin n (2 * r * m) k hk) else false
    ∀ d ∈ buildTwoBitExts Φ steps, d.formula.eval σ = true := by
  intro r m σ d hd
  obtain ⟨ui, k, hkLt, rfl | rfl⟩ := mem_buildTwoBitExts_elim hd
  · have hClSat : ∀ c ∈ nodeGateClauses n r m ui ⟨k, hkLt⟩
        (stepToTNode Φ ((univList Φ)[ui.1]'ui.2) k (steps[k]'hkLt)),
        c.eval α = true := by
      intro c hc
      apply (CNF.eval_eq_true_iff α (gateCNF Φ steps)).1 hsat c
      simp only [gateCNF, List.mem_flatMap, List.mem_finRange, true_and]
      exact ⟨⟨k, hkLt⟩, ui, hc⟩
    have hdiLt : defVarIdx r ui.1 k < 2 * r * m := defVarIdx_lt ui.2 hkLt
    rcases hnd : stepToTNode Φ ((univList Φ)[ui.1]'ui.2) k (steps[k]'hkLt) with
        opt | ⟨x, a, b⟩ | ⟨a, b⟩
    · rw [hnd] at hClSat
      rcases opt with _ | (_ | _)
      · have hc := hClSat _ (by simp only [nodeGateClauses]; exact List.mem_cons_self)
        simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false,
          beq_iff_eq] at hc
        simp [σ, r, hdiLt, hc]
      · have hc := hClSat _ (by simp only [nodeGateClauses]; exact List.mem_cons_self)
        simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false,
          beq_iff_eq] at hc
        simp [σ, r, hdiLt, hc]
      · have hc := hClSat _ (by simp only [nodeGateClauses]; exact List.mem_cons_self)
        simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false,
          beq_iff_eq] at hc
        simp [σ, r, hdiLt, hc]
    · have ⟨ha, hb⟩ : a < k ∧ b < k := by
        rcases hst : steps[k]'hkLt with c | ⟨a', b', x'⟩
        · simp [hst] at hnd
        · simp only [stepToTNode_resStep, hst] at hnd
          split_ifs at hnd with h1 h2; cases hnd
          exact h1
      have haM : a < m := Nat.lt_trans ha hkLt
      have hbM : b < m := Nat.lt_trans hb hkLt
      rw [hnd] at hClSat
      simp only [nodeGateClauses, haM, hbM, ↓reduceDIte] at hClSat
      have hc1 := hClSat _ List.mem_cons_self
      have hc2 := hClSat _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hc3 := hClSat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hc4 := hClSat _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hdaLt : defVarIdx r ui.1 a < 2 * r * m := defVarIdx_lt ui.2 haM
      have hdbLt : defVarIdx r ui.1 b < 2 * r * m := defVarIdx_lt ui.2 hbM
      simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil,
        Bool.or_false] at hc1 hc2 hc3 hc4
      simp only [EFregeAllRed.QExtDef.eval_formula, tNodeTwoBitRHS_ite, eval_dAtom,
        Proposition.eval_or_bool, Proposition.eval_and_bool, eval_neg_bool,
        show ∀ w, Proposition.eval σ (.atom w) = σ w from fun _ ↦ rfl, σ, r,
        hdiLt, hdaLt, hdbLt, ↓reduceDIte]
      cases hx : α (origFin n (2 * r * m) x) <;>
        cases hk : α (extFin n (2 * r * m) (defVarIdx r ui.1 k) hdiLt) <;>
        cases ha' : α (extFin n (2 * r * m) (defVarIdx r ui.1 a) hdaLt) <;>
        cases hb' : α (extFin n (2 * r * m) (defVarIdx r ui.1 b) hdbLt) <;> simp_all
    · have ⟨ha, hb⟩ : a < k ∧ b < k := by
        rcases hst : steps[k]'hkLt with c | ⟨a', b', x'⟩
        · simp [hst] at hnd
        · simp only [stepToTNode_resStep, hst] at hnd
          split_ifs at hnd with h1 h2; cases hnd
          exact h1
      have haM : a < m := Nat.lt_trans ha hkLt
      have hbM : b < m := Nat.lt_trans hb hkLt
      rw [hnd] at hClSat
      simp only [nodeGateClauses, haM, hbM, ↓reduceDIte] at hClSat
      have hc1 := hClSat _ List.mem_cons_self
      have hc2 := hClSat _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hc3 := hClSat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hdaLt : defVarIdx r ui.1 a < 2 * r * m := defVarIdx_lt ui.2 haM
      have hdbLt : defVarIdx r ui.1 b < 2 * r * m := defVarIdx_lt ui.2 hbM
      simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil,
        Bool.or_false] at hc1 hc2 hc3
      simp only [EFregeAllRed.QExtDef.eval_formula, tNodeTwoBitRHS_union, eval_dAtom,
        Proposition.eval_or_bool, σ, r, hdiLt, hdaLt, hdbLt, ↓reduceDIte]
      cases hk : α (extFin n (2 * r * m) (defVarIdx r ui.1 k) hdiLt) <;>
        cases ha' : α (extFin n (2 * r * m) (defVarIdx r ui.1 a) hdaLt) <;>
        cases hb' : α (extFin n (2 * r * m) (defVarIdx r ui.1 b) hdbLt) <;> simp_all
  · have hClSat : ∀ c ∈ nodeGateClauses n r m ui ⟨k, hkLt⟩
        (stepToTNode Φ ((univList Φ)[ui.1]'ui.2) k (steps[k]'hkLt)),
        c.eval α = true := by
      intro c hc
      apply (CNF.eval_eq_true_iff α (gateCNF Φ steps)).1 hsat c
      simp only [gateCNF, List.mem_flatMap, List.mem_finRange, true_and]
      exact ⟨⟨k, hkLt⟩, ui, hc⟩
    have hviLt : valVarIdx r ui.1 k < 2 * r * m := valVarIdx_lt ui.2 hkLt
    rcases hnd : stepToTNode Φ ((univList Φ)[ui.1]'ui.2) k (steps[k]'hkLt) with
        opt | ⟨x, a, b⟩ | ⟨a, b⟩
    · rw [hnd] at hClSat
      rcases opt with _ | (_ | _)
      · have hc := hClSat _
          (by simp only [nodeGateClauses]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false,
          beq_iff_eq] at hc
        simp [σ, r, hviLt, hc]
      · have hc := hClSat _
          (by simp only [nodeGateClauses]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false,
          beq_iff_eq] at hc
        simp [σ, r, hviLt, hc]
      · have hc := hClSat _
          (by simp only [nodeGateClauses]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false,
          beq_iff_eq] at hc
        simp [σ, r, hviLt, hc]
    · have ⟨ha, hb⟩ : a < k ∧ b < k := by
        rcases hst : steps[k]'hkLt with c | ⟨a', b', x'⟩
        · simp [hst] at hnd
        · simp only [stepToTNode_resStep, hst] at hnd
          split_ifs at hnd with h1 h2; cases hnd
          exact h1
      have haM : a < m := Nat.lt_trans ha hkLt
      have hbM : b < m := Nat.lt_trans hb hkLt
      rw [hnd] at hClSat
      simp only [nodeGateClauses, haM, hbM, ↓reduceDIte] at hClSat
      have hc1 := hClSat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      have hc2 := hClSat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))
      have hc3 := hClSat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
      have hc4 := hClSat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
      have hvaLt : valVarIdx r ui.1 a < 2 * r * m := valVarIdx_lt ui.2 haM
      have hvbLt : valVarIdx r ui.1 b < 2 * r * m := valVarIdx_lt ui.2 hbM
      simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil,
        Bool.or_false] at hc1 hc2 hc3 hc4
      simp only [EFregeAllRed.QExtDef.eval_formula, tNodeTwoBitRHS_ite, eval_vAtom,
        Proposition.eval_or_bool, Proposition.eval_and_bool, eval_neg_bool,
        show ∀ w, Proposition.eval σ (.atom w) = σ w from fun _ ↦ rfl, σ, r,
        hviLt, hvaLt, hvbLt, ↓reduceDIte]
      cases hx : α (origFin n (2 * r * m) x) <;>
        cases hk : α (extFin n (2 * r * m) (valVarIdx r ui.1 k) hviLt) <;>
        cases ha' : α (extFin n (2 * r * m) (valVarIdx r ui.1 a) hvaLt) <;>
        cases hb' : α (extFin n (2 * r * m) (valVarIdx r ui.1 b) hvbLt) <;> simp_all
    · have ⟨ha, hb⟩ : a < k ∧ b < k := by
        rcases hst : steps[k]'hkLt with c | ⟨a', b', x'⟩
        · simp [hst] at hnd
        · simp only [stepToTNode_resStep, hst] at hnd
          split_ifs at hnd with h1 h2; cases hnd
          exact h1
      have haM : a < m := Nat.lt_trans ha hkLt
      have hbM : b < m := Nat.lt_trans hb hkLt
      rw [hnd] at hClSat
      simp only [nodeGateClauses, haM, hbM, ↓reduceDIte] at hClSat
      have hc1 := hClSat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hc2 := hClSat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      have hc3 := hClSat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))
      have hc4 := hClSat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
      have hdaLt : defVarIdx r ui.1 a < 2 * r * m := defVarIdx_lt ui.2 haM
      have hvaLt : valVarIdx r ui.1 a < 2 * r * m := valVarIdx_lt ui.2 haM
      have hvbLt : valVarIdx r ui.1 b < 2 * r * m := valVarIdx_lt ui.2 hbM
      simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil,
        Bool.or_false] at hc1 hc2 hc3 hc4
      simp only [EFregeAllRed.QExtDef.eval_formula, tNodeTwoBitRHS_union, eval_dAtom, eval_vAtom,
        Proposition.eval_or_bool, Proposition.eval_and_bool, eval_neg_bool, σ, r,
        hviLt, hdaLt, hvaLt, hvbLt, ↓reduceDIte]
      cases hda' : α (extFin n (2 * r * m) (defVarIdx r ui.1 a) hdaLt) <;>
        cases hk : α (extFin n (2 * r * m) (valVarIdx r ui.1 k) hviLt) <;>
        cases ha' : α (extFin n (2 * r * m) (valVarIdx r ui.1 a) hvaLt) <;>
        cases hb' : α (extFin n (2 * r * m) (valVarIdx r ui.1 b) hvbLt) <;> simp_all

/-- Maximum extension index appearing in a list of propositional `EFrege.ExtDef`s. -/
private def maxExtIdx {W : Type*} (exts : List (EFrege.ExtDef W)) : ℕ :=
  exts.foldr (fun d acc ↦ max d.idx acc) 0

private theorem idx_le_maxExtIdx {W : Type*} {exts : List (EFrege.ExtDef W)}
    {d : EFrege.ExtDef W} (hd : d ∈ exts) : d.idx ≤ maxExtIdx exts := by
  induction exts with
  | nil => cases hd
  | cons e es ih =>
    rcases List.mem_cons.1 hd with rfl | hmem
    · simp [maxExtIdx]
    · exact le_trans (ih hmem) (by simp [maxExtIdx])

/-- Shift substitution mapping propositional `EFrege` variables `Fin (n + M) ⊕ ℕ` into QBF
variables `Fin n ⊕ ℕ`, placing fresh extensions at `offset + k`. -/
private def shiftSub {n : ℕ} (Φ : PCNF (Fin n)) (M offset : ℕ) :
    Fin (n + M) ⊕ ℕ → Formula (Fin n ⊕ ℕ)
  | .inl i => decodeFin Φ M i
  | .inr k => .atom (.inr (offset + k))

/-- Translate a propositional `EFrege.ValidExts` list into `QExtDef`s placed at level
`Φ.prefixList.length` with shifted indices `offset + e.idx`. -/
private def shiftExts {n : ℕ} (Φ : PCNF (Fin n)) (M offset : ℕ)
    (exts : List (EFrege.ExtDef (Fin (n + M)))) : List (EFregeAllRed.QExtDef (Fin n)) :=
  exts.map fun e ↦ ⟨offset + e.idx, Φ.prefixList.length, e.rhs.subst (shiftSub Φ M offset)⟩

private theorem validQExts_shiftExts_append {n : ℕ} {Φ : PCNF (Fin n)} {M offset : ℕ}
    {prev : List (EFregeAllRed.QExtDef (Fin n))} (hprev : EFregeAllRed.ValidQExts Φ prev)
    (hprevBd : ∀ d ∈ prev, d.idx < offset)
    (hprevCov : ∀ k < M, ∃ d ∈ prev, d.idx = k)
    {exts : List (EFrege.ExtDef (Fin (n + M)))} (hexts : EFrege.ValidExts exts) :
    EFregeAllRed.ValidQExts Φ (shiftExts Φ M offset exts ++ prev) := by
  have hprevLev : ∀ d ∈ prev, d.level ≤ Φ.prefixList.length := by
    have hrec : ∀ {ds : List (EFregeAllRed.QExtDef (Fin n))},
        EFregeAllRed.ValidQExts Φ ds → ∀ d ∈ ds, d.level ≤ Φ.prefixList.length := by
      intro ds hds
      induction hds with
      | nil => intro _ h; cases h
      | @cons d ds _ hlev _ _ _ ih =>
        intro d₀ hd₀
        rcases List.mem_cons.1 hd₀ with rfl | hmem
        · exact hlev
        · exact ih d₀ hmem
    exact hrec hprev
  have hVarsSub : ∀ (φ : Formula (Fin (n + M) ⊕ ℕ)) (y : Fin n ⊕ ℕ),
      y ∈ propVars (φ.subst (shiftSub Φ M offset)) →
      ∃ x ∈ propVars φ, y ∈ propVars (shiftSub Φ M offset x) := by
    intro φ
    induction φ with
    | atom x => intro y hy; exact ⟨x, Finset.mem_singleton_self x, hy⟩
    | falsum => intro y hy; simp at hy
    | and a b iha ihb =>
      intro y hy; simp only [subst_and, propVars_and, Finset.mem_union] at hy
      rcases hy with ha | hb
      · obtain ⟨x, hx, hyx⟩ := iha y ha; exact ⟨x, Finset.mem_union_left _ hx, hyx⟩
      · obtain ⟨x, hx, hyx⟩ := ihb y hb; exact ⟨x, Finset.mem_union_right _ hx, hyx⟩
    | or a b iha ihb =>
      intro y hy; simp only [subst_or, propVars_or, Finset.mem_union] at hy
      rcases hy with ha | hb
      · obtain ⟨x, hx, hyx⟩ := iha y ha; exact ⟨x, Finset.mem_union_left _ hx, hyx⟩
      · obtain ⟨x, hx, hyx⟩ := ihb y hb; exact ⟨x, Finset.mem_union_right _ hx, hyx⟩
    | imp a b iha ihb =>
      intro y hy; simp only [subst_imp, propVars_imp, Finset.mem_union] at hy
      rcases hy with ha | hb
      · obtain ⟨x, hx, hyx⟩ := iha y ha; exact ⟨x, Finset.mem_union_left _ hx, hyx⟩
      · obtain ⟨x, hx, hyx⟩ := ihb y hb; exact ⟨x, Finset.mem_union_right _ hx, hyx⟩
  induction hexts with
  | nil => exact hprev
  | @cons e es hes hfresh hclosed ih =>
    simp only [shiftExts, List.map_cons, List.cons_append]
    refine .cons ih le_rfl ?_ ?_ ?_
    · intro d' hd'
      rcases List.mem_append.1 hd' with h1 | h2
      · obtain ⟨e', he', rfl⟩ := List.mem_map.1 h1
        have hne := hfresh e' he'; dsimp only; omega
      · have := hprevBd d' h2; dsimp only; omega
    · intro v hv
      obtain ⟨w, -, hvw⟩ := hVarsSub e.rhs (.inl v) hv
      cases w with
      | inl i =>
        simp only [shiftSub, decodeFin] at hvw
        split_ifs at hvw with h1 h2
        · simp only [propVars_atom, Finset.mem_singleton, Sum.inl.injEq] at hvw
          subst hvw
          exact ⟨h2, PCNF.varIndex_lt_length h2⟩
        · simp at hvw
        · simp at hvw
      | inr k => simp [shiftSub] at hvw
    · intro j hj
      obtain ⟨w, hw, hjw⟩ := hVarsSub e.rhs (.inr j) hj
      cases w with
      | inl i =>
        simp only [shiftSub, decodeFin] at hjw
        split_ifs at hjw with h1 h2
        · simp at hjw
        · simp at hjw
        · simp only [propVars_atom, Finset.mem_singleton, Sum.inr.injEq] at hjw
          subst hjw
          obtain ⟨d', hd', hd'Idx⟩ := hprevCov (i.1 - n) (by omega)
          exact ⟨d', List.mem_append_right _ hd', hd'Idx, hprevLev d' hd'⟩
      | inr k =>
        simp only [shiftSub, propVars_atom, Finset.mem_singleton, Sum.inr.injEq] at hjw
        subst hjw
        obtain ⟨e', he', rfl⟩ := hclosed k hw
        exact ⟨⟨offset + e'.idx, Φ.prefixList.length, e'.rhs.subst (shiftSub Φ M offset)⟩,
          List.mem_append_left _ (List.mem_map_of_mem he'), rfl, le_rfl⟩

/-- Derive `(liftClauseFormula c).subst (shiftSub Φ M 0)` for every `c ∈ gateCNF Φ steps` from
`buildTwoBitExts Φ steps` in at most `40 * (K₀ + 6) * (gateCNF Φ steps).length` lines. -/
private theorem deriv_gateCNF_all {K₀ n : ℕ} (hK : GateClauseBounds K₀)
    (Φ : PCNF (Fin n)) (steps : List (MResStep (Fin n)))
    (hpiv : ∀ i (hi : i < steps.length) a b x, steps[i]'hi = .resStep a b x → x ∈ Φ.prefixVars) :
    ∃ Lgate : List (Formula (Fin n ⊕ ℕ)),
      Frege.IsProof ((buildTwoBitExts Φ steps).map EFregeAllRed.QExtDef.formula) Lgate ∧
      (∀ c ∈ gateCNF Φ steps,
        (liftClauseFormula c).subst (shiftSub Φ (2 * (univList Φ).length * steps.length) 0) ∈
          Lgate) ∧
      Lgate.length ≤ (40 * (K₀ + 6)) * (gateCNF Φ steps).length := by
  obtain ⟨hKbot, hKtop, hKor, hKmux⟩ := hK
  let U := univList Φ
  let r := U.length
  let m := steps.length
  let M := 2 * r * m
  let Γext := (buildTwoBitExts Φ steps).map EFregeAllRed.QExtDef.formula
  let f := shiftSub Φ M 0
  have hEach : ∀ c ∈ gateCNF Φ steps,
      DerivableInSize Γext ((liftClauseFormula c).subst f) (40 * (K₀ + 6)) := by
    intro c hc
    simp only [gateCNF, List.mem_flatMap, List.mem_finRange, true_and] at hc
    obtain ⟨i, ui, hcm⟩ := hc
    have hmemExt := (mem_buildTwoBitExts_spec Φ steps).2 ui i.1 i.2
    have hExtD : EFregeAllRed.QExtDef.formula
        ⟨defVarIdx r ui.1 i.1, Φ.varIndex (U[ui.1]'ui.2),
          (tNodeTwoBitRHS r ui.1 (stepToTNode Φ (U[ui.1]'ui.2) i.1 (steps[i.1]'i.2))).1⟩ ∈ Γext :=
      List.mem_map_of_mem hmemExt.1
    have hExtV : EFregeAllRed.QExtDef.formula
        ⟨valVarIdx r ui.1 i.1, Φ.varIndex (U[ui.1]'ui.2),
          (tNodeTwoBitRHS r ui.1 (stepToTNode Φ (U[ui.1]'ui.2) i.1 (steps[i.1]'i.2))).2⟩ ∈ Γext :=
      List.mem_map_of_mem hmemExt.2
    have hToLift : ∀ (cl : Clause (Fin (n + M))), cl.length ≤ 3 →
        DerivableInSize Γext ((imps (cl.map Literal.negFormula) ⊥).subst (decodeFin Φ M)) K₀ →
        DerivableInSize Γext ((liftClauseFormula cl).subst f) (40 * (K₀ + 6)) := by
      intro cl hclLen hraw
      let Δ := cl.dedup.map fun l ↦ l.negFormula.subst (decodeFin Φ M)
      have hBot : DerivableInSize (Γext ++ Δ) ⊥ (K₀ + 6) := by
        have h1 := derivMonoHyp hraw (List.subset_append_left Γext Δ)
        rw [subst_imps, List.map_map] at h1
        have hEl := derivImpsElim h1 (k := 1) fun δ hδ ↦ by
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hδ
          exact .hyp (List.mem_append_right _
            (List.mem_map_of_mem (List.mem_dedup.2 hl)))
        exact hEl.mono (by simp; omega)
      have hdedLen : Δ.length ≤ 3 := by
        have := (List.dedup_sublist cl).length_le; simp [Δ]; omega
      have hDed : DerivableInSize Γext (imps Δ ⊥) (40 * (K₀ + 6)) :=
        (derivDeductList hBot).mono (by nlinarith)
      have hEqFinal : (liftClauseFormula cl).subst f = imps Δ ⊥ := by
        simp only [liftClauseFormula_eq_subst, Clause.toFormula, subst_imps, List.map_map, Δ]
        congr 1
        apply List.map_congr_left
        rintro ⟨idx, b⟩ _
        cases b <;> rfl
      rwa [hEqFinal]
    rcases hnd : stepToTNode Φ (U[ui.1]'ui.2) i.1 (steps[i.1]'i.2) with opt | ⟨x, a, b⟩ | ⟨a, b⟩
    · rw [hnd] at hExtD hExtV hcm
      rw [EFregeAllRed.QExtDef.formula_eq_propIff] at hExtD hExtV
      cases opt with
      | none =>
        simp only [tNodeTwoBitRHS_leaf_none] at hExtD hExtV
        simp only [nodeGateClauses, List.mem_cons, List.not_mem_nil, or_false] at hcm
        rcases hcm with rfl | rfl
        · refine hToLift _ (by simp) ?_
          simpa [imps, Literal.negFormula, subst_imp, subst_bot, subst_atom, M, r, m, U,
            decodeFin_ext, dAtom_eq_atom] using hKbot _ hExtD
        · refine hToLift _ (by simp) ?_
          simpa [imps, Literal.negFormula, subst_imp, subst_bot, subst_atom, M, r, m, U,
            decodeFin_ext, vAtom_eq_atom] using hKbot _ hExtV
      | some val =>
        cases val
        · simp only [tNodeTwoBitRHS_leaf_false] at hExtD hExtV
          simp only [nodeGateClauses, List.mem_cons, List.not_mem_nil, or_false] at hcm
          rcases hcm with rfl | rfl
          · refine hToLift _ (by simp) ?_
            simpa [imps, Literal.negFormula, Proposition.neg, subst_imp, subst_bot, subst_atom,
              M, r, m, U, decodeFin_ext, dAtom_eq_atom] using hKtop _ hExtD
          · refine hToLift _ (by simp) ?_
            simpa [imps, Literal.negFormula, subst_imp, subst_bot, subst_atom, M, r, m, U,
              decodeFin_ext, vAtom_eq_atom] using hKbot _ hExtV
        · simp only [tNodeTwoBitRHS_leaf_true] at hExtD hExtV
          simp only [nodeGateClauses, List.mem_cons, List.not_mem_nil, or_false] at hcm
          rcases hcm with rfl | rfl
          · refine hToLift _ (by simp) ?_
            simpa [imps, Literal.negFormula, Proposition.neg, subst_imp, subst_bot, subst_atom,
              M, r, m, U, decodeFin_ext, dAtom_eq_atom] using hKtop _ hExtD
          · refine hToLift _ (by simp) ?_
            simpa [imps, Literal.negFormula, Proposition.neg, subst_imp, subst_bot, subst_atom,
              M, r, m, U, decodeFin_ext, vAtom_eq_atom] using hKtop _ hExtV
    · have hxMem : x ∈ Φ.prefixVars := by
        rcases hst : steps[i.1]'i.2 with c₀ | ⟨a', b', x'⟩
        · simp [hst] at hnd
        · simp only [stepToTNode_resStep, hst] at hnd
          split_ifs at hnd with h1 h2; cases hnd
          exact hpiv i.1 i.2 a b x hst
      rw [hnd] at hExtD hExtV hcm
      simp only [EFregeAllRed.QExtDef.formula_eq_propIff, tNodeTwoBitRHS_ite] at hExtD hExtV
      simp only [nodeGateClauses] at hcm
      split_ifs at hcm with ha hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
        have hD := hKmux _ _ _ _ hExtD
        have hV := hKmux _ _ _ _ hExtV
        rcases hcm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · refine hToLift _ (by simp) ?_
          simpa [imps, Literal.negFormula, Proposition.neg, subst_imp, subst_bot, subst_atom,
            M, r, m, U, decodeFin_orig Φ (2 * (univList Φ).length * steps.length) hxMem,
            decodeFin_ext, dAtom_eq_atom] using hD.1
        · refine hToLift _ (by simp) ?_
          simpa [imps, Literal.negFormula, Proposition.neg, subst_imp, subst_bot, subst_atom,
            M, r, m, U, decodeFin_orig Φ (2 * (univList Φ).length * steps.length) hxMem,
            decodeFin_ext, dAtom_eq_atom] using hD.2.1
        · refine hToLift _ (by simp) ?_
          simpa [imps, Literal.negFormula, Proposition.neg, subst_imp, subst_bot, subst_atom,
            M, r, m, U, decodeFin_orig Φ (2 * (univList Φ).length * steps.length) hxMem,
            decodeFin_ext, dAtom_eq_atom] using hD.2.2.1
        · refine hToLift _ (by simp) ?_
          simpa [imps, Literal.negFormula, Proposition.neg, subst_imp, subst_bot, subst_atom,
            M, r, m, U, decodeFin_orig Φ (2 * (univList Φ).length * steps.length) hxMem,
            decodeFin_ext, dAtom_eq_atom] using hD.2.2.2
        · refine hToLift _ (by simp) ?_
          simpa [imps, Literal.negFormula, Proposition.neg, subst_imp, subst_bot, subst_atom,
            M, r, m, U, decodeFin_orig Φ (2 * (univList Φ).length * steps.length) hxMem,
            decodeFin_ext, vAtom_eq_atom] using hV.1
        · refine hToLift _ (by simp) ?_
          simpa [imps, Literal.negFormula, Proposition.neg, subst_imp, subst_bot, subst_atom,
            M, r, m, U, decodeFin_orig Φ (2 * (univList Φ).length * steps.length) hxMem,
            decodeFin_ext, vAtom_eq_atom] using hV.2.1
        · refine hToLift _ (by simp) ?_
          simpa [imps, Literal.negFormula, Proposition.neg, subst_imp, subst_bot, subst_atom,
            M, r, m, U, decodeFin_orig Φ (2 * (univList Φ).length * steps.length) hxMem,
            decodeFin_ext, vAtom_eq_atom] using hV.2.2.1
        · refine hToLift _ (by simp) ?_
          simpa [imps, Literal.negFormula, Proposition.neg, subst_imp, subst_bot, subst_atom,
            M, r, m, U, decodeFin_orig Φ (2 * (univList Φ).length * steps.length) hxMem,
            decodeFin_ext, vAtom_eq_atom] using hV.2.2.2
      · cases hcm
      · cases hcm
    · rw [hnd] at hExtD hExtV hcm
      simp only [EFregeAllRed.QExtDef.formula_eq_propIff, tNodeTwoBitRHS_union] at hExtD hExtV
      simp only [nodeGateClauses] at hcm
      split_ifs at hcm with ha hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
        have hD := hKor _ _ _ hExtD
        have hV := hKmux _ _ _ _ hExtV
        rcases hcm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · refine hToLift _ (by simp) ?_
          simpa [imps, Literal.negFormula, Proposition.neg, subst_imp, subst_bot, subst_atom,
            M, r, m, U, decodeFin_ext, dAtom_eq_atom] using hD.1
        · refine hToLift _ (by simp) ?_
          simpa [imps, Literal.negFormula, Proposition.neg, subst_imp, subst_bot, subst_atom,
            M, r, m, U, decodeFin_ext, dAtom_eq_atom] using hD.2.1
        · refine hToLift _ (by simp) ?_
          simpa [imps, Literal.negFormula, Proposition.neg, subst_imp, subst_bot, subst_atom,
            M, r, m, U, decodeFin_ext, dAtom_eq_atom] using hD.2.2
        · refine hToLift _ (by simp) ?_
          simpa [imps, Literal.negFormula, Proposition.neg, subst_imp, subst_bot, subst_atom,
            M, r, m, U, decodeFin_ext, dAtom_eq_atom, vAtom_eq_atom] using hV.1
        · refine hToLift _ (by simp) ?_
          simpa [imps, Literal.negFormula, Proposition.neg, subst_imp, subst_bot, subst_atom,
            M, r, m, U, decodeFin_ext, dAtom_eq_atom, vAtom_eq_atom] using hV.2.1
        · refine hToLift _ (by simp) ?_
          simpa [imps, Literal.negFormula, Proposition.neg, subst_imp, subst_bot, subst_atom,
            M, r, m, U, decodeFin_ext, dAtom_eq_atom, vAtom_eq_atom] using hV.2.2.1
        · refine hToLift _ (by simp) ?_
          simpa [imps, Literal.negFormula, Proposition.neg, subst_imp, subst_bot, subst_atom,
            M, r, m, U, decodeFin_ext, dAtom_eq_atom, vAtom_eq_atom] using hV.2.2.2
      · cases hcm
      · cases hcm
  have hCombine : ∀ cs : CNF (Fin (n + M)), (∀ c ∈ cs, c ∈ gateCNF Φ steps) →
      ∃ L : List (Formula (Fin n ⊕ ℕ)),
        Frege.IsProof Γext L ∧
        (∀ c ∈ cs, (liftClauseFormula c).subst f ∈ L) ∧
        L.length ≤ (40 * (K₀ + 6)) * cs.length := by
    intro cs
    induction cs with
    | nil => intro _; exact ⟨[], .nil, fun _ h ↦ (by cases h), by simp⟩
    | cons c cs ih =>
      intro hsub
      obtain ⟨L₁, hL₁, hc₁, hl₁⟩ := hEach c (hsub c List.mem_cons_self)
      obtain ⟨L₂, hL₂, hcs₂, hl₂⟩ := ih fun c' hc' ↦ hsub c' (List.mem_cons_of_mem _ hc')
      refine ⟨L₁ ++ L₂, hL₂.append hL₁, fun c' hc' ↦ ?_, ?_⟩
      · rcases List.mem_cons.1 hc' with rfl | hc''
        · exact List.mem_append_left _ hc₁
        · exact List.mem_append_right _ (hcs₂ c' hc'')
      · simp only [List.length_append, List.length_cons]; nlinarith
  exact hCombine (gateCNF Φ steps) fun _ h ↦ h

/-- Convert a propositional `EFrege` refutation of `gateCNF ++ [unit₁, unit₂, unit₃, unit₄]` into
a Frege derivation of `⊥` from `Γ ++ Lgate ++ [a₁, a₂, a₃, a₄]` using shifted extensions. -/
private theorem replay_unit_efrege_refutation {n : ℕ} {Φ : PCNF (Fin n)}
    {steps : List (MResStep (Fin n))} {offset s : ℕ}
    {Γ Lgate : List (Formula (Fin n ⊕ ℕ))}
    (hLgate : Frege.IsProof Γ Lgate)
    (hGateMem : ∀ c ∈ gateCNF Φ steps,
      (liftClauseFormula c).subst (shiftSub Φ (2 * (univList Φ).length * steps.length) 0) ∈
        Lgate)
    {p1 p2 p3 p4 : ℕ}
    (hp1 : p1 < 2 * (univList Φ).length * steps.length)
    (hp2 : p2 < 2 * (univList Φ).length * steps.length)
    (hp3 : p3 < 2 * (univList Φ).length * steps.length)
    (hp4 : p4 < 2 * (univList Φ).length * steps.length)
    {b1 b2 b3 b4 : Bool}
    {exts : List (EFrege.ExtDef (Fin (n + 2 * (univList Φ).length * steps.length)))}
    {L : List (Formula (Fin (n + 2 * (univList Φ).length * steps.length) ⊕ ℕ))}
    (hL : Frege.IsProof
      ((gateCNF Φ steps ++
        [[(extFin n _ p1 hp1, b1)], [(extFin n _ p2 hp2, b2)],
         [(extFin n _ p3 hp3, b3)], [(extFin n _ p4 hp4, b4)]]).map liftClauseFormula ++
        exts.map EFrege.ExtDef.formula) L)
    (hBot : (⊥ : Formula _) ∈ L) (hLen : L.length ≤ s)
    (hExtInΓ : ∀ d ∈ shiftExts Φ (2 * (univList Φ).length * steps.length) offset exts,
      d.formula ∈ Γ) :
    let litF := fun (p : ℕ) (b : Bool) ↦
      if b then (Proposition.atom (Sum.inr p) : Formula (Fin n ⊕ ℕ))
      else Proposition.neg (.atom (Sum.inr p))
    DerivableInSize (Γ ++ [litF p1 b1, litF p2 b2, litF p3 b3, litF p4 b4]) ⊥
      (Lgate.length + s + 260) := by
  intro litF
  let M := 2 * (univList Φ).length * steps.length
  let f := shiftSub Φ M offset
  let Δ := [litF p1 b1, litF p2 b2, litF p3 b3, litF p4 b4]
  have hSame0 : ∀ (c : Clause (Fin (n + M))),
      (liftClauseFormula c).subst f = (liftClauseFormula c).subst (shiftSub Φ M 0) := by
    intro c
    simp only [liftClauseFormula_eq_subst, Clause.toFormula, subst_imps, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨idx, b⟩ _; cases b <;> rfl
  have hUnit : ∀ (p : ℕ) (hp : p < M) (b : Bool), litF p b ∈ Δ →
      DerivableInSize (Γ ++ Δ) ((liftClauseFormula [(extFin n M p hp, b)]).subst f) 60 := by
    intro p hp b hmem
    cases b
    · have hEq : (liftClauseFormula [(extFin n M p hp, false)]).subst f = litF p false := by
        simp [liftClauseFormula_singleton_false, subst_imp, subst_bot, subst_atom, f, shiftSub,
          decodeFin_ext, litF, Proposition.neg]
      rw [hEq]
      exact (.hyp (List.mem_append_right _ hmem) : DerivableInSize _ _ 1).mono (by omega)
    · have hEq : (liftClauseFormula [(extFin n M p hp, true)]).subst f =
          .imp (Proposition.neg (litF p true)) ⊥ := by
        simp [liftClauseFormula_singleton_true, subst_imp, subst_bot, subst_atom, f, shiftSub,
          decodeFin_ext, litF, Proposition.neg]
      rw [hEq]
      have hNeg : DerivableInSize ((Γ ++ Δ) ++ [Proposition.neg (litF p true)])
          (Proposition.neg (litF p true)) 1 := .hyp (by simp)
      have hPos : DerivableInSize ((Γ ++ Δ) ++ [Proposition.neg (litF p true)])
          (litF p true) 1 :=
        .hyp (List.mem_append_left _ (List.mem_append_right _ hmem))
      exact (derivDeduct (hNeg.mp hPos)).mono (by omega)
  obtain ⟨U1, hU1, hm1, hl1⟩ := hUnit p1 hp1 b1 (by simp [Δ])
  obtain ⟨U2, hU2, hm2, hl2⟩ := hUnit p2 hp2 b2 (by simp [Δ])
  obtain ⟨U3, hU3, hm3, hl3⟩ := hUnit p3 hp3 b3 (by simp [Δ])
  obtain ⟨U4, hU4, hm4, hl4⟩ := hUnit p4 hp4 b4 (by simp [Δ])
  let Lpre := U1 ++ (U2 ++ (U3 ++ (U4 ++ Lgate)))
  have hLpre : Frege.IsProof (Γ ++ Δ) Lpre :=
    ((((hLgate.mono (List.subset_append_left _ _)).append hU4).append hU3).append hU2).append hU1
  have hSubL := isProof_subst hL f
  have hSubHyp : ∀ φ ∈
      ((gateCNF Φ steps ++
        [[(extFin n _ p1 hp1, b1)], [(extFin n _ p2 hp2, b2)],
         [(extFin n _ p3 hp3, b3)], [(extFin n _ p4 hp4, b4)]]).map liftClauseFormula ++
        exts.map EFrege.ExtDef.formula).map (·.subst f),
      φ ∈ (Γ ++ Δ) ++ Lpre := by
    intro φ hφ
    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.1 hφ
    rcases List.mem_append.1 hψ with hc | he
    · obtain ⟨c, hcMem, rfl⟩ := List.mem_map.1 hc
      rcases List.mem_append.1 hcMem with hg | hu
      · refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_right _ ?_))))
        rw [hSame0 c]; exact hGateMem c hg
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact List.mem_append_right _ (List.mem_append_left _ hm1)
        · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hm2))
        · exact List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ (List.mem_append_left _ hm3)))
        · exact List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hm4))))
    · obtain ⟨e, heMem, rfl⟩ := List.mem_map.1 he
      have hEq : e.formula.subst f =
          (⟨offset + e.idx, Φ.prefixList.length, e.rhs.subst f⟩ :
            EFregeAllRed.QExtDef (Fin n)).formula := by
        simp [EFregeAllRed.QExtDef.formula_eq_propIff, f, shiftSub]
      rw [hEq]
      exact List.mem_append_left _ (List.mem_append_left _
        (hExtInΓ _ (List.mem_map_of_mem heMem)))
  obtain ⟨L', hP', hLen', hSub'⟩ := (hSubL.mono hSubHyp).cut hLpre fun _ h ↦ h
  refine ⟨L' ++ Lpre, hP', hSub' ⊥ (List.mem_map.2 ⟨⊥, hBot, rfl⟩), ?_⟩
  simp only [Lpre, List.length_append]
  have h1 : (L.map (·.subst f)).length ≤ s := by simpa using hLen
  omega

/-- Pure polynomial arithmetic domination for the converse direction of Section 5.3. -/
private theorem converse_poly_domination
    {c₀ k₀ K_gate n r m pLen LgateLen auxLen B : ℕ}
    (hBpos : 1 ≤ B) (hn : n ≤ B) (hr : r ≤ B) (hm : m ≤ B) (hp : pLen ≤ B)
    (hLgate : LgateLen ≤ 8 * K_gate * (r * m))
    (hAux : auxLen ≤ m * r * (2 * (c₀ * ((n + 2 * r * m) + (32 * r * m + 10)) ^ k₀))) :
    let s_u := c₀ * ((n + 2 * r * m) + (32 * r * m + 10)) ^ k₀
    let stepCertBound :=
      20 * (20 * (20 * (20 * (LgateLen + s_u + 260) + 2) +
        20 * (20 * (LgateLen + s_u + 260) + 2) + 3))
    let S_c := 2560000 * K_gate + 320000 * c₀ * 50 ^ k₀ + 90000000
    auxLen + 2 * r * m + m * r * stepCertBound + m * phase1StepBound pLen r +
      r * (2 + 10 * (r + 1) * (400 + 45 * r)) ≤
      (2 * c₀ * 50 ^ k₀ + 2 + S_c + 6000000000 + 10000) * B ^ (2 * k₀ + 4) := by
  intro s_u stepCertBound S_c
  have hBpow : ∀ d ≤ 2 * k₀ + 4, B ^ d ≤ B ^ (2 * k₀ + 4) := fun d hd ↦
    Nat.pow_le_pow_right hBpos hd
  have hrmLe : r * m ≤ B ^ 2 := by
    calc r * m ≤ B * B := Nat.mul_le_mul hr hm
      _ = B ^ 2 := (sq B).symm
  have hSuBound : s_u ≤ c₀ * 50 ^ k₀ * B ^ (2 * k₀) := by
    have hArg : (n + 2 * r * m) + (32 * r * m + 10) ≤ 50 * B ^ 2 := by
      have hB1 : B ≤ B ^ 2 := by nlinarith
      nlinarith
    calc s_u = c₀ * ((n + 2 * r * m) + (32 * r * m + 10)) ^ k₀ := rfl
      _ ≤ c₀ * (50 * B ^ 2) ^ k₀ := Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left hArg k₀)
      _ = c₀ * (50 ^ k₀ * (B ^ 2) ^ k₀) := by rw [Nat.mul_pow]
      _ = c₀ * 50 ^ k₀ * B ^ (2 * k₀) := by rw [← Nat.pow_mul, mul_assoc]
  have hLgateBound : LgateLen ≤ 8 * K_gate * B ^ 2 :=
    hLgate.trans (Nat.mul_le_mul_left _ hrmLe)
  have hStepCert : m * r * stepCertBound ≤ S_c * B ^ (2 * k₀ + 4) := by
    have hB2 : B ^ 2 ≤ B ^ (2 * k₀ + 2) := Nat.pow_le_pow_right hBpos (by omega)
    have hB2k : B ^ (2 * k₀) ≤ B ^ (2 * k₀ + 2) := Nat.pow_le_pow_right hBpos (by omega)
    have hB0 : 1 ≤ B ^ (2 * k₀ + 2) := Nat.one_le_pow _ _ hBpos
    have hInner : LgateLen + s_u + 260 ≤
        (8 * K_gate + c₀ * 50 ^ k₀ + 260) * B ^ (2 * k₀ + 2) := by
      have h1 : LgateLen ≤ 8 * K_gate * B ^ (2 * k₀ + 2) :=
        hLgateBound.trans (Nat.mul_le_mul_left _ hB2)
      have h2 : s_u ≤ c₀ * 50 ^ k₀ * B ^ (2 * k₀ + 2) :=
        hSuBound.trans (Nat.mul_le_mul_left _ hB2k)
      have h3 : 260 ≤ 260 * B ^ (2 * k₀ + 2) := by nlinarith
      calc LgateLen + s_u + 260
          ≤ 8 * K_gate * B ^ (2 * k₀ + 2) + c₀ * 50 ^ k₀ * B ^ (2 * k₀ + 2) +
            260 * B ^ (2 * k₀ + 2) := by omega
        _ = (8 * K_gate + c₀ * 50 ^ k₀ + 260) * B ^ (2 * k₀ + 2) := by ring
    have hStep : stepCertBound ≤ S_c * B ^ (2 * k₀ + 2) := by
      have hEq : stepCertBound = 320000 * (LgateLen + s_u + 260) + 33200 := by
        simp only [stepCertBound]; ring
      rw [hEq]
      calc 320000 * (LgateLen + s_u + 260) + 33200
          ≤ 320000 * ((8 * K_gate + c₀ * 50 ^ k₀ + 260) * B ^ (2 * k₀ + 2)) +
            33200 * B ^ (2 * k₀ + 2) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hInner) (by nlinarith)
        _ = (2560000 * K_gate + 320000 * c₀ * 50 ^ k₀ + 83233200) * B ^ (2 * k₀ + 2) := by ring
        _ ≤ S_c * B ^ (2 * k₀ + 2) := Nat.mul_le_mul_right _ (by simp only [S_c]; omega)
    calc m * r * stepCertBound ≤ (B * B) * (S_c * B ^ (2 * k₀ + 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hm hr) hStep
      _ = S_c * B ^ (2 * k₀ + 4) := by ring
  have hAuxBound : auxLen ≤ 2 * c₀ * 50 ^ k₀ * B ^ (2 * k₀ + 4) := by
    calc auxLen ≤ m * r * (2 * s_u) := hAux
      _ ≤ B * B * (2 * (c₀ * 50 ^ k₀ * B ^ (2 * k₀))) :=
          Nat.mul_le_mul (Nat.mul_le_mul hm hr) (Nat.mul_le_mul_left 2 hSuBound)
      _ = 2 * c₀ * 50 ^ k₀ * B ^ (2 * k₀ + 2) := by ring
      _ ≤ 2 * c₀ * 50 ^ k₀ * B ^ (2 * k₀ + 4) := Nat.mul_le_mul_left _ (hBpow _ (by omega))
  have hBaseExtBound : 2 * r * m ≤ 2 * B ^ (2 * k₀ + 4) := by
    calc 2 * r * m = 2 * (r * m) := by ring
      _ ≤ 2 * B ^ 2 := Nat.mul_le_mul_left 2 hrmLe
      _ ≤ 2 * B ^ (2 * k₀ + 4) := Nat.mul_le_mul_left 2 (hBpow 2 (by omega))
  have hPhase1 : m * phase1StepBound pLen r ≤ 6000000000 * B ^ (2 * k₀ + 4) := by
    have hstep : phase1StepBound pLen r ≤ 6000000000 * B ^ 3 :=
      phase1StepBound_le_cubic hp hr hBpos
    calc m * phase1StepBound pLen r ≤ B * (6000000000 * B ^ 3) := Nat.mul_le_mul hm hstep
      _ = 6000000000 * B ^ 4 := by ring
      _ ≤ 6000000000 * B ^ (2 * k₀ + 4) := Nat.mul_le_mul_left _ (hBpow 4 (by omega))
  have hPhase2 : r * (2 + 10 * (r + 1) * (400 + 45 * r)) ≤ 10000 * B ^ (2 * k₀ + 4) := by
    have h1 : r + 1 ≤ 2 * B := by omega
    have h2 : 400 + 45 * r ≤ 445 * B := by omega
    have hB12 : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B hBpos
    have hMid : 2 + 10 * (r + 1) * (400 + 45 * r) ≤ 10000 * B ^ 2 := by
      have hmul : 10 * (r + 1) * (400 + 45 * r) ≤ 8900 * B ^ 2 := by
        calc 10 * (r + 1) * (400 + 45 * r)
            ≤ 10 * (2 * B) * (445 * B) := Nat.mul_le_mul (Nat.mul_le_mul_left 10 h1) h2
          _ = 8900 * B ^ 2 := by ring
      nlinarith
    calc r * (2 + 10 * (r + 1) * (400 + 45 * r))
        ≤ B * (10000 * B ^ 2) := Nat.mul_le_mul hr hMid
      _ = 10000 * B ^ 3 := by ring
      _ ≤ 10000 * B ^ (2 * k₀ + 4) := Nat.mul_le_mul_left _ (hBpow 3 (by omega))
  calc auxLen + 2 * r * m + m * r * stepCertBound + m * phase1StepBound pLen r +
        r * (2 + 10 * (r + 1) * (400 + 45 * r))
      ≤ 2 * c₀ * 50 ^ k₀ * B ^ (2 * k₀ + 4) + 2 * B ^ (2 * k₀ + 4) +
        S_c * B ^ (2 * k₀ + 4) + 6000000000 * B ^ (2 * k₀ + 4) +
        10000 * B ^ (2 * k₀ + 4) := by omega
    _ = (2 * c₀ * 50 ^ k₀ + 2 + S_c + 6000000000 + 10000) * B ^ (2 * k₀ + 4) := by ring

/-- **Converse Direction of Section 5.3 Equivalence**: If propositional Extended Frege is
polynomially bounded on all unsatisfiable CNFs, then `eFrege+∀red` polynomially simulates
`MRes-T`. -/
theorem efregeAllRed_polySimulates_mresT_of_efrege_polyBounded
    (hEF : PropositionalEFregePolyBounded) :
    EFregeAllRedPolySimulatesMResT := by
  obtain ⟨c₀, k₀, hEF⟩ := hEF
  obtain ⟨K₀, hK⟩ := exists_gate_clause_bound
  let K_gate := 40 * (K₀ + 6)
  let S_c := 2560000 * K_gate + 320000 * c₀ * 50 ^ k₀ + 90000000
  refine ⟨2 * c₀ * 50 ^ k₀ + 2 + S_c + 6000000000 + 10000, 2 * k₀ + 4,
    fun n Φ hΦ lines hπ ↦ ?_⟩
  obtain ⟨hπT, hLenT, -⟩ := theorem_8 hΦ hπ
  let lines' := mresRToMResT Φ lines
  let steps := lines'.map MResRLine.step
  let U := univList Φ
  let r := U.length
  let m := lines'.length
  let M := 2 * r * m
  have hstepsLen : steps.length = m := by simp [steps, m]
  have hPrefLeN : Φ.prefixList.length ≤ n := by
    calc Φ.prefixList.length = Φ.prefixVars.length := (PCNF.prefixVars_length Φ).symm
      _ = Φ.prefixVars.toFinset.card := (List.toFinset_card_of_nodup hΦ.nodup_prefix).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have hrLeN : r ≤ n := le_trans (univList_length_le Φ) hPrefLeN
  have hpiv : ∀ i (hi : i < steps.length) a b x,
      steps[i]'hi = .resStep a b x → x ∈ Φ.prefixVars := by
    intro i hi a b x hst
    have hi' : i < m := by simpa [steps] using hi
    have hv := hπT.1 i hi'
    have hst' : (lines'[i]'hi').step = .resStep a b x := by simpa [steps] using hst
    rw [mresRLineValid_resStep_iff hst'] at hv
    exact PCNF.mem_prefixVars_iff.2 (Or.inl hv.2.2.2.2.1)
  have hValidBase := validQExts_buildTwoBitExts hpiv
  obtain ⟨Lgate, hLgate, hGateMem, hLgateLen⟩ := deriv_gateCNF_all hK Φ steps hpiv
  let s_u := c₀ * ((n + M) + (32 * r * m + 10)) ^ k₀
  let stepCertBound :=
    20 * (20 * (20 * (20 * (Lgate.length + s_u + 260) + 2) +
      20 * (20 * (Lgate.length + s_u + 260) + 2) + 3))
  have hPairCert : ∀ (i : Fin m) (ui : Fin r) (a b : ℕ) (x : Fin n),
      (lines'[i.1]'i.2).step = .resStep a b x → Φ.ltQ (U[ui.1]'ui.2) x →
      ∀ (prev : List (EFregeAllRed.QExtDef (Fin n))) (offset : ℕ),
        EFregeAllRed.ValidQExts Φ (prev ++ buildTwoBitExts Φ steps) →
        (∀ d ∈ prev ++ buildTwoBitExts Φ steps, d.idx < offset) →
        ∃ (addExts : List (EFregeAllRed.QExtDef (Fin n))) (offset' : ℕ),
          EFregeAllRed.ValidQExts Φ (addExts ++ (prev ++ buildTwoBitExts Φ steps)) ∧
          (∀ d ∈ addExts ++ (prev ++ buildTwoBitExts Φ steps), d.idx < offset') ∧
          addExts.length ≤ 2 * s_u ∧
          DerivableInSize
            (Φ.matrix.map liftClauseFormula ++
              (addExts ++ (prev ++ buildTwoBitExts Φ steps)).map EFregeAllRed.QExtDef.formula)
            (unionConsFormula r ui.1 a b) stepCertBound := by
    intro i ui a b x hst hgt prev offset hValidPrev hBdPrev
    have hv := hπT.1 i.1 i.2
    rw [mresRLineValid_resStep_iff hst] at hv
    obtain ⟨ha, hb, _, _, _, _, hStrat⟩ := hv.2.2
    have haM : a < m := Nat.lt_trans ha i.2
    have hbM : b < m := Nat.lt_trans hb i.2
    have hdaLt : defVarIdx r ui.1 a < M := defVarIdx_lt ui.2 haM
    have hdbLt : defVarIdx r ui.1 b < M := defVarIdx_lt ui.2 hbM
    have hvaLt : valVarIdx r ui.1 a < M := valVarIdx_lt ui.2 haM
    have hvbLt : valVarIdx r ui.1 b < M := valVarIdx_lt ui.2 hbM
    have hUnsat : ∀ (ba bb : Bool), ba ≠ bb →
        ¬ (gateCNF Φ steps ++
          [[(extFin n _ (defVarIdx r ui.1 a) (by rw [hstepsLen]; exact hdaLt), true)],
           [(extFin n _ (defVarIdx r ui.1 b) (by rw [hstepsLen]; exact hdbLt), true)],
           [(extFin n _ (valVarIdx r ui.1 a) (by rw [hstepsLen]; exact hvaLt), ba)],
           [(extFin n _ (valVarIdx r ui.1 b)
             (by rw [hstepsLen]; exact hvbLt), bb)]]).Satisfiable := by
      intro ba bb hne ⟨α, hα⟩
      rw [CNF.eval_eq_true_iff] at hα
      have hGateSat : (gateCNF Φ steps).eval α = true :=
        (CNF.eval_eq_true_iff _ _).2 fun c hc ↦ hα c (List.mem_append_left _ hc)
      have hall := eval_twoBitExts_of_gateCNF α hGateSat
      let σ : Fin n ⊕ ℕ → Bool := fun w ↦
        match w with
        | .inl v => α (origFin n (2 * r * steps.length) v)
        | .inr k => if hk : k < 2 * r * steps.length then α (extFin n _ k hk) else false
      have hEa := eval_twoBit_sound hΦ hπT.1 hall a haM ui
      have hEb := eval_twoBit_sound hΦ hπT.1 hall b hbM ui
      have hCons := ((hStrat (U[ui.1]'ui.2) (mem_univList_iff.1 (List.getElem_mem ui.2))).2
        hgt).1 (fun y ↦ σ (.inl y))
      have hLineEq : ∀ k (hk : k < m),
          ((lines'[k]'hk).strategy (U[ui.1]'ui.2)).eval =
            (lineTGraph Φ steps (U[ui.1]'ui.2) k (by simpa [steps] using hk)).eval := by
        intro k hk
        simp only [lines', mresRToMResT_getElem]
        congr 1
        apply lineTGraph_prefix_eq Φ (U[ui.1]'ui.2)
        intro j hj; simp [steps, lines']
      rw [show (tGraphRepr (Fin n)).eval = TGraph.eval from rfl,
        hLineEq a haM, hLineEq b hbM] at hCons
      have hdaT : σ (.inr (defVarIdx r ui.1 a)) = true := by
        have hc := hα _ (List.mem_append_right _ List.mem_cons_self)
        simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false,
          beq_iff_eq] at hc
        have hlt : defVarIdx r ui.1 a < 2 * r * steps.length := by rw [hstepsLen]; exact hdaLt
        simp only [σ, hlt, ↓reduceDIte]
        exact hc
      have hdbT : σ (.inr (defVarIdx r ui.1 b)) = true := by
        have hc := hα _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
        simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false,
          beq_iff_eq] at hc
        have hlt : defVarIdx r ui.1 b < 2 * r * steps.length := by rw [hstepsLen]; exact hdbLt
        simp only [σ, hlt, ↓reduceDIte]
        exact hc
      have hvaB : σ (.inr (valVarIdx r ui.1 a)) = ba := by
        have hc := hα _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false] at hc
        have hlt : valVarIdx r ui.1 a < 2 * r * steps.length := by rw [hstepsLen]; exact hvaLt
        simp only [σ, hlt, ↓reduceDIte]
        cases ba <;> simp_all
      have hvbB : σ (.inr (valVarIdx r ui.1 b)) = bb := by
        have hc := hα _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))))
        simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false] at hc
        have hlt : valVarIdx r ui.1 b < 2 * r * steps.length := by rw [hstepsLen]; exact hvbLt
        simp only [σ, hlt, ↓reduceDIte]
        cases bb <;> simp_all
      have haS : a < steps.length := by omega
      have hbS : b < steps.length := by omega
      dsimp only [U, r] at hEa hEb hdaT hdbT hvaB hvbB hCons
      cases hra : (lineTGraph Φ steps ((univList Φ)[ui.1]'ui.2) a haS).eval
          (fun y ↦ σ (.inl y)) with
      | none =>
        rw [hra] at hEa; dsimp only at hEa
        change σ (.inr (defVarIdx (univList Φ).length ui.1 a)) = false at hEa
        rw [hdaT] at hEa; cases hEa
      | some va =>
        rw [hra] at hEa; dsimp only at hEa
        cases hrb : (lineTGraph Φ steps ((univList Φ)[ui.1]'ui.2) b hbS).eval
            (fun y ↦ σ (.inl y)) with
        | none =>
          rw [hrb] at hEb; dsimp only at hEb
          change σ (.inr (defVarIdx (univList Φ).length ui.1 b)) = false at hEb
          rw [hdbT] at hEb; cases hEb
        | some vb =>
          rw [hrb] at hEb; dsimp only at hEb
          have hEaV : σ (.inr (valVarIdx (univList Φ).length ui.1 a)) = va := hEa.2
          have hEbV : σ (.inr (valVarIdx (univList Φ).length ui.1 b)) = vb := hEb.2
          have hvEq : va = vb := hCons va vb hra hrb
          exact hne (by rw [← hvaB, hEaV, hvEq, ← hEbV, hvbB])
    have hCnfBound : ∀ (ba bb : Bool),
        cnfSize (gateCNF Φ steps ++
          [[(extFin n _ (defVarIdx r ui.1 a) (by rw [hstepsLen]; exact hdaLt), true)],
           [(extFin n _ (defVarIdx r ui.1 b) (by rw [hstepsLen]; exact hdbLt), true)],
           [(extFin n _ (valVarIdx r ui.1 a) (by rw [hstepsLen]; exact hvaLt), ba)],
           [(extFin n _ (valVarIdx r ui.1 b) (by rw [hstepsLen]; exact hvbLt), bb)]]) ≤
          32 * r * m + 10 := by
      intro ba bb
      have hgs : cnfSize (gateCNF Φ steps) ≤ 32 * r * m + 1 := by
        simpa only [r, U, hstepsLen] using (cnfSize_gateCNF_le Φ steps).2
      simp only [cnfSize_eq_sum_add, List.map_append, List.sum_append, List.length_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil] at hgs ⊢
      omega
    have hRef01 : EFrege.RefutableInSize _ s_u :=
      (hEF _ _ (hUnsat true false (by decide))).mono (by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_left
        have h1 := hCnfBound true false
        have h2 : 2 * (univList Φ).length * steps.length = M := by simp [M, r, U, hstepsLen]
        omega)
    have hRef10 : EFrege.RefutableInSize _ s_u :=
      (hEF _ _ (hUnsat false true (by decide))).mono (by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_left
        have h1 := hCnfBound false true
        have h2 : 2 * (univList Φ).length * steps.length = M := by simp [M, r, U, hstepsLen]
        omega)
    obtain ⟨exts01, L01, hV01, hP01, hB01, hS01⟩ := hRef01
    obtain ⟨exts10, L10, hV10, hP10, hB10, hS10⟩ := hRef10
    let off1 := offset + maxExtIdx exts01 + 1
    let off2 := off1 + maxExtIdx exts10 + 1
    let s01 := shiftExts Φ (2 * r * steps.length) offset exts01
    let s10 := shiftExts Φ (2 * r * steps.length) off1 exts10
    have hBaseCov : ∀ k < 2 * r * steps.length,
        ∃ d ∈ prev ++ buildTwoBitExts Φ steps, d.idx = k := by
      intro k hk
      let q := k / 2
      have hk' : k < 2 * (r * steps.length) := by rw [← Nat.mul_assoc]; exact hk
      have hq : q < r * steps.length := by omega
      have hrPos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by rw [hr0] at hq; simp at hq
      let iIdx := q / r
      let uIdx := q % r
      have huLt : uIdx < r := Nat.mod_lt q hrPos
      have hiLt : iIdx < steps.length := Nat.div_lt_of_lt_mul hq
      have hmSpec := (mem_buildTwoBitExts_spec Φ steps).2 ⟨uIdx, huLt⟩ iIdx hiLt
      have hdiv : iIdx * r + uIdx = q := by
        simpa [iIdx, uIdx, Nat.mul_comm] using Nat.div_add_mod q r
      by_cases heven : k % 2 = 0
      · refine ⟨_, List.mem_append_right _ hmSpec.1, ?_⟩
        rw [defVarIdx_eq]; dsimp only [r, U] at hdiv ⊢; omega
      · refine ⟨_, List.mem_append_right _ hmSpec.2, ?_⟩
        rw [valVarIdx_eq]; dsimp only [r, U] at hdiv ⊢; omega
    have hVal1 := validQExts_shiftExts_append hValidPrev hBdPrev hBaseCov hV01
    have hBd1 : ∀ d ∈ s01 ++ (prev ++ buildTwoBitExts Φ steps), d.idx < off1 := by
      intro d hd
      rcases List.mem_append.1 hd with h1 | h2
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h1
        have := idx_le_maxExtIdx he; dsimp only; omega
      · have := hBdPrev d h2; omega
    have hVal2 := validQExts_shiftExts_append hVal1 hBd1
      (fun k hk ↦ let ⟨d, hd, hEq⟩ := hBaseCov k hk; ⟨d, List.mem_append_right _ hd, hEq⟩) hV10
    have hBd2 : ∀ d ∈ (s10 ++ s01) ++ (prev ++ buildTwoBitExts Φ steps), d.idx < off2 := by
      intro d hd
      rw [List.append_assoc] at hd
      rcases List.mem_append.1 hd with h1 | h2
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h1
        have := idx_le_maxExtIdx he; dsimp only; omega
      · have := hBd1 d h2; omega
    let Γall := Φ.matrix.map liftClauseFormula ++
      ((s10 ++ s01) ++ (prev ++ buildTwoBitExts Φ steps)).map EFregeAllRed.QExtDef.formula
    have hLgateAll : Frege.IsProof Γall Lgate :=
      hLgate.mono fun φ hφ ↦ List.mem_append_right _ (by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hφ
        exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_append_right _ hd)))
    have hRep01 := replay_unit_efrege_refutation (s := s_u) hLgateAll hGateMem
      (by rw [hstepsLen]; exact hdaLt) (by rw [hstepsLen]; exact hdbLt)
      (by rw [hstepsLen]; exact hvaLt) (by rw [hstepsLen]; exact hvbLt)
      hP01 hB01 (by omega)
      (fun d hd ↦ List.mem_append_right _ (List.mem_map_of_mem
        (List.mem_append_left _ (List.mem_append_right _ hd))))
    have hRep10 := replay_unit_efrege_refutation (s := s_u) hLgateAll hGateMem
      (by rw [hstepsLen]; exact hdaLt) (by rw [hstepsLen]; exact hdbLt)
      (by rw [hstepsLen]; exact hvaLt) (by rw [hstepsLen]; exact hvbLt)
      hP10 hB10 (by omega)
      (fun d hd ↦ List.mem_append_right _ (List.mem_map_of_mem
        (List.mem_append_left _ (List.mem_append_left _ hd))))
    have hRep01' : DerivableInSize
        (Γall ++ [dAtom r ui.1 a, dAtom r ui.1 b, vAtom r ui.1 a,
          Proposition.neg (vAtom r ui.1 b)]) ⊥ (Lgate.length + s_u + 260) := hRep01
    have hRep10' : DerivableInSize
        (Γall ++ [dAtom r ui.1 a, dAtom r ui.1 b, Proposition.neg (vAtom r ui.1 a),
          vAtom r ui.1 b]) ⊥ (Lgate.length + s_u + 260) := hRep10
    have hImpl1 : DerivableInSize (((Γall ++ [dAtom r ui.1 a]) ++ [dAtom r ui.1 b]) ++
        [vAtom r ui.1 a]) (vAtom r ui.1 b) (20 * (Lgate.length + s_u + 260) + 2) := by
      apply derivByContra
      exact derivMonoHyp hRep01' fun φ hφ ↦ by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ ⊢
        rcases hφ with hγ | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl (Or.inl (Or.inl hγ)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
        · exact Or.inl (Or.inl (Or.inr rfl))
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr rfl
    have hImpl2 : DerivableInSize (((Γall ++ [dAtom r ui.1 a]) ++ [dAtom r ui.1 b]) ++
        [vAtom r ui.1 b]) (vAtom r ui.1 a) (20 * (Lgate.length + s_u + 260) + 2) := by
      apply derivByContra
      exact derivMonoHyp hRep10' fun φ hφ ↦ by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ ⊢
        rcases hφ with hγ | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl (Or.inl (Or.inl hγ)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
        · exact Or.inl (Or.inl (Or.inr rfl))
        · exact Or.inr rfl
        · exact Or.inl (Or.inr rfl)
    refine ⟨s10 ++ s01, off2, by simpa only [List.append_assoc] using hVal2, hBd2, ?_,
      derivDeduct (derivDeduct (derivIffI hImpl1 hImpl2))⟩
    simp only [s10, s01, shiftExts, List.length_append, List.length_map]
    omega
  let pairs : List (Fin m × Fin r) :=
    (List.finRange m).flatMap fun i ↦ (List.finRange r).map fun ui ↦ (i, ui)
  have hpairsLen : pairs.length = m * r := by
    simp [pairs, List.length_flatMap, List.map_const', List.sum_replicate, nsmul_eq_mul]
  have hFold : ∀ ps : List (Fin m × Fin r),
      ∃ (auxExts : List (EFregeAllRed.QExtDef (Fin n))) (offset : ℕ)
        (Lcert : List (Formula (Fin n ⊕ ℕ))),
        EFregeAllRed.ValidQExts Φ (auxExts ++ buildTwoBitExts Φ steps) ∧
        (∀ d ∈ auxExts ++ buildTwoBitExts Φ steps, d.idx < offset) ∧
        auxExts.length ≤ ps.length * (2 * s_u) ∧
        Frege.IsProof
          (Φ.matrix.map liftClauseFormula ++
            (auxExts ++ buildTwoBitExts Φ steps).map EFregeAllRed.QExtDef.formula) Lcert ∧
        Lcert.length ≤ ps.length * stepCertBound ∧
        ∀ p ∈ ps, ∀ a b x, (lines'[p.1.1]'p.1.2).step = .resStep a b x →
          Φ.ltQ (U[p.2.1]'p.2.2) x → unionConsFormula r p.2.1 a b ∈ Lcert := by
    intro ps
    induction ps with
    | nil =>
      refine ⟨[], 2 * r * steps.length, [], hValidBase, fun d hd ↦
        (mem_buildTwoBitExts_spec Φ steps).1 d hd, by simp, .nil, by simp, fun _ h ↦ by cases h⟩
    | cons p ps ih =>
      obtain ⟨aux, off, Lc, hV, hBd, hAuxLen, hLc, hLcLen, hMem⟩ := ih
      rcases hst : (lines'[p.1.1]'p.1.2).step with c | ⟨a, b, x⟩
      · refine ⟨aux, off, Lc, hV, hBd, by simp only [List.length_cons]; nlinarith, hLc,
          by simp only [List.length_cons]; nlinarith, fun q hq a' b' x' hst' hgt' ↦ ?_⟩
        rcases List.mem_cons.1 hq with rfl | hq'
        · rw [hst] at hst'; cases hst'
        · exact hMem q hq' a' b' x' hst' hgt'
      · by_cases hgt : Φ.ltQ (U[p.2.1]'p.2.2) x
        · obtain ⟨addE, off', hV', hBd', hAddLen, Lnew, hLnew, hInNew, hLenNew⟩ :=
            hPairCert p.1 p.2 a b x hst hgt aux off hV hBd
          have hSub : Φ.matrix.map liftClauseFormula ++
              (aux ++ buildTwoBitExts Φ steps).map EFregeAllRed.QExtDef.formula ⊆
              Φ.matrix.map liftClauseFormula ++
                ((addE ++ aux) ++ buildTwoBitExts Φ steps).map EFregeAllRed.QExtDef.formula := by
            intro φ hφ
            rcases List.mem_append.1 hφ with h1 | h2
            · exact List.mem_append_left _ h1
            · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h2
              exact List.mem_append_right _
                (List.mem_map_of_mem (by rw [List.append_assoc]; exact List.mem_append_right _ hd))
          refine ⟨addE ++ aux, off', Lnew ++ Lc,
            by simpa only [List.append_assoc] using hV',
            by simpa only [List.append_assoc] using hBd',
            by simp only [List.length_append, List.length_cons]; nlinarith,
            (hLc.mono hSub).append (by simpa only [List.append_assoc] using hLnew),
            by simp only [List.length_append, List.length_cons]; nlinarith,
            fun q hq a' b' x' hst' hgt' ↦ ?_⟩
          rcases List.mem_cons.1 hq with rfl | hq'
          · rw [hst] at hst'; cases hst'
            exact List.mem_append_left _ hInNew
          · exact List.mem_append_right _ (hMem q hq' a' b' x' hst' hgt')
        · refine ⟨aux, off, Lc, hV, hBd, by simp only [List.length_cons]; nlinarith, hLc,
            by simp only [List.length_cons]; nlinarith, fun q hq a' b' x' hst' hgt' ↦ ?_⟩
          rcases List.mem_cons.1 hq with rfl | hq'
          · rw [hst] at hst'; cases hst'; exact absurd hgt' hgt
          · exact hMem q hq' a' b' x' hst' hgt'
  obtain ⟨auxExts, -, Lcert, hVcert, -, hAuxLen, hLcert, hLcertLen, hCertMem⟩ := hFold pairs
  have hcert : HasConsistencyCert Φ lines' auxExts (m * r * stepCertBound) := by
    refine ⟨hVcert, Lcert, hLcert, by rw [hpairsLen] at hLcertLen; exact hLcertLen,
      fun i hi a b x hst ui hgt ↦ hCertMem (⟨i, hi⟩, ui) ?_ a b x hst hgt⟩
    simp [pairs]
  have hRefFinal := theorem_simulation_certified hΦ hπT hcert
  set B := n + cnfSize Φ.matrix + lines.length
  have hBpos : 1 ≤ B := Nat.le_trans (cnfSize_pos Φ.matrix) (by omega)
  have hmEq : m = lines.length := hLenT
  have hmLeB : m ≤ B := by omega
  have hrLeB : r ≤ B := by omega
  have hnLeB : n ≤ B := by omega
  have hPrefLeB : Φ.prefixList.length ≤ B := le_trans hPrefLeN hnLeB
  have hLgateRM : Lgate.length ≤ 8 * K_gate * (r * m) := by
    have hg : (gateCNF Φ steps).length ≤ 8 * r * m := by
      simpa only [r, U, hstepsLen] using (cnfSize_gateCNF_le Φ steps).1
    calc Lgate.length ≤ K_gate * (gateCNF Φ steps).length := hLgateLen
      _ ≤ K_gate * (8 * r * m) := Nat.mul_le_mul_left K_gate hg
      _ = 8 * K_gate * (r * m) := by ring
  have hAuxRM : auxExts.length ≤ m * r * (2 * s_u) := by
    simpa only [hpairsLen] using hAuxLen
  exact hRefFinal.mono (converse_poly_domination hBpos hnLeB hrLeB hmLeB hPrefLeB hLgateRM hAuxRM)

end ConverseDirection

/-! ### Part 2: Exact Proof-Complexity Equivalence Theorems -/

section Equivalences

/-- **Exact Proof-Complexity Equivalence (`MRes-T`)**: `eFrege+∀red` polynomially simulates
`MRes-T` if and only if propositional Extended Frege is polynomially bounded on all unsatisfiable
CNFs. -/
theorem efregeAllRed_polySimulates_mresT_iff_efrege_polyBounded :
    EFregeAllRedPolySimulatesMResT ↔ PropositionalEFregePolyBounded :=
  ⟨efrege_polyBounded_of_efregeAllRed_polySimulates_mresT,
   efregeAllRed_polySimulates_mresT_of_efrege_polyBounded⟩

/-- **Exact Proof-Complexity Equivalence (`MRes-R`)**: `eFrege+∀red` polynomially simulates every
proof system in the `MRes-R` family if and only if propositional Extended Frege is polynomially
bounded on all unsatisfiable CNFs. -/
theorem efregeAllRed_polySimulates_mresR_iff_efrege_polyBounded :
    EFregeAllRedPolySimulatesMResR ↔ PropositionalEFregePolyBounded := by
  constructor
  · intro hR
    apply efrege_polyBounded_of_efregeAllRed_polySimulates_mresT
    exact hR (fun n ↦ tGraphRepr (Fin n))
  · intro hEF R
    obtain ⟨c, k, hT⟩ := efregeAllRed_polySimulates_mresT_of_efrege_polyBounded hEF
    refine ⟨c, k, fun n Φ hΦ lines hπ ↦ ?_⟩
    obtain ⟨hπT, hlen, -⟩ := theorem_8 hΦ hπ
    simpa only [hlen] using hT n Φ hΦ (mresRToMResT Φ lines) hπT

end Equivalences

end Papers.arxiv_2112_11044
