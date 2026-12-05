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

public import Papers.arxiv_2112_11044.EFregeSimulation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.3 Barrier Analysis: 1-Bit Counterexample and Barrier QBF `Φ_ψ`

This module establishes the first half of the exact proof-complexity barrier governing Section 5.3
of `arXiv:2112.11044` (`samplepaper.tex:804-913`):

1. **Unconditional 1-bit counterexample (`ind2_oneBit_counterexample`)**: refutes the claim in
   `Induction 2` case (iii) (`samplepaper.tex:872-874`) that under a single-bit encoding
   `Option Bool → Bool` of `T`-nodes, disagreement `s^u_{i, r(u,i)} ≠ s^u_{i, r(u,j)}` at a
   `#`-union step only occurs when `T^u_j` is syntactically trivial (`*`).
2. **Barrier QBF family `barrierQBF` (`Φ_ψ`)**: for any propositional CNF `ψ` on `Fin n`,
   constructs a well-formed prenex QBF `Φ_ψ = ∃ x_0…x_{n-1} ∀ u ∃ y_0…y_k` of linear size
   `O(|ψ|)` such that:
   - `Φ_ψ.IsFalse ↔ ¬ ψ.Satisfiable` (`barrierQBF_isFalse_iff`),
   - whenever `¬ ψ.Satisfiable`, `Φ_ψ` admits a valid linear-size `MRes-T` refutation of at most
     `3 * cnfSize ψ` lines (`barrierQBF_mresT_refutation`).

The Expansion-Projection Theorem (`efregeAllRed_barrierQBF_to_efrege`) lives in
`Papers.arxiv_2112_11044.EFregeProjection`, the full biconditional equivalence
(`EFregeAllRedPolySimulatesMResT ↔ PropositionalEFregePolyBounded`) lives in
`Papers.arxiv_2112_11044.EFregeEquiv`, and the unconditional polynomial simulation of
select-isomorphic `MRes-T` lives in `Papers.arxiv_2112_11044.EFregeIsoSelect`.

## Main definitions

- `Papers.arxiv_2112_11044.BarrierVar`: variable type `∃ x ∀ u ∃ y` for `Φ_ψ`.
- `Papers.arxiv_2112_11044.cleanCNF`: tautology-stripped, deduplicated CNF preprocessing.
- `Papers.arxiv_2112_11044.barrierQBF`: the linear-size barrier QBF `Φ_ψ`.

## Main results

- `Papers.arxiv_2112_11044.ind2_oneBit_counterexample`: unconditional counterexample to the
  1-bit `Induction 2` case (iii) reduction.
- `Papers.arxiv_2112_11044.barrierQBF_mresT_refutation`: linear-size `MRes-T` refutation of
  `Φ_ψ` for any unsatisfiable CNF `ψ`.
- `Papers.arxiv_2112_11044.barrierQBF_isFalse_iff`: `Φ_ψ` is false iff `ψ` is unsatisfiable.
-/

public section

namespace Papers.arxiv_2112_11044

open Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula

universe u v

/-! ### Part 1: Unconditional 1-Bit Counterexample to `Induction 2` Case (iii) -/

section OneBitCounterexample

/-- **Counterexample to `Induction 2` case (iii) (`samplepaper.tex:872-874`)**: for any two
consistent partial strategies `H₁, H₂` such that `H₁ α₀ = some false`, `H₁ α₁ = none`,
`H₂ α₀ = none`, `H₂ α₁ = some true` (hence neither `H₁` nor `H₂` is constantly `none`/`*`),
and for **any** 1-bit Boolean encoding `enc : Option Bool → Bool` separating `some false` and
`some true`, the merged strategy `H₁ ∘ H₂` strictly disagrees with at least one parent under `enc`
at an input where that parent evaluates to `none` — even though both parents are non-trivial. -/
theorem ind2_oneBit_counterexample {V : Type v}
    {H₁ H₂ : (V → Bool) → Option Bool} {α₀ α₁ : V → Bool}
    (h10 : H₁ α₀ = some false) (h11 : H₁ α₁ = none)
    (h20 : H₂ α₀ = none) (h21 : H₂ α₁ = some true)
    (enc : Option Bool → Bool) (hsep : enc (some false) ≠ enc (some true)) :
    (∃ α, H₁ α ≠ none) ∧
    (∃ α, H₂ α ≠ none) ∧
    (enc (Strategy.union H₁ H₂ α₁) ≠ enc (H₁ α₁) ∨
     enc (Strategy.union H₁ H₂ α₀) ≠ enc (H₂ α₀)) := by
  refine ⟨⟨α₀, by simp [h10]⟩, ⟨α₁, by simp [h21]⟩, ?_⟩
  have hu0 : Strategy.union H₁ H₂ α₀ = some false := by simp [Strategy.union_apply, h10]
  have hu1 : Strategy.union H₁ H₂ α₁ = some true := by simp [Strategy.union_apply, h11, h21]
  rw [hu0, hu1, h11, h20]
  cases hN : enc none <;> cases hF : enc (some false) <;> cases hT : enc (some true) <;>
    simp_all

/-- Concrete instantiation of `ind2_oneBit_counterexample` on a valid 2-branch `#`-union step
over `Bool`: `H₁(false) = 0, H₁(true) = *` and `H₂(false) = *, H₂(true) = 1`. -/
theorem ind2_oneBit_counterexample_concrete (enc : Option Bool → Bool)
    (hsep : enc (some false) ≠ enc (some true)) :
    let H₁ : (Unit → Bool) → Option Bool := fun α ↦ if α () then none else some false
    let H₂ : (Unit → Bool) → Option Bool := fun α ↦ if α () then some true else none
    Strategy.Consistent H₁ H₂ ∧
    (∃ α, H₁ α ≠ none) ∧
    (∃ α, H₂ α ≠ none) ∧
    (∃ α, enc (Strategy.union H₁ H₂ α) ≠ enc (H₁ α) ∨
          enc (Strategy.union H₁ H₂ α) ≠ enc (H₂ α)) := by
  intro H₁ H₂
  have hcons : Strategy.Consistent H₁ H₂ := fun α ↦ by
    cases h : α () <;> simp [H₁, H₂, h]
  have hce := ind2_oneBit_counterexample
    (α₀ := fun _ ↦ false) (α₁ := fun _ ↦ true)
    (H₁ := H₁) (H₂ := H₂) rfl rfl rfl rfl enc hsep
  refine ⟨hcons, hce.1, hce.2.1, ?_⟩
  rcases hce.2.2 with h1 | h2
  · exact ⟨fun _ ↦ true, Or.inl h1⟩
  · exact ⟨fun _ ↦ false, Or.inr h2⟩

end OneBitCounterexample

/-! ### Part 2: Preprocessing (`cleanCNF`) and Barrier QBF `Φ_ψ` -/

section BarrierQBF

/-- Boolean non-tautologicality check for a clause over `Fin n`. -/
@[expose] def isNonTautFin (n : ℕ) (c : Clause (Fin n)) : Bool :=
  !((List.finRange n).any fun i ↦ decide ((i, true) ∈ c) && decide ((i, false) ∈ c))

/-- `isNonTautFin n c = true` iff `ClauseNonTautological c`. -/
theorem isNonTautFin_eq_true_iff {n : ℕ} {c : Clause (Fin n)} :
    isNonTautFin n c = true ↔ ClauseNonTautological c := by
  simp only [isNonTautFin, Bool.not_eq_true', List.any_eq_false, List.mem_finRange, true_implies,
    Bool.and_eq_true, decide_eq_true_eq, clauseNonTautological_iff]

/-- Remove tautological clauses and deduplicate literals in every remaining clause of `ψ`. -/
@[expose] def cleanCNF (n : ℕ) (ψ : CNF (Fin n)) : CNF (Fin n) :=
  (ψ.filter (isNonTautFin n)).map List.dedup

/-- Every clause of `cleanCNF n ψ` is non-tautological. -/
theorem cleanCNF_nonTaut {n : ℕ} {ψ : CNF (Fin n)} {c : Clause (Fin n)}
    (hc : c ∈ cleanCNF n ψ) : ClauseNonTautological c := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  have hnt := isNonTautFin_eq_true_iff.1 (List.mem_filter.1 hd).2
  exact hnt.subset fun l hl ↦ List.mem_dedup.1 hl

/-- Every clause of `cleanCNF n ψ` has no duplicate literals. -/
theorem cleanCNF_nodup {n : ℕ} {ψ : CNF (Fin n)} {c : Clause (Fin n)}
    (hc : c ∈ cleanCNF n ψ) : c.Nodup := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hc
  exact List.nodup_dedup _

/-- `cleanCNF n ψ` evaluates identically to `ψ` under every assignment. -/
theorem eval_cleanCNF {n : ℕ} (ψ : CNF (Fin n)) (σ : Fin n → Bool) :
    (cleanCNF n ψ).eval σ = ψ.eval σ := by
  apply Bool.eq_iff_iff.2
  simp only [CNF.eval_eq_true_iff, cleanCNF, List.mem_map, List.mem_filter]
  constructor
  · intro h c hc
    by_cases hnt : isNonTautFin n c = true
    · have hded := h c.dedup ⟨c, ⟨hc, hnt⟩, rfl⟩
      rw [Clause.eval_eq_true_iff] at hded ⊢
      obtain ⟨l, hl, hval⟩ := hded
      exact ⟨l, List.mem_dedup.1 hl, hval⟩
    · have htaut : ¬ ClauseNonTautological c := fun h ↦ hnt (isNonTautFin_eq_true_iff.2 h)
      rw [clauseNonTautological_iff] at htaut
      push Not at htaut
      obtain ⟨x, ht, hf⟩ := htaut
      rw [Clause.eval_eq_true_iff]
      cases hσ : σ x
      · exact ⟨(x, false), hf, by simp [hσ]⟩
      · exact ⟨(x, true), ht, by simp [hσ]⟩
  · rintro h _ ⟨c, ⟨hc, -⟩, rfl⟩
    have hcT := h c hc
    rw [Clause.eval_eq_true_iff] at hcT ⊢
    obtain ⟨l, hl, hval⟩ := hcT
    exact ⟨l, List.mem_dedup.2 hl, hval⟩

/-- `cleanCNF n ψ` preserves satisfiability. -/
theorem cleanCNF_satisfiable_iff {n : ℕ} (ψ : CNF (Fin n)) :
    (cleanCNF n ψ).Satisfiable ↔ ψ.Satisfiable := by
  simp only [CNF.Satisfiable, eval_cleanCNF]

/-- `cleanCNF n ψ` does not increase `cnfSize`. -/
theorem cnfSize_cleanCNF_le {n : ℕ} (ψ : CNF (Fin n)) :
    cnfSize (cleanCNF n ψ) ≤ cnfSize ψ := by
  have hsum : ∀ l : CNF (Fin n),
      (((l.filter (isNonTautFin n)).map List.dedup).map List.length).sum ≤
        (l.map List.length).sum := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      simp only [List.filter_cons]
      split_ifs
      · simp only [List.map_cons, List.sum_cons]
        have hded : c.dedup.length ≤ c.length := (List.dedup_sublist c).length_le
        omega
      · simp only [List.map_cons, List.sum_cons]; omega
  have hlen : (cleanCNF n ψ).length ≤ ψ.length := by
    simp only [cleanCNF, List.length_map]
    exact List.length_filter_le _ _
  have h1 := hsum ψ
  simp only [cnfSize_eq_sum_add, cleanCNF] at hlen h1 ⊢
  omega

/-- Every clause formula of `cleanCNF n ψ` is literally equal to a clause formula of `ψ`. -/
theorem mem_cleanCNF_toFormula_mem {n : ℕ} {ψ : CNF (Fin n)} {c : Clause (Fin n)}
    (hc : c ∈ cleanCNF n ψ) :
    liftClauseFormula c ∈ ψ.map liftClauseFormula := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  have hdMem : d ∈ ψ := (List.mem_filter.1 hd).1
  rw [liftClauseFormula_dedup]
  exact List.mem_map_of_mem hdMem

/-- Variables of the barrier QBF `Φ_ψ`: `∃ x_0…x_{n-1} ∀ u ∃ y_0…y_k`. -/
inductive BarrierVar (n k : ℕ) where
  /-- Outer existential variable `x_i`. -/
  | x (i : Fin n)
  /-- Unique universal variable `u`. -/
  | u
  /-- Inner existential chain variable `y_j` (`0 ≤ j ≤ k`). -/
  | y (j : Fin (k + 1))
  deriving DecidableEq

/-- Explicit bijection `BarrierVar n k ≃ Fin (n + k + 2)` for encoding `Φ_ψ` on `Fin N`. -/
@[expose] def barrierVarEquiv (n k : ℕ) : BarrierVar n k ≃ Fin (n + k + 2) where
  toFun
    | .x i => ⟨i.1, by omega⟩
    | .u => ⟨n, by omega⟩
    | .y j => ⟨n + 1 + j.1, by omega⟩
  invFun m :=
    if h1 : m.1 < n then .x ⟨m.1, h1⟩
    else if h2 : m.1 = n then .u
    else .y ⟨m.1 - (n + 1), by omega⟩
  left_inv v := by
    cases v with
    | x i => simp [i.2]
    | u => simp
    | y j =>
      have h1 : ¬ n + 1 + j.1 < n := by omega
      have h2 : n + 1 + j.1 ≠ n := by omega
      simp [h1, h2]
  right_inv m := by
    by_cases h1 : m.1 < n
    · simp [h1]
    · by_cases h2 : m.1 = n
      · ext; simp [h2]
      · ext; simp [h1, h2]; omega

/-- Base clause `C_base = y_k ∨ u`. -/
@[expose] def barrierCBase (n k : ℕ) : Clause (BarrierVar n k) :=
  [(.y ⟨k, Nat.lt_succ_self k⟩, true), (.u, true)]

/-- `(y_k, true)` occurs in `barrierCBase n k`. -/
@[simp] theorem mem_barrierCBase_y (n k : ℕ) :
    (.y ⟨k, Nat.lt_succ_self k⟩, true) ∈ barrierCBase n k := by simp [barrierCBase]

/-- `(u, true)` occurs in `barrierCBase n k`. -/
@[simp] theorem mem_barrierCBase_u (n k : ℕ) :
    (.u, true) ∈ barrierCBase n k := by simp [barrierCBase]

/-- Clause `Q_j = y_j ∨ D_j` (lifting literals of `D_j = ψ[j]` to `.x`). -/
@[expose] def barrierQ (n : ℕ) (ψ : CNF (Fin n)) (j : Fin ψ.length) :
    Clause (BarrierVar n ψ.length) :=
  (.y ⟨j.1, Nat.lt_succ_of_lt j.2⟩, true) :: (ψ[j.1]'j.2).map fun l ↦ (.x l.1, l.2)

/-- `(y_j, true)` occurs in `barrierQ n ψ j`. -/
@[simp] theorem mem_barrierQ_y (n : ℕ) (ψ : CNF (Fin n)) (j : Fin ψ.length) :
    (.y ⟨j.1, Nat.lt_succ_of_lt j.2⟩, true) ∈ barrierQ n ψ j := by simp [barrierQ]

/-- Distinct literal count of `barrierQ n ψ j` exceeds that of `ψ[j]` by at most `1`. -/
theorem barrierQ_dedup_length_le (n : ℕ) (ψ : CNF (Fin n)) (j : Fin ψ.length) :
    (barrierQ n ψ j).dedup.length ≤ (ψ[j.1]'j.2).dedup.length + 1 := by
  have h1 : (barrierQ n ψ j).toFinset.card ≤
      ((ψ[j.1]'j.2).map fun l ↦ (BarrierVar.x (k := ψ.length) l.1, l.2)).toFinset.card + 1 := by
    simp [barrierQ, List.toFinset_cons]
  have hsubIm :
      ((ψ[j.1]'j.2).map fun l ↦ (BarrierVar.x (k := ψ.length) l.1, l.2)).toFinset ⊆
        (ψ[j.1]'j.2).toFinset.image (fun l ↦ (BarrierVar.x (k := ψ.length) l.1, l.2)) := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image] at hx ⊢
    exact hx
  have hmap := (Finset.card_le_card hsubIm).trans Finset.card_image_le
  simp only [List.card_toFinset] at h1 hmap
  omega

/-- Clause `P_{j, l} = ¬y_{j+1} ∨ y_j ∨ ¬l`. -/
@[expose] def barrierP (n : ℕ) (ψ : CNF (Fin n)) (j : Fin ψ.length) (l : Literal (Fin n)) :
    Clause (BarrierVar n ψ.length) :=
  [(.y ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, false),
   (.y ⟨j.1, Nat.lt_succ_of_lt j.2⟩, true),
   (.x l.1, !l.2)]

/-- `(y_j, true)` occurs in `barrierP n ψ j l`. -/
@[simp] theorem mem_barrierP_y (n : ℕ) (ψ : CNF (Fin n)) (j : Fin ψ.length)
    (l : Literal (Fin n)) :
    (.y ⟨j.1, Nat.lt_succ_of_lt j.2⟩, true) ∈ barrierP n ψ j l := by simp [barrierP]

/-- `(y_{j+1}, false)` occurs in `barrierP n ψ j l`. -/
@[simp] theorem mem_barrierP_y_succ (n : ℕ) (ψ : CNF (Fin n)) (j : Fin ψ.length)
    (l : Literal (Fin n)) :
    (.y ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, false) ∈ barrierP n ψ j l := by simp [barrierP]

/-- Final clause `F_fin = ¬y_0 ∨ ¬u`. -/
@[expose] def barrierFFin (n k : ℕ) : Clause (BarrierVar n k) :=
  [(.y ⟨0, Nat.zero_lt_succ k⟩, false), (.u, false)]

/-- `(u, false)` occurs in `barrierFFin n k`. -/
@[simp] theorem mem_barrierFFin_u (n k : ℕ) :
    (.u, false) ∈ barrierFFin n k := by simp [barrierFFin]

/-- `(y_0, false)` occurs in `barrierFFin n k`. -/
theorem mem_barrierFFin_y (n k : ℕ) :
    (.y ⟨0, Nat.zero_lt_succ k⟩, false) ∈ barrierFFin n k := by simp [barrierFFin]

/-- The **Barrier QBF `Φ_ψ`** (`∃ x_0…x_{n-1} ∀ u ∃ y_0…y_k`) constructed from a propositional
CNF `ψ` on `Fin n`. -/
@[expose] def barrierQBF (n : ℕ) (ψ : CNF (Fin n)) : PCNF (BarrierVar n ψ.length) where
  prefixList :=
    ((List.finRange n).map fun i ↦ (BarrierVar.x i, true)) ++
    [(BarrierVar.u, false)] ++
    ((List.finRange (ψ.length + 1)).map fun j ↦ (BarrierVar.y j, true))
  matrix :=
    [barrierCBase n ψ.length] ++
    ((List.finRange ψ.length).flatMap fun j ↦
      barrierQ n ψ j :: (ψ[j.1]'j.2).map (barrierP n ψ j)) ++
    [barrierFFin n ψ.length]

section BarrierProperties

variable {n : ℕ} {ψ : CNF (Fin n)}

/-- Prefix length of `barrierQBF n ψ` is `n + ψ.length + 2`. -/
@[simp] theorem barrierQBF_prefixList_length :
    (barrierQBF n ψ).prefixList.length = n + ψ.length + 2 := by
  simp [barrierQBF]; omega

/-- Every `BarrierVar` belongs to `(barrierQBF n ψ).prefixVars`. -/
theorem mem_barrierQBF_prefixVars (v : BarrierVar n ψ.length) :
    v ∈ (barrierQBF n ψ).prefixVars := by
  simp only [PCNF.prefixVars_eq_map, barrierQBF, List.map_append, List.map_map, List.map_cons,
    List.map_nil, Function.comp_def, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false]
  cases v with
  | x i => exact Or.inl (Or.inl ⟨i, rfl⟩)
  | u => exact Or.inl (Or.inr rfl)
  | y j => exact Or.inr ⟨j, rfl⟩

/-- `v` is universal in `barrierQBF n ψ` iff `v = .u`. -/
@[simp] theorem barrierQBF_isUniversal_iff {v : BarrierVar n ψ.length} :
    (barrierQBF n ψ).isUniversal v ↔ v = .u := by
  simp [PCNF.isUniversal_iff_mem, barrierQBF]

/-- `v` is existential in `barrierQBF n ψ` iff `v ≠ .u`. -/
@[simp] theorem barrierQBF_isExistential_iff {v : BarrierVar n ψ.length} :
    (barrierQBF n ψ).isExistential v ↔ v ≠ .u := by
  simp only [PCNF.isExistential_iff_mem, barrierQBF, List.mem_append, List.mem_map,
    List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    and_true]
  cases v <;> simp

private theorem barrierQBF_prefixVars_eq :
    (barrierQBF n ψ).prefixVars =
      (List.finRange n).map (BarrierVar.x (k := ψ.length)) ++
        (.u :: (List.finRange (ψ.length + 1)).map (BarrierVar.y (n := n))) := by
  simp [PCNF.prefixVars_eq_map, barrierQBF, List.map_map, Function.comp_def, List.append_assoc]

/-- Exact prefix index of every variable in `barrierQBF n ψ`. -/
theorem barrierQBF_varIndex_x (i : Fin n) :
    (barrierQBF n ψ).varIndex (.x i) = i.1 := by
  set X := (List.finRange n).map (BarrierVar.x (k := ψ.length))
  have hxMem : BarrierVar.x i ∈ X := List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩
  rw [PCNF.varIndex_eq_idxOf, barrierQBF_prefixVars_eq, List.idxOf_append_of_mem hxMem]
  have hXnd : X.Nodup := (List.nodup_finRange n).map (fun _ _ h ↦ by cases h; rfl)
  have hget : X[i.1]'(by simp [X]) = BarrierVar.x i := by simp [X]
  have hidxLt : X.idxOf (BarrierVar.x i) < X.length := List.idxOf_lt_length_iff.2 hxMem
  exact (List.Nodup.getElem_inj_iff hXnd (i := X.idxOf (BarrierVar.x i)) (j := i.1)).1
    (by rw [List.getElem_idxOf hidxLt, hget])

theorem barrierQBF_varIndex_u :
    (barrierQBF n ψ).varIndex .u = n := by
  set X := (List.finRange n).map (BarrierVar.x (k := ψ.length))
  have huNotX : BarrierVar.u ∉ X := by
    simp only [X, List.mem_map, List.mem_finRange, true_and, not_exists]
    intro _ h; cases h
  rw [PCNF.varIndex_eq_idxOf, barrierQBF_prefixVars_eq, List.idxOf_append_of_notMem huNotX]
  simp [X]

theorem barrierQBF_varIndex_y (j : Fin (ψ.length + 1)) :
    (barrierQBF n ψ).varIndex (.y j) = n + 1 + j.1 := by
  set X := (List.finRange n).map (BarrierVar.x (k := ψ.length))
  set Y := (List.finRange (ψ.length + 1)).map (BarrierVar.y (n := n))
  have hyNotX : BarrierVar.y j ∉ X := by
    simp only [X, List.mem_map, List.mem_finRange, true_and, not_exists]
    intro _ h; cases h
  have hYnd : Y.Nodup := (List.nodup_finRange _).map (fun _ _ h ↦ by cases h; rfl)
  have hyMem : BarrierVar.y j ∈ Y := List.mem_map.2 ⟨j, List.mem_finRange _, rfl⟩
  have hget : Y[j.1]'(by simp [Y]) = BarrierVar.y j := by simp [Y]
  have hidxLt : Y.idxOf (BarrierVar.y j) < Y.length := List.idxOf_lt_length_iff.2 hyMem
  have hidx : Y.idxOf (BarrierVar.y j) = j.1 :=
    (List.Nodup.getElem_inj_iff hYnd (i := Y.idxOf (BarrierVar.y j)) (j := j.1)).1
      (by rw [List.getElem_idxOf hidxLt, hget])
  rw [PCNF.varIndex_eq_idxOf, barrierQBF_prefixVars_eq, List.idxOf_append_of_notMem hyNotX,
    List.idxOf_cons_ne _ ((by intro h; cases h) : BarrierVar.u ≠ BarrierVar.y j), hidx]
  simp only [X, List.length_map, List.length_finRange]; omega

/-- `x_i < u < y_j` in the quantifier prefix of `barrierQBF n ψ`. -/
theorem barrierQBF_ltQ_x_u (i : Fin n) : (barrierQBF n ψ).ltQ (.x i) .u := by
  simp [PCNF.ltQ_iff_varIndex, barrierQBF_varIndex_x, barrierQBF_varIndex_u, i.2]

theorem barrierQBF_ltQ_u_y (j : Fin (ψ.length + 1)) : (barrierQBF n ψ).ltQ .u (.y j) := by
  simp [PCNF.ltQ_iff_varIndex, barrierQBF_varIndex_u, barrierQBF_varIndex_y]; omega

/-- Characterization of matrix clauses of `barrierQBF n ψ`. -/
theorem mem_barrierQBF_matrix_iff {c : Clause (BarrierVar n ψ.length)} :
    c ∈ (barrierQBF n ψ).matrix ↔
      c = barrierCBase n ψ.length ∨
      (∃ j : Fin ψ.length, c = barrierQ n ψ j) ∨
      (∃ (j : Fin ψ.length) (l : Literal (Fin n)), l ∈ ψ[j.1]'j.2 ∧ c = barrierP n ψ j l) ∨
      c = barrierFFin n ψ.length := by
  simp only [barrierQBF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ((rfl | ⟨j, rfl | ⟨l, hl, rfl⟩⟩) | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨j, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, l, hl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | ⟨j, rfl⟩ | ⟨j, l, hl, rfl⟩ | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨j, Or.inl rfl⟩)
    · exact Or.inl (Or.inr ⟨j, Or.inr ⟨l, hl, rfl⟩⟩)
    · exact Or.inr rfl

/-- `barrierQBF n ψ` is well-formed whenever every clause of `ψ` is non-tautological. -/
theorem barrierQBF_wellFormed (hnt : ∀ c ∈ ψ, ClauseNonTautological c) :
    (barrierQBF n ψ).WellFormed where
  nodup_prefix := by
    simp only [PCNF.prefixVars_eq_map, barrierQBF, List.map_append, List.map_map, List.map_cons,
      List.map_nil, Function.comp_def]
    have hX : ((List.finRange n).map (BarrierVar.x (k := ψ.length))).Nodup :=
      (List.nodup_finRange n).map (fun _ _ h ↦ by cases h; rfl)
    have hY : ((List.finRange (ψ.length + 1)).map (BarrierVar.y (n := n))).Nodup :=
      (List.nodup_finRange _).map (fun _ _ h ↦ by cases h; rfl)
    refine List.nodup_append.2
      ⟨List.nodup_append.2 ⟨hX, List.nodup_singleton _, fun a h1 b h2 h ↦ ?_⟩,
      hY, fun a h1 b h2 h ↦ ?_⟩
    · simp only [List.mem_map, List.mem_finRange, true_and, List.mem_singleton] at h1 h2
      obtain ⟨_, rfl⟩ := h1; subst h2; cases h
    · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and,
        List.mem_singleton] at h1 h2
      obtain ⟨_, rfl⟩ := h2
      rcases h1 with ⟨_, rfl⟩ | rfl <;> cases h
  closed_matrix := fun _ _ l _ ↦ mem_barrierQBF_prefixVars l.1
  nonTaut_matrix := fun c hc ↦ by
    rcases mem_barrierQBF_matrix_iff.1 hc with rfl | ⟨j, rfl⟩ | ⟨j, l, -, rfl⟩ | rfl
    · intro w ⟨_, hf⟩; simp [barrierCBase] at hf
    · intro w ⟨ht, hf⟩
      simp only [barrierQ, List.mem_cons, List.mem_map, Prod.mk.injEq] at ht hf
      rcases ht with ⟨rfl, -⟩ | ⟨⟨i, b⟩, h1, hEq1⟩
      · rcases hf with ⟨_, hfl⟩ | ⟨_, _, hEq2, -⟩
        · cases hfl
        · cases hEq2
      · rcases hf with ⟨_, hfl⟩ | ⟨⟨i', b'⟩, h2, hEq2⟩
        · cases hfl
        · rcases hEq1 with ⟨rfl, rfl⟩; rcases hEq2 with ⟨hii, rfl⟩
          cases hii
          exact hnt (ψ[j.1]'j.2) (List.getElem_mem j.2) i ⟨h1, h2⟩
    · intro w ⟨ht, hf⟩
      simp only [barrierP, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ht hf
      rcases l with ⟨i, pol⟩
      cases pol <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
        Bool.true_eq_false, and_false, and_true, false_or, or_false] at ht hf
      · rcases ht with h1 | h1
        · rw [h1] at hf; have := Fin.mk.inj (BarrierVar.y.inj hf); omega
        · rw [h1] at hf; cases hf
      · rcases hf with h2 | h2
        · rw [ht] at h2; have := Fin.mk.inj (BarrierVar.y.inj h2); omega
        · rw [ht] at h2; cases h2
    · intro w ⟨ht, _⟩; simp [barrierFFin] at ht

/-- Linear size bound on `(barrierQBF n ψ).matrix`: `cnfSize Φ.matrix ≤ 7 * cnfSize ψ`. -/
theorem cnfSize_barrierQBF_le :
    cnfSize (barrierQBF n ψ).matrix ≤ 7 * cnfSize ψ := by
  have hflat : ∀ (l : List (Fin ψ.length)),
      ((l.flatMap fun j ↦ barrierQ n ψ j :: (ψ[j.1]'j.2).map (barrierP n ψ j)).map
          List.length).sum =
        l.length + 4 * (l.map fun j ↦ (ψ[j.1]'j.2).length).sum ∧
      (l.flatMap fun j ↦ barrierQ n ψ j :: (ψ[j.1]'j.2).map (barrierP n ψ j)).length =
        l.length + (l.map fun j ↦ (ψ[j.1]'j.2).length).sum := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.flatMap_cons, List.map_append, List.map_cons, List.sum_append,
        List.sum_cons, List.length_append, List.length_cons, List.length_map, ih.1, ih.2]
      have hQ : (barrierQ n ψ j).length = (ψ[j.1]'j.2).length + 1 := by simp [barrierQ]
      have hP : (((ψ[j.1]'j.2).map (barrierP n ψ j)).map List.length).sum =
          3 * (ψ[j.1]'j.2).length := by
        simp only [barrierP, List.map_map, Function.comp_def, List.length_cons, List.length_nil,
          List.map_const', List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
        ring
      rw [hQ, hP]
      constructor <;> ring
  have hfinSum : ((List.finRange ψ.length).map fun j ↦ (ψ[j.1]'j.2).length).sum =
      (ψ.map List.length).sum := by
    have hmap : (List.finRange ψ.length).map (fun j ↦ (ψ[j.1]'j.2).length) =
        ψ.map List.length := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp
    rw [hmap]
  obtain ⟨h1, h2⟩ := hflat (List.finRange ψ.length)
  rw [hfinSum, List.length_finRange] at h1 h2
  simp only [cnfSize_eq_sum_add, barrierQBF, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_cons,
    List.length_nil, h1, h2]
  have hB : (barrierCBase n ψ.length).length = 2 := rfl
  have hF : (barrierFFin n ψ.length).length = 2 := rfl
  rw [hB, hF]
  omega

/-- Falsifying `u`-literals and existential subclauses for `barrierQBF n ψ`. -/
@[simp] theorem barrierQBF_exSub_base :
    (barrierQBF n ψ).existentialSubclause (barrierCBase n ψ.length) =
      [(.y ⟨ψ.length, Nat.lt_succ_self ψ.length⟩, true)] := by
  simp [PCNF.existentialSubclause_eq_filter, barrierCBase]

@[simp] theorem barrierQBF_exSub_Q (j : Fin ψ.length) :
    (barrierQBF n ψ).existentialSubclause (barrierQ n ψ j) = barrierQ n ψ j := by
  simp only [PCNF.existentialSubclause_eq_filter, barrierQ, List.filter_eq_self, List.mem_cons,
    List.mem_map, decide_eq_true_eq]
  rintro l (rfl | ⟨_, _, rfl⟩) <;> simp

@[simp] theorem barrierQBF_exSub_P (j : Fin ψ.length) (l : Literal (Fin n)) :
    (barrierQBF n ψ).existentialSubclause (barrierP n ψ j l) = barrierP n ψ j l := by
  simp [PCNF.existentialSubclause_eq_filter, barrierP]

@[simp] theorem barrierQBF_exSub_fin :
    (barrierQBF n ψ).existentialSubclause (barrierFFin n ψ.length) =
      [(.y ⟨0, Nat.zero_lt_succ ψ.length⟩, false)] := by
  simp [PCNF.existentialSubclause_eq_filter, barrierFFin]

@[simp] theorem falsifyingLit_barrierCBase :
    PCNF.falsifyingLit (barrierCBase n ψ.length) .u = some false := by
  simp [PCNF.falsifyingLit_eq_ite, barrierCBase]

@[simp] theorem falsifyingLit_barrierQ (j : Fin ψ.length) :
    PCNF.falsifyingLit (barrierQ n ψ j) .u = none := by
  simp [PCNF.falsifyingLit_eq_ite, barrierQ]

@[simp] theorem falsifyingLit_barrierP (j : Fin ψ.length) (l : Literal (Fin n)) :
    PCNF.falsifyingLit (barrierP n ψ j l) .u = none := by
  simp [PCNF.falsifyingLit_eq_ite, barrierP]

@[simp] theorem falsifyingLit_barrierFFin :
    PCNF.falsifyingLit (barrierFFin n ψ.length) .u = some true := by
  simp [PCNF.falsifyingLit_eq_ite, barrierFFin]

end BarrierProperties

end BarrierQBF

/-! ### Part 3: Linear-Size `MRes-T` Refutation of `barrierQBF n ψ` when `¬ ψ.Satisfiable` -/

section BarrierMResT

variable {n : ℕ}

/-- Process the remaining literals `ls` of `D_j` on top of an existing `(clause, step)` list `acc`,
returning the extended list and the index of the derived clause containing only `(.y j, true)`. -/
def barrierClauseChain (ψ : CNF (Fin n)) (j : Fin ψ.length) (idxNext : ℕ) :
    List (Literal (Fin n)) →
    List (Clause (BarrierVar n ψ.length) × MResStep (BarrierVar n ψ.length)) →
    ℕ →
    List (Clause (BarrierVar n ψ.length) × MResStep (BarrierVar n ψ.length)) × ℕ
  | [], acc, idxCur => (acc, idxCur)
  | l :: rest, acc, idxCur =>
    let idxP := acc.length
    let cP := barrierP n ψ j l
    let cNext := if h : idxNext < acc.length then (acc[idxNext]'h).1 else []
    let cResY := cNext.resolvent cP (.y ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
    let idxResY := acc.length + 1
    let cCur := if h : idxCur < acc.length then (acc[idxCur]'h).1 else []
    let cNew :=
      if l.2 then cCur.resolvent cResY (.x l.1)
      else cResY.resolvent cCur (.x l.1)
    let stepNew :=
      if l.2 then MResStep.resStep idxCur idxResY (.x l.1)
      else MResStep.resStep idxResY idxCur (.x l.1)
    let acc' := acc ++
      [(cP, .axiomStep cP),
       (cResY, .resStep idxNext idxP (.y ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)),
       (cNew, stepNew)]
    barrierClauseChain ψ j idxNext rest acc' (acc.length + 2)

/-- Build the full `(clause, step)` sequence for `barrierQBF n ψ` backwards from `j = ψ.length`
down to `j = 0`. -/
def barrierChainAux (ψ : CNF (Fin n)) :
    (d : ℕ) → d ≤ ψ.length →
    List (Clause (BarrierVar n ψ.length) × MResStep (BarrierVar n ψ.length)) × ℕ
  | 0, _ =>
    ([([(.y ⟨ψ.length, Nat.lt_succ_self ψ.length⟩, true)],
       .axiomStep (barrierCBase n ψ.length))], 0)
  | d + 1, hd =>
    let prev := barrierChainAux ψ d (Nat.le_of_succ_le hd)
    let j : Fin ψ.length := ⟨ψ.length - (d + 1), by omega⟩
    let idxQ := prev.1.length
    let accQ := prev.1 ++ [(barrierQ n ψ j, .axiomStep (barrierQ n ψ j))]
    barrierClauseChain ψ j prev.2 (ψ[j.1]'j.2) accQ idxQ

/-- Complete `(clause, step)` refutation of `barrierQBF n ψ` (total length `≤ 3 * cnfSize ψ`). -/
def barrierSteps (ψ : CNF (Fin n)) :
    List (Clause (BarrierVar n ψ.length) × MResStep (BarrierVar n ψ.length)) :=
  let res := barrierChainAux ψ ψ.length le_rfl
  let idx0 := res.2
  let idxFin := res.1.length
  let c0 := if h : idx0 < res.1.length then (res.1[idx0]'h).1 else []
  let cFin := [(.y ⟨0, Nat.zero_lt_succ ψ.length⟩, false)]
  res.1 ++
    [(cFin, .axiomStep (barrierFFin n ψ.length)),
     (c0.resolvent cFin (.y ⟨0, Nat.zero_lt_succ ψ.length⟩),
      .resStep idx0 idxFin (.y ⟨0, Nat.zero_lt_succ ψ.length⟩))]

/-- Length of `barrierClauseChain`. -/
private theorem barrierClauseChain_length (ψ : CNF (Fin n)) (j : Fin ψ.length) (idxNext : ℕ) :
    ∀ (ls : List (Literal (Fin n)))
      (acc : List (Clause (BarrierVar n ψ.length) × MResStep (BarrierVar n ψ.length)))
      (idxCur : ℕ),
      (barrierClauseChain ψ j idxNext ls acc idxCur).1.length = acc.length + 3 * ls.length := by
  intro ls
  induction ls with
  | nil => intro acc idxCur; simp [barrierClauseChain]
  | cons l rest ih =>
    intro acc idxCur
    simp only [barrierClauseChain, ih, List.length_append, List.length_cons, List.length_nil]
    omega

/-- Prefix preservation and length of `barrierClauseChain`. -/
private theorem barrierClauseChain_spec (ψ : CNF (Fin n)) (j : Fin ψ.length) (idxNext : ℕ) :
    ∀ (ls : List (Literal (Fin n)))
      (acc : List (Clause (BarrierVar n ψ.length) × MResStep (BarrierVar n ψ.length)))
      (idxCur : ℕ),
      idxCur < acc.length →
      let out := barrierClauseChain ψ j idxNext ls acc idxCur
      out.1.length = acc.length + 3 * ls.length ∧
      out.2 < out.1.length ∧
      (∀ k (hk : k < acc.length),
        out.1[k]'(by rw [barrierClauseChain_length]; omega) = acc[k]'hk) := by
  intro ls
  induction ls with
  | nil =>
    intro acc idxCur hcur
    exact ⟨by simp [barrierClauseChain], hcur, fun _ _ ↦ rfl⟩
  | cons l rest ih =>
    intro acc idxCur hcur
    set acc' := acc ++
      [(barrierP n ψ j l, .axiomStep (barrierP n ψ j l)),
       ((if h : idxNext < acc.length then (acc[idxNext]'h).1 else []).resolvent
          (barrierP n ψ j l) (.y ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩),
        .resStep idxNext acc.length (.y ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)),
       (if l.2 then
          (if h : idxCur < acc.length then (acc[idxCur]'h).1 else []).resolvent
            ((if h : idxNext < acc.length then (acc[idxNext]'h).1 else []).resolvent
              (barrierP n ψ j l) (.y ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) (.x l.1)
        else
          ((if h : idxNext < acc.length then (acc[idxNext]'h).1 else []).resolvent
            (barrierP n ψ j l) (.y ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)).resolvent
            (if h : idxCur < acc.length then (acc[idxCur]'h).1 else []) (.x l.1),
        if l.2 then .resStep idxCur (acc.length + 1) (.x l.1)
        else .resStep (acc.length + 1) idxCur (.x l.1))]
    have hlen' : acc'.length = acc.length + 3 := by simp [acc']
    have hrec := ih acc' (acc.length + 2) (by omega)
    refine ⟨barrierClauseChain_length ψ j idxNext (l :: rest) acc idxCur,
      by simpa only [barrierClauseChain] using hrec.2.1, fun k hk ↦ ?_⟩
    have h1 := hrec.2.2 k (by omega)
    rw [List.getElem_append_left hk] at h1
    simpa only [barrierClauseChain] using h1

/-- Length bound on `barrierSteps ψ`: at most `3 * cnfSize ψ`. -/
theorem barrierSteps_length_le (ψ : CNF (Fin n)) :
    (barrierSteps ψ).length ≤ 3 * cnfSize ψ := by
  have hAux : ∀ d (hd : d ≤ ψ.length),
      (barrierChainAux ψ d hd).1.length =
        1 + d + 3 * (((List.finRange ψ.length).drop (ψ.length - d)).map
          fun j ↦ (ψ[j.1]'j.2).length).sum ∧
      (barrierChainAux ψ d hd).2 < (barrierChainAux ψ d hd).1.length := by
    intro d
    induction d with
    | zero =>
      intro _
      simp [barrierChainAux, List.drop_of_length_le]
    | succ d ih =>
      intro hd
      obtain ⟨hprevLen, hprevIdx⟩ := ih (Nat.le_of_succ_le hd)
      let j : Fin ψ.length := ⟨ψ.length - (d + 1), by omega⟩
      let accQ := (barrierChainAux ψ d (Nat.le_of_succ_le hd)).1 ++
        [(barrierQ n ψ j, .axiomStep (barrierQ n ψ j))]
      have hsp := barrierClauseChain_spec ψ j (barrierChainAux ψ d (Nat.le_of_succ_le hd)).2
        (ψ[j.1]'j.2) accQ (barrierChainAux ψ d (Nat.le_of_succ_le hd)).1.length (by simp [accQ])
      have hdrop : (List.finRange ψ.length).drop (ψ.length - (d + 1)) =
          j :: (List.finRange ψ.length).drop (ψ.length - d) := by
        have hlt : ψ.length - (d + 1) < (List.finRange ψ.length).length := by simp; omega
        have heq : ψ.length - (d + 1) + 1 = ψ.length - d := by omega
        rw [List.drop_eq_getElem_cons hlt, heq]
        simp [j, List.getElem_finRange]
      refine ⟨?_, hsp.2.1⟩
      have hlen1 : (barrierChainAux ψ (d + 1) hd).1.length =
          accQ.length + 3 * (ψ[j.1]'j.2).length := hsp.1
      rw [hlen1, hdrop]
      simp only [accQ, List.length_append, List.length_singleton, hprevLen,
        List.map_cons, List.sum_cons]
      ring
  obtain ⟨hlen, _⟩ := hAux ψ.length le_rfl
  have hmap : ((List.finRange ψ.length).drop (ψ.length - ψ.length)).map
      (fun j ↦ (ψ[j.1]'j.2).length) = ψ.map List.length := by
    simp only [Nat.sub_self, List.drop_zero]
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [hmap] at hlen
  simp only [barrierSteps, List.length_append, List.length_cons, List.length_nil, hlen,
    cnfSize_eq_sum_add]
  omega

/-- Appending new steps to a valid `MRes-T` prefix preserves line validity on all old indices. -/
private theorem mresTProof_prefix_valid {V : Type*} [DecidableEq V] {Φ : PCNF V}
    {pref ext : List (Clause V × MResStep V)}
    (hpref : MResTProof Φ (stepsToMResTLines Φ pref))
    {k : ℕ} (hk : k < (stepsToMResTLines Φ (pref ++ ext)).length) (hkOld : k < pref.length) :
    MResRLineValid Φ (tGraphRepr V) (stepsToMResTLines Φ (pref ++ ext)) k hk := by
  have hv := hpref k (by simpa using hkOld)
  have hEqLine : ∀ m (hm : m < pref.length),
      let hm' : m < (stepsToMResTLines Φ (pref ++ ext)).length := by
        simp only [stepsToMResTLines_length, List.length_append]; omega
      let hm0 : m < (stepsToMResTLines Φ pref).length := by simpa using hm
      ((stepsToMResTLines Φ (pref ++ ext))[m]'hm').clause =
        ((stepsToMResTLines Φ pref)[m]'hm0).clause ∧
      ((stepsToMResTLines Φ (pref ++ ext))[m]'hm').step =
        ((stepsToMResTLines Φ pref)[m]'hm0).step ∧
      ∀ u, (((stepsToMResTLines Φ (pref ++ ext))[m]'hm').strategy u).eval =
        (((stepsToMResTLines Φ pref)[m]'hm0).strategy u).eval := by
    intro m hm
    refine ⟨by simp [stepsToMResTLines_getElem, List.getElem_append_left hm],
      by simp [stepsToMResTLines_getElem, List.getElem_append_left hm], fun u ↦ ?_⟩
    simp only [stepsToMResTLines_getElem]
    exact congrArg TGraph.eval
      (lineTGraph_prefix_eq Φ u (steps₁ := pref.map Prod.snd)
        (steps₂ := (pref ++ ext).map Prod.snd) (by simpa using hm)
        (by simp only [List.length_map, List.length_append]; omega)
        fun j hj ↦ by
          simp only [List.map_append,
            List.getElem_append_left
              (by simp only [List.length_map]; omega : j < (pref.map Prod.snd).length)])
  rcases hst : ((stepsToMResTLines Φ pref)[k]'(by simpa using hkOld)).step with cl | ⟨a, b, v⟩
  · have hst' : ((stepsToMResTLines Φ (pref ++ ext))[k]'hk).step = .axiomStep cl :=
      (hEqLine k hkOld).2.1.trans hst
    rw [mresRLineValid_axiomStep_iff hst] at hv
    rw [mresRLineValid_axiomStep_iff hst']
    refine ⟨(hEqLine k hkOld).1.symm ▸ hv.1, fun lit hl ↦ hv.2.1 lit ((hEqLine k hkOld).1 ▸ hl),
      hv.2.2.1, (hEqLine k hkOld).1.trans hv.2.2.2.1, fun w hw ↦ ?_⟩
    rw [show (tGraphRepr V).eval = TGraph.eval from rfl, (hEqLine k hkOld).2.2 w]
    exact hv.2.2.2.2 w hw
  · have hst' : ((stepsToMResTLines Φ (pref ++ ext))[k]'hk).step = .resStep a b v :=
      (hEqLine k hkOld).2.1.trans hst
    rw [mresRLineValid_resStep_iff hst] at hv
    rw [mresRLineValid_resStep_iff hst']
    obtain ⟨ha, hb, hvEx, hvA, hvB, hCeq, hStrat⟩ := hv.2.2
    refine ⟨(hEqLine k hkOld).1.symm ▸ hv.1, fun lit hl ↦ hv.2.1 lit ((hEqLine k hkOld).1 ▸ hl),
      ha, hb, hvEx,
      (hEqLine a (Nat.lt_trans ha hkOld)).1.symm ▸ hvA,
      (hEqLine b (Nat.lt_trans hb hkOld)).1.symm ▸ hvB,
      (hEqLine k hkOld).1.trans (hCeq.trans (by
        rw [(hEqLine a (Nat.lt_trans ha hkOld)).1, (hEqLine b (Nat.lt_trans hb hkOld)).1])),
      fun w hw ↦ ?_⟩
    rw [show (tGraphRepr V).eval = TGraph.eval from rfl, (hEqLine k hkOld).2.2 w,
      (hEqLine a (Nat.lt_trans ha hkOld)).2.2 w, (hEqLine b (Nat.lt_trans hb hkOld)).2.2 w]
    exact hStrat w hw

/-- Semantic & syntactic validity of `barrierClauseChain` on a `ClauseNonTautological` + `Nodup`
suffix `ls` of `ψ[j]`. -/
private theorem barrierClauseChain_valid (ψ : CNF (Fin n)) (hnt : ∀ c ∈ ψ, ClauseNonTautological c)
    (j : Fin ψ.length) (idxNext : ℕ)
    (ls : Clause (Fin n)) (hlsSub : ∀ l ∈ ls, l ∈ ψ[j.1]'j.2)
    (hlsNodup : ls.Nodup) (hlsNT : ClauseNonTautological ls)
    (acc : List (Clause (BarrierVar n ψ.length) × MResStep (BarrierVar n ψ.length)))
    (idxCur : ℕ) (hnext : idxNext < acc.length) (hcur : idxCur < acc.length)
    (hnextMem : (.y ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, true) ∈ (acc[idxNext]'hnext).1)
    (hnextOnly : ∀ lit ∈ (acc[idxNext]'hnext).1, lit = (.y ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, true))
    (hcurY : (.y ⟨j.1, Nat.lt_succ_of_lt j.2⟩, true) ∈ (acc[idxCur]'hcur).1)
    (hcurSub : ∀ lit ∈ (acc[idxCur]'hcur).1,
      lit = (.y ⟨j.1, Nat.lt_succ_of_lt j.2⟩, true) ∨ ∃ l' ∈ ls, lit = (.x l'.1, l'.2))
    (hcurSup : ∀ l' ∈ ls, (.x l'.1, l'.2) ∈ (acc[idxCur]'hcur).1)
    (haccValid : MResTProof (barrierQBF n ψ) (stepsToMResTLines (barrierQBF n ψ) acc)) :
    let out := barrierClauseChain ψ j idxNext ls acc idxCur
    let houtLt := (barrierClauseChain_spec ψ j idxNext ls acc idxCur hcur).2.1
    MResTProof (barrierQBF n ψ) (stepsToMResTLines (barrierQBF n ψ) out.1) ∧
    (.y ⟨j.1, Nat.lt_succ_of_lt j.2⟩, true) ∈ (out.1[out.2]'houtLt).1 ∧
    (∀ lit ∈ (out.1[out.2]'houtLt).1, lit = (.y ⟨j.1, Nat.lt_succ_of_lt j.2⟩, true)) ∧
    (∀ α : BarrierVar n ψ.length → Bool,
      (((stepsToMResTLines (barrierQBF n ψ) out.1)[out.2]'(by simpa using houtLt)).strategy
          .u).eval α =
        if ls.eval (fun i ↦ α (.x i)) then
          (((stepsToMResTLines (barrierQBF n ψ) acc)[idxNext]'(by simpa using hnext)).strategy
            .u).eval α
        else
          (((stepsToMResTLines (barrierQBF n ψ) acc)[idxCur]'(by simpa using hcur)).strategy
            .u).eval α) := by
  induction ls generalizing acc idxCur with
  | nil =>
    refine ⟨haccValid, hcurY, fun lit hlit ↦ ?_, fun α ↦ by simp [barrierClauseChain, Clause.eval]⟩
    rcases hcurSub lit hlit with rfl | ⟨_, h, _⟩
    · rfl
    · cases h
  | cons l rest ih =>
    obtain ⟨hlNotRest, hrestNodup⟩ := List.nodup_cons.1 hlsNodup
    have hrestNT : ClauseNonTautological rest := hlsNT.subset fun _ h ↦ List.mem_cons_of_mem _ h
    have hlMemDj : l ∈ ψ[j.1]'j.2 := hlsSub l List.mem_cons_self
    have hrestSub : ∀ l' ∈ rest, l' ∈ ψ[j.1]'j.2 := fun l' hl' ↦
      hlsSub l' (List.mem_cons_of_mem _ hl')
    have hrestNeX : ∀ l' ∈ rest, l'.1 ≠ l.1 := by
      intro l' hl' heq
      rcases l with ⟨r, pol⟩; rcases l' with ⟨r', pol'⟩
      simp only at heq; subst heq
      cases pol <;> cases pol'
      · exact hlNotRest hl'
      · exact hlsNT r' ⟨List.mem_cons_of_mem _ hl', List.mem_cons_self⟩
      · exact hlsNT r' ⟨List.mem_cons_self, List.mem_cons_of_mem _ hl'⟩
      · exact hlNotRest hl'
    let Φ := barrierQBF n ψ
    let yNext : BarrierVar n ψ.length := .y ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
    let yCur : BarrierVar n ψ.length := .y ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    let cP := barrierP n ψ j l
    let cNext := (acc[idxNext]'hnext).1
    let cResY := cNext.resolvent cP yNext
    let cCur := (acc[idxCur]'hcur).1
    let cNew := if l.2 then cCur.resolvent cResY (.x l.1) else cResY.resolvent cCur (.x l.1)
    let stepNew : MResStep (BarrierVar n ψ.length) :=
      if l.2 then MResStep.resStep idxCur (acc.length + 1) (.x l.1)
      else MResStep.resStep (acc.length + 1) idxCur (.x l.1)
    let acc' := acc ++ [(cP, .axiomStep cP), (cResY, .resStep idxNext acc.length yNext),
      (cNew, stepNew)]
    have hlen' : acc'.length = acc.length + 3 := by simp [acc']
    -- Characterize `cResY` = `[(.y j, true), (.x l.1, !l.2)]`
    have hcResY_mem : ∀ lit, lit ∈ cResY ↔ lit = (yCur, true) ∨ lit = (.x l.1, !l.2) := by
      intro lit
      simp only [cResY, Clause.mem_resolvent, cP, barrierP, List.mem_cons, List.not_mem_nil,
        or_false]
      constructor
      · rintro (⟨h1, hne⟩ | ⟨rfl | rfl | rfl, hne⟩)
        · exact absurd (hnextOnly lit h1) hne
        · exact absurd rfl hne
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inr ⟨Or.inr (Or.inl rfl), fun h ↦ by
            have := Fin.mk.inj (BarrierVar.y.inj (Prod.mk.inj h).1); omega⟩
        · exact Or.inr ⟨Or.inr (Or.inr rfl), fun h ↦ by
            have := (Prod.mk.inj h).1; dsimp only [yNext] at this; cases this⟩
    -- Characterize `cNew`
    have hcNewY : (yCur, true) ∈ cNew := by
      cases hl2 : l.2 <;>
        simp only [cNew, hl2, Bool.false_eq_true, ↓reduceIte, Clause.mem_resolvent]
      · exact Or.inr ⟨hcurY, fun h ↦ by
          have := (Prod.mk.inj h).1; dsimp only [yCur] at this; cases this⟩
      · exact Or.inl ⟨hcurY, fun h ↦ by
          have := (Prod.mk.inj h).1; dsimp only [yCur] at this; cases this⟩
    have hcNewSub : ∀ lit ∈ cNew, lit = (yCur, true) ∨ ∃ l' ∈ rest, lit = (.x l'.1, l'.2) := by
      intro lit hlit
      cases hl2 : l.2 <;>
        simp only [cNew, hl2, Bool.false_eq_true, ↓reduceIte, Clause.mem_resolvent] at hlit
      · rcases hlit with ⟨hR, hne⟩ | ⟨hC, hne⟩
        · rcases (hcResY_mem lit).1 hR with rfl | rfl
          · exact Or.inl rfl
          · simp [hl2] at hne
        · rcases hcurSub lit hC with rfl | ⟨l', hl', rfl⟩
          · exact Or.inl rfl
          · rcases List.mem_cons.1 hl' with rfl | hrest
            · simp [hl2] at hne
            · exact Or.inr ⟨l', hrest, rfl⟩
      · rcases hlit with ⟨hC, hne⟩ | ⟨hR, hne⟩
        · rcases hcurSub lit hC with rfl | ⟨l', hl', rfl⟩
          · exact Or.inl rfl
          · rcases List.mem_cons.1 hl' with rfl | hrest
            · simp [hl2] at hne
            · exact Or.inr ⟨l', hrest, rfl⟩
        · rcases (hcResY_mem lit).1 hR with rfl | rfl
          · exact Or.inl rfl
          · simp [hl2] at hne
    have hcNewSup : ∀ l' ∈ rest, (.x l'.1, l'.2) ∈ cNew := by
      intro l' hl'
      have hne : l'.1 ≠ l.1 := hrestNeX l' hl'
      have hmemC : (.x l'.1, l'.2) ∈ cCur := hcurSup l' (List.mem_cons_of_mem _ hl')
      cases hl2 : l.2 <;>
        simp only [cNew, hl2, Bool.false_eq_true, ↓reduceIte, Clause.mem_resolvent]
      · exact Or.inr ⟨hmemC, fun h ↦ hne (BarrierVar.x.inj (Prod.mk.inj h).1)⟩
      · exact Or.inl ⟨hmemC, fun h ↦ hne (BarrierVar.x.inj (Prod.mk.inj h).1)⟩
    -- Prove DAG prefix preservation between `acc` and `acc'`
    have hDAGeq : ∀ k (hk : k < acc.length) (α : BarrierVar n ψ.length → Bool),
        (((stepsToMResTLines Φ acc')[k]'(by
            simp only [stepsToMResTLines_length, hlen']; omega)).strategy .u).eval α =
          (((stepsToMResTLines Φ acc)[k]'(by simpa using hk)).strategy .u).eval α := by
      intro k hk α
      simp only [stepsToMResTLines_getElem]
      exact congrArg (fun g : TGraph (BarrierVar n ψ.length) ↦ g.eval α)
        (lineTGraph_prefix_eq Φ .u (steps₁ := acc.map Prod.snd) (steps₂ := acc'.map Prod.snd)
          (by simpa using hk) (by simp only [List.length_map, hlen']; omega) fun m hm ↦ by
          simp only [acc', List.map_append,
            List.getElem_append_left
              (by simp only [List.length_map]; omega : m < (acc.map Prod.snd).length)])
    -- Compute strategies of the 3 new lines in `acc'`
    have hStratP :
        (((stepsToMResTLines Φ acc')[acc.length]'(by simp [hlen'])).strategy .u).eval =
        fun _ ↦ none := by
      simp only [stepsToMResTLines_getElem]
      have h := lineTGraph_eval_axiom (Φ := Φ) (steps := acc'.map Prod.snd) (u := .u)
        (i := acc.length) (by simp [hlen']) (c := cP) (by simp [acc'])
      simpa [cP] using h
    have hStratResY : ∀ α,
        (((stepsToMResTLines Φ acc')[acc.length + 1]'(by simp [hlen'])).strategy .u).eval α =
          (((stepsToMResTLines Φ acc)[idxNext]'(by simpa using hnext)).strategy .u).eval α := by
      intro α
      simp only [stepsToMResTLines_getElem]
      have hnotlt : ¬ Φ.ltQ yNext .u := Nat.not_lt_of_gt (barrierQBF_ltQ_u_y _)
      have hEv := lineTGraph_eval_res_not_ltQ (Φ := Φ) (steps := acc'.map Prod.snd) (u := .u)
        (i := acc.length + 1) (by simp [hlen']) (a := idxNext) (b := acc.length) (x := yNext)
        (by simp [acc']) (by omega) (Nat.lt_succ_self _) hnotlt
      have hP' : (lineTGraph Φ (acc'.map Prod.snd) .u acc.length (by simp [hlen'])).eval α =
          none := by simpa [stepsToMResTLines_getElem] using congrFun hStratP α
      have hN' :
          (lineTGraph Φ (acc'.map Prod.snd) .u idxNext
            (by simp only [List.length_map, hlen']; omega)).eval α =
          (lineTGraph Φ (acc.map Prod.snd) .u idxNext (by simpa using hnext)).eval α := by
        simpa [stepsToMResTLines_getElem] using hDAGeq idxNext hnext α
      rw [congrFun hEv α, Strategy.union_apply, hP', hN', optUnion_none_right]
    have hStratNew : ∀ α,
        (((stepsToMResTLines Φ acc')[acc.length + 2]'(by simp [hlen'])).strategy .u).eval α =
          if l.eval (fun i ↦ α (.x i)) then
            (((stepsToMResTLines Φ acc)[idxNext]'(by simpa using hnext)).strategy .u).eval α
          else
            (((stepsToMResTLines Φ acc)[idxCur]'(by simpa using hcur)).strategy .u).eval α := by
      intro α
      simp only [stepsToMResTLines_getElem]
      have hltQ : Φ.ltQ (.x l.1) .u := barrierQBF_ltQ_x_u l.1
      have hCurEq :
          (lineTGraph Φ (acc'.map Prod.snd) .u idxCur
            (by simp only [List.length_map, hlen']; omega)).eval α =
          (lineTGraph Φ (acc.map Prod.snd) .u idxCur (by simpa using hcur)).eval α := by
        simpa [stepsToMResTLines_getElem] using hDAGeq idxCur hcur α
      have hResEq :
          (lineTGraph Φ (acc'.map Prod.snd) .u (acc.length + 1) (by simp [hlen'])).eval α =
          (lineTGraph Φ (acc.map Prod.snd) .u idxNext (by simpa using hnext)).eval α := by
        simpa [stepsToMResTLines_getElem] using hStratResY α
      cases hl2 : l.2
      · have hEv := lineTGraph_eval_res_ltQ (Φ := Φ) (steps := acc'.map Prod.snd) (u := .u)
          (i := acc.length + 2) (by simp [hlen']) (a := acc.length + 1) (b := idxCur) (x := .x l.1)
          (by simp [acc', stepNew, hl2]) (by omega) (by omega) hltQ
        rw [congrFun hEv α, Strategy.ite_apply, hCurEq, hResEq]
        cases hα : α (.x l.1) <;> simp [Literal.eval, hl2, hα]
      · have hEv := lineTGraph_eval_res_ltQ (Φ := Φ) (steps := acc'.map Prod.snd) (u := .u)
          (i := acc.length + 2) (by simp [hlen']) (a := idxCur) (b := acc.length + 1) (x := .x l.1)
          (by simp [acc', stepNew, hl2]) (by omega) (by omega) hltQ
        rw [congrFun hEv α, Strategy.ite_apply, hCurEq, hResEq]
        cases hα : α (.x l.1) <;> simp [Literal.eval, hl2, hα]
    -- Prove `MResTProof Φ (stepsToMResTLines Φ acc')`
    have hacc'Valid : MResTProof Φ (stepsToMResTLines Φ acc') := by
      intro k hk
      have hk' : k < acc'.length := by simpa using hk
      by_cases hkOld : k < acc.length
      · exact mresTProof_prefix_valid haccValid hk hkOld
      · by_cases hk0 : k = acc.length
        · subst hk0
          have hgetP : ((stepsToMResTLines Φ acc')[acc.length]'hk).clause = cP ∧
              ((stepsToMResTLines Φ acc')[acc.length]'hk).step = .axiomStep cP := by
            simp [stepsToMResTLines_getElem, acc']
          rw [mresRLineValid_axiomStep_iff hgetP.2, hgetP.1]
          have hcPMem : cP ∈ Φ.matrix :=
            mem_barrierQBF_matrix_iff.2 (Or.inr (Or.inr (Or.inl ⟨j, l, hlMemDj, rfl⟩)))
          refine ⟨(barrierQBF_wellFormed hnt).nonTaut_matrix cP hcPMem,
            fun lit hl ↦ by
              simp only [cP, barrierP, List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl | rfl <;> simp [Φ],
            hcPMem, (barrierQBF_exSub_P j l).symm, fun w hw ↦ ?_⟩
          have hwu : w = .u := barrierQBF_isUniversal_iff.1 hw
          subst hwu
          simpa [show (tGraphRepr _).eval = TGraph.eval from rfl, cP] using hStratP
        · by_cases hk1 : k = acc.length + 1
          · subst hk1
            have hgetR : ((stepsToMResTLines Φ acc')[acc.length + 1]'hk).clause = cResY ∧
                ((stepsToMResTLines Φ acc')[acc.length + 1]'hk).step =
                  .resStep idxNext acc.length yNext := by
              simp [stepsToMResTLines_getElem, acc']
            rw [mresRLineValid_resStep_iff hgetR.2, hgetR.1]
            refine ⟨fun w ⟨ht, hf⟩ ↦ ?_, fun lit hl ↦ ?_,
              by omega, by omega, by simp [Φ, yNext], ?_, ?_, ?_, fun w hw ↦ ?_⟩
            · have ht' := (hcResY_mem (w, true)).1 ht
              have hf' := (hcResY_mem (w, false)).1 hf
              simp only [Prod.mk.injEq, and_true, Bool.false_eq_true, and_false,
                false_or] at ht' hf'
              rcases ht' with rfl | ⟨rfl, hpol⟩
              · have := hf'.1; dsimp only [yCur] at this; cases this
              · cases hpol.trans hf'.2.symm
            · rcases (hcResY_mem lit).1 hl with rfl | rfl <;> simp [Φ, yCur]
            · simpa [stepsToMResTLines_getElem, acc', List.getElem_append_left hnext] using hnextMem
            · simp [stepsToMResTLines_getElem, acc', cP, barrierP, yNext]
            · simp [stepsToMResTLines_getElem, acc', List.getElem_append_left hnext, cResY, cNext]
            · have hwu : w = .u := barrierQBF_isUniversal_iff.1 hw
              subst hwu
              refine ⟨fun hlt ↦ absurd hlt (Nat.not_lt_of_gt (barrierQBF_ltQ_u_y _)), fun _ ↦ ?_⟩
              have hP0 :
                  (((stepsToMResTLines Φ acc')[acc.length]'(by simp [hlen'])).strategy .u).eval =
                    fun _ ↦ none := hStratP
              refine ⟨?_, ?_⟩
              · rw [show (tGraphRepr _).eval = TGraph.eval from rfl, hP0]
                exact Strategy.consistent_const_none_right _
              · funext α
                rw [show (tGraphRepr _).eval = TGraph.eval from rfl, Strategy.union_apply, hP0,
                  optUnion_none_right, hStratResY α, hDAGeq idxNext hnext α]
          · have hk2 : k = acc.length + 2 := by omega
            subst hk2
            have hgetN : ((stepsToMResTLines Φ acc')[acc.length + 2]'hk).clause = cNew ∧
                ((stepsToMResTLines Φ acc')[acc.length + 2]'hk).step = stepNew := by
              simp [stepsToMResTLines_getElem, acc']
            have hntNew : ClauseNonTautological cNew := by
              intro w ⟨ht, hf⟩
              rcases hcNewSub _ ht with h1 | ⟨l1, hl1, h1⟩ <;>
                rcases hcNewSub _ hf with h2 | ⟨l2, hl2, h2⟩
              · cases (Prod.mk.inj h2).2
              · have := (Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1).1
                dsimp only [yCur] at this; cases this
              · cases (Prod.mk.inj h2).2
              · rcases l1 with ⟨r1, b1⟩; rcases l2 with ⟨r2, b2⟩
                obtain ⟨hw1, hb1⟩ := Prod.mk.inj h1
                obtain ⟨hw2, hb2⟩ := Prod.mk.inj h2
                have hr : r1 = r2 := BarrierVar.x.inj (hw1.symm.trans hw2)
                subst hr; subst hb1; subst hb2
                exact hrestNT r1 ⟨hl1, hl2⟩
            have hexNew : ∀ lit ∈ cNew, Φ.isExistential lit.1 := fun lit hlit ↦ by
              rcases hcNewSub lit hlit with rfl | ⟨_, _, rfl⟩ <;> simp [Φ, yCur]
            cases hl2 : l.2
            · have hstN : ((stepsToMResTLines Φ acc')[acc.length + 2]'hk).step =
                  .resStep (acc.length + 1) idxCur (.x l.1) := by
                rw [hgetN.2]; simp [stepNew, hl2]
              rw [mresRLineValid_resStep_iff hstN, hgetN.1]
              refine ⟨hntNew, hexNew, by omega, by omega, by simp [Φ], ?_, ?_, ?_, fun w hw ↦ ?_⟩
              · have h1 : ((stepsToMResTLines Φ acc')[acc.length + 1]'(by simp [hlen'])).clause =
                    cResY := by simp [stepsToMResTLines_getElem, acc']
                rw [h1, hcResY_mem]; exact Or.inr (by simp [hl2])
              · have h1 : ((stepsToMResTLines Φ acc')[idxCur]'(by simp [hlen']; omega)).clause =
                    cCur := by
                  simp [stepsToMResTLines_getElem, acc', List.getElem_append_left hcur, cCur]
                rw [h1]; exact hl2 ▸ hcurSup l List.mem_cons_self
              · simp [stepsToMResTLines_getElem, acc', List.getElem_append_left hcur, cNew, hl2,
                  cCur]
              · have hwu : w = .u := barrierQBF_isUniversal_iff.1 hw
                subst hwu
                refine ⟨fun _ ↦ ?_, fun hgt ↦
                  absurd hgt (Nat.not_lt_of_gt (barrierQBF_ltQ_x_u l.1))⟩
                funext α
                rw [show (tGraphRepr _).eval = TGraph.eval from rfl, Strategy.ite_apply,
                  hStratNew α, hDAGeq idxCur hcur α, hStratResY α]
                cases hα : α (.x l.1) <;> simp [Literal.eval, hl2, hα]
            · have hstN : ((stepsToMResTLines Φ acc')[acc.length + 2]'hk).step =
                  .resStep idxCur (acc.length + 1) (.x l.1) := by
                rw [hgetN.2]; simp [stepNew, hl2]
              rw [mresRLineValid_resStep_iff hstN, hgetN.1]
              refine ⟨hntNew, hexNew, by omega, by omega, by simp [Φ], ?_, ?_, ?_, fun w hw ↦ ?_⟩
              · have h1 : ((stepsToMResTLines Φ acc')[idxCur]'(by simp [hlen']; omega)).clause =
                    cCur := by
                  simp [stepsToMResTLines_getElem, acc', List.getElem_append_left hcur, cCur]
                rw [h1]; exact hl2 ▸ hcurSup l List.mem_cons_self
              · have h1 : ((stepsToMResTLines Φ acc')[acc.length + 1]'(by simp [hlen'])).clause =
                    cResY := by simp [stepsToMResTLines_getElem, acc']
                rw [h1, hcResY_mem]; exact Or.inr (by simp [hl2])
              · simp [stepsToMResTLines_getElem, acc', List.getElem_append_left hcur, cNew, hl2,
                  cCur]
              · have hwu : w = .u := barrierQBF_isUniversal_iff.1 hw
                subst hwu
                refine ⟨fun _ ↦ ?_, fun hgt ↦
                  absurd hgt (Nat.not_lt_of_gt (barrierQBF_ltQ_x_u l.1))⟩
                funext α
                rw [show (tGraphRepr _).eval = TGraph.eval from rfl, Strategy.ite_apply,
                  hStratNew α, hDAGeq idxCur hcur α, hStratResY α]
                cases hα : α (.x l.1) <;> simp [Literal.eval, hl2, hα]
    have hrec := ih hrestSub hrestNodup hrestNT acc' (acc.length + 2)
      (by omega) (by omega)
      (by simpa [acc', List.getElem_append_left hnext] using hnextMem)
      (by simpa [acc', List.getElem_append_left hnext] using hnextOnly)
      (by simpa [acc'] using hcNewY)
      (by simpa [acc'] using hcNewSub)
      (by simpa [acc'] using hcNewSup)
      hacc'Valid
    have hEqOut : barrierClauseChain ψ j idxNext (l :: rest) acc idxCur =
        barrierClauseChain ψ j idxNext rest acc' (acc.length + 2) := by
      dsimp only [barrierClauseChain]
      simp only [hnext, hcur, ↓reduceDIte]
      rfl
    refine ⟨by simpa [hEqOut] using hrec.1,
      by simpa [hEqOut] using hrec.2.1,
      by simpa [hEqOut] using hrec.2.2.1, fun α ↦ ?_⟩
    have hEv := hrec.2.2.2 α
    simp only [hEqOut]
    rw [hEv, hDAGeq idxNext hnext α, hStratNew α]
    cases h1 : Literal.eval (fun i ↦ α (.x i)) l <;> simp [Clause.eval, h1, Φ]

/-- **Linear-size `MRes-T` refutation of `barrierQBF n ψ`**: for every unsatisfiable,
non-tautological, duplicate-free CNF `ψ` on `Fin n`, `barrierQBF n ψ` admits a valid `MRes-T`
refutation of at most `3 * cnfSize ψ` lines. -/
theorem barrierQBF_mresT_refutation {ψ : CNF (Fin n)}
    (hnt : ∀ c ∈ ψ, ClauseNonTautological c) (hnd : ∀ c ∈ ψ, c.Nodup)
    (hunsat : ¬ ψ.Satisfiable) :
    MResTRefutation (barrierQBF n ψ) (stepsToMResTLines (barrierQBF n ψ) (barrierSteps ψ)) ∧
    (stepsToMResTLines (barrierQBF n ψ) (barrierSteps ψ)).length ≤ 3 * cnfSize ψ := by
  let Φ := barrierQBF n ψ
  have hAux : ∀ d (hd : d ≤ ψ.length),
      let res := barrierChainAux ψ d hd
      ∃ hlt : res.2 < res.1.length,
        MResTProof Φ (stepsToMResTLines Φ res.1) ∧
        (.y ⟨ψ.length - d, by omega⟩, true) ∈ (res.1[res.2]'hlt).1 ∧
        (∀ lit ∈ (res.1[res.2]'hlt).1, lit = (.y ⟨ψ.length - d, by omega⟩, true)) ∧
        (∀ α : BarrierVar n ψ.length → Bool,
          (((stepsToMResTLines Φ res.1)[res.2]'(by simpa using hlt)).strategy .u).eval α =
            if ∀ (m : ℕ) (hm : m < ψ.length), ψ.length - d ≤ m →
                (ψ[m]'hm).eval (fun i ↦ α (.x i)) = true then
              some false
            else none) := by
    intro d
    induction d with
    | zero =>
      intro hd0
      refine ⟨by simp [barrierChainAux], ?_, by simp [barrierChainAux],
        by simp [barrierChainAux], fun α ↦ ?_⟩
      · intro k hk
        have hk0 : k = 0 := by simp only [stepsToMResTLines_length, barrierChainAux,
          List.length_cons, List.length_nil] at hk; omega
        subst hk0
        have hget0 :
            ((stepsToMResTLines Φ (barrierChainAux ψ 0 hd0).1)[0]'hk).clause =
              [(.y ⟨ψ.length, Nat.lt_succ_self _⟩, true)] ∧
            ((stepsToMResTLines Φ (barrierChainAux ψ 0 hd0).1)[0]'hk).step =
              .axiomStep (barrierCBase n ψ.length) := by
          simp [stepsToMResTLines_getElem, barrierChainAux]
        rw [mresRLineValid_axiomStep_iff hget0.2, hget0.1]
        refine ⟨fun w ⟨_, hf⟩ ↦ by simp at hf,
          fun l hl ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            subst hl; simp [Φ],
          mem_barrierQBF_matrix_iff.2 (Or.inl rfl), (barrierQBF_exSub_base (ψ := ψ)).symm,
          fun w hw ↦ ?_⟩
        have hwu : w = .u := barrierQBF_isUniversal_iff.1 hw
        subst hwu
        rw [show (tGraphRepr _).eval = TGraph.eval from rfl]
        simp only [stepsToMResTLines_getElem]
        exact lineTGraph_eval_axiom (by simp [barrierChainAux]) (by simp [barrierChainAux])
      · have hvac : ∀ (m : ℕ) (hm : m < ψ.length), ψ.length - 0 ≤ m →
            (ψ[m]'hm).eval (fun i ↦ α (.x i)) = true := fun m hm hle ↦ by omega
        rw [ite_eq_left_iff.2 fun h ↦ absurd hvac h]
        simp only [stepsToMResTLines_getElem]
        have h := lineTGraph_eval_axiom (Φ := Φ)
          (steps := (barrierChainAux ψ 0 hd0).1.map Prod.snd) (u := .u) (i := 0)
          (by simp [barrierChainAux]) (c := barrierCBase n ψ.length) (by simp [barrierChainAux])
        change (lineTGraph Φ ((barrierChainAux ψ 0 hd0).1.map Prod.snd) .u 0 _).eval α = some false
        rw [congrFun h α]
        exact falsifyingLit_barrierCBase
    | succ d ih =>
      intro hd
      obtain ⟨hprevLt, hprevValid, hprevMem, hprevOnly, hprevEval⟩ := ih (Nat.le_of_succ_le hd)
      set prev := barrierChainAux ψ d (Nat.le_of_succ_le hd)
      set j : Fin ψ.length := ⟨ψ.length - (d + 1), by omega⟩
      set accQ := prev.1 ++ [(barrierQ n ψ j, .axiomStep (barrierQ n ψ j))]
      have hlenQ : accQ.length = prev.1.length + 1 := by simp [accQ]
      have hDAGq : ∀ k (hk : k < prev.1.length) (α : BarrierVar n ψ.length → Bool),
          (((stepsToMResTLines Φ accQ)[k]'(by
              simp only [stepsToMResTLines_length, hlenQ]; omega)).strategy .u).eval α =
            (((stepsToMResTLines Φ prev.1)[k]'(by simpa using hk)).strategy .u).eval α := by
        intro k hk α
        simp only [stepsToMResTLines_getElem]
        exact congrArg (fun g : TGraph (BarrierVar n ψ.length) ↦ g.eval α)
          (lineTGraph_prefix_eq Φ .u (steps₁ := prev.1.map Prod.snd) (steps₂ := accQ.map Prod.snd)
            (by simpa using hk) (by simp only [List.length_map, hlenQ]; omega) fun m hm ↦ by
            simp only [accQ, List.map_append,
              List.getElem_append_left
                (by simp only [List.length_map]; omega : m < (prev.1.map Prod.snd).length)])
      have hStratQ :
          (((stepsToMResTLines Φ accQ)[prev.1.length]'(by simp [hlenQ])).strategy .u).eval =
            fun _ ↦ none := by
        simp only [stepsToMResTLines_getElem]
        have h := lineTGraph_eval_axiom (Φ := Φ) (steps := accQ.map Prod.snd) (u := .u)
          (i := prev.1.length) (by simp [hlenQ]) (c := barrierQ n ψ j) (by simp [accQ])
        simpa using h
      have haccQValid : MResTProof Φ (stepsToMResTLines Φ accQ) := by
        intro k hk
        have hk' : k < accQ.length := by simpa using hk
        by_cases hkOld : k < prev.1.length
        · exact mresTProof_prefix_valid hprevValid hk hkOld
        · have hkEq : k = prev.1.length := by omega
          subst hkEq
          have hgetQ : ((stepsToMResTLines Φ accQ)[prev.1.length]'hk).clause = barrierQ n ψ j ∧
              ((stepsToMResTLines Φ accQ)[prev.1.length]'hk).step =
                .axiomStep (barrierQ n ψ j) := by
            simp [stepsToMResTLines_getElem, accQ]
          rw [mresRLineValid_axiomStep_iff hgetQ.2, hgetQ.1]
          have hQMem : barrierQ n ψ j ∈ Φ.matrix :=
            mem_barrierQBF_matrix_iff.2 (Or.inr (Or.inl ⟨j, rfl⟩))
          refine ⟨(barrierQBF_wellFormed hnt).nonTaut_matrix _ hQMem,
            fun lit hl ↦ by
              simp only [barrierQ, List.mem_cons, List.mem_map] at hl
              rcases hl with rfl | ⟨_, _, rfl⟩ <;> simp [Φ],
            hQMem, (barrierQBF_exSub_Q j).symm, fun w hw ↦ ?_⟩
          have hwu : w = .u := barrierQBF_isUniversal_iff.1 hw
          subst hwu
          simpa [show (tGraphRepr _).eval = TGraph.eval from rfl] using hStratQ
      have hjSucc : (⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ : Fin (ψ.length + 1)) =
          ⟨ψ.length - d, by omega⟩ := by ext; simp [j]; omega
      have hchain := barrierClauseChain_valid ψ hnt j prev.2 (ψ[j.1]'j.2) (fun _ h ↦ h)
        (hnd _ (List.getElem_mem j.2)) (hnt _ (List.getElem_mem j.2))
        accQ prev.1.length (by rw [hlenQ]; exact Nat.lt_succ_of_lt hprevLt) (by simp [accQ])
        (by simpa [accQ, List.getElem_append_left hprevLt, hjSucc] using hprevMem)
        (by simpa [accQ, List.getElem_append_left hprevLt, hjSucc] using hprevOnly)
        (by simp [accQ, barrierQ])
        (by intro lit hlit; simp only [accQ, List.getElem_append_right le_rfl, Nat.sub_self,
              List.getElem_cons_zero, barrierQ, List.mem_cons, List.mem_map] at hlit
            rcases hlit with rfl | ⟨l', hl', rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨l', hl', rfl⟩)
        (by intro l' hl'; simp only [accQ, List.getElem_append_right le_rfl, Nat.sub_self,
              List.getElem_cons_zero, barrierQ, List.mem_cons, List.mem_map]
            exact Or.inr ⟨l', hl', rfl⟩)
        haccQValid
      have houtLt := (barrierClauseChain_spec ψ j prev.2 (ψ[j.1]'j.2) accQ prev.1.length
        (by simp [accQ])).2.1
      refine ⟨houtLt, hchain.1, hchain.2.1, hchain.2.2.1, fun α ↦ ?_⟩
      have hEv := hchain.2.2.2 α
      change (((stepsToMResTLines Φ
        (barrierClauseChain ψ j prev.2 (ψ[j.1]'j.2) accQ prev.1.length).1)[
          (barrierClauseChain ψ j prev.2 (ψ[j.1]'j.2) accQ prev.1.length).2]'(by
            simpa using houtLt)).strategy .u).eval α = _
      rw [hEv, hDAGq prev.2 hprevLt α, hprevEval α, show
        (((stepsToMResTLines Φ accQ)[prev.1.length]'(by simp [hlenQ])).strategy .u).eval α = none
        from congrFun hStratQ α]
      by_cases hDj : (ψ[j.1]'j.2).eval (fun i ↦ α (.x i)) = true
      · rw [ite_eq_left_iff.2 fun h ↦ absurd hDj h]
        by_cases hTail : ∀ (m : ℕ) (hm : m < ψ.length), ψ.length - d ≤ m →
            (ψ[m]'hm).eval (fun i ↦ α (.x i)) = true
        · have hAll : ∀ (m : ℕ) (hm : m < ψ.length), ψ.length - (d + 1) ≤ m →
              (ψ[m]'hm).eval (fun i ↦ α (.x i)) = true := fun m hm hle ↦ by
            by_cases hmj : m = j.1
            · subst hmj; exact hDj
            · exact hTail m hm (by simp [j] at hmj; omega)
          rw [ite_eq_left_iff.2 fun h ↦ absurd hTail h, ite_eq_left_iff.2 fun h ↦ absurd hAll h]
        · have hNotAll : ¬ ∀ (m : ℕ) (hm : m < ψ.length), ψ.length - (d + 1) ≤ m →
              (ψ[m]'hm).eval (fun i ↦ α (.x i)) = true := fun h ↦
            hTail fun m hm hle ↦ h m hm (by omega)
          rw [ite_eq_right_iff.2 fun h ↦ absurd h hTail,
            ite_eq_right_iff.2 fun h ↦ absurd h hNotAll]
      · have hNotAll : ¬ ∀ (m : ℕ) (hm : m < ψ.length), ψ.length - (d + 1) ≤ m →
            (ψ[m]'hm).eval (fun i ↦ α (.x i)) = true := fun h ↦ hDj (h j.1 j.2 (by simp [j]))
        rw [ite_eq_right_iff.2 fun h ↦ absurd h hDj, ite_eq_right_iff.2 fun h ↦ absurd h hNotAll]
  obtain ⟨h0Lt, h0Valid, h0Mem, h0Only, h0Eval⟩ := hAux ψ.length le_rfl
  set res := barrierChainAux ψ ψ.length le_rfl
  set idx0 := res.2
  set c0 := (res.1[idx0]'h0Lt).1
  let cFin : Clause (BarrierVar n ψ.length) := [(.y ⟨0, Nat.zero_lt_succ ψ.length⟩, false)]
  have hstepsEq : barrierSteps ψ =
      res.1 ++ [(cFin, .axiomStep (barrierFFin n ψ.length)),
        (c0.resolvent cFin (.y ⟨0, Nat.zero_lt_succ ψ.length⟩),
         .resStep idx0 res.1.length (.y ⟨0, Nat.zero_lt_succ ψ.length⟩))] := by
    simp [barrierSteps, res, idx0, c0, cFin, h0Lt]
  have hlenS : (barrierSteps ψ).length = res.1.length + 2 := by rw [hstepsEq]; simp
  have hEmpty : c0.resolvent cFin (.y ⟨0, Nat.zero_lt_succ ψ.length⟩) = [] := by
    rw [Clause.resolvent, List.append_eq_nil_iff]
    constructor <;> rw [List.filter_eq_nil_iff]
    · intro lit hlit
      have heq : lit = (.y ⟨0, Nat.zero_lt_succ ψ.length⟩, true) := by
        simpa [Nat.sub_self] using h0Only lit hlit
      simp [heq]
    · intro lit hlit
      simp only [cFin, List.mem_cons, List.not_mem_nil, or_false] at hlit
      subst hlit; simp
  have h0None : ∀ α,
      (((stepsToMResTLines Φ res.1)[idx0]'(by simpa using h0Lt)).strategy .u).eval α = none := by
    intro α
    rw [h0Eval α]
    have hnot : ¬ ∀ (m : ℕ) (hm : m < ψ.length), ψ.length - ψ.length ≤ m →
        (ψ[m]'hm).eval (fun i ↦ α (.x i)) = true := by
      intro hall
      apply hunsat
      refine ⟨fun i ↦ α (.x i), (CNF.eval_eq_true_iff _ _).2 fun c hc ↦ ?_⟩
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hc
      exact hall m hm (by omega)
    rw [ite_eq_right_iff.2 fun h ↦ absurd h hnot]
  have hDAGf : ∀ k (hk : k < res.1.length) (α : BarrierVar n ψ.length → Bool),
      (((stepsToMResTLines Φ (barrierSteps ψ))[k]'(by
          simp only [stepsToMResTLines_length, hlenS]; omega)).strategy .u).eval α =
        (((stepsToMResTLines Φ res.1)[k]'(by simpa using hk)).strategy .u).eval α := by
    intro k hk α
    simp only [stepsToMResTLines_getElem]
    exact congrArg (fun g : TGraph (BarrierVar n ψ.length) ↦ g.eval α)
      (lineTGraph_prefix_eq Φ .u (steps₁ := res.1.map Prod.snd)
        (steps₂ := (barrierSteps ψ).map Prod.snd) (by simpa using hk)
        (by simp only [List.length_map, hlenS]; omega) fun m hm ↦ by
        simp only [hstepsEq, List.map_append,
          List.getElem_append_left
            (by simp only [List.length_map]; omega : m < (res.1.map Prod.snd).length)])
  have hStratFin :
      (((stepsToMResTLines Φ (barrierSteps ψ))[res.1.length]'(by simp [hlenS])).strategy .u).eval =
        fun _ ↦ some true := by
    simp only [stepsToMResTLines_getElem]
    have h := lineTGraph_eval_axiom (Φ := Φ) (steps := (barrierSteps ψ).map Prod.snd) (u := .u)
      (i := res.1.length) (by simp [hlenS]) (c := barrierFFin n ψ.length) (by simp [hstepsEq])
    simpa using h
  refine ⟨⟨?_, by simp [hstepsEq], ?_⟩,
    by simpa [stepsToMResTLines_length] using barrierSteps_length_le ψ⟩
  · intro k hk
    have hk' : k < (barrierSteps ψ).length := by simpa using hk
    by_cases hkOld : k < res.1.length
    · have hk'' : k < (stepsToMResTLines Φ (res.1 ++
          [(cFin, .axiomStep (barrierFFin n ψ.length)),
           (c0.resolvent cFin (.y ⟨0, Nat.zero_lt_succ ψ.length⟩),
            .resStep idx0 res.1.length (.y ⟨0, Nat.zero_lt_succ ψ.length⟩))])).length := by
        simpa [hstepsEq] using hk
      simpa only [hstepsEq] using mresTProof_prefix_valid h0Valid hk'' hkOld
    · by_cases hk0 : k = res.1.length
      · subst hk0
        have hgetF : ((stepsToMResTLines Φ (barrierSteps ψ))[res.1.length]'hk).clause = cFin ∧
            ((stepsToMResTLines Φ (barrierSteps ψ))[res.1.length]'hk).step =
              .axiomStep (barrierFFin n ψ.length) := by
          simp [stepsToMResTLines_getElem, hstepsEq]
        rw [mresRLineValid_axiomStep_iff hgetF.2, hgetF.1]
        refine ⟨fun w ⟨ht, _⟩ ↦ by simp [cFin] at ht,
          fun lit hl ↦ by
            simp only [cFin, List.mem_cons, List.not_mem_nil, or_false] at hl
            subst hl; simp,
          mem_barrierQBF_matrix_iff.2 (Or.inr (Or.inr (Or.inr rfl))),
          (barrierQBF_exSub_fin (ψ := ψ)).symm, fun w hw ↦ ?_⟩
        have hwu : w = .u := barrierQBF_isUniversal_iff.1 hw
        subst hwu
        simpa [show (tGraphRepr _).eval = TGraph.eval from rfl] using hStratFin
      · have hk1 : k = res.1.length + 1 := by omega
        subst hk1
        have hgetE : ((stepsToMResTLines Φ (barrierSteps ψ))[res.1.length + 1]'hk).clause = [] ∧
            ((stepsToMResTLines Φ (barrierSteps ψ))[res.1.length + 1]'hk).step =
              .resStep idx0 res.1.length (.y ⟨0, Nat.zero_lt_succ ψ.length⟩) := by
          simp only [stepsToMResTLines_getElem, hstepsEq,
            List.getElem_append_right (by omega : res.1.length ≤ res.1.length + 1),
            Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero, and_true]
          exact hEmpty
        rw [mresRLineValid_resStep_iff hgetE.2, hgetE.1]
        refine ⟨clauseNonTautological_nil, (fun _ h ↦ by cases h),
          by omega, by omega, by simp, ?_, ?_, ?_, fun w hw ↦ ?_⟩
        · simp only [stepsToMResTLines_getElem, hstepsEq, List.getElem_append_left h0Lt]
          simpa [Nat.sub_self] using h0Mem
        · simp [stepsToMResTLines_getElem, hstepsEq, cFin]
        · simp only [stepsToMResTLines_getElem, hstepsEq, List.getElem_append_left h0Lt,
            List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
          exact hEmpty.symm
        · have hwu : w = .u := barrierQBF_isUniversal_iff.1 hw
          subst hwu
          refine ⟨fun hlt ↦ absurd hlt (Nat.not_lt_of_gt (barrierQBF_ltQ_u_y _)), fun _ ↦ ?_⟩
          have hA0 :
              (((stepsToMResTLines Φ (barrierSteps ψ))[idx0]'(by simp [hlenS]; omega)).strategy
                .u).eval = fun _ ↦ none :=
            funext fun α ↦ (hDAGf idx0 h0Lt α).trans (h0None α)
          refine ⟨by rw [show (tGraphRepr _).eval = TGraph.eval from rfl, hA0]
                     exact Strategy.consistent_const_none_left _, ?_⟩
          funext α
          rw [show (tGraphRepr _).eval = TGraph.eval from rfl, Strategy.union_apply, hA0,
            optUnion_none_left, hStratFin]
          simp only [stepsToMResTLines_getElem]
          have hnotlt : ¬ Φ.ltQ (.y ⟨0, Nat.zero_lt_succ ψ.length⟩) .u :=
            Nat.not_lt_of_gt (barrierQBF_ltQ_u_y _)
          have hEv := lineTGraph_eval_res_not_ltQ (Φ := Φ)
            (steps := (barrierSteps ψ).map Prod.snd) (u := .u) (i := res.1.length + 1)
            (by simp [hlenS]) (a := idx0) (b := res.1.length)
            (x := .y ⟨0, Nat.zero_lt_succ ψ.length⟩) (by simp [hstepsEq]) (by omega)
            (Nat.lt_succ_self _) hnotlt
          have h1 : (lineTGraph Φ ((barrierSteps ψ).map Prod.snd) .u idx0
              (by simp [hlenS]; omega)).eval α = none := by
            simpa [stepsToMResTLines_getElem] using congrFun hA0 α
          have h2 : (lineTGraph Φ ((barrierSteps ψ).map Prod.snd) .u res.1.length
              (by simp [hlenS])).eval α = some true := by
            simpa [stepsToMResTLines_getElem] using congrFun hStratFin α
          rw [congrFun hEv α, Strategy.union_apply, h1, h2]; rfl
  · rw [List.getLast_eq_getElem]
    simp only [stepsToMResTLines_length, hlenS, stepsToMResTLines_getElem]
    have hidx : res.1.length + 2 - 1 = res.1.length + 1 := by omega
    simp only [hidx, hstepsEq,
      List.getElem_append_right (by omega : res.1.length ≤ res.1.length + 1),
      Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
    exact hEmpty

/-- **Exact falsity characterization (`barrierQBF_isFalse_iff`)**: for any non-tautological,
duplicate-free CNF `ψ` on `Fin n`, `(barrierQBF n ψ).IsFalse ↔ ¬ ψ.Satisfiable`. -/
theorem barrierQBF_isFalse_iff {ψ : CNF (Fin n)}
    (hnt : ∀ c ∈ ψ, ClauseNonTautological c) (hnd : ∀ c ∈ ψ, c.Nodup) :
    (barrierQBF n ψ).IsFalse ↔ ¬ ψ.Satisfiable := by
  constructor
  · intro hfalse ⟨α, hα⟩
    have hcm := (barrierQBF_wellFormed hnt).isFalse_iff_exists_countermodel.1 hfalse
    obtain ⟨H, hdep, hfals⟩ := hcm
    let extA : BarrierVar n ψ.length → Bool := fun v ↦
      match v with
      | .x i => α i
      | .u => false
      | .y _ => false
    let uVal : Bool := (H .u extA).getD false
    let β : BarrierVar n ψ.length → Bool := fun v ↦
      match v with
      | .x i => α i
      | .u => uVal
      | .y _ => !uVal
    have hmatF : (barrierQBF n ψ).matrix.eval β = false := by
      refine hfals β β (fun _ _ ↦ rfl) fun w hw val hval ↦ ?_
      have hwu : w = .u := barrierQBF_isUniversal_iff.1 hw
      subst hwu
      have hEqH : H .u β = H .u extA := by
        apply hdep .u hw
        intro v hv
        obtain ⟨hvEx, hvLt⟩ := ((barrierQBF_wellFormed hnt).mem_leftExistentials_iff hw).1 hv
        cases v with
        | x i => rfl
        | u => simp at hvEx
        | y j => exact absurd hvLt (Nat.not_lt_of_gt (barrierQBF_ltQ_u_y j))
      rw [hEqH] at hval
      simp [β, uVal, hval]
    have hmatT : (barrierQBF n ψ).matrix.eval β = true := by
      rw [CNF.eval_eq_true_iff]
      intro c hc
      rcases mem_barrierQBF_matrix_iff.1 hc with rfl | ⟨j, rfl⟩ | ⟨j, l, -, rfl⟩ | rfl
      · cases hu : uVal <;> simp [barrierCBase, Clause.eval, Literal.eval, β, hu]
      · cases hu : uVal
        · simp [barrierQ, Clause.eval, Literal.eval, β, hu]
        · have hDj : (ψ[j.1]'j.2).eval α = true :=
            (CNF.eval_eq_true_iff α ψ).1 hα _ (List.getElem_mem j.2)
          obtain ⟨l, hl, hval⟩ := (Clause.eval_eq_true_iff _ _).1 hDj
          rw [Clause.eval_eq_true_iff]
          exact ⟨(.x l.1, l.2), List.mem_cons_of_mem _ (List.mem_map_of_mem hl),
            by simpa [Literal.eval, β] using hval⟩
      · cases hu : uVal <;> simp [barrierP, Clause.eval, Literal.eval, β, hu]
      · cases hu : uVal <;> simp [barrierFFin, Clause.eval, Literal.eval, β, hu]
    rw [hmatF] at hmatT
    cases hmatT
  · intro hunsat
    exact mresR_sound (barrierQBF_wellFormed hnt) (barrierQBF_mresT_refutation hnt hnd hunsat).1

end BarrierMResT

end Papers.arxiv_2112_11044
