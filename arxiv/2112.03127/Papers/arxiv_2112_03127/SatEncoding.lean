module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Balaji, Andrew Lott, Alex Rice,
   "Schur's theorem in integer lattices", arXiv:2112.03127, https://arxiv.org/abs/2112.03127,
   DOI: https://doi.org/10.2140/involve.2022.15.857. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_03127.Defs
public import Std.Sat.CNF

/-!
# Syntactic CNF Encoding of Lattice Schur Colorings

This module formalizes the propositional conjunctive normal form (CNF) encoding of lattice Schur
avoidance from Section 4 of Vishal Balaji, Andrew Lott, and Alex Rice,
*Schur's Theorem in Integer Lattices* (`SchurLatticeREVISED2.tex`),
represented on genuine syntactic CNF formulas `Std.Sat.CNF (latticeBox d N × Fin (r - 1))`:

1. **Boolean variables and coloring valuations**: for `p ∈ [N]^d` and `m ∈ Fin (r - 1)`, the
   variable `(p, m) : latticeBox d N × Fin (r - 1)` represents `φ_m(p)`, with forward encoder
   `schurColoringValuation` and inverse decoder `coloringOfValuation`.
2. **At-most-one-color CNF `\mathcal{D}`**: `atMostOneColorCNF d N r` emits the binary negative
   clauses `¬ φ_i(p) ∨ ¬ φ_j(p)` for `p ∈ [N]^d` and `i < j` in `Fin (r - 1)`, establishing a
   mutually inverse bijection between satisfying assignments of `\mathcal{D}` and `r`-colorings
   `latticeBox d N → Fin r`.
3. **Configuration families `\mathcal{F}` and avoidance CNFs `\mathcal{C}_p`, `\mathcal{C}`,
   `\mathcal{D} ∧ \mathcal{C}`**: `nondegenSchurFinset` and `nondegenSchurSetFamily` formalize
   both the tuple-indexed and point-set families of `j`-nondegenerate Schur `k`-configurations in
   `[N]^d`, while `configClauseCNF`, `noMonoConfigCNF`, and `schurLatticeCNF` assemble
   `\mathcal{C}_p`, `\mathcal{C}`, and `\mathcal{D} ∧ \mathcal{C}`.
4. **Satisfiability equivalences and threshold characterizations**: `schurLatticeCNF` evaluates to
   `true` on `schurColoringValuation Δ` if and only if `¬ HasMonoNondegenSchur j k Δ`, linking SAT
   satisfiability to `N < modifiedSchurNumber d j r k` and unsatisfiability to
   `IsLatticeSchurRamsey d j r k N`.

## Main declarations

- `schurColoringValuation`, `schurColoringValuation_eq_false_iff_last`, `coloringOfValuation`,
  `coloringOfValuation_schurColoringValuation`, `schurColoringValuation_coloringOfValuation`:
  forward/inverse correspondence between `r`-colorings of `[N]^d` and Boolean assignments on
  `latticeBox d N × Fin (r - 1)`.
- `atMostOneColorCNF`, `mem_atMostOneColorCNF_iff`, `eval_atMostOneColorCNF_iff`,
  `eval_atMostOneColorCNF_schurColoringValuation`: syntactic CNF `\mathcal{D}` for at-most-one
  active color bit per lattice point.
- `nondegenSchurFinset`, `nondegenSchurSetFamily`,
  `hasMonoNondegenSchur_iff_exists_mem_nondegenSchurFinset`,
  `hasMonoNondegenSchur_iff_exists_mem_nondegenSchurSetFamily`: tuple and point-set families
  `\mathcal{F}` of `j`-nondegenerate Schur `k`-configurations.
- `configClauseCNF`, `noMonoConfigCNF`, `schurLatticeCNF`,
  `eval_configClauseCNF_schurColoringValuation_iff`,
  `eval_schurLatticeCNF_schurColoringValuation_iff`, `eval_schurLatticeCNF_iff`:
  per-configuration CNF `\mathcal{C}_p`, full avoidance CNF `\mathcal{C}`, combined CNF
  `\mathcal{D} ∧ \mathcal{C}`, and semantic equivalences.
- `exists_eval_schurLatticeCNF_iff`, `forall_eval_schurLatticeCNF_eq_false_iff`,
  `unsat_schurLatticeCNF_iff`, `exists_eval_schurLatticeCNF_iff_lt_modifiedSchurNumber`,
  `forall_eval_schurLatticeCNF_eq_false_iff_modifiedSchurNumber_le`: SAT-solver satisfiability and
  unsatisfiability characterizations of `IsLatticeSchurRamsey` and `modifiedSchurNumber`.

## Source correspondence

Corresponds to `SchurLatticeREVISED2.tex`:
- Section 4, Boolean variables `\phi_m(p)` and last-color convention (lines 169–175):
  `schurColoringValuation`, `schurColoringValuation_eq_false_iff_last`, `coloringOfValuation`.
- Section 4, at-most-one-color CNF `\mathcal{D}` (line 176): `atMostOneColorCNF`,
  `eval_atMostOneColorCNF_iff`, `eval_atMostOneColorCNF_schurColoringValuation`,
  `coloringOfValuation_schurColoringValuation`, `schurColoringValuation_coloringOfValuation`.
- Section 4, configuration family `\mathcal{F}`, per-configuration CNF `\mathcal{C}_p`, and
  avoidance CNF `\mathcal{C}` (lines 177–180): `nondegenSchurFinset`, `nondegenSchurSetFamily`,
  `configClauseCNF`, `noMonoConfigCNF`, `eval_configClauseCNF_schurColoringValuation_iff`.
- Section 4, combined CNF `\mathcal{D} \land \mathcal{C}` (lines 181–183):
  `schurLatticeCNF`, `eval_schurLatticeCNF_schurColoringValuation_iff`,
  `eval_schurLatticeCNF_iff`, `exists_eval_schurLatticeCNF_iff`,
  `forall_eval_schurLatticeCNF_eq_false_iff`,
  `exists_eval_schurLatticeCNF_iff_lt_modifiedSchurNumber`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_03127

/-! ### 1. Syntactic `Std.Sat.CNF` Evaluation Helpers -/

section SatHelpers

private lemma eval_clause_ofLiterals_iff {α : Type*} {φ : α → Bool}
    {l : List (Std.Sat.Literal α)} :
    (Std.Sat.CNF.Clause.ofLiterals l).eval φ = true ↔ ∃ lit ∈ l, φ lit.1 = lit.2 := by
  rw [← Std.Sat.CNF.Clause.sat_def, Std.Sat.CNF.Clause.sat_iff_exists_mem_eq]
  simp only [← Std.Sat.CNF.Clause.mem_literals_iff, Std.Sat.CNF.Clause.literals_ofLiterals]

private lemma eval_mk_toArray_iff {α : Type*} {φ : α → Bool}
    {cs : List (Std.Sat.CNF.Clause α)} :
    (⟨cs.toArray⟩ : Std.Sat.CNF α).eval φ = true ↔ ∀ c ∈ cs, c.eval φ = true := by
  rw [← Std.Sat.CNF.sat_def, Std.Sat.CNF.sat_iff_all_mem_sat]
  simp only [Std.Sat.CNF.Internal.mem_iff, List.mem_toArray, Std.Sat.CNF.Clause.sat_def]

private lemma mem_foldr_append_iff {α β : Type*} (g : β → Std.Sat.CNF α) (xs : List β)
    {c : Std.Sat.CNF.Clause α} :
    c ∈ xs.foldr (fun x acc ↦ g x ++ acc) .empty ↔ ∃ x ∈ xs, c ∈ g x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, Std.Sat.CNF.mem_append, ih, List.mem_cons, exists_eq_or_imp]

private lemma eval_foldr_append_iff {α β : Type*} {φ : α → Bool} (g : β → Std.Sat.CNF α)
    (xs : List β) :
    (xs.foldr (fun x acc ↦ g x ++ acc) .empty).eval φ = true ↔
      ∀ x ∈ xs, (g x).eval φ = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, Std.Sat.CNF.eval_append, Bool.and_eq_true, ih, List.mem_cons,
      forall_eq_or_imp]

end SatHelpers

/-! ### 2. Boolean Variables, Coloring Valuations, and At-Most-One-Color CNF `\mathcal{D}` -/

section ValuationAndAtMostOne

/-- Boolean valuation `φ_m(p)` on `latticeBox d N × Fin (r - 1)` induced by an `r`-coloring
`Δ : latticeBox d N → Fin r`, evaluating `(p, m)` to `true` if `(Δ p).val = m.val` and `false`
otherwise. -/
def schurColoringValuation {d N r : ℕ} (Δ : latticeBox d N → Fin r) :
    latticeBox d N × Fin (r - 1) → Bool :=
  fun pm ↦ decide ((Δ pm.1).val = pm.2.val)

/-- Definitional unfolding of `schurColoringValuation`. -/
lemma schurColoringValuation_def {d N r : ℕ} (Δ : latticeBox d N → Fin r) :
    schurColoringValuation Δ = fun pm ↦ decide ((Δ pm.1).val = pm.2.val) := by rfl

@[simp, grind =]
lemma schurColoringValuation_apply {d N r : ℕ} (Δ : latticeBox d N → Fin r)
    (pm : latticeBox d N × Fin (r - 1)) :
    schurColoringValuation Δ pm = decide ((Δ pm.1).val = pm.2.val) := by rfl

lemma schurColoringValuation_eq_true_iff {d N r : ℕ} {Δ : latticeBox d N → Fin r}
    {p : latticeBox d N} {m : Fin (r - 1)} :
    schurColoringValuation Δ (p, m) = true ↔ (Δ p).val = m.val := by
  simp

lemma schurColoringValuation_eq_false_iff {d N r : ℕ} {Δ : latticeBox d N → Fin r}
    {p : latticeBox d N} {m : Fin (r - 1)} :
    schurColoringValuation Δ (p, m) = false ↔ (Δ p).val ≠ m.val := by
  simp

/-- For `1 ≤ r`, all `r - 1` Boolean color bits `schurColoringValuation Δ (p, m)` at a lattice
point `p ∈ [N]^d` evaluate to `false` if and only if `Δ p` is the last color
`⟨r - 1, by omega⟩`. -/
theorem schurColoringValuation_eq_false_iff_last {d N r : ℕ} (hr : 1 ≤ r)
    (Δ : latticeBox d N → Fin r) (p : latticeBox d N) :
    (∀ m : Fin (r - 1), schurColoringValuation Δ (p, m) = false) ↔
      Δ p = ⟨r - 1, by omega⟩ := by
  constructor
  · intro hall
    by_cases hlt : (Δ p).val < r - 1
    · exfalso
      exact (schurColoringValuation_eq_false_iff.mp (hall ⟨(Δ p).val, hlt⟩)) rfl
    · have hp := (Δ p).isLt
      exact Fin.ext (by dsimp; omega)
  · intro hp m
    rw [schurColoringValuation_eq_false_iff, hp]
    have hm := m.isLt
    dsimp; omega

/-- Syntactic CNF formula `\mathcal{D}` on `latticeBox d N × Fin (r - 1)` asserting at most one
active color bit per lattice point `p ∈ [N]^d`, consisting of all binary negative clauses
`¬ φ_i(p) ∨ ¬ φ_j(p)` for `p : latticeBox d N` and `i < j` in `Fin (r - 1)`. -/
noncomputable def atMostOneColorCNF (d N r : ℕ) :
    Std.Sat.CNF (latticeBox d N × Fin (r - 1)) where
  clauses :=
    ((Finset.univ : Finset (latticeBox d N)).toList.flatMap fun p ↦
      (List.finRange (r - 1)).flatMap fun i ↦
        ((List.finRange (r - 1)).filter fun j ↦ decide (i < j)).map fun j ↦
          Std.Sat.CNF.Clause.ofLiterals [((p, i), false), ((p, j), false)]).toArray

/-- Definitional unfolding of `atMostOneColorCNF`. -/
lemma atMostOneColorCNF_def (d N r : ℕ) :
    atMostOneColorCNF d N r =
      ⟨((Finset.univ : Finset (latticeBox d N)).toList.flatMap fun p ↦
        (List.finRange (r - 1)).flatMap fun i ↦
          ((List.finRange (r - 1)).filter fun j ↦ decide (i < j)).map fun j ↦
            Std.Sat.CNF.Clause.ofLiterals [((p, i), false), ((p, j), false)]).toArray⟩ := by
  rfl

@[simp]
theorem mem_atMostOneColorCNF_iff {d N r : ℕ}
    {c : Std.Sat.CNF.Clause (latticeBox d N × Fin (r - 1))} :
    c ∈ atMostOneColorCNF d N r ↔
      ∃ (p : latticeBox d N) (i j : Fin (r - 1)),
        i < j ∧ c = Std.Sat.CNF.Clause.ofLiterals [((p, i), false), ((p, j), false)] := by
  rw [atMostOneColorCNF_def, Std.Sat.CNF.Internal.mem_iff, List.mem_toArray]
  simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and, List.mem_finRange,
    List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨p, i, j, hij, rfl⟩
    exact ⟨p, i, j, hij, rfl⟩
  · rintro ⟨p, i, j, hij, rfl⟩
    exact ⟨p, i, j, hij, rfl⟩

@[simp]
theorem eval_atMostOneColorCNF_iff {d N r : ℕ}
    {φ : latticeBox d N × Fin (r - 1) → Bool} :
    (atMostOneColorCNF d N r).eval φ = true ↔
      ∀ (p : latticeBox d N) (i j : Fin (r - 1)),
        i < j → ¬ (φ (p, i) = true ∧ φ (p, j) = true) := by
  rw [atMostOneColorCNF_def, eval_mk_toArray_iff]
  simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and, List.mem_finRange,
    List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h p i j hij ⟨hi, hj⟩
    have hc := h _ ⟨p, i, j, hij, rfl⟩
    rw [eval_clause_ofLiterals_iff] at hc
    rcases hc with ⟨lit, hlit, hval⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
    rcases hlit with rfl | rfl
    · exact Bool.false_ne_true (hval.symm.trans hi)
    · exact Bool.false_ne_true (hval.symm.trans hj)
  · rintro h _ ⟨p, i, j, hij, rfl⟩
    rw [eval_clause_ofLiterals_iff]
    by_cases hi : φ (p, i) = true
    · have hj : φ (p, j) = false := by
        cases hjp : φ (p, j) with
        | false => rfl
        | true => exact False.elim (h p i j hij ⟨hi, hjp⟩)
      exact ⟨((p, j), false), by simp, hj⟩
    · have hif : φ (p, i) = false := Bool.eq_false_iff.mpr hi
      exact ⟨((p, i), false), by simp, hif⟩

/-- Every valuation `schurColoringValuation Δ` induced by an `r`-coloring
`Δ : latticeBox d N → Fin r` satisfies `atMostOneColorCNF d N r`. -/
theorem eval_atMostOneColorCNF_schurColoringValuation {d N r : ℕ}
    (Δ : latticeBox d N → Fin r) :
    (atMostOneColorCNF d N r).eval (schurColoringValuation Δ) = true := by
  rw [eval_atMostOneColorCNF_iff]
  intro p i j hij ⟨hi, hj⟩
  rw [schurColoringValuation_eq_true_iff] at hi hj
  have hij_val : i.val < j.val := hij
  omega

/-- Inverse decoder reconstructing an `r`-coloring `latticeBox d N → Fin r` (for `1 ≤ r`) from a
Boolean valuation `φ : latticeBox d N × Fin (r - 1) → Bool`, selecting the first `m : Fin (r - 1)`
with `φ (p, m) = true` when one exists and defaulting to the last color `⟨r - 1, by omega⟩`
otherwise. -/
def coloringOfValuation {d N r : ℕ} (hr : 1 ≤ r)
    (φ : latticeBox d N × Fin (r - 1) → Bool) (p : latticeBox d N) : Fin r :=
  match (List.finRange (r - 1)).find? (fun m ↦ φ (p, m)) with
  | some m => ⟨m.val, by omega⟩
  | none => ⟨r - 1, by omega⟩

/-- Definitional unfolding of `coloringOfValuation`. -/
lemma coloringOfValuation_def {d N r : ℕ} (hr : 1 ≤ r)
    (φ : latticeBox d N × Fin (r - 1) → Bool) (p : latticeBox d N) :
    coloringOfValuation hr φ p =
      match (List.finRange (r - 1)).find? (fun m ↦ φ (p, m)) with
      | some m => ⟨m.val, by omega⟩
      | none => ⟨r - 1, by omega⟩ := by rfl

private lemma eq_of_eval_atMostOneColorCNF {d N r : ℕ}
    {φ : latticeBox d N × Fin (r - 1) → Bool}
    (hD : (atMostOneColorCNF d N r).eval φ = true) {p : latticeBox d N}
    {m₁ m₂ : Fin (r - 1)} (h₁ : φ (p, m₁) = true) (h₂ : φ (p, m₂) = true) :
    m₁ = m₂ := by
  rw [eval_atMostOneColorCNF_iff] at hD
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact False.elim (hD p m₁ m₂ hlt ⟨h₁, h₂⟩)
  · rfl
  · exact False.elim (hD p m₂ m₁ hgt ⟨h₂, h₁⟩)

/-- Under `atMostOneColorCNF d N r`, if `φ (p, m) = true`, then `coloringOfValuation hr φ p` equals
`⟨m.val, by omega⟩`. -/
theorem coloringOfValuation_eq_of_eq_true {d N r : ℕ} (hr : 1 ≤ r)
    {φ : latticeBox d N × Fin (r - 1) → Bool}
    (hD : (atMostOneColorCNF d N r).eval φ = true) {p : latticeBox d N} {m : Fin (r - 1)}
    (hm : φ (p, m) = true) :
    coloringOfValuation hr φ p = ⟨m.val, by omega⟩ := by
  rw [coloringOfValuation_def]
  cases hfind : (List.finRange (r - 1)).find? (fun m' ↦ φ (p, m')) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind m (List.mem_finRange m)
    exact hnone hm
  | some m₀ =>
    have hm₀ : φ (p, m₀) = true := List.find?_some (p := fun m' ↦ φ (p, m')) hfind
    have heq : m₀ = m := eq_of_eval_atMostOneColorCNF hD hm₀ hm
    subst heq; rfl

/-- For `1 ≤ r`, `coloringOfValuation hr φ p` equals the last color `⟨r - 1, by omega⟩` if and only
if `φ (p, m) = false` for all `m : Fin (r - 1)`. -/
theorem coloringOfValuation_eq_last_iff {d N r : ℕ} (hr : 1 ≤ r)
    (φ : latticeBox d N × Fin (r - 1) → Bool) (p : latticeBox d N) :
    coloringOfValuation hr φ p = ⟨r - 1, by omega⟩ ↔
      ∀ m : Fin (r - 1), φ (p, m) = false := by
  rw [coloringOfValuation_def]
  cases hfind : (List.finRange (r - 1)).find? (fun m' ↦ φ (p, m')) with
  | none =>
    simp only [true_iff]
    intro m
    exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp hfind m (List.mem_finRange m))
  | some m₀ =>
    have hm₀ : φ (p, m₀) = true := List.find?_some (p := fun m' ↦ φ (p, m')) hfind
    have hlt := m₀.isLt
    constructor
    · intro h
      have hv : m₀.val = r - 1 := congrArg Fin.val h
      omega
    · intro hall
      exact False.elim (Bool.false_ne_true ((hall m₀).symm.trans hm₀))

/-- Left-inverse identity: for `1 ≤ r`, decoding `schurColoringValuation Δ` via
`coloringOfValuation hr` recovers `Δ`. -/
@[simp]
theorem coloringOfValuation_schurColoringValuation {d N r : ℕ} (hr : 1 ≤ r)
    (Δ : latticeBox d N → Fin r) :
    coloringOfValuation hr (schurColoringValuation Δ) = Δ := by
  ext p
  by_cases hlt : (Δ p).val < r - 1
  · have htrue : schurColoringValuation Δ (p, ⟨(Δ p).val, hlt⟩) = true := by simp
    have hdec := coloringOfValuation_eq_of_eq_true hr
      (eval_atMostOneColorCNF_schurColoringValuation Δ) htrue
    exact congrArg Fin.val hdec
  · have hall : ∀ m : Fin (r - 1), schurColoringValuation Δ (p, m) = false :=
      (schurColoringValuation_eq_false_iff_last hr Δ p).mpr
        (Fin.ext (by have := (Δ p).isLt; dsimp; omega))
    have hlast := (coloringOfValuation_eq_last_iff hr (schurColoringValuation Δ) p).mpr hall
    have hp := (Δ p).isLt
    rw [hlast]; dsimp; omega

/-- Right-inverse identity: for `1 ≤ r`, any Boolean valuation `φ` satisfying
`atMostOneColorCNF d N r` is recovered by `schurColoringValuation (coloringOfValuation hr φ)`. -/
theorem schurColoringValuation_coloringOfValuation {d N r : ℕ} (hr : 1 ≤ r)
    {φ : latticeBox d N × Fin (r - 1) → Bool}
    (hD : (atMostOneColorCNF d N r).eval φ = true) :
    schurColoringValuation (coloringOfValuation hr φ) = φ := by
  funext ⟨p, m⟩
  by_cases hex : ∃ m₀ : Fin (r - 1), φ (p, m₀) = true
  · obtain ⟨m₀, hm₀⟩ := hex
    have hcol := coloringOfValuation_eq_of_eq_true hr hD hm₀
    rw [schurColoringValuation_apply, hcol]
    dsimp only
    by_cases hmeq : m₀ = m
    · subst hmeq; simp [hm₀]
    · have hval_ne : m₀.val ≠ m.val := fun hv ↦ hmeq (Fin.ext hv)
      have hfm : φ (p, m) = false := by
        cases hpm : φ (p, m) with
        | false => rfl
        | true => exact False.elim (hmeq (eq_of_eval_atMostOneColorCNF hD hm₀ hpm))
      simp [hval_ne, hfm]
  · push Not at hex
    have hall : ∀ m₀ : Fin (r - 1), φ (p, m₀) = false :=
      fun m₀ ↦ Bool.eq_false_iff.mpr (hex m₀)
    have hcol := (coloringOfValuation_eq_last_iff hr φ p).mpr hall
    rw [hall m, schurColoringValuation_eq_false_iff, hcol]
    have hm := m.isLt
    dsimp; omega

end ValuationAndAtMostOne

/-! ### 3. Configuration Families `\mathcal{F}` and Avoidance CNFs `\mathcal{C}_p`, `\mathcal{C}` -/

section ConfigCNFs

/-- Finite set of all `j`-nondegenerate Schur `k`-tuples `p : Fin k → latticeBox d N` in `[N]^d`. -/
noncomputable def nondegenSchurFinset (d j k N : ℕ) : Finset (Fin k → latticeBox d N) := by
  classical
  exact Finset.univ.filter (fun p ↦ IsNondegenSchur d j k (fun l ↦ (p l).1))

/-- Definitional unfolding of `nondegenSchurFinset`. -/
lemma nondegenSchurFinset_def (d j k N : ℕ) :
    nondegenSchurFinset d j k N =
      (by
        classical
        exact Finset.univ.filter (fun p ↦ IsNondegenSchur d j k (fun l ↦ (p l).1))) := by
  rfl

@[simp, grind =]
theorem mem_nondegenSchurFinset_iff {d j k N : ℕ} {p : Fin k → latticeBox d N} :
    p ∈ nondegenSchurFinset d j k N ↔ IsNondegenSchur d j k (fun l ↦ (p l).1) := by
  rw [nondegenSchurFinset_def]
  classical
  simp

/-- Finite point-set family `\mathcal{F}` of subsets `{p_0, ..., p_{k-1}} ⊆ latticeBox d N` traced
out by all `j`-nondegenerate Schur `k`-tuples in `[N]^d`. -/
noncomputable def nondegenSchurSetFamily (d j k N : ℕ) : Finset (Finset (latticeBox d N)) :=
  (nondegenSchurFinset d j k N).image (fun p ↦ Finset.univ.image p)

/-- Definitional unfolding of `nondegenSchurSetFamily`. -/
lemma nondegenSchurSetFamily_def (d j k N : ℕ) :
    nondegenSchurSetFamily d j k N =
      (nondegenSchurFinset d j k N).image (fun p ↦ Finset.univ.image p) := by rfl

@[simp, grind =]
theorem mem_nondegenSchurSetFamily_iff {d j k N : ℕ} {S : Finset (latticeBox d N)} :
    S ∈ nondegenSchurSetFamily d j k N ↔
      ∃ p : Fin k → latticeBox d N,
        IsNondegenSchur d j k (fun l ↦ (p l).1) ∧ Finset.univ.image p = S := by
  rw [nondegenSchurSetFamily_def, Finset.mem_image]
  simp only [mem_nondegenSchurFinset_iff]

/-- Characterization of `HasMonoNondegenSchur` via `nondegenSchurFinset`. -/
theorem hasMonoNondegenSchur_iff_exists_mem_nondegenSchurFinset {d N r j k : ℕ}
    {Δ : latticeBox d N → Fin r} :
    HasMonoNondegenSchur j k Δ ↔
      ∃ p ∈ nondegenSchurFinset d j k N, ∃ c : Fin r, ∀ l : Fin k, Δ (p l) = c := by
  rw [hasMonoNondegenSchur_iff]
  constructor
  · rintro ⟨x, hx, hnd, c, hc⟩
    exact ⟨fun l ↦ ⟨x l, hx l⟩, mem_nondegenSchurFinset_iff.mpr hnd, c, hc⟩
  · rintro ⟨p, hp, c, hc⟩
    exact ⟨fun l ↦ (p l).1, fun l ↦ (p l).2, mem_nondegenSchurFinset_iff.mp hp, c, hc⟩

/-- Characterization of `HasMonoNondegenSchur` via the point-set family `nondegenSchurSetFamily`:
an `r`-coloring `Δ` has a monochromatic `j`-nondegenerate Schur `k`-tuple if and only if some point
set `S ∈ nondegenSchurSetFamily d j k N` is monochromatic under `Δ`. -/
theorem hasMonoNondegenSchur_iff_exists_mem_nondegenSchurSetFamily {d N r j k : ℕ}
    {Δ : latticeBox d N → Fin r} :
    HasMonoNondegenSchur j k Δ ↔
      ∃ S ∈ nondegenSchurSetFamily d j k N, ∃ c : Fin r, ∀ q ∈ S, Δ q = c := by
  rw [hasMonoNondegenSchur_iff_exists_mem_nondegenSchurFinset]
  constructor
  · rintro ⟨p, hp, c, hc⟩
    refine ⟨Finset.univ.image p, ?_, c, ?_⟩
    · exact mem_nondegenSchurSetFamily_iff.mpr ⟨p, mem_nondegenSchurFinset_iff.mp hp, rfl⟩
    · simp only [Finset.forall_mem_image, Finset.mem_univ, true_implies]
      exact hc
  · rintro ⟨S, hS, c, hc⟩
    obtain ⟨p, hp, rfl⟩ := mem_nondegenSchurSetFamily_iff.mp hS
    simp only [Finset.forall_mem_image, Finset.mem_univ, true_implies] at hc
    exact ⟨p, mem_nondegenSchurFinset_iff.mpr hp, c, hc⟩

/-- Syntactic per-configuration CNF formula `\mathcal{C}_p` forbidding `p : Fin k → latticeBox d N`
from being monochromatic in any of the `r` colors:
`(⋀_{i ∈ Fin (r - 1)} ⋁_{l ∈ Fin k} ¬ φ_i(p_l)) ∧ (⋁_{i ∈ Fin (r - 1)} ⋁_{l ∈ Fin k} φ_i(p_l))`. -/
def configClauseCNF {d N : ℕ} (r : ℕ) {k : ℕ} (p : Fin k → latticeBox d N) :
    Std.Sat.CNF (latticeBox d N × Fin (r - 1)) where
  clauses :=
    (((List.finRange (r - 1)).map fun i ↦
        Std.Sat.CNF.Clause.ofLiterals
          ((List.finRange k).map fun l ↦ ((p l, i), false))) ++
      [Std.Sat.CNF.Clause.ofLiterals
        ((List.finRange (r - 1)).flatMap fun i ↦
          (List.finRange k).map fun l ↦ ((p l, i), true))]).toArray

/-- Definitional unfolding of `configClauseCNF`. -/
lemma configClauseCNF_def {d N : ℕ} (r : ℕ) {k : ℕ} (p : Fin k → latticeBox d N) :
    configClauseCNF r p =
      ⟨(((List.finRange (r - 1)).map fun i ↦
          Std.Sat.CNF.Clause.ofLiterals
            ((List.finRange k).map fun l ↦ ((p l, i), false))) ++
        [Std.Sat.CNF.Clause.ofLiterals
          ((List.finRange (r - 1)).flatMap fun i ↦
            (List.finRange k).map fun l ↦ ((p l, i), true))]).toArray⟩ := by
  rfl

@[simp]
theorem eval_configClauseCNF_iff {d N r k : ℕ} {p : Fin k → latticeBox d N}
    {φ : latticeBox d N × Fin (r - 1) → Bool} :
    (configClauseCNF r p).eval φ = true ↔
      (∀ i : Fin (r - 1), ∃ l : Fin k, φ (p l, i) = false) ∧
        ∃ (i : Fin (r - 1)) (l : Fin k), φ (p l, i) = true := by
  rw [configClauseCNF_def, eval_mk_toArray_iff]
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_singleton]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := h _ (Or.inl ⟨i, rfl⟩)
      rw [eval_clause_ofLiterals_iff] at hi
      rcases hi with ⟨lit, hlit, hval⟩
      simp only [List.mem_map, List.mem_finRange, true_and] at hlit
      rcases hlit with ⟨l, rfl⟩
      exact ⟨l, hval⟩
    · have hpos := h _ (Or.inr rfl)
      rw [eval_clause_ofLiterals_iff] at hpos
      rcases hpos with ⟨lit, hlit, hval⟩
      simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, true_and] at hlit
      rcases hlit with ⟨i, l, rfl⟩
      exact ⟨i, l, hval⟩
  · rintro ⟨hneg, i₀, l₀, hpos⟩ c hc
    rcases hc with ⟨i, rfl⟩ | rfl
    · obtain ⟨l, hl⟩ := hneg i
      rw [eval_clause_ofLiterals_iff]
      exact ⟨((p l, i), false), List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩, hl⟩
    · rw [eval_clause_ofLiterals_iff]
      refine ⟨((p l₀, i₀), true), ?_, hpos⟩
      simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
      exact ⟨i₀, l₀, rfl⟩

/-- Syntactic CNF formula `\mathcal{C}` concatenating `configClauseCNF r p` across all
`j`-nondegenerate Schur `k`-tuples `p ∈ nondegenSchurFinset d j k N`. -/
noncomputable def noMonoConfigCNF (d j r k N : ℕ) :
    Std.Sat.CNF (latticeBox d N × Fin (r - 1)) :=
  (nondegenSchurFinset d j k N).toList.foldr (fun p acc ↦ configClauseCNF r p ++ acc) .empty

/-- Definitional unfolding of `noMonoConfigCNF`. -/
lemma noMonoConfigCNF_def (d j r k N : ℕ) :
    noMonoConfigCNF d j r k N =
      (nondegenSchurFinset d j k N).toList.foldr (fun p acc ↦ configClauseCNF r p ++ acc)
        .empty := by
  rfl

@[simp]
theorem mem_noMonoConfigCNF_iff {d j r k N : ℕ}
    {c : Std.Sat.CNF.Clause (latticeBox d N × Fin (r - 1))} :
    c ∈ noMonoConfigCNF d j r k N ↔
      ∃ p ∈ nondegenSchurFinset d j k N, c ∈ configClauseCNF r p := by
  rw [noMonoConfigCNF_def, mem_foldr_append_iff]
  simp only [Finset.mem_toList]

@[simp]
theorem eval_noMonoConfigCNF_iff {d j r k N : ℕ}
    {φ : latticeBox d N × Fin (r - 1) → Bool} :
    (noMonoConfigCNF d j r k N).eval φ = true ↔
      ∀ p ∈ nondegenSchurFinset d j k N, (configClauseCNF r p).eval φ = true := by
  rw [noMonoConfigCNF_def, eval_foldr_append_iff]
  simp only [Finset.mem_toList]

/-- Combined syntactic CNF formula `\mathcal{D} ∧ \mathcal{C}` encoding `r`-colorings of `[N]^d`
free of monochromatic `j`-nondegenerate Schur `k`-tuples. -/
noncomputable def schurLatticeCNF (d j r k N : ℕ) :
    Std.Sat.CNF (latticeBox d N × Fin (r - 1)) :=
  atMostOneColorCNF d N r ++ noMonoConfigCNF d j r k N

/-- Definitional unfolding of `schurLatticeCNF`. -/
lemma schurLatticeCNF_def (d j r k N : ℕ) :
    schurLatticeCNF d j r k N = atMostOneColorCNF d N r ++ noMonoConfigCNF d j r k N := by rfl

@[simp]
theorem mem_schurLatticeCNF_iff {d j r k N : ℕ}
    {c : Std.Sat.CNF.Clause (latticeBox d N × Fin (r - 1))} :
    c ∈ schurLatticeCNF d j r k N ↔
      c ∈ atMostOneColorCNF d N r ∨ c ∈ noMonoConfigCNF d j r k N := by
  rw [schurLatticeCNF_def, Std.Sat.CNF.mem_append]

/-- Boolean conjunction decomposition of `Std.Sat.CNF.eval` on `schurLatticeCNF`. -/
theorem eval_schurLatticeCNF {d j r k N : ℕ}
    (φ : latticeBox d N × Fin (r - 1) → Bool) :
    (schurLatticeCNF d j r k N).eval φ =
      ((atMostOneColorCNF d N r).eval φ && (noMonoConfigCNF d j r k N).eval φ) := by
  rw [schurLatticeCNF_def, Std.Sat.CNF.eval_append]

end ConfigCNFs

/-! ### 4. Main Equivalence Theorems and SAT Threshold Characterizations -/

section MainEquivalences

/-- For `1 ≤ r`, an `r`-coloring `Δ : latticeBox d N → Fin r` satisfies `configClauseCNF r p` under
`schurColoringValuation Δ` if and only if the tuple `p : Fin k → latticeBox d N` is not
monochromatic under `Δ`. -/
theorem eval_configClauseCNF_schurColoringValuation_iff {d N r k : ℕ} (hr : 1 ≤ r)
    (Δ : latticeBox d N → Fin r) (p : Fin k → latticeBox d N) :
    (configClauseCNF r p).eval (schurColoringValuation Δ) = true ↔
      ¬ ∃ c : Fin r, ∀ l : Fin k, Δ (p l) = c := by
  rw [eval_configClauseCNF_iff]
  constructor
  · rintro ⟨hneg, i₀, l₀, hpos⟩ ⟨c, hc⟩
    by_cases hlt : c.val < r - 1
    · obtain ⟨l, hl⟩ := hneg ⟨c.val, hlt⟩
      rw [schurColoringValuation_eq_false_iff, hc l] at hl
      exact hl rfl
    · rw [schurColoringValuation_eq_true_iff, hc l₀] at hpos
      have hi₀ := i₀.isLt
      omega
  · intro hnot
    push Not at hnot
    refine ⟨fun i ↦ ?_, ?_⟩
    · obtain ⟨l, hl⟩ := hnot ⟨i.val, by omega⟩
      refine ⟨l, schurColoringValuation_eq_false_iff.mpr ?_⟩
      intro hv
      exact hl (Fin.ext hv)
    · obtain ⟨l, hl⟩ := hnot ⟨r - 1, by omega⟩
      have hne : (Δ (p l)).val ≠ r - 1 := fun hv ↦ hl (Fin.ext hv)
      have hlt : (Δ (p l)).val < r - 1 := by have := (Δ (p l)).isLt; omega
      exact ⟨⟨(Δ (p l)).val, hlt⟩, l, schurColoringValuation_eq_true_iff.mpr rfl⟩

/-- For `1 ≤ r`, `noMonoConfigCNF d j r k N` evaluates to `true` on `schurColoringValuation Δ` if
and only if `Δ` admits no monochromatic `j`-nondegenerate Schur `k`-tuple. -/
theorem eval_noMonoConfigCNF_schurColoringValuation_iff {d j r k N : ℕ} (hr : 1 ≤ r)
    (Δ : latticeBox d N → Fin r) :
    (noMonoConfigCNF d j r k N).eval (schurColoringValuation Δ) = true ↔
      ¬ HasMonoNondegenSchur j k Δ := by
  rw [eval_noMonoConfigCNF_iff, hasMonoNondegenSchur_iff_exists_mem_nondegenSchurFinset]
  push Not
  refine forall₂_congr fun p _ ↦ ?_
  rw [eval_configClauseCNF_schurColoringValuation_iff hr]
  push Not; rfl

/-- **Main CNF coloring equivalence (`\mathcal{D} ∧ \mathcal{C}`)**: for `1 ≤ r` and any
`r`-coloring `Δ : latticeBox d N → Fin r`, the combined syntactic CNF `schurLatticeCNF d j r k N`
evaluates to `true` under `schurColoringValuation Δ` if and only if `Δ` has no monochromatic
`j`-nondegenerate Schur `k`-tuple in `[N]^d`. -/
theorem eval_schurLatticeCNF_schurColoringValuation_iff {d j r k N : ℕ} (hr : 1 ≤ r)
    (Δ : latticeBox d N → Fin r) :
    (schurLatticeCNF d j r k N).eval (schurColoringValuation Δ) = true ↔
      ¬ HasMonoNondegenSchur j k Δ := by
  rw [eval_schurLatticeCNF, eval_atMostOneColorCNF_schurColoringValuation Δ, Bool.true_and,
    eval_noMonoConfigCNF_schurColoringValuation_iff hr Δ]

/-- **Arbitrary Boolean assignment equivalence**: for `1 ≤ r` and any assignment
`φ : latticeBox d N × Fin (r - 1) → Bool`, `schurLatticeCNF d j r k N` evaluates to `true` under
`φ` if and only if `φ` satisfies `atMostOneColorCNF d N r` and the decoded `r`-coloring
`coloringOfValuation hr φ` admits no monochromatic `j`-nondegenerate Schur `k`-tuple. -/
theorem eval_schurLatticeCNF_iff {d j r k N : ℕ} (hr : 1 ≤ r)
    {φ : latticeBox d N × Fin (r - 1) → Bool} :
    (schurLatticeCNF d j r k N).eval φ = true ↔
      (atMostOneColorCNF d N r).eval φ = true ∧
        ¬ HasMonoNondegenSchur j k (coloringOfValuation hr φ) := by
  rw [eval_schurLatticeCNF, Bool.and_eq_true]
  refine and_congr_right fun hD ↦ ?_
  conv_lhs => rw [← schurColoringValuation_coloringOfValuation hr hD]
  exact eval_noMonoConfigCNF_schurColoringValuation_iff hr (coloringOfValuation hr φ)

/-- **SAT satisfiability characterization**: for `1 ≤ r`, `schurLatticeCNF d j r k N` is
satisfiable if and only if there exists an `r`-coloring `Δ : latticeBox d N → Fin r` avoiding
monochromatic `j`-nondegenerate Schur `k`-tuples. -/
theorem exists_eval_schurLatticeCNF_iff {d j r k N : ℕ} (hr : 1 ≤ r) :
    (∃ φ : latticeBox d N × Fin (r - 1) → Bool,
      (schurLatticeCNF d j r k N).eval φ = true) ↔
    ∃ Δ : latticeBox d N → Fin r, ¬ HasMonoNondegenSchur j k Δ := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨coloringOfValuation hr φ, ((eval_schurLatticeCNF_iff hr).mp hφ).2⟩
  · rintro ⟨Δ, hΔ⟩
    exact ⟨schurColoringValuation Δ,
      (eval_schurLatticeCNF_schurColoringValuation_iff hr Δ).mpr hΔ⟩

/-- **SAT unsatisfiability characterization of `IsLatticeSchurRamsey`**: for `1 ≤ r` and `0 < N`,
every Boolean assignment evaluates `schurLatticeCNF d j r k N` to `false` if and only if
`IsLatticeSchurRamsey d j r k N` holds. -/
theorem forall_eval_schurLatticeCNF_eq_false_iff {d j r k N : ℕ} (hr : 1 ≤ r) (hN : 0 < N) :
    (∀ φ : latticeBox d N × Fin (r - 1) → Bool,
      (schurLatticeCNF d j r k N).eval φ = false) ↔
    IsLatticeSchurRamsey d j r k N := by
  have hneg : (∀ φ : latticeBox d N × Fin (r - 1) → Bool,
      (schurLatticeCNF d j r k N).eval φ = false) ↔
      ¬ ∃ φ : latticeBox d N × Fin (r - 1) → Bool,
        (schurLatticeCNF d j r k N).eval φ = true := by
    simp only [Bool.eq_false_iff]
    push Not; rfl
  rw [hneg, exists_eval_schurLatticeCNF_iff hr, isLatticeSchurRamsey_iff]
  push Not
  exact ⟨fun h ↦ ⟨hN, h⟩, fun h ↦ h.2⟩

/-- Equivalently in `Std.Sat.CNF.Unsat` form: for `1 ≤ r` and `0 < N`,
`(schurLatticeCNF d j r k N).Unsat` holds if and only if `IsLatticeSchurRamsey d j r k N`. -/
theorem unsat_schurLatticeCNF_iff {d j r k N : ℕ} (hr : 1 ≤ r) (hN : 0 < N) :
    (schurLatticeCNF d j r k N).Unsat ↔ IsLatticeSchurRamsey d j r k N := by
  rw [Std.Sat.CNF.unsat_def, forall_eval_schurLatticeCNF_eq_false_iff hr hN]

/-- **SAT satisfiability characterization of `N < modifiedSchurNumber d j r k`**: for `1 ≤ r` and
`0 < N`, whenever a valid Ramsey box size exists, `schurLatticeCNF d j r k N` is satisfiable if and
only if `N < modifiedSchurNumber d j r k`. -/
theorem exists_eval_schurLatticeCNF_iff_lt_modifiedSchurNumber {d j r k N : ℕ}
    (hr : 1 ≤ r) (hN : 0 < N) (hex : ∃ M, IsLatticeSchurRamsey d j r k M) :
    (∃ φ : latticeBox d N × Fin (r - 1) → Bool,
      (schurLatticeCNF d j r k N).eval φ = true) ↔
    N < modifiedSchurNumber d j r k := by
  rw [lt_modifiedSchurNumber_iff_of_exists hex, ← forall_eval_schurLatticeCNF_eq_false_iff hr hN]
  simp only [Bool.eq_false_iff]
  push Not; rfl

/-- **SAT unsatisfiability characterization of `modifiedSchurNumber d j r k ≤ N`**: for `1 ≤ r` and
`0 < N`, whenever a valid Ramsey box size exists, `schurLatticeCNF d j r k N` evaluates to `false`
on every assignment if and only if `modifiedSchurNumber d j r k ≤ N`. -/
theorem forall_eval_schurLatticeCNF_eq_false_iff_modifiedSchurNumber_le {d j r k N : ℕ}
    (hr : 1 ≤ r) (hN : 0 < N) (hex : ∃ M, IsLatticeSchurRamsey d j r k M) :
    (∀ φ : latticeBox d N × Fin (r - 1) → Bool,
      (schurLatticeCNF d j r k N).eval φ = false) ↔
    modifiedSchurNumber d j r k ≤ N := by
  rw [modifiedSchurNumber_le_iff_of_exists hex, forall_eval_schurLatticeCNF_eq_false_iff hr hN]

end MainEquivalences

end Papers.arxiv_2112_03127
