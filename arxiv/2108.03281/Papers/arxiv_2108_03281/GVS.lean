module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Lorna Treffert, James
   Ostrowski, Phillip C. Lotshaw, Travis S. Humble, George Siopsis, "Globally optimizing QAOA
   circuit depth for constrained optimization problems", arXiv:2108.03281,
   https://arxiv.org/abs/2108.03281. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03281.SATFormulations

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global Variable Substitution (GVS) and Theorem 2 (`thm:simplesplitdegree`)

Formalizes Section 3 (`main.tex:331-497`) of `arXiv:2108.03281`:

- **GVS algebraic constraints (`main.tex:340-346`)**: counterexample to the literal negative slack
  sign in Eq. (7) (`main.tex:343`), paired with the sharp repaired McCormick/Fortet binary
  equality constraints enforcing `u_j = ∏_{i ∈ S} x_i` for every subset `S` of size `≥ 2` using
  `|S| - 1` first-constraint slacks and `|S|` second-constraint slacks.
- **Theorem 2 (`thm:simplesplitdegree`, `main.tex:350-368`)**: exact degree formulas in the
  substitution-induced derived graph `gvsSubGraph D` for every slack variable `δ_{c,k}`, every
  original variable `x_i`, and every substitution variable `u_j`.
- **3-SAT GVS specialization (`main.tex:375-410`)**: reduction of Theorem 2 to pair substitutions
  (`|u| = 2`, `m_u = 1`), full derived graph `gvsFullGraph` including unsubstituted 2-variable
  clause-expansion edges `P`, exact Eqs. (9)–(11), exact ancillary qubit count `4 |U|`, Vizing
  circuit-depth dichotomy, and an unconditional non-degenerate witness.
-/

public section

namespace Papers.arxiv_2108_03281

open Finset

section GVSConstraints

variable {V : Type*}

/-- The paper's literal first GVS constraint Eq. (7) (`main.tex:343`):
`u = ∑_{i ∈ S} x_i - ∑_{k=1}^m δ_k - (|S| - 1)`. -/
def paperGVSConstraint1 (S : Finset V) (m : ℕ) (x : V → Bool) (u : Bool)
    (δ : Fin m → Bool) : Prop :=
  boolInt u = (∑ i ∈ S, boolInt (x i)) - (∑ k : Fin m, boolInt (δ k)) - ((S.card : ℤ) - 1)

/-- Second GVS constraints Eq. (8) (`main.tex:344`): `u = x_i - δ'_i` for all `i ∈ S`. -/
def gvsConstraint2 (S : Finset V) (x : V → Bool) (u : Bool) (δ' : S → Bool) : Prop :=
  ∀ i : S, boolInt u = boolInt (x i.1) - boolInt (δ' i)

/-- **Formalization Note 3 (counterexample to Eq. (7), `main.tex:343`)**: with the minus sign
before `∑ δ_k` on `S = {0, 1}` (`|S| = 2`, `m = 1`):
1. When `x = (0, 0)` and `u = 0 = x₀ x₁`, no binary slack `δ` satisfies Eq. (7).
2. When `x = (1, 1)` and `u = 0 ≠ x₀ x₁`, `δ = 1` and `δ' = (1, 1)` satisfy both Eq. (7) and
   Eq. (8). -/
theorem gvsConstraint_paper_counterexample :
    let S : Finset (Fin 2) := Finset.univ
    (∀ δ : Fin 1 → Bool, ¬ paperGVSConstraint1 S 1 (fun _ ↦ false) false δ) ∧
    (∃ (δ : Fin 1 → Bool) (δ' : S → Bool),
      paperGVSConstraint1 S 1 (fun _ ↦ true) false δ ∧
      gvsConstraint2 S (fun _ ↦ true) false δ') := by
  refine ⟨?_, ⟨fun _ ↦ true, fun _ ↦ true, ?_, ?_⟩⟩
  · intro δ h
    unfold paperGVSConstraint1 at h
    cases hd : δ 0 <;> simp [hd] at h
  · simp [paperGVSConstraint1]
  · intro i; simp

/-- Sharp repaired first GVS constraint (`main.tex:343`):
`u = ∑_{i ∈ S} x_i + ∑_{k=1}^{|S|-1} δ_k - (|S| - 1)`, which uses the identical variable support
as Eq. (7) and hence induces the identical derived graph. -/
def gvsConstraint1 (S : Finset V) (x : V → Bool) (u : Bool)
    (δ : Fin (S.card - 1) → Bool) : Prop :=
  boolInt u = (∑ i ∈ S, boolInt (x i)) +
    (∑ k : Fin (S.card - 1), boolInt (δ k)) - ((S.card : ℤ) - 1)

/-- **Exactness of the repaired GVS constraints (`main.tex:340-346`)**: for any finite variable
subset `S`, binary slacks satisfying `gvsConstraint1` and `gvsConstraint2` exist if and only if
`u = ∏_{i ∈ S} x_i`. -/
theorem exists_gvsSlacks_iff_prod (S : Finset V) (x : V → Bool) (u : Bool) :
    (∃ (δ : Fin (S.card - 1) → Bool) (δ' : S → Bool),
      gvsConstraint1 S x u δ ∧ gvsConstraint2 S x u δ') ↔
      boolInt u = ∏ i ∈ S, boolInt (x i) := by
  classical
  constructor
  · rintro ⟨δ, δ', h1, h2⟩
    by_cases hall : ∀ i ∈ S, x i = true
    · have hsum : ∑ i ∈ S, boolInt (x i) = (S.card : ℤ) := by
        calc ∑ i ∈ S, boolInt (x i) = ∑ _i ∈ S, (1 : ℤ) :=
              Finset.sum_congr rfl fun i hi ↦ by simp [hall i hi]
          _ = (S.card : ℤ) := by simp
      have hprod : ∏ i ∈ S, boolInt (x i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [hall i hi]
      have hδ_nn : 0 ≤ ∑ k : Fin (S.card - 1), boolInt (δ k) :=
        Finset.sum_nonneg fun k _ ↦ by cases δ k <;> simp
      unfold gvsConstraint1 at h1
      rw [hsum] at h1
      rw [hprod]
      cases hu : u <;> simp [hu] at h1 ⊢
      linarith
    · push Not at hall
      obtain ⟨i₀, hi₀, hxf⟩ := hall
      have hx0 : x i₀ = false := Bool.eq_false_iff.2 hxf
      have hprod : ∏ i ∈ S, boolInt (x i) = 0 :=
        Finset.prod_eq_zero hi₀ (by simp [hx0])
      have h2i := h2 ⟨i₀, hi₀⟩
      rw [hx0] at h2i
      rw [hprod]
      cases hu : u <;> cases hδ : δ' ⟨i₀, hi₀⟩ <;> simp [hu, hδ] at h2i ⊢
  · intro heq
    let Z : Finset V := S.filter fun i ↦ x i = false
    have hsum_x : ∑ i ∈ S, boolInt (x i) = (S.card : ℤ) - (Z.card : ℤ) := by
      have hdisj : Disjoint (S.filter fun i ↦ x i = true) Z := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        have ht : x i = true := (Finset.mem_filter.1 h1).2
        have hf : x i = false := (Finset.mem_filter.1 h2).2
        rw [ht] at hf; exact Bool.noConfusion hf
      have hunion : (S.filter fun i ↦ x i = true) ∪ Z = S := by
        ext i
        simp only [Z, Finset.mem_union, Finset.mem_filter]
        cases x i <;> simp
      have hpart : (S.filter fun i ↦ x i = true).card + Z.card = S.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hstep : ∀ i, boolInt (x i) = if x i = true then 1 else 0 := fun i ↦ by
        cases x i <;> simp
      have hsum_t : ∑ i ∈ S, boolInt (x i) = ((S.filter fun i ↦ x i = true).card : ℤ) := by
        simp_rw [hstep]
        simp [Finset.sum_boole]
      omega
    let δ' : S → Bool := fun i ↦ x i.1 && !u
    have h2 : gvsConstraint2 S x u δ' := by
      intro i
      by_cases hu : u = true
      · have hprod1 : ∏ j ∈ S, boolInt (x j) = 1 := by
          rw [← heq, hu]; simp
        have hxi : x i.1 = true := by
          by_contra hne
          have hxf : x i.1 = false := Bool.eq_false_iff.2 hne
          have h0 : ∏ j ∈ S, boolInt (x j) = 0 :=
            Finset.prod_eq_zero i.2 (by simp [hxf])
          omega
        simp [δ', hu, hxi]
      · have huf : u = false := Bool.eq_false_iff.2 hu
        simp only [δ', huf, Bool.not_false, Bool.and_true]
        cases x i.1 <;> simp
    by_cases hz : Z.card = 0
    · have hall : ∀ i ∈ S, x i = true := by
        intro i hi
        by_contra hne
        have hxf : x i = false := Bool.eq_false_iff.2 hne
        have hmem : i ∈ Z := Finset.mem_filter.2 ⟨hi, hxf⟩
        have hpos : 0 < Z.card := Finset.card_pos.2 ⟨i, hmem⟩
        omega
      have hprod1 : ∏ i ∈ S, boolInt (x i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [hall i hi]
      refine ⟨fun _ ↦ false, δ', ?_, h2⟩
      unfold gvsConstraint1
      rw [heq, hprod1, hsum_x, hz]
      simp
    · have hz_pos : 1 ≤ Z.card := Nat.one_le_iff_ne_zero.2 hz
      have hz_le : Z.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 (by omega : 0 < Z.card)
      have hprod0 : ∏ i ∈ S, boolInt (x i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_filter.1 hi₀).1
          (by simp [(Finset.mem_filter.1 hi₀).2])
      let δ : Fin (S.card - 1) → Bool := fun k ↦ decide (k.1 < Z.card - 1)
      have hsum_δ : ∑ k : Fin (S.card - 1), boolInt (δ k) = ((Z.card - 1 : ℕ) : ℤ) := by
        have hcard_flt : (Finset.univ.filter fun k : Fin (S.card - 1) ↦ k.1 < Z.card - 1).card =
            Z.card - 1 := by
          let emb : Fin (Z.card - 1) ↪ Fin (S.card - 1) :=
            Fin.castLEEmb (Nat.sub_le_sub_right hz_le 1)
          have hEq : (Finset.univ.filter fun k : Fin (S.card - 1) ↦ k.1 < Z.card - 1) =
              Finset.univ.map emb := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
              Fin.castLEEmb_apply]
            constructor
            · intro hk; exact ⟨⟨k.1, hk⟩, rfl⟩
            · rintro ⟨j, rfl⟩; exact j.2
          rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        have hstep : ∀ k : Fin (S.card - 1), boolInt (δ k) =
            if k.1 < Z.card - 1 then 1 else 0 := fun k ↦ by
          by_cases hk : k.1 < Z.card - 1 <;> simp [δ, hk]
        simp_rw [hstep]
        simp [Finset.sum_boole, hcard_flt]
      refine ⟨δ, δ', ?_, h2⟩
      unfold gvsConstraint1
      rw [heq, hprod0, hsum_x, hsum_δ]
      omega

end GVSConstraints

section GeneralGVSTheorem2

/-- A global variable substitution (GVS) decomposition of a finite collection of squarefree
monomials (each of size `≥ 3`) into disjoint 2-factor products (`main.tex:335-360`). -/
structure GVSDecomposition (V : Type*) [DecidableEq V] where
  /-- Set `M` of original higher-degree squarefree monomials (`|m| ≥ 3`). -/
  monomials : Finset (Finset V)
  /-- Every monomial in `M` contains at least 3 variables. -/
  monomial_card_ge_three : ∀ m ∈ monomials, 3 ≤ m.card
  /-- Set `U` of all global substitutions made (each replacing `≥ 2` variables). -/
  subs : Finset (Finset V)
  /-- Every substitution in `U` replaces at least 2 variables. -/
  sub_card_ge_two : ∀ u ∈ subs, 2 ≤ u.card
  /-- Number `m_{u}` of first-constraint slack variables for substitution `u` (`main.tex:343`). -/
  slackCount : Finset V → ℕ
  /-- First factor in the disjoint 2-factor decomposition of monomial `m`. -/
  factorA : Finset V → Finset V
  /-- Second factor in the disjoint 2-factor decomposition of monomial `m`. -/
  factorB : Finset V → Finset V
  /-- The two factors of each monomial are disjoint (`main.tex:337`). -/
  split_disjoint : ∀ m ∈ monomials, Disjoint (factorA m) (factorB m)
  /-- The two factors partition each monomial `m`. -/
  split_union : ∀ m ∈ monomials, factorA m ∪ factorB m = m
  /-- The first factor of each monomial is nonempty. -/
  split_nonemptyA : ∀ m ∈ monomials, (factorA m).Nonempty
  /-- The second factor of each monomial is nonempty. -/
  split_nonemptyB : ∀ m ∈ monomials, (factorB m).Nonempty
  /-- Every first factor of size `≥ 2` is an active substitution in `U`. -/
  factorA_mem_subs : ∀ m ∈ monomials, 2 ≤ (factorA m).card → factorA m ∈ subs
  /-- Every second factor of size `≥ 2` is an active substitution in `U`. -/
  factorB_mem_subs : ∀ m ∈ monomials, 2 ≤ (factorB m).card → factorB m ∈ subs

namespace GVSDecomposition

variable {V : Type*} [DecidableEq V] (D : GVSDecomposition V)

/-- Vertices of the GVS derived graph: original variables `x_i`, substitution variables `u_j`,
first-constraint slacks `δ^{(1)}_{u,k}`, and second-constraint slacks `δ^{(2)}_{u,i}`. -/
inductive Vertex where
  | var (i : V)
  | sub (u : D.subs)
  | slack1 (u : D.subs) (k : Fin (D.slackCount u.1))
  | slack2 (u : D.subs) (i : u.1)

/-- Predicate picking out original variable vertices `x_i`. -/
def Vertex.isVar : D.Vertex → Bool
  | .var _ => true
  | .sub _ => false
  | .slack1 _ _ => false
  | .slack2 _ _ => false

/-- Explicit equivalence between `D.Vertex` and the disjoint union of original variables,
substitution variables, and both slack families. -/
def vertexEquiv :
    (V ⊕ (D.subs ⊕ ((u : D.subs) × Fin (D.slackCount u.1)) ⊕ ((u : D.subs) × u.1))) ≃
      D.Vertex where
  toFun
    | .inl i => .var i
    | .inr (.inl u) => .sub u
    | .inr (.inr (.inl ⟨u, k⟩)) => .slack1 u k
    | .inr (.inr (.inr ⟨u, i⟩)) => .slack2 u i
  invFun
    | .var i => .inl i
    | .sub u => .inr (.inl u)
    | .slack1 u k => .inr (.inr (.inl ⟨u, k⟩))
    | .slack2 u i => .inr (.inr (.inr ⟨u, i⟩))
  left_inv s := by rcases s with i | u | ⟨u, k⟩ | ⟨u, i⟩ <;> rfl
  right_inv w := by cases w <;> rfl

instance [Fintype V] : Fintype D.Vertex :=
  Fintype.ofEquiv _ D.vertexEquiv

instance instDecidableEqVertex : DecidableEq D.Vertex := fun w₁ w₂ ↦ by
  cases w₁ with
  | var i =>
    cases w₂ with
    | var j => exact decidable_of_iff (i = j) ⟨by rintro rfl; rfl, Vertex.var.inj⟩
    | _ => exact isFalse (fun h ↦ by cases h)
  | sub u =>
    cases w₂ with
    | sub u' => exact decidable_of_iff (u = u') ⟨by rintro rfl; rfl, Vertex.sub.inj⟩
    | _ => exact isFalse (fun h ↦ by cases h)
  | slack1 u k =>
    cases w₂ with
    | slack1 u' k' =>
      by_cases hu : u = u'
      · subst hu
        exact decidable_of_iff (k = k') ⟨by rintro rfl; rfl, fun h ↦ by cases h; rfl⟩
      · exact isFalse (fun h ↦ hu (by cases h; rfl))
    | _ => exact isFalse (fun h ↦ by cases h)
  | slack2 u i =>
    cases w₂ with
    | slack2 u' j =>
      by_cases hu : u = u'
      · subst hu
        exact decidable_of_iff (i = j) ⟨by rintro rfl; rfl, fun h ↦ by cases h; rfl⟩
      · exact isFalse (fun h ↦ hu (by cases h; rfl))
    | _ => exact isFalse (fun h ↦ by cases h)

/-- Set `U_i` of substitutions containing variable `x_i` (`main.tex:351`). -/
def subsContaining (i : V) : Finset (Finset V) :=
  D.subs.filter fun u ↦ i ∈ u

/-- Membership characterization of `D.subsContaining i`. -/
theorem mem_subsContaining_iff {i : V} {u : Finset V} :
    u ∈ D.subsContaining i ↔ u ∈ D.subs ∧ i ∈ u := by
  simp [subsContaining]

/-- Set `C'_{x_i}` of monomials containing `x_i` in which `x_i` is not contained in any
substitution used for that monomial (i.e., `{i}` is one of the two factors of `m`,
`main.tex:360`). -/
def unsubMonomials (i : V) : Finset (Finset V) :=
  D.monomials.filter fun m ↦ D.factorA m = {i} ∨ D.factorB m = {i}

/-- Membership characterization of `D.unsubMonomials i`. -/
theorem mem_unsubMonomials_iff {i : V} {m : Finset V} :
    m ∈ D.unsubMonomials i ↔ m ∈ D.monomials ∧ (D.factorA m = {i} ∨ D.factorB m = {i}) := by
  simp [unsubMonomials]

/-- Set `C_{u_j}` of monomials using substitution `u` (`main.tex:360`). -/
def monomialsUsing (u : Finset V) : Finset (Finset V) :=
  D.monomials.filter fun m ↦ D.factorA m = u ∨ D.factorB m = u

/-- Membership characterization of `D.monomialsUsing u`. -/
theorem mem_monomialsUsing_iff {u m : Finset V} :
    m ∈ D.monomialsUsing u ↔ m ∈ D.monomials ∧ (D.factorA m = u ∨ D.factorB m = u) := by
  simp [monomialsUsing]

/-- Whether vertex `w` participates in the first constraint Eq. (7) of substitution `u`. -/
def inConstraint1 (u : D.subs) : D.Vertex → Prop
  | .var i => i ∈ u.1
  | .sub u' => u' = u
  | .slack1 u' _ => u' = u
  | .slack2 _ _ => False

/-- Evaluation of `inConstraint1` on a variable vertex. -/
@[simp] theorem inConstraint1_var (u : D.subs) (i : V) :
    D.inConstraint1 u (.var i) ↔ i ∈ u.1 := by simp [inConstraint1]

/-- Evaluation of `inConstraint1` on a substitution vertex. -/
@[simp] theorem inConstraint1_sub (u u' : D.subs) :
    D.inConstraint1 u (.sub u') ↔ u' = u := by simp [inConstraint1]

/-- Evaluation of `inConstraint1` on a first-constraint slack vertex. -/
@[simp] theorem inConstraint1_slack1 (u u' : D.subs) (k : Fin (D.slackCount u'.1)) :
    D.inConstraint1 u (.slack1 u' k) ↔ u' = u := by simp [inConstraint1]

/-- Evaluation of `inConstraint1` on a second-constraint slack vertex. -/
@[simp] theorem inConstraint1_slack2 (u u' : D.subs) (i : u'.1) :
    D.inConstraint1 u (.slack2 u' i) ↔ False := by simp [inConstraint1]

/-- Whether vertex `w` participates in the second constraint Eq. (8) of substitution `u` for
variable `i ∈ u`. -/
def inConstraint2 (u : D.subs) (i : u.1) : D.Vertex → Prop
  | .var j => j = i.1
  | .sub u' => u' = u
  | .slack1 _ _ => False
  | .slack2 u' j => u' = u ∧ j.1 = i.1

/-- Evaluation of `inConstraint2` on a variable vertex. -/
@[simp] theorem inConstraint2_var (u : D.subs) (i : u.1) (j : V) :
    D.inConstraint2 u i (.var j) ↔ j = i.1 := by simp [inConstraint2]

/-- Evaluation of `inConstraint2` on a substitution vertex. -/
@[simp] theorem inConstraint2_sub (u u' : D.subs) (i : u.1) :
    D.inConstraint2 u i (.sub u') ↔ u' = u := by simp [inConstraint2]

/-- Evaluation of `inConstraint2` on a first-constraint slack vertex. -/
@[simp] theorem inConstraint2_slack1 (u u' : D.subs) (i : u.1) (k : Fin (D.slackCount u'.1)) :
    D.inConstraint2 u i (.slack1 u' k) ↔ False := by simp [inConstraint2]

/-- Evaluation of `inConstraint2` on a second-constraint slack vertex. -/
theorem inConstraint2_slack2_iff (u u' : D.subs) (i : u.1) (j : u'.1) :
    D.inConstraint2 u i (.slack2 u' j) ↔ u' = u ∧ j.1 = i.1 := by simp [inConstraint2]

/-- Whether vertex `w` represents the factor subset `A : Finset V` (either `A = {i}` for `.var i`
or `A = u.1` for `.sub u`). -/
def factorRepresents (A : Finset V) : D.Vertex → Prop
  | .var i => A = {i}
  | .sub u => A = u.1
  | .slack1 _ _ => False
  | .slack2 _ _ => False

/-- Evaluation of `factorRepresents` on a variable vertex. -/
@[simp] theorem factorRepresents_var (A : Finset V) (i : V) :
    D.factorRepresents A (.var i) ↔ A = {i} := by simp [factorRepresents]

/-- Evaluation of `factorRepresents` on a substitution vertex. -/
@[simp] theorem factorRepresents_sub (A : Finset V) (u : D.subs) :
    D.factorRepresents A (.sub u) ↔ A = u.1 := by simp [factorRepresents]

/-- Evaluation of `factorRepresents` on a first-constraint slack vertex. -/
@[simp] theorem factorRepresents_slack1 (A : Finset V) (u : D.subs) (k : Fin (D.slackCount u.1)) :
    D.factorRepresents A (.slack1 u k) ↔ False := by simp [factorRepresents]

/-- Evaluation of `factorRepresents` on a second-constraint slack vertex. -/
@[simp] theorem factorRepresents_slack2 (A : Finset V) (u : D.subs) (i : u.1) :
    D.factorRepresents A (.slack2 u i) ↔ False := by simp [factorRepresents]

/-- The substitution-induced derived graph `G_s` of Theorem 2 (`main.tex:346, 350-368`): edges
arise from dualizing constraints (7)–(8) and from substituting `u ∈ U` into the monomials `M`. -/
def subGraph : SimpleGraph D.Vertex where
  Adj w₁ w₂ := w₁ ≠ w₂ ∧
    ((∃ u : D.subs, D.inConstraint1 u w₁ ∧ D.inConstraint1 u w₂) ∨
     (∃ (u : D.subs) (i : u.1), D.inConstraint2 u i w₁ ∧ D.inConstraint2 u i w₂) ∨
     (∃ m ∈ D.monomials,
       (D.factorRepresents (D.factorA m) w₁ ∧ D.factorRepresents (D.factorB m) w₂) ∨
       (D.factorRepresents (D.factorB m) w₁ ∧ D.factorRepresents (D.factorA m) w₂)))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ by
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨u, h1, h2⟩ | ⟨u, i, h1, h2⟩ | ⟨m, hm, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl ⟨u, h2, h1⟩
    · exact Or.inr (Or.inl ⟨u, i, h2, h1⟩)
    · exact Or.inr (Or.inr ⟨m, hm, Or.inr ⟨h2, h1⟩⟩)
    · exact Or.inr (Or.inr ⟨m, hm, Or.inl ⟨h2, h1⟩⟩)⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization of `D.subGraph`. -/
theorem subGraph_adj_iff {w₁ w₂ : D.Vertex} :
    D.subGraph.Adj w₁ w₂ ↔ w₁ ≠ w₂ ∧
      ((∃ u : D.subs, D.inConstraint1 u w₁ ∧ D.inConstraint1 u w₂) ∨
       (∃ (u : D.subs) (i : u.1), D.inConstraint2 u i w₁ ∧ D.inConstraint2 u i w₂) ∨
       (∃ m ∈ D.monomials,
         (D.factorRepresents (D.factorA m) w₁ ∧ D.factorRepresents (D.factorB m) w₂) ∨
         (D.factorRepresents (D.factorB m) w₁ ∧ D.factorRepresents (D.factorA m) w₂))) := by
  rfl

/-- Decidability of `D.inConstraint1 u w`. -/
instance instDecidableInConstraint1 (u : D.subs) (w : D.Vertex) :
    Decidable (D.inConstraint1 u w) := by
  cases w with
  | var i => exact inferInstanceAs (Decidable (i ∈ u.1))
  | sub u' => exact inferInstanceAs (Decidable (u' = u))
  | slack1 u' _ => exact inferInstanceAs (Decidable (u' = u))
  | slack2 _ _ => exact isFalse (by simp)

/-- Decidability of `D.inConstraint2 u i w`. -/
instance instDecidableInConstraint2 (u : D.subs) (i : u.1) (w : D.Vertex) :
    Decidable (D.inConstraint2 u i w) := by
  cases w with
  | var j => exact inferInstanceAs (Decidable (j = i.1))
  | sub u' => exact inferInstanceAs (Decidable (u' = u))
  | slack1 _ _ => exact isFalse (by simp)
  | slack2 u' j => exact inferInstanceAs (Decidable (u' = u ∧ j.1 = i.1))

/-- Decidability of `D.factorRepresents A w`. -/
instance instDecidableFactorRepresents (A : Finset V) (w : D.Vertex) :
    Decidable (D.factorRepresents A w) := by
  cases w with
  | var i => exact inferInstanceAs (Decidable (A = {i}))
  | sub u => exact inferInstanceAs (Decidable (A = u.1))
  | slack1 _ _ => exact isFalse (by simp)
  | slack2 _ _ => exact isFalse (by simp)

/-- Decidability of adjacency in `D.subGraph`. -/
instance instDecidableRelSubGraphAdj : DecidableRel D.subGraph.Adj := fun _ _ ↦
  decidable_of_iff _ D.subGraph_adj_iff.symm

/-- Every factor of size `≥ 1` of a monomial `m ∈ D.monomials` is represented by a unique vertex in
`D.Vertex`. -/
private theorem exists_factorRepresents {m : Finset V} (hm : m ∈ D.monomials)
    {A : Finset V} (hA : A = D.factorA m ∨ A = D.factorB m) :
    ∃ w : D.Vertex, D.factorRepresents A w := by
  have hne : A.Nonempty := by
    rcases hA with rfl | rfl
    · exact D.split_nonemptyA m hm
    · exact D.split_nonemptyB m hm
  by_cases h1 : A.card = 1
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
    exact ⟨.var i, hi⟩
  · have hge2 : 2 ≤ A.card := by
      have hpos : 1 ≤ A.card := Finset.card_pos.2 hne
      omega
    have hmem : A ∈ D.subs := by
      rcases hA with rfl | rfl
      · exact D.factorA_mem_subs m hm hge2
      · exact D.factorB_mem_subs m hm hge2
    exact ⟨.sub ⟨A, hmem⟩, rfl⟩

private theorem factorRepresents_unique {A : Finset V} {w₁ w₂ : D.Vertex}
    (h₁ : D.factorRepresents A w₁) (h₂ : D.factorRepresents A w₂) : w₁ = w₂ := by
  cases w₁ with
  | var i =>
    cases w₂ with
    | var j =>
      simp only [factorRepresents] at h₁ h₂
      rw [h₁] at h₂
      exact congrArg Vertex.var (Finset.singleton_injective h₂)
    | sub u =>
      simp only [factorRepresents] at h₁ h₂
      have hcard := D.sub_card_ge_two u.1 u.2
      rw [← h₂, h₁, Finset.card_singleton] at hcard; omega
    | slack1 _ _ => exact h₂.elim
    | slack2 _ _ => exact h₂.elim
  | sub u =>
    cases w₂ with
    | var j =>
      simp only [factorRepresents] at h₁ h₂
      have hcard := D.sub_card_ge_two u.1 u.2
      rw [← h₁, h₂, Finset.card_singleton] at hcard; omega
    | sub u' =>
      simp only [factorRepresents] at h₁ h₂
      exact congrArg Vertex.sub (Subtype.ext (h₁.symm.trans h₂))
    | slack1 _ _ => exact h₂.elim
    | slack2 _ _ => exact h₂.elim
  | slack1 _ _ => exact h₁.elim
  | slack2 _ _ => exact h₁.elim

/-- **Theorem 2, Part 1a (`thm:simplesplitdegree`, `main.tex:354`)**: every first-constraint slack
vertex `δ^{(1)}_{u,k}` has degree `|u| + m_u` in `D.subGraph`. -/
theorem subGraph_degree_slack1 [Fintype V] [DecidableRel D.subGraph.Adj]
    (u : D.subs) (k : Fin (D.slackCount u.1)) :
    D.subGraph.degree (.slack1 u k) = u.1.card + D.slackCount u.1 := by
  classical
  rw [← D.subGraph.card_neighborFinset_eq_degree (.slack1 u k)]
  let S_var : Finset D.Vertex := u.1.image Vertex.var
  let S_sub : Finset D.Vertex := {.sub u}
  let S_sl : Finset D.Vertex := (Finset.univ.erase k).image (Vertex.slack1 u)
  have hEq : D.subGraph.neighborFinset (.slack1 u k) = S_var ∪ S_sub ∪ S_sl := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [subGraph, S_var, S_sub, S_sl, Finset.mem_union, Finset.mem_image,
      Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true]
    cases w with
    | var i =>
      simp only [inConstraint1, inConstraint2, factorRepresents, false_and, and_false,
        exists_false, or_false, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
        Vertex.var.injEq, exists_eq_right]
      exact ⟨fun ⟨u', hu', hi⟩ ↦ hu' ▸ hi, fun hi ↦ ⟨u, rfl, hi⟩⟩
    | sub u' =>
      simp only [inConstraint1, inConstraint2, factorRepresents, false_and, and_false,
        exists_false, or_false, false_or, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
        Vertex.sub.injEq]
      exact ⟨fun ⟨u'', hu1, hu2⟩ ↦ hu2.trans hu1.symm, fun h ↦ ⟨u, rfl, h⟩⟩
    | slack1 u' k' =>
      simp only [inConstraint1, inConstraint2, factorRepresents, and_false, exists_false,
        or_false, false_or, ne_eq, reduceCtorEq]
      constructor
      · rintro ⟨hne, u'', hu1, hu2⟩
        have hu_eq : u' = u := hu2.trans hu1.symm
        cases hu_eq
        refine ⟨k', fun hk ↦ hne (congrArg (Vertex.slack1 u) hk.symm), rfl⟩
      · rintro ⟨k'', hk'', hEq_v⟩
        rcases Vertex.slack1.inj hEq_v with ⟨hu_eq, hk_heq⟩
        cases hu_eq
        have hk_eq : k'' = k' := eq_of_heq hk_heq
        subst k''
        exact ⟨fun h ↦ hk'' (eq_of_heq (Vertex.slack1.inj h).2).symm, u, rfl, rfl⟩
    | slack2 u' i' =>
      simp
  rw [hEq, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Vertex.var.inj h),
      Finset.card_singleton,
      Finset.card_image_of_injective _ (fun _ _ h ↦ eq_of_heq (Vertex.slack1.inj h).2),
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    have hpos : 0 < D.slackCount u.1 := Nat.pos_of_ne_zero (by intro h; exact Fin.elim0 (h ▸ k))
    omega
  · rw [Finset.disjoint_left]; intro w h1 h2
    rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩
    have := Finset.mem_singleton.1 h2; cases this
  · rw [Finset.disjoint_left]; intro w h1 h2
    rcases Finset.mem_image.1 h2 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.1 h1 with h1 | h1
    · rcases Finset.mem_image.1 h1 with ⟨_, _, h⟩; cases h
    · have := Finset.mem_singleton.1 h1; cases this

/-- **Theorem 2, Part 1b (`thm:simplesplitdegree`, `main.tex:354`)**: every second-constraint slack
vertex `δ^{(2)}_{u,i}` has degree `2` in `D.subGraph`. -/
theorem subGraph_degree_slack2 [Fintype V] [DecidableRel D.subGraph.Adj]
    (u : D.subs) (i : u.1) :
    D.subGraph.degree (.slack2 u i) = 2 := by
  classical
  rw [← D.subGraph.card_neighborFinset_eq_degree (.slack2 u i)]
  have hEq : D.subGraph.neighborFinset (.slack2 u i) = {.sub u, .var i.1} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [subGraph, Finset.mem_insert, Finset.mem_singleton]
    cases w with
    | var j =>
      simp only [inConstraint1, inConstraint2, factorRepresents, false_and, and_false,
        exists_false, or_false, false_or, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
        Vertex.var.injEq]
      constructor
      · rintro ⟨u', i', ⟨_, hi'⟩, hj⟩; exact hj.trans hi'.symm
      · rintro rfl; exact ⟨u, i, ⟨rfl, rfl⟩, rfl⟩
    | sub u' =>
      simp only [inConstraint1, inConstraint2, factorRepresents, false_and, and_false,
        exists_false, or_false, false_or, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
        Vertex.sub.injEq]
      constructor
      · rintro ⟨u'', _, ⟨hu1, _⟩, hu2⟩; exact hu2.trans hu1.symm
      · intro h; subst u'; exact ⟨u, i, ⟨rfl, rfl⟩, rfl⟩
    | slack1 _ _ =>
      simp
    | slack2 u' j =>
      simp only [inConstraint1, inConstraint2, factorRepresents, and_false,
        exists_false, or_false, false_or, ne_eq, reduceCtorEq, iff_false, not_and]
      intro hne ⟨u'', i'', ⟨hu1, hi1⟩, ⟨hu2, hi2⟩⟩
      have h1 : u = u' := hu1.trans hu2.symm
      have h2 : i.1 = j.1 := hi1.trans hi2.symm
      apply hne
      cases h1
      congr 1
      exact Subtype.ext h2
  rw [hEq, Finset.card_pair (by intro h; cases h)]

/-- **Theorem 2, Part 1 (`thm:simplesplitdegree`, `main.tex:354`)**: every slack variable of
substitution `u` has degree in `{2, |u| + m_u}`. -/
theorem subGraph_degree_slack_mem [Fintype V] [DecidableRel D.subGraph.Adj] (u : D.subs) :
    (∀ k : Fin (D.slackCount u.1),
      D.subGraph.degree (.slack1 u k) ∈ ({2, u.1.card + D.slackCount u.1} : Set ℕ)) ∧
    (∀ i : u.1,
      D.subGraph.degree (.slack2 u i) ∈ ({2, u.1.card + D.slackCount u.1} : Set ℕ)) := by
  exact ⟨fun k ↦ by rw [D.subGraph_degree_slack1 u k]; simp,
    fun i ↦ by rw [D.subGraph_degree_slack2 u i]; simp⟩

/-- **Theorem 2, Part 3 (`thm:simplesplitdegree`, `main.tex:356`)**: every substitution variable
`u ∈ U` has degree `2 |u| + m_u + |C_u|` in `D.subGraph`. -/
theorem subGraph_degree_sub [Fintype V] [DecidableRel D.subGraph.Adj] (u : D.subs) :
    D.subGraph.degree (.sub u) = 2 * u.1.card + D.slackCount u.1 + (D.monomialsUsing u.1).card := by
  classical
  rw [← D.subGraph.card_neighborFinset_eq_degree (.sub u)]
  let S_var : Finset D.Vertex := u.1.image Vertex.var
  let S_sl1 : Finset D.Vertex := Finset.univ.image (Vertex.slack1 u)
  let S_sl2 : Finset D.Vertex := Finset.univ.image (Vertex.slack2 u)
  let S_mon : Finset D.Vertex :=
    Finset.univ.filter fun w : D.Vertex ↦
      ∃ m ∈ D.monomialsUsing u.1, D.factorRepresents (m \ u.1) w
  have hsdiffA : ∀ {m : Finset V}, m ∈ D.monomials → D.factorA m = u.1 → m \ u.1 = D.factorB m :=
    fun {m} hm hA ↦ calc
      m \ u.1 = (D.factorA m ∪ D.factorB m) \ D.factorA m := by rw [D.split_union m hm, hA]
      _ = D.factorB m := Finset.union_sdiff_cancel_left (D.split_disjoint m hm)
  have hsdiffB : ∀ {m : Finset V}, m ∈ D.monomials → D.factorB m = u.1 → m \ u.1 = D.factorA m :=
    fun {m} hm hB ↦ calc
      m \ u.1 = (D.factorA m ∪ D.factorB m) \ D.factorB m := by rw [D.split_union m hm, hB]
      _ = D.factorA m := Finset.union_sdiff_cancel_right (D.split_disjoint m hm)
  have hpartner : ∀ w : D.Vertex,
      (∃ m ∈ D.monomials,
        (D.factorRepresents (D.factorA m) (.sub u) ∧ D.factorRepresents (D.factorB m) w) ∨
        (D.factorRepresents (D.factorB m) (.sub u) ∧ D.factorRepresents (D.factorA m) w)) ↔
      w ∈ S_mon := by
    intro w
    simp only [S_mon, Finset.mem_filter, Finset.mem_univ, true_and, monomialsUsing,
      factorRepresents]
    constructor
    · rintro ⟨m, hm, ⟨hA, hB⟩ | ⟨hB, hA⟩⟩
      · exact ⟨m, ⟨hm, Or.inl hA⟩, (hsdiffA hm hA).symm ▸ hB⟩
      · exact ⟨m, ⟨hm, Or.inr hB⟩, (hsdiffB hm hB).symm ▸ hA⟩
    · rintro ⟨m, ⟨hm, hA | hB⟩, hrep⟩
      · exact ⟨m, hm, Or.inl ⟨hA, hsdiffA hm hA ▸ hrep⟩⟩
      · exact ⟨m, hm, Or.inr ⟨hB, hsdiffB hm hB ▸ hrep⟩⟩
  have hmon_disj_self : .sub u ∉ S_mon := by
    intro hmem
    obtain ⟨m, _, hrep⟩ := (Finset.mem_filter.1 hmem).2
    have hdisj : Disjoint u.1 (m \ u.1) := Finset.disjoint_sdiff
    have hEq : m \ u.1 = u.1 := hrep
    rw [hEq] at hdisj
    have hne : u.1.Nonempty := Finset.card_pos.1 (by have := D.sub_card_ge_two u.1 u.2; omega)
    exact Finset.not_disjoint_iff.2 ⟨hne.choose, hne.choose_spec, hne.choose_spec⟩ hdisj
  have hEq : D.subGraph.neighborFinset (.sub u) = (S_var ∪ S_sl1 ∪ S_sl2) ∪ S_mon := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [subGraph, hpartner, Finset.mem_union]
    constructor
    · rintro ⟨hne, ⟨u', h1, h2⟩ | ⟨u', i', h1, h2⟩ | hmon⟩
      · have hu' : u = u' := h1
        cases hu'
        left
        cases w with
        | var i => left; left; exact Finset.mem_image.2 ⟨i, h2, rfl⟩
        | sub u'' => exact (hne (congrArg Vertex.sub h2.symm)).elim
        | slack1 u'' k =>
          have hu'' : u'' = u := h2
          cases hu''
          left; right; exact Finset.mem_image.2 ⟨k, Finset.mem_univ k, rfl⟩
        | slack2 _ _ => exact h2.elim
      · have hu' : u = u' := h1
        cases hu'
        left
        cases w with
        | var j => left; left; exact Finset.mem_image.2 ⟨j, h2 ▸ i'.2, rfl⟩
        | sub u'' => exact (hne (congrArg Vertex.sub h2.symm)).elim
        | slack1 _ _ => exact h2.elim
        | slack2 u'' j =>
          rcases h2 with ⟨hu'', _⟩
          cases hu''
          right; exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩
      · exact Or.inr hmon
    · rintro (((hvar | hsl1) | hsl2) | hmon)
      · rcases Finset.mem_image.1 hvar with ⟨i, hi, rfl⟩
        exact ⟨(fun h ↦ by cases h), Or.inl ⟨u, rfl, hi⟩⟩
      · rcases Finset.mem_image.1 hsl1 with ⟨k, _, rfl⟩
        exact ⟨(fun h ↦ by cases h), Or.inl ⟨u, rfl, rfl⟩⟩
      · rcases Finset.mem_image.1 hsl2 with ⟨i, _, rfl⟩
        exact ⟨(fun h ↦ by cases h), Or.inr (Or.inl ⟨u, i, rfl, ⟨rfl, rfl⟩⟩)⟩
      · exact ⟨fun h ↦ hmon_disj_self (h ▸ hmon), Or.inr (Or.inr hmon)⟩
  have hmon_card : S_mon.card = (D.monomialsUsing u.1).card := by
    have hbij : ∀ m ∈ D.monomialsUsing u.1, ∃ w : D.Vertex, D.factorRepresents (m \ u.1) w := by
      intro m hm
      obtain ⟨hmM, hA | hB⟩ := Finset.mem_filter.1 hm
      · rw [hsdiffA hmM hA]; exact D.exists_factorRepresents hmM (Or.inr rfl)
      · rw [hsdiffB hmM hB]; exact D.exists_factorRepresents hmM (Or.inl rfl)
    refine Finset.card_bij (fun w hw ↦
        (Classical.choose (Finset.mem_filter.1 hw).2)) ?_ ?_ ?_
    · intro w hw
      exact (Classical.choose_spec (Finset.mem_filter.1 hw).2).1
    · intro w₁ hw₁ w₂ hw₂ hEqm
      have hs₁ := (Classical.choose_spec (Finset.mem_filter.1 hw₁).2).2
      have hs₂ := (Classical.choose_spec (Finset.mem_filter.1 hw₂).2).2
      rw [hEqm] at hs₁
      exact D.factorRepresents_unique hs₁ hs₂
    · intro m hm
      obtain ⟨w, hw⟩ := hbij m hm
      have hwS : w ∈ S_mon := Finset.mem_filter.2 ⟨Finset.mem_univ w, m, hm, hw⟩
      refine ⟨w, hwS, ?_⟩
      let m' := Classical.choose (Finset.mem_filter.1 hwS).2
      have hm'_spec := Classical.choose_spec (Finset.mem_filter.1 hwS).2
      have hu_sub : u.1 ⊆ m := by
        obtain ⟨hmM, hA | hB⟩ := Finset.mem_filter.1 hm
        · rw [← D.split_union m hmM, ← hA]; exact Finset.subset_union_left
        · rw [← D.split_union m hmM, ← hB]; exact Finset.subset_union_right
      have hu_sub' : u.1 ⊆ m' := by
        obtain ⟨hmM', hA' | hB'⟩ := Finset.mem_filter.1 hm'_spec.1
        · rw [← D.split_union m' hmM', ← hA']; exact Finset.subset_union_left
        · rw [← D.split_union m' hmM', ← hB']; exact Finset.subset_union_right
      have hsdiff_eq : m' \ u.1 = m \ u.1 := by
        cases w with
        | var i => exact hm'_spec.2.trans hw.symm
        | sub u' => exact hm'_spec.2.trans hw.symm
        | slack1 _ _ => exact hw.elim
        | slack2 _ _ => exact hw.elim
      change m' = m
      rw [← Finset.sdiff_union_of_subset hu_sub', hsdiff_eq, Finset.sdiff_union_of_subset hu_sub]
  have hdisj_mon : Disjoint (S_var ∪ S_sl1 ∪ S_sl2) S_mon := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨m, _, hrep⟩ := (Finset.mem_filter.1 hw2).2
    rcases Finset.mem_union.1 hw1 with h12 | hsl2
    · rcases Finset.mem_union.1 h12 with hvar | hsl1
      · rcases Finset.mem_image.1 hvar with ⟨i, hi, rfl⟩
        have hEq_s : m \ u.1 = {i} := hrep
        have him : i ∈ m \ u.1 := hEq_s ▸ Finset.mem_singleton_self i
        exact (Finset.mem_sdiff.1 him).2 hi
      · rcases Finset.mem_image.1 hsl1 with ⟨k, _, rfl⟩
        exact hrep.elim
    · rcases Finset.mem_image.1 hsl2 with ⟨i, _, rfl⟩
      exact hrep.elim
  rw [hEq, Finset.card_union_of_disjoint hdisj_mon, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Vertex.var.inj h),
      Finset.card_image_of_injective _ (fun _ _ h ↦ eq_of_heq (Vertex.slack1.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h ↦ eq_of_heq (Vertex.slack2.inj h).2),
      Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_coe, hmon_card]
    omega
  · rw [Finset.disjoint_left]; intro w h1 h2
    rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨_, _, h⟩; cases h
  · rw [Finset.disjoint_left]; intro w h1 h2
    rcases Finset.mem_image.1 h2 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.1 h1 with h1 | h1
    · rcases Finset.mem_image.1 h1 with ⟨_, _, h⟩; cases h
    · rcases Finset.mem_image.1 h1 with ⟨_, _, h⟩; cases h

/-- Exact neighbor-partition formula for `deg_s(x_i)` in `D.subGraph`. -/
theorem subGraph_degree_var_eq_add [Fintype V] [DecidableRel D.subGraph.Adj] (i : V) :
    D.subGraph.degree (.var i) =
      (∑ u ∈ D.subsContaining i, (D.slackCount u + 2)) +
        ((Finset.univ.erase i).filter fun p : V ↦
          (D.subsContaining i ∩ D.subsContaining p).Nonempty).card +
        (D.unsubMonomials i).card := by
  classical
  rw [← D.subGraph.card_neighborFinset_eq_degree (.var i)]
  let U_i : Finset D.subs := Finset.univ.filter fun u : D.subs ↦ i ∈ u.1
  let S_sub : Finset D.Vertex := U_i.image Vertex.sub
  let S_sl1 : Finset D.Vertex :=
    U_i.biUnion fun u ↦ Finset.univ.image (Vertex.slack1 u)
  let S_sl2 : Finset D.Vertex :=
    U_i.attach.image fun u ↦ Vertex.slack2 u.1
      ⟨i, (Finset.mem_filter.1 (show u.1 ∈ Finset.univ.filter (fun w : D.subs ↦ i ∈ w.1)
        from u.2)).2⟩
  let S_co : Finset D.Vertex :=
    ((Finset.univ.erase i).filter fun p : V ↦
      (D.subsContaining i ∩ D.subsContaining p).Nonempty).image Vertex.var
  let S_unsub : Finset D.Vertex :=
    Finset.univ.filter fun w : D.Vertex ↦
      ∃ m ∈ D.unsubMonomials i, D.factorRepresents (m.erase i) w
  have herA : ∀ {m : Finset V}, m ∈ D.monomials → D.factorA m = {i} → m.erase i = D.factorB m :=
    fun {m} hm hA ↦ calc
      m.erase i = (D.factorA m ∪ D.factorB m) \ D.factorA m := by
        rw [← Finset.sdiff_singleton_eq_erase, D.split_union m hm, hA]
      _ = D.factorB m := Finset.union_sdiff_cancel_left (D.split_disjoint m hm)
  have herB : ∀ {m : Finset V}, m ∈ D.monomials → D.factorB m = {i} → m.erase i = D.factorA m :=
    fun {m} hm hB ↦ calc
      m.erase i = (D.factorA m ∪ D.factorB m) \ D.factorB m := by
        rw [← Finset.sdiff_singleton_eq_erase, D.split_union m hm, hB]
      _ = D.factorA m := Finset.union_sdiff_cancel_right (D.split_disjoint m hm)
  have hpartner : ∀ w : D.Vertex,
      (∃ m ∈ D.monomials,
        (D.factorRepresents (D.factorA m) (.var i) ∧ D.factorRepresents (D.factorB m) w) ∨
        (D.factorRepresents (D.factorB m) (.var i) ∧ D.factorRepresents (D.factorA m) w)) ↔
      w ∈ S_unsub := by
    intro w
    simp only [S_unsub, Finset.mem_filter, Finset.mem_univ, true_and, unsubMonomials,
      factorRepresents]
    constructor
    · rintro ⟨m, hm, ⟨hA, hB⟩ | ⟨hB, hA⟩⟩
      · exact ⟨m, ⟨hm, Or.inl hA⟩, (herA hm hA).symm ▸ hB⟩
      · exact ⟨m, ⟨hm, Or.inr hB⟩, (herB hm hB).symm ▸ hA⟩
    · rintro ⟨m, ⟨hm, hA | hB⟩, hrep⟩
      · exact ⟨m, hm, Or.inl ⟨hA, herA hm hA ▸ hrep⟩⟩
      · exact ⟨m, hm, Or.inr ⟨hB, herB hm hB ▸ hrep⟩⟩
  have hunsub_only_sub : ∀ w ∈ S_unsub, ∃ u : D.subs, w = .sub u ∧ i ∉ u.1 := by
    intro w hw
    obtain ⟨m, hm_un, hrep⟩ := (Finset.mem_filter.1 hw).2
    obtain ⟨hm, hA | hB⟩ := Finset.mem_filter.1 hm_un
    · have him : i ∈ m := by
        rw [← D.split_union m hm, hA]; exact Finset.mem_union_left _ (Finset.mem_singleton_self i)
      have hcard_er : 2 ≤ (m.erase i).card := by
        have h3 := D.monomial_card_ge_three m hm
        rw [Finset.card_erase_of_mem him]; omega
      cases w with
      | var j =>
        have : (m.erase i).card = 1 := by rw [hrep, Finset.card_singleton]
        omega
      | sub u =>
        refine ⟨u, rfl, ?_⟩
        intro hiu
        have : i ∈ m.erase i := hrep.symm ▸ hiu
        exact (Finset.notMem_erase i m) this
      | slack1 _ _ => exact hrep.elim
      | slack2 _ _ => exact hrep.elim
    · have him : i ∈ m := by
        rw [← D.split_union m hm, hB]; exact Finset.mem_union_right _ (Finset.mem_singleton_self i)
      have hcard_er : 2 ≤ (m.erase i).card := by
        have h3 := D.monomial_card_ge_three m hm
        rw [Finset.card_erase_of_mem him]; omega
      cases w with
      | var j =>
        have : (m.erase i).card = 1 := by rw [hrep, Finset.card_singleton]
        omega
      | sub u =>
        refine ⟨u, rfl, ?_⟩
        intro hiu
        have : i ∈ m.erase i := hrep.symm ▸ hiu
        exact (Finset.notMem_erase i m) this
      | slack1 _ _ => exact hrep.elim
      | slack2 _ _ => exact hrep.elim
  have hEq : D.subGraph.neighborFinset (.var i) =
      (((S_sub ∪ S_sl1) ∪ S_sl2) ∪ S_co) ∪ S_unsub := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [subGraph, hpartner, Finset.mem_union]
    constructor
    · rintro ⟨hne, ⟨u, h1, h2⟩ | ⟨u, j, h1, h2⟩ | hun⟩
      · left
        cases w with
        | var p =>
          right
          refine Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_erase.2
            ⟨fun hp ↦ hne (congrArg Vertex.var hp.symm), Finset.mem_univ p⟩,
            ⟨u.1, Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨u.2, h1⟩,
              Finset.mem_filter.2 ⟨u.2, h2⟩⟩⟩⟩, rfl⟩
        | sub u' =>
          have hu' : u' = u := h2
          subst u'
          left; left; left
          exact Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, h1⟩, rfl⟩
        | slack1 u' k =>
          have hu' : u' = u := h2
          cases hu'
          left; left; right
          exact Finset.mem_biUnion.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, h1⟩,
            Finset.mem_image.2 ⟨k, Finset.mem_univ k, rfl⟩⟩
        | slack2 _ _ => exact h2.elim
      · have hij : i = j.1 := h1
        have hiu : i ∈ u.1 := hij ▸ j.2
        left
        cases w with
        | var p => exact (hne (congrArg Vertex.var (h1.trans h2.symm))).elim
        | sub u' =>
          have hu' : u' = u := h2
          subst u'
          left; left; left
          exact Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hiu⟩, rfl⟩
        | slack1 _ _ => exact h2.elim
        | slack2 u' j' =>
          rcases h2 with ⟨hu', hj'⟩
          cases hu'
          have hj_eq : j' = ⟨i, hiu⟩ := Subtype.ext (hj'.trans hij.symm)
          subst j'
          left; right
          exact Finset.mem_image.2 ⟨⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hiu⟩⟩,
            Finset.mem_attach _ _, rfl⟩
      · exact Or.inr hun
    · rintro ((((hsub | hsl1) | hsl2) | hco) | hun)
      · rcases Finset.mem_image.1 hsub with ⟨u, hu, rfl⟩
        exact ⟨(fun h ↦ by cases h), Or.inl ⟨u, (Finset.mem_filter.1 hu).2, rfl⟩⟩
      · rcases Finset.mem_biUnion.1 hsl1 with ⟨u, hu, hk⟩
        rcases Finset.mem_image.1 hk with ⟨k, _, rfl⟩
        exact ⟨(fun h ↦ by cases h), Or.inl ⟨u, (Finset.mem_filter.1 hu).2, rfl⟩⟩
      · rcases Finset.mem_image.1 hsl2 with ⟨u, _, rfl⟩
        exact ⟨(fun h ↦ by cases h),
          Or.inr (Or.inl ⟨u.1, ⟨i, (Finset.mem_filter.1
            (show u.1 ∈ Finset.univ.filter (fun w : D.subs ↦ i ∈ w.1) from u.2)).2⟩,
            rfl, ⟨rfl, rfl⟩⟩)⟩
      · rcases Finset.mem_image.1 hco with ⟨p, hp, rfl⟩
        obtain ⟨hper, u, hu⟩ := Finset.mem_filter.1 hp
        have hne : i ≠ p := (Finset.mem_erase.1 hper).1.symm
        obtain ⟨hui, hup⟩ := Finset.mem_inter.1 hu
        exact ⟨fun h ↦ hne (Vertex.var.inj h),
          Or.inl ⟨⟨u, (Finset.mem_filter.1 hui).1⟩,
            (Finset.mem_filter.1 hui).2, (Finset.mem_filter.1 hup).2⟩⟩
      · obtain ⟨u, rfl, _⟩ := hunsub_only_sub w hun
        exact ⟨(fun h ↦ by cases h), Or.inr (Or.inr hun)⟩
  have hcard_Ui : U_i.card = (D.subsContaining i).card := by
    refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
    · intro u hu; exact Finset.mem_filter.2 ⟨u.2, (Finset.mem_filter.1 hu).2⟩
    · intro u₁ _ u₂ _ h; exact Subtype.ext h
    · intro u hu
      obtain ⟨huS, hui⟩ := Finset.mem_filter.1 hu
      exact ⟨⟨u, huS⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hui⟩, rfl⟩
  have hsum_sl1 : S_sl1.card = ∑ u ∈ D.subsContaining i, D.slackCount u := by
    rw [Finset.card_biUnion]
    · trans ∑ u ∈ U_i, D.slackCount u.1
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ eq_of_heq (Vertex.slack1.inj h).2),
          Finset.card_univ, Fintype.card_fin]
      · refine Finset.sum_bij (fun u _ ↦ u.1) ?_ ?_ ?_ ?_
        · intro u hu; exact Finset.mem_filter.2 ⟨u.2, (Finset.mem_filter.1 hu).2⟩
        · intro u₁ _ u₂ _ h; exact Subtype.ext h
        · intro u hu
          obtain ⟨huS, hui⟩ := Finset.mem_filter.1 hu
          exact ⟨⟨u, huS⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hui⟩, rfl⟩
        · intro _ _; rfl
    · intro u₁ _ u₂ _ hne
      change Disjoint (Finset.univ.image (Vertex.slack1 u₁))
        (Finset.univ.image (Vertex.slack1 u₂))
      rw [Finset.disjoint_left]
      intro w h1 h2
      rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨_, _, hEqw⟩
      exact hne (Vertex.slack1.inj hEqw).1.symm
  have hcard_unsub : S_unsub.card = (D.unsubMonomials i).card := by
    refine Finset.card_bij (fun w hw ↦ Classical.choose (Finset.mem_filter.1 hw).2) ?_ ?_ ?_
    · intro w hw; exact (Classical.choose_spec (Finset.mem_filter.1 hw).2).1
    · intro w₁ hw₁ w₂ hw₂ hEqm
      have hs₁ := (Classical.choose_spec (Finset.mem_filter.1 hw₁).2).2
      have hs₂ := (Classical.choose_spec (Finset.mem_filter.1 hw₂).2).2
      rw [hEqm] at hs₁
      exact D.factorRepresents_unique hs₁ hs₂
    · intro m hm
      obtain ⟨hmM, hA | hB⟩ := Finset.mem_filter.1 hm
      · obtain ⟨w, hw⟩ := D.exists_factorRepresents hmM (Or.inr rfl)
        have hwS : w ∈ S_unsub := Finset.mem_filter.2
          ⟨Finset.mem_univ w, m, hm, (herA hmM hA).symm ▸ hw⟩
        refine ⟨w, hwS, ?_⟩
        let m' := Classical.choose (Finset.mem_filter.1 hwS).2
        have hm'_spec := Classical.choose_spec (Finset.mem_filter.1 hwS).2
        have him : i ∈ m := by
          rw [← D.split_union m hmM, hA]
          exact Finset.mem_union_left _ (Finset.mem_singleton_self i)
        have him' : i ∈ m' := by
          obtain ⟨hmM', hA' | hB'⟩ := Finset.mem_filter.1 hm'_spec.1
          · rw [← D.split_union m' hmM', hA']
            exact Finset.mem_union_left _ (Finset.mem_singleton_self i)
          · rw [← D.split_union m' hmM', hB']
            exact Finset.mem_union_right _ (Finset.mem_singleton_self i)
        have her_eq : m'.erase i = m.erase i := by
          cases w with
          | var j => exact hm'_spec.2.trans ((herA hmM hA).symm ▸ hw).symm
          | sub u => exact hm'_spec.2.trans ((herA hmM hA).symm ▸ hw).symm
          | slack1 _ _ => exact hw.elim
          | slack2 _ _ => exact hw.elim
        change m' = m
        rw [← Finset.insert_erase him', her_eq, Finset.insert_erase him]
      · obtain ⟨w, hw⟩ := D.exists_factorRepresents hmM (Or.inl rfl)
        have hwS : w ∈ S_unsub := Finset.mem_filter.2
          ⟨Finset.mem_univ w, m, hm, (herB hmM hB).symm ▸ hw⟩
        refine ⟨w, hwS, ?_⟩
        let m' := Classical.choose (Finset.mem_filter.1 hwS).2
        have hm'_spec := Classical.choose_spec (Finset.mem_filter.1 hwS).2
        have him : i ∈ m := by
          rw [← D.split_union m hmM, hB]
          exact Finset.mem_union_right _ (Finset.mem_singleton_self i)
        have him' : i ∈ m' := by
          obtain ⟨hmM', hA' | hB'⟩ := Finset.mem_filter.1 hm'_spec.1
          · rw [← D.split_union m' hmM', hA']
            exact Finset.mem_union_left _ (Finset.mem_singleton_self i)
          · rw [← D.split_union m' hmM', hB']
            exact Finset.mem_union_right _ (Finset.mem_singleton_self i)
        have her_eq : m'.erase i = m.erase i := by
          cases w with
          | var j => exact hm'_spec.2.trans ((herB hmM hB).symm ▸ hw).symm
          | sub u => exact hm'_spec.2.trans ((herB hmM hB).symm ▸ hw).symm
          | slack1 _ _ => exact hw.elim
          | slack2 _ _ => exact hw.elim
        change m' = m
        rw [← Finset.insert_erase him', her_eq, Finset.insert_erase him]
  have hd1 : Disjoint S_sub S_sl1 := by
    rw [Finset.disjoint_left]; intro w h1 h2
    rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_biUnion.1 h2 with ⟨_, _, hk⟩
    rcases Finset.mem_image.1 hk with ⟨_, _, h⟩; cases h
  have hd2 : Disjoint (S_sub ∪ S_sl1) S_sl2 := by
    rw [Finset.disjoint_left]; intro w h1 h2
    rcases Finset.mem_image.1 h2 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.1 h1 with h1 | h1
    · rcases Finset.mem_image.1 h1 with ⟨_, _, h⟩; cases h
    · rcases Finset.mem_biUnion.1 h1 with ⟨_, _, hk⟩
      rcases Finset.mem_image.1 hk with ⟨_, _, h⟩; cases h
  have hd3 : Disjoint (S_sub ∪ S_sl1 ∪ S_sl2) S_co := by
    rw [Finset.disjoint_left]; intro w h1 h2
    rcases Finset.mem_image.1 h2 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.1 h1 with h12 | hsl2
    · rcases Finset.mem_union.1 h12 with hsub | hsl1
      · rcases Finset.mem_image.1 hsub with ⟨_, _, h⟩; cases h
      · rcases Finset.mem_biUnion.1 hsl1 with ⟨_, _, hk⟩
        rcases Finset.mem_image.1 hk with ⟨_, _, h⟩; cases h
    · rcases Finset.mem_image.1 hsl2 with ⟨_, _, h⟩; cases h
  have hd4 : Disjoint (S_sub ∪ S_sl1 ∪ S_sl2 ∪ S_co) S_unsub := by
    rw [Finset.disjoint_left]; intro w h1 h2
    obtain ⟨u, rfl, hiu_not⟩ := hunsub_only_sub w h2
    rcases Finset.mem_union.1 h1 with h123 | hco
    · rcases Finset.mem_union.1 h123 with h12 | hsl2
      · rcases Finset.mem_union.1 h12 with hsub | hsl1
        · rcases Finset.mem_image.1 hsub with ⟨u', hu', hEq_u⟩
          have : u' = u := Vertex.sub.inj hEq_u
          exact hiu_not (this ▸ (Finset.mem_filter.1 hu').2)
        · rcases Finset.mem_biUnion.1 hsl1 with ⟨_, _, hk⟩
          rcases Finset.mem_image.1 hk with ⟨_, _, h⟩; cases h
      · rcases Finset.mem_image.1 hsl2 with ⟨_, _, h⟩; cases h
    · rcases Finset.mem_image.1 hco with ⟨_, _, h⟩; cases h
  rw [hEq, Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
    Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Vertex.sub.inj h),
    Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (Vertex.slack2.inj h).1),
    Finset.card_attach, Finset.card_image_of_injective _ (fun _ _ h ↦ Vertex.var.inj h),
    hcard_Ui, hsum_sl1, hcard_unsub]
  have hsum2 : ∑ u ∈ D.subsContaining i, (D.slackCount u + 2) =
      (∑ u ∈ D.subsContaining i, D.slackCount u) + 2 * (D.subsContaining i).card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Double-counting identity for co-occurring variables across substitutions:
`∑_{p ≠ i} |U_i ∩ U_p| = ∑_{u ∈ U_i} (|u| - 1)`. -/
theorem sum_subs_inter_eq [Fintype V] (i : V) :
    ∑ p ∈ Finset.univ.erase i, (D.subsContaining i ∩ D.subsContaining p).card =
      ∑ u ∈ D.subsContaining i, (u.card - 1) := by
  classical
  have hswap : ∑ p ∈ Finset.univ.erase i, (D.subsContaining i ∩ D.subsContaining p).card =
      ∑ u ∈ D.subsContaining i, ((Finset.univ.erase i).filter fun p ↦ p ∈ u).card := by
    simp only [Finset.card_eq_sum_ones]
    trans ∑ p ∈ Finset.univ.erase i, ∑ u ∈ D.subsContaining i, if p ∈ u then 1 else 0
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1
      ext u
      simp only [Finset.mem_inter, Finset.mem_filter, subsContaining]
      tauto
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      exact (Finset.sum_filter (fun p ↦ p ∈ u) (fun _ ↦ 1)).symm
  rw [hswap]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hiu : i ∈ u := (Finset.mem_filter.1 hu).2
  have hset : ((Finset.univ.erase i).filter fun p ↦ p ∈ u) = u.erase i := by
    ext p; simp [and_comm]
  rw [hset, Finset.card_erase_of_mem hiu]

/-- **Theorem 2, Part 2 (`thm:simplesplitdegree`, `main.tex:355`)**: exact degree of every original
variable `x_i` in the substitution-induced derived graph `D.subGraph`:
`deg_s(x_i) = ∑_{u ∈ U_i} (|u| + m_u + 1) - ∑_{p ≠ i, U_i ∩ U_p ≠ ∅} (|U_i ∩ U_p| - 1)`
`+ |C'_{x_i}|`. -/
theorem subGraph_degree_var [Fintype V] [DecidableRel D.subGraph.Adj] (i : V) :
    D.subGraph.degree (.var i) =
      (∑ u ∈ D.subsContaining i, (u.card + D.slackCount u + 1)) -
        (∑ p ∈ (Finset.univ.erase i).filter (fun p : V ↦
          (D.subsContaining i ∩ D.subsContaining p).Nonempty),
          ((D.subsContaining i ∩ D.subsContaining p).card - 1)) +
        (D.unsubMonomials i).card := by
  classical
  rw [D.subGraph_degree_var_eq_add]
  let N := (Finset.univ.erase i).filter fun p : V ↦
    (D.subsContaining i ∩ D.subsContaining p).Nonempty
  have hsum_N : ∑ p ∈ N, (D.subsContaining i ∩ D.subsContaining p).card =
      ∑ u ∈ D.subsContaining i, (u.card - 1) := by
    rw [← D.sum_subs_inter_eq i]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro p hp hnot
    have hempty : D.subsContaining i ∩ D.subsContaining p = ∅ :=
      Finset.not_nonempty_iff_eq_empty.1 fun hne ↦ hnot (Finset.mem_filter.2 ⟨hp, hne⟩)
    simp [hempty]
  have hsplit : ∑ p ∈ N, ((D.subsContaining i ∩ D.subsContaining p).card - 1) + N.card =
      ∑ p ∈ N, (D.subsContaining i ∩ D.subsContaining p).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpos : 1 ≤ (D.subsContaining i ∩ D.subsContaining p).card :=
      Finset.card_pos.2 (Finset.mem_filter.1 hp).2
    omega
  have hsum_u : ∑ u ∈ D.subsContaining i, (u.card + D.slackCount u + 1) =
      (∑ u ∈ D.subsContaining i, (D.slackCount u + 2)) +
        ∑ u ∈ D.subsContaining i, (u.card - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hge2 := D.sub_card_ge_two u (Finset.mem_filter.1 hu).1
    omega
  dsimp only [N] at hsum_N hsplit
  omega

/-! ### Section 3.2: Specialization to 3-SAT Pair Substitutions (`main.tex:375-410`) -/

/-- When every substitution replaces a pair of variables (`|u| = 2`), any two distinct variables
`i ≠ p` share at most one substitution (`|U_i ∩ U_p| ≤ 1`, `main.tex:385, 409`). -/
theorem card_subsContaining_inter_le_one (hpair : ∀ u ∈ D.subs, u.card = 2)
    {i p : V} (hne : i ≠ p) :
    (D.subsContaining i ∩ D.subsContaining p).card ≤ 1 := by
  refine Finset.card_le_one.2 fun u₁ hu₁ u₂ hu₂ ↦ ?_
  obtain ⟨hu₁i, hu₁p⟩ := Finset.mem_inter.1 hu₁
  obtain ⟨hu₂i, hu₂p⟩ := Finset.mem_inter.1 hu₂
  have heq1 : ({i, p} : Finset V) = u₁ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact (Finset.mem_filter.1 hu₁i).2
      · exact (Finset.mem_filter.1 hu₁p).2
    · rw [Finset.card_pair hne, hpair u₁ (Finset.mem_filter.1 hu₁i).1]
  have heq2 : ({i, p} : Finset V) = u₂ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact (Finset.mem_filter.1 hu₂i).2
      · exact (Finset.mem_filter.1 hu₂p).2
    · rw [Finset.card_pair hne, hpair u₂ (Finset.mem_filter.1 hu₂i).1]
  exact heq1.symm.trans heq2

/-- **3-SAT specialization of Theorem 2 (`main.tex:380-383`)**: when every substitution has
`|u| = 2` and `m_u = 1`, `deg_s(δ) ∈ {2, 3}`, `deg_s(x_i) = 4 |U_i| + |C'_{x_i}|`, and
`deg_s(u) = 5 + |C_u|`. -/
theorem subGraph_degrees_threeSAT [Fintype V] [DecidableRel D.subGraph.Adj]
    (hpair : ∀ u ∈ D.subs, u.card = 2) (hm1 : ∀ u ∈ D.subs, D.slackCount u = 1) :
    (∀ (u : D.subs) (k : Fin (D.slackCount u.1)),
      D.subGraph.degree (.slack1 u k) ∈ ({2, 3} : Set ℕ)) ∧
    (∀ (u : D.subs) (i : u.1),
      D.subGraph.degree (.slack2 u i) ∈ ({2, 3} : Set ℕ)) ∧
    (∀ i : V, D.subGraph.degree (.var i) =
      4 * (D.subsContaining i).card + (D.unsubMonomials i).card) ∧
    (∀ u : D.subs, D.subGraph.degree (.sub u) = 5 + (D.monomialsUsing u.1).card) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u k
    rw [D.subGraph_degree_slack1 u k, hpair u.1 u.2, hm1 u.1 u.2]
    simp
  · intro u i
    rw [D.subGraph_degree_slack2 u i]
    simp
  · intro i
    rw [D.subGraph_degree_var i]
    have hsum1 : ∑ u ∈ D.subsContaining i, (u.card + D.slackCount u + 1) =
        4 * (D.subsContaining i).card := by
      have h4 : ∀ u ∈ D.subsContaining i, u.card + D.slackCount u + 1 = 4 := fun u hu ↦ by
        have hS := (Finset.mem_filter.1 hu).1
        rw [hpair u hS, hm1 u hS]
      rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum0 : ∑ p ∈ (Finset.univ.erase i).filter (fun p : V ↦
          (D.subsContaining i ∩ D.subsContaining p).Nonempty),
          ((D.subsContaining i ∩ D.subsContaining p).card - 1) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hne : i ≠ p := (Finset.mem_erase.1 (Finset.mem_filter.1 hp).1).1.symm
      have hle := D.card_subsContaining_inter_le_one hpair hne
      omega
    rw [hsum1, hsum0, Nat.sub_zero]
  · intro u
    rw [D.subGraph_degree_sub u, hpair u.1 u.2, hm1 u.1 u.2]

/-- The full 3-SAT GVS derived graph (`main.tex:388-410`), obtained by adding all 2-variable
monomial edges `s(i, j) ∈ P` from clause expansions onto `D.subGraph`. -/
def fullGraph (P : Finset (Finset V)) : SimpleGraph D.Vertex where
  Adj w₁ w₂ := D.subGraph.Adj w₁ w₂ ∨
    ∃ i j : V, i ≠ j ∧ ({i, j} : Finset V) ∈ P ∧ w₁ = .var i ∧ w₂ = .var j
  symm := ⟨fun _ _ h ↦ by
    rcases h with hs | ⟨i, j, hne, hP, rfl, rfl⟩
    · exact Or.inl (SimpleGraph.Adj.symm hs)
    · exact Or.inr ⟨j, i, hne.symm, by rwa [Finset.pair_comm], rfl, rfl⟩⟩
  loopless := ⟨fun w h ↦ by
    rcases h with hs | ⟨i, j, hne, _, h1, h2⟩
    · exact D.subGraph.loopless.irrefl w hs
    · exact hne (Vertex.var.inj (h1.symm.trans h2))⟩

/-- Adjacency characterization of `D.fullGraph P`. -/
theorem fullGraph_adj_iff {P : Finset (Finset V)} {w₁ w₂ : D.Vertex} :
    (D.fullGraph P).Adj w₁ w₂ ↔ D.subGraph.Adj w₁ w₂ ∨
      ∃ i j : V, i ≠ j ∧ ({i, j} : Finset V) ∈ P ∧ w₁ = .var i ∧ w₂ = .var j := by
  rfl

/-- Decidability of adjacency in `D.fullGraph P`. -/
instance instDecidableRelFullGraphAdj (P : Finset (Finset V)) :
    DecidableRel (D.fullGraph P).Adj := fun w₁ w₂ ↦ by
  cases w₁ with
  | var i =>
    cases w₂ with
    | var j =>
      refine decidable_of_iff (D.subGraph.Adj (.var i) (.var j) ∨ (i ≠ j ∧ ({i, j} : Finset V) ∈ P))
        ?_
      rw [fullGraph_adj_iff]
      constructor
      · rintro (h | ⟨hne, hP⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, j, hne, hP, rfl, rfl⟩
      · rintro (h | ⟨i', j', hne, hP, hi, hj⟩)
        · exact Or.inl h
        · cases Vertex.var.inj hi; cases Vertex.var.inj hj; exact Or.inr ⟨hne, hP⟩
    | sub u =>
      exact decidable_of_iff (D.subGraph.Adj (.var i) (.sub u))
        (by rw [fullGraph_adj_iff]; simp)
    | slack1 u k =>
      exact decidable_of_iff (D.subGraph.Adj (.var i) (.slack1 u k))
        (by rw [fullGraph_adj_iff]; simp)
    | slack2 u j =>
      exact decidable_of_iff (D.subGraph.Adj (.var i) (.slack2 u j))
        (by rw [fullGraph_adj_iff]; simp)
  | sub u => exact decidable_of_iff (D.subGraph.Adj (.sub u) w₂) (by rw [fullGraph_adj_iff]; simp)
  | slack1 u k =>
    exact decidable_of_iff (D.subGraph.Adj (.slack1 u k) w₂) (by rw [fullGraph_adj_iff]; simp)
  | slack2 u i =>
    exact decidable_of_iff (D.subGraph.Adj (.slack2 u i) w₂) (by rw [fullGraph_adj_iff]; simp)

/-- Ancillary qubit count for 3-SAT GVS (`main.tex:785`): each pair substitution (`|u| = 2`,
`m_u = 1`) introduces exactly `4` ancillary qubits (`u_{i,j}` and three slacks `δ`). -/
theorem card_gvsAncillas_threeSAT [Fintype V]
    (hpair : ∀ u ∈ D.subs, u.card = 2) (hm1 : ∀ u ∈ D.subs, D.slackCount u = 1) :
    Fintype.card {w : D.Vertex // w.isVar = false} = 4 * D.subs.card := by
  let e : (D.subs ⊕ ((u : D.subs) × Fin (D.slackCount u.1)) ⊕ ((u : D.subs) × u.1)) ≃
      {w : D.Vertex // w.isVar = false} :=
    { toFun := fun
        | .inl u => ⟨.sub u, rfl⟩
        | .inr (.inl ⟨u, k⟩) => ⟨.slack1 u k, rfl⟩
        | .inr (.inr ⟨u, i⟩) => ⟨.slack2 u i, rfl⟩
      invFun := fun ⟨w, hw⟩ ↦
        match w, hw with
        | .var _, hw => by simp [Vertex.isVar] at hw
        | .sub u, _ => .inl u
        | .slack1 u k, _ => .inr (.inl ⟨u, k⟩)
        | .slack2 u i, _ => .inr (.inr ⟨u, i⟩)
      left_inv := fun s ↦ by rcases s with u | ⟨u, k⟩ | ⟨u, i⟩ <;> rfl
      right_inv := fun ⟨w, hw⟩ ↦ by
        cases w with
        | var _ => simp [Vertex.isVar] at hw
        | sub _ => rfl
        | slack1 _ _ => rfl
        | slack2 _ _ => rfl }
  rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_sigma, Fintype.card_coe]
  have h1 : ∑ u : D.subs, Fintype.card (Fin (D.slackCount u.1)) = D.subs.card := by
    simp only [Fintype.card_fin]
    calc ∑ u : D.subs, D.slackCount u.1 = ∑ _u : D.subs, 1 :=
          Finset.sum_congr rfl fun u _ ↦ hm1 u.1 u.2
      _ = D.subs.card := by simp
  have h2 : ∑ u : D.subs, Fintype.card u.1 = 2 * D.subs.card := by
    simp only [Fintype.card_coe]
    calc ∑ u : D.subs, u.1.card = ∑ _u : D.subs, 2 :=
          Finset.sum_congr rfl fun u _ ↦ hpair u.1 u.2
      _ = 2 * D.subs.card := by simp [mul_comm]
  rw [h1, h2]
  omega

/-- **Eqs. (9)–(11) (`main.tex:397-408`)**: exact vertex degrees in the full 3-SAT GVS derived graph
`D.fullGraph P` (where `P` is the set of 2-variable monomials from clause expansions):
- `deg(δ) ∈ {2, 3}` (Eq. 9),
- `deg(x_i) = 4 |U_i| - |P_i ∩ U_i| + |P_i| + |C'_{x_i}|` (Eq. 10),
- `deg(u) = 5 + |C_u|` (Eq. 11). -/
theorem fullGraph_degrees_threeSAT [Fintype V] (P : Finset (Finset V))
    (hP_pair : ∀ e ∈ P, e.card = 2)
    (hpair : ∀ u ∈ D.subs, u.card = 2) (hm1 : ∀ u ∈ D.subs, D.slackCount u = 1)
    [DecidableRel (D.fullGraph P).Adj] :
    (∀ (u : D.subs) (k : Fin (D.slackCount u.1)),
      (D.fullGraph P).degree (.slack1 u k) ∈ ({2, 3} : Set ℕ)) ∧
    (∀ (u : D.subs) (i : u.1),
      (D.fullGraph P).degree (.slack2 u i) ∈ ({2, 3} : Set ℕ)) ∧
    (∀ i : V,
      let P_i := P.filter fun e ↦ i ∈ e
      (D.fullGraph P).degree (.var i) =
        4 * (D.subsContaining i).card - (P_i ∩ D.subsContaining i).card +
          P_i.card + (D.unsubMonomials i).card) ∧
    (∀ u : D.subs,
      (D.fullGraph P).degree (.sub u) = 5 + (D.monomialsUsing u.1).card) := by
  classical
  have hsub := D.subGraph_degrees_threeSAT hpair hm1
  have hnonvar_nbr : ∀ w : D.Vertex, w.isVar = false →
      (D.fullGraph P).neighborFinset w = D.subGraph.neighborFinset w := by
    intro w hw
    ext z
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    simp only [fullGraph]
    constructor
    · rintro (hs | ⟨i, j, _, _, rfl, _⟩)
      · exact hs
      · simp [Vertex.isVar] at hw
    · exact Or.inl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u k
    rw [← (D.fullGraph P).card_neighborFinset_eq_degree, hnonvar_nbr _ rfl,
      D.subGraph.card_neighborFinset_eq_degree]
    exact hsub.1 u k
  · intro u i
    rw [← (D.fullGraph P).card_neighborFinset_eq_degree, hnonvar_nbr _ rfl,
      D.subGraph.card_neighborFinset_eq_degree]
    exact hsub.2.1 u i
  · intro i
    dsimp only
    let P_i := P.filter fun e ↦ i ∈ e
    let extra : Finset D.Vertex :=
      ((P_i \ D.subsContaining i).biUnion fun e ↦ e.erase i).image Vertex.var
    have hnbr : (D.fullGraph P).neighborFinset (.var i) =
        D.subGraph.neighborFinset (.var i) ∪ extra := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_union, SimpleGraph.mem_neighborFinset]
      simp only [fullGraph]
      constructor
      · rintro (hs | ⟨a, b, hab, hP, hia, rfl⟩)
        · exact Or.inl hs
        · have ha : a = i := Vertex.var.inj hia.symm
          subst a
          by_cases hsub_ab : ({i, b} : Finset V) ∈ D.subs
          · left
            refine ⟨fun h ↦ hab (Vertex.var.inj h),
              Or.inl ⟨⟨{i, b}, hsub_ab⟩, Finset.mem_insert_self i {b},
                Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩⟩
          · right
            refine Finset.mem_image.2 ⟨b, Finset.mem_biUnion.2 ⟨{i, b},
              Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hP, Finset.mem_insert_self i {b}⟩,
                fun hm ↦ hsub_ab (Finset.mem_filter.1 hm).1⟩,
              Finset.mem_erase.2 ⟨hab.symm,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩⟩, rfl⟩
      · rintro (hs | hex)
        · exact Or.inl hs
        · rcases Finset.mem_image.1 hex with ⟨b, hb, rfl⟩
          rcases Finset.mem_biUnion.1 hb with ⟨e, he, hbe⟩
          have heP : e ∈ P := (Finset.mem_filter.1 (Finset.mem_sdiff.1 he).1).1
          have hie : i ∈ e := (Finset.mem_filter.1 (Finset.mem_sdiff.1 he).1).2
          have hbi : b ≠ i := (Finset.mem_erase.1 hbe).1
          have hbe' : b ∈ e := (Finset.mem_erase.1 hbe).2
          have he_eq : ({i, b} : Finset V) = e := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro v hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl <;> assumption
            · rw [hP_pair e heP, Finset.card_pair hbi.symm]
          exact Or.inr ⟨i, b, hbi.symm, he_eq ▸ heP, rfl, rfl⟩
    have hdisj : Disjoint (D.subGraph.neighborFinset (.var i)) extra := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases Finset.mem_image.1 hw2 with ⟨b, hb, rfl⟩
      rcases Finset.mem_biUnion.1 hb with ⟨e, he, hbe⟩
      have heP : e ∈ P := (Finset.mem_filter.1 (Finset.mem_sdiff.1 he).1).1
      have hie : i ∈ e := (Finset.mem_filter.1 (Finset.mem_sdiff.1 he).1).2
      have hnot_sub : e ∉ D.subsContaining i := (Finset.mem_sdiff.1 he).2
      have hbi : b ≠ i := (Finset.mem_erase.1 hbe).1
      have hbe' : b ∈ e := (Finset.mem_erase.1 hbe).2
      have he_eq : ({i, b} : Finset V) = e := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> assumption
        · rw [hP_pair e heP, Finset.card_pair hbi.symm]
      obtain ⟨hne, ⟨u, hui, hub⟩ | ⟨u, j, hj1, hj2⟩ | ⟨m, hm, ⟨hA, hB⟩ | ⟨hB, hA⟩⟩⟩ :=
        (D.subGraph.mem_neighborFinset (.var i) (.var b)).1 hw1
      · have hu_eq : ({i, b} : Finset V) = u.1 := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl <;> assumption
          · rw [Finset.card_pair hbi.symm, hpair u.1 u.2]
        exact hnot_sub (Finset.mem_filter.2 ⟨he_eq ▸ hu_eq ▸ u.2, hie⟩)
      · exact hbi (hj2.trans hj1.symm)
      · have h3 := D.monomial_card_ge_three m hm
        have hlen : m.card ≤ 2 := by
          rw [← D.split_union m hm]
          calc (D.factorA m ∪ D.factorB m).card
              ≤ (D.factorA m).card + (D.factorB m).card := Finset.card_union_le _ _
            _ = 1 + 1 := by rw [hA, hB, Finset.card_singleton, Finset.card_singleton]
        omega
      · have h3 := D.monomial_card_ge_three m hm
        have hlen : m.card ≤ 2 := by
          rw [← D.split_union m hm]
          calc (D.factorA m ∪ D.factorB m).card
              ≤ (D.factorA m).card + (D.factorB m).card := Finset.card_union_le _ _
            _ = 1 + 1 := by rw [hA, hB, Finset.card_singleton, Finset.card_singleton]
        omega
    have hextra_card : extra.card = (P_i \ D.subsContaining i).card := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Vertex.var.inj h), Finset.card_biUnion]
      · have he1 : ∀ e ∈ P_i \ D.subsContaining i, (e.erase i).card = 1 := fun e he ↦ by
          have heP : e ∈ P := (Finset.mem_filter.1 (Finset.mem_sdiff.1 he).1).1
          have hie : i ∈ e := (Finset.mem_filter.1 (Finset.mem_sdiff.1 he).1).2
          rw [Finset.card_erase_of_mem hie, hP_pair e heP]
        rw [Finset.sum_congr rfl he1, Finset.sum_const, smul_eq_mul, mul_one]
      · intro e₁ he₁ e₂ he₂ hne
        change Disjoint (e₁.erase i) (e₂.erase i)
        rw [Finset.disjoint_left]
        intro b hb₁ hb₂
        have hie₁ : i ∈ e₁ := (Finset.mem_filter.1 (Finset.mem_sdiff.1 he₁).1).2
        have hie₂ : i ∈ e₂ := (Finset.mem_filter.1 (Finset.mem_sdiff.1 he₂).1).2
        have hbi : b ≠ i := (Finset.mem_erase.1 hb₁).1
        have hEq1 : ({i, b} : Finset V) = e₁ := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact hie₁
            · exact (Finset.mem_erase.1 hb₁).2
          · rw [Finset.card_pair hbi.symm,
              hP_pair e₁ (Finset.mem_filter.1 (Finset.mem_sdiff.1 he₁).1).1]
        have hEq2 : ({i, b} : Finset V) = e₂ := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact hie₂
            · exact (Finset.mem_erase.1 hb₂).2
          · rw [Finset.card_pair hbi.symm,
              hP_pair e₂ (Finset.mem_filter.1 (Finset.mem_sdiff.1 he₂).1).1]
        exact hne (hEq1.symm.trans hEq2)
    rw [← (D.fullGraph P).card_neighborFinset_eq_degree, hnbr,
      Finset.card_union_of_disjoint hdisj, D.subGraph.card_neighborFinset_eq_degree,
      hsub.2.2.1 i, hextra_card]
    have hsdiff_add : (P_i \ D.subsContaining i).card + (P_i ∩ D.subsContaining i).card =
        P_i.card := Finset.card_sdiff_add_card_inter P_i (D.subsContaining i)
    have hinter_le1 : (P_i ∩ D.subsContaining i).card ≤ P_i.card :=
      Finset.card_le_card Finset.inter_subset_left
    have hinter_le2 : (P_i ∩ D.subsContaining i).card ≤ (D.subsContaining i).card :=
      Finset.card_le_card Finset.inter_subset_right
    dsimp only [P_i] at hsdiff_add hinter_le1 hinter_le2 ⊢
    omega
  · intro u
    rw [← (D.fullGraph P).card_neighborFinset_eq_degree, hnonvar_nbr _ rfl,
      D.subGraph.card_neighborFinset_eq_degree]
    exact hsub.2.2.2 u

end GVSDecomposition

/-- Non-degenerate witness for Theorem 2 (`thm:simplesplitdegree`): a 5-variable higher-degree
GVS instance with two overlapping size-3 substitutions (`|U₀ ∩ U₁| = 2`, testing the nontrivial
overlap subtraction term `z_{i,p}(|U_i ∩ U_p| - 1)`). -/
theorem theorem2_nondegenerate_witness :
    ∃ (D : GVSDecomposition (Fin 5)),
      D.monomials.card = 2 ∧
      D.subs.card = 2 ∧
      (D.subsContaining 0 ∩ D.subsContaining 1).card = 2 ∧
      (∃ (_ : DecidableRel D.subGraph.Adj), D.subGraph.degree (.var 0) = 11) := by
  classical
  let u1 : Finset (Fin 5) := {0, 1, 2}
  let u2 : Finset (Fin 5) := {0, 1, 3}
  let m1 : Finset (Fin 5) := {0, 1, 2, 4}
  let m2 : Finset (Fin 5) := {0, 1, 3, 4}
  let D : GVSDecomposition (Fin 5) :=
    { monomials := {m1, m2}
      monomial_card_ge_three := by decide
      subs := {u1, u2}
      sub_card_ge_two := by decide
      slackCount := fun u ↦ u.card - 1
      factorA := fun m ↦ if m = m1 then u1 else {4}
      factorB := fun m ↦ if m = m1 then {4} else u2
      split_disjoint := by decide
      split_union := by decide
      split_nonemptyA := by decide
      split_nonemptyB := by decide
      factorA_mem_subs := by decide
      factorB_mem_subs := by decide }
  refine ⟨D, by decide, by decide, by decide, inferInstance, ?_⟩
  rw [D.subGraph_degree_var 0]
  have h1 : ∑ u ∈ D.subsContaining 0, (u.card + D.slackCount u + 1) = 12 := by decide
  have h2 : ∑ p ∈ ((Finset.univ : Finset (Fin 5)).erase 0).filter (fun p ↦
      (D.subsContaining 0 ∩ D.subsContaining p).Nonempty),
      ((D.subsContaining 0 ∩ D.subsContaining p).card - 1) = 1 := by decide
  have h3 : (D.unsubMonomials 0).card = 0 := by decide
  rw [h1, h2, h3]

end GeneralGVSTheorem2

end Papers.arxiv_2108_03281
