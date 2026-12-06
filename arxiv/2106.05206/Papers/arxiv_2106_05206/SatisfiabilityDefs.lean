module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Deyo and Veit Elser, "Avoiding Traps in
   Nonconvex Problems", arXiv:2106.05206 (v2), https://arxiv.org/abs/2106.05206. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.NearestPoint

/-!
# Bipartite Divide-and-Concur Satisfiability Model and Discrete Clause Constraint

Formalization of the first half of Section 3 (``, `\eqref{conj}`,
lines 142–161, 169, and 188) of Sean Deyo and Veit Elser, *Avoiding Traps in Nonconvex Problems*
(`arXiv:2106.05206v2`), covering the bipartite clause–variable conjunctive normal form (CNF) model
of logical satisfiability (SAT), the discrete clause constraint set $A \subseteq \mathbb{R}^{|E|}$,
closed-form clausewise nearest-point projection $P_A$, and uniform $k$-SAT and $3$-SAT
cardinalities of $A$.

## Main declarations

- **Boolean sign encoding and sign polarities**: `Papers.arxiv_2106_05206.boolSign`,
  `Papers.arxiv_2106_05206.boolSign_injective`, `Papers.arxiv_2106_05206.IsSignPolarity`,
  `Papers.arxiv_2106_05206.IsSignPolarity.mul_boolSign_eq_one_iff`.
- **Bipartite clause–variable CNF model**: `Papers.arxiv_2106_05206.applyPolarityBool`,
  `Papers.arxiv_2106_05206.clauseEdges`, `Papers.arxiv_2106_05206.evalSatClause`,
  `Papers.arxiv_2106_05206.evalSatClauseBool`,
  `Papers.arxiv_2106_05206.evalSatClauseBool_eq_true_iff`,
  `Papers.arxiv_2106_05206.evalSatCNF`, `Papers.arxiv_2106_05206.evalSatCNFBool`,
  `Papers.arxiv_2106_05206.evalSatCNFBool_eq_true_iff`,
  `Papers.arxiv_2106_05206.IsSatisfiableSatCNF`.
- **Discrete clause constraint $A$, clausewise nearest-point projection, and $k$-SAT cardinality**:
  `Papers.arxiv_2106_05206.SatSearchSpace`, `Papers.arxiv_2106_05206.satSetA`,
  `Papers.arxiv_2106_05206.norm_of_mem_satSetA`, `Papers.arxiv_2106_05206.finite_satSetA`,
  `Papers.arxiv_2106_05206.isCompact_satSetA`, `Papers.arxiv_2106_05206.isClosed_satSetA`,
  `Papers.arxiv_2106_05206.nonempty_satSetA_iff`,
  `Papers.arxiv_2106_05206.exists_isMetricProj_satSetA`,
  `Papers.arxiv_2106_05206.norm_sub_sq_eq_sum_clauseEdges`,
  `Papers.arxiv_2106_05206.signRound`, `Papers.arxiv_2106_05206.clauseRoundSatisfied`,
  `Papers.arxiv_2106_05206.polarity_mul_eq_neg_abs_of_not_clauseRoundSatisfied`,
  `Papers.arxiv_2106_05206.clauseMinAbsEdge`, `Papers.arxiv_2106_05206.satProjA`,
  `Papers.arxiv_2106_05206.sum_clauseEdges_sub_satProjA_sq_le`,
  `Papers.arxiv_2106_05206.isMetricProj_satProjA`, `Papers.arxiv_2106_05206.IsUniformKSat`,
  `Papers.arxiv_2106_05206.ncard_satSetA_of_isUniformKSat`,
  `Papers.arxiv_2106_05206.ncard_satSetA_three_sat`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.05206v2`), Section 3
(``, subsection *Experiments with logical satisfiability*, lines 142–161,
169, and 188):

- Lines 144–154 (bipartite clause–variable graph $G = (C, V, E)$, clause disjunction $y_c$, and CNF
  conjunction ``): `boolSign`, `IsSignPolarity`, `applyPolarityBool`, `clauseEdges`,
  `evalSatClause`, `evalSatClauseBool`, `evalSatClauseBool_eq_true_iff`, `evalSatCNF`,
  `evalSatCNFBool`, `evalSatCNFBool_eq_true_iff`, `IsSatisfiableSatCNF`.
- Lines 154–161 & 169 & 188 (ambient space $\mathbb{R}^{|E|}$, discrete clause constraint $A$,
  root-mean-square norm $\sqrt{|E|}$, clausewise projection $P_A$, and $k$-SAT / $3$-SAT
  cardinality): `SatSearchSpace`, `satSetA`, `norm_of_mem_satSetA`, `finite_satSetA`,
  `isCompact_satSetA`, `isClosed_satSetA`, `nonempty_satSetA_iff`, `exists_isMetricProj_satSetA`,
  `norm_sub_sq_eq_sum_clauseEdges`, `signRound`, `clauseRoundSatisfied`, `clauseMinAbsEdge`,
  `satProjA`, `isMetricProj_satProjA`, `IsUniformKSat`, `ncard_satSetA_of_isUniformKSat`,
  `ncard_satSetA_three_sat`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2106_05206

open Finset Function Metric Set
open scoped RealInnerProductSpace

/-! ### Section 1: Boolean Sign Encoding and Polarity Arithmetic -/

section BoolSignAndPolarity

/-- Real $\pm 1$ encoding of a Boolean value, mapping `true` to $+1$ and `false` to $-1$. -/
@[expose] def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional unfolding of `boolSign`. -/
theorem boolSign_def : boolSign = fun b : Bool ↦ if b then (1 : ℝ) else -1 := rfl

@[simp, grind =] theorem boolSign_true : boolSign true = 1 := rfl

@[simp, grind =] theorem boolSign_false : boolSign false = -1 := rfl

/-- Negating a Boolean negates its $\pm 1$ sign encoding. -/
@[simp, grind =] theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> simp [boolSign_def]

/-- Every `boolSign b` takes values in $\{1, -1\}$. -/
theorem boolSign_eq_one_or_neg_one (b : Bool) : boolSign b = 1 ∨ boolSign b = -1 := by
  cases b <;> simp

@[simp, grind =] theorem sq_boolSign (b : Bool) : boolSign b ^ 2 = 1 := by cases b <;> norm_num

@[simp, grind =] theorem mul_self_boolSign (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> norm_num

@[simp, grind =] theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by cases b <;> norm_num

@[simp, grind =] theorem boolSign_eq_one_iff {b : Bool} : boolSign b = 1 ↔ b = true := by
  cases b <;> norm_num

@[simp, grind =] theorem boolSign_eq_neg_one_iff {b : Bool} : boolSign b = -1 ↔ b = false := by
  cases b <;> norm_num

/-- The sign encoding `boolSign : Bool → ℝ` is injective. -/
theorem boolSign_injective : Function.Injective boolSign := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂ <;> first | rfl | norm_num [boolSign] at h

@[simp]
theorem boolSign_inj {b₁ b₂ : Bool} : boolSign b₁ = boolSign b₂ ↔ b₁ = b₂ :=
  boolSign_injective.eq_iff

/-- Multiplication of $\pm 1$ Boolean signs corresponds to Boolean equality `b₁ == b₂`. -/
theorem mul_boolSign_eq_boolSign_beq (b₁ b₂ : Bool) :
    boolSign b₁ * boolSign b₂ = boolSign (b₁ == b₂) := by
  cases b₁ <;> cases b₂ <;> norm_num

private theorem boolSign_decide_eq_one {t : ℝ} (ht : t = 1 ∨ t = -1) :
    boolSign (decide (t = 1)) = t := by
  rcases ht with rfl | rfl <;> norm_num

/-- Predicate asserting that a polarity map `polarity : ι → ℝ` takes values in $\{1, -1\}$,
encoding non-negated literals by $+1$ and negated literals by $-1$. -/
def IsSignPolarity {ι : Type*} (polarity : ι → ℝ) : Prop :=
  ∀ e : ι, polarity e = 1 ∨ polarity e = -1

/-- Definitional unfolding of `IsSignPolarity`. -/
theorem isSignPolarity_def {ι : Type*} (polarity : ι → ℝ) :
    IsSignPolarity polarity = (∀ e : ι, polarity e = 1 ∨ polarity e = -1) := by rfl

@[simp, grind =] theorem isSignPolarity_iff {ι : Type*} {polarity : ι → ℝ} :
    IsSignPolarity polarity ↔ ∀ e : ι, polarity e = 1 ∨ polarity e = -1 := by rfl

/-- Composing `boolSign` with any Boolean sign map satisfies `IsSignPolarity`. -/
theorem isSignPolarity_boolSign {ι : Type*} (s : ι → Bool) :
    IsSignPolarity (fun e ↦ boolSign (s e)) := fun e ↦ boolSign_eq_one_or_neg_one (s e)

/-- Under `IsSignPolarity`, every polarity entry has unit square. -/
theorem IsSignPolarity.sq_eq_one {ι : Type*} {polarity : ι → ℝ}
    (hp : IsSignPolarity polarity) (e : ι) : polarity e ^ 2 = 1 := by
  rcases hp e with h | h <;> rw [h] <;> norm_num

/-- Under `IsSignPolarity`, every polarity entry is self-inverse under multiplication. -/
theorem IsSignPolarity.mul_self_eq_one {ι : Type*} {polarity : ι → ℝ}
    (hp : IsSignPolarity polarity) (e : ι) : polarity e * polarity e = 1 := by
  rcases hp e with h | h <;> rw [h] <;> norm_num

/-- Under `IsSignPolarity`, no polarity entry vanishes. -/
theorem IsSignPolarity.ne_zero {ι : Type*} {polarity : ι → ℝ}
    (hp : IsSignPolarity polarity) (e : ι) : polarity e ≠ 0 := by
  rcases hp e with h | h <;> rw [h] <;> norm_num

/-- Under `IsSignPolarity`, `polarity e * boolSign b` always lies in $\{1, -1\}$. -/
theorem IsSignPolarity.mul_boolSign_eq_one_or_neg_one {ι : Type*} {polarity : ι → ℝ}
    (hp : IsSignPolarity polarity) (e : ι) (b : Bool) :
    polarity e * boolSign b = 1 ∨ polarity e * boolSign b = -1 := by
  rcases hp e with h | h <;> cases b <;> rw [h] <;> norm_num

/-- Under `IsSignPolarity`, `polarity e * boolSign b = 1` holds iff `boolSign b = polarity e`. -/
theorem IsSignPolarity.mul_boolSign_eq_one_iff {ι : Type*} {polarity : ι → ℝ}
    (hp : IsSignPolarity polarity) {e : ι} {b : Bool} :
    polarity e * boolSign b = 1 ↔ boolSign b = polarity e := by
  rcases hp e with h | h <;> cases b <;> rw [h] <;> norm_num

/-- Under `IsSignPolarity`, every edge polarity is satisfied by a Boolean value. -/
theorem IsSignPolarity.exists_bool_mul_boolSign_eq_one {ι : Type*} {polarity : ι → ℝ}
    (hp : IsSignPolarity polarity) (e : ι) : ∃ b : Bool, polarity e * boolSign b = 1 := by
  rcases hp e with h | h
  · exact ⟨true, by rw [h]; norm_num⟩
  · exact ⟨false, by rw [h]; norm_num⟩

end BoolSignAndPolarity

/-! ### Section 2: Bipartite Clause–Variable CNF Model -/

section BipartiteCNF

variable {C V : Type*}

/-- Boolean literal operation $n \circ b$: preserves `b` when $n = 1$ and negates `b` otherwise. -/
def applyPolarityBool (p : ℝ) (b : Bool) : Bool := by
  classical exact if p = 1 then b else !b

/-- Definitional unfolding of `applyPolarityBool`. -/
theorem applyPolarityBool_def (p : ℝ) (b : Bool) :
    applyPolarityBool p b = (by classical exact if p = 1 then b else !b) := by rfl

@[simp, grind =] theorem applyPolarityBool_one (b : Bool) : applyPolarityBool 1 b = b := by
  simp [applyPolarityBool_def]

@[simp, grind =] theorem applyPolarityBool_neg_one (b : Bool) : applyPolarityBool (-1) b = !b := by
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  simp [applyPolarityBool_def, hne]

/-- Under `IsSignPolarity`, `applyPolarityBool (polarity e) b = true` iff
`polarity e * boolSign b = 1`. -/
theorem IsSignPolarity.applyPolarityBool_eq_true_iff {ι : Type*} {polarity : ι → ℝ}
    (hp : IsSignPolarity polarity) {e : ι} {b : Bool} :
    applyPolarityBool (polarity e) b = true ↔ polarity e * boolSign b = 1 := by
  rcases hp e with h | h <;> cases b <;> norm_num [h]

/-- Finset of attached edges $e \in E$ incident on clause $c \in C$. -/
@[expose] def clauseEdges [DecidableEq C] (E : Finset (C × V)) (c : C) : Finset E :=
  E.attach.filter (fun e ↦ e.1.1 = c)

/-- Definitional unfolding of `clauseEdges`. -/
theorem clauseEdges_def [DecidableEq C] (E : Finset (C × V)) (c : C) :
    clauseEdges E c = E.attach.filter (fun e ↦ e.1.1 = c) := rfl

@[simp, grind =] theorem mem_clauseEdges_iff [DecidableEq C] {E : Finset (C × V)} {c : C}
    {e : E} : e ∈ clauseEdges E c ↔ e.1.1 = c := by simp [clauseEdges_def]

/-- Every edge `e : E` belongs to `clauseEdges E e.1.1`. -/
theorem self_mem_clauseEdges [DecidableEq C] {E : Finset (C × V)} (e : E) :
    e ∈ clauseEdges E e.1.1 := mem_clauseEdges_iff.mpr rfl

/-- Propositional satisfaction of clause $c \in C$ under assignment $\sigma : V \to \mathrm{Bool}$,
requiring $+1 \in \{n_{c \to v} \, \mathrm{boolSign}(\sigma(v)) \mid (c, v) \in E\}$. -/
def evalSatClause (E : Finset (C × V)) (polarity : E → ℝ) (σ : V → Bool) (c : C) : Prop :=
  ∃ v : V, ∃ h : (c, v) ∈ E, polarity ⟨(c, v), h⟩ * boolSign (σ v) = 1

/-- Definitional unfolding of `evalSatClause`. -/
theorem evalSatClause_def (E : Finset (C × V)) (polarity : E → ℝ) (σ : V → Bool) (c : C) :
    evalSatClause E polarity σ c =
      (∃ v : V, ∃ h : (c, v) ∈ E, polarity ⟨(c, v), h⟩ * boolSign (σ v) = 1) := by rfl

@[simp, grind =] theorem evalSatClause_iff {E : Finset (C × V)} {polarity : E → ℝ}
    {σ : V → Bool} {c : C} :
    evalSatClause E polarity σ c ↔
      ∃ v : V, ∃ h : (c, v) ∈ E, polarity ⟨(c, v), h⟩ * boolSign (σ v) = 1 := by rfl

/-- Reformulation of `evalSatClause` over `clauseEdges E c`. -/
theorem evalSatClause_iff_clauseEdges [DecidableEq C] {E : Finset (C × V)} {polarity : E → ℝ}
    {σ : V → Bool} {c : C} :
    evalSatClause E polarity σ c ↔
      ∃ e ∈ clauseEdges E c, polarity e * boolSign (σ e.1.2) = 1 := by
  constructor
  · rintro ⟨v, h, heq⟩
    exact ⟨⟨(c, v), h⟩, mem_clauseEdges_iff.mpr rfl, heq⟩
  · rintro ⟨⟨⟨c', v⟩, h⟩, hmem, heq⟩
    have hc : c' = c := mem_clauseEdges_iff.mp hmem
    subst hc
    exact ⟨v, h, heq⟩

/-- Boolean evaluation $y_c = \bigvee_{v : (c, v) \in E} (n_{c \to v} \circ \sigma(v))$ of clause
$c \in C$ in the Boolean lattice `Bool`. -/
def evalSatClauseBool [DecidableEq C] (E : Finset (C × V)) (polarity : E → ℝ) (σ : V → Bool)
    (c : C) : Bool :=
  (clauseEdges E c).sup (fun e ↦ applyPolarityBool (polarity e) (σ e.1.2))

/-- Definitional unfolding of `evalSatClauseBool`. -/
theorem evalSatClauseBool_def [DecidableEq C] (E : Finset (C × V)) (polarity : E → ℝ)
    (σ : V → Bool) (c : C) :
    evalSatClauseBool E polarity σ c =
      (clauseEdges E c).sup (fun e ↦ applyPolarityBool (polarity e) (σ e.1.2)) := by rfl

/-- `evalSatClauseBool` evaluates to `true` iff at least one literal in `clauseEdges E c` evaluates
to `true`. -/
theorem evalSatClauseBool_eq_true_iff_exists [DecidableEq C] {E : Finset (C × V)}
    {polarity : E → ℝ} {σ : V → Bool} {c : C} :
    evalSatClauseBool E polarity σ c = true ↔
      ∃ e ∈ clauseEdges E c, applyPolarityBool (polarity e) (σ e.1.2) = true := by
  rw [evalSatClauseBool_def]
  change (clauseEdges E c).sup _ = (⊤ : Bool) ↔ _
  rw [← top_le_iff, Finset.le_sup_iff (by decide : (⊥ : Bool) < ⊤)]
  simp only [top_le_iff]
  rfl

/-- Under `IsSignPolarity`, Boolean clause evaluation `evalSatClauseBool` agrees with propositional
clause satisfaction `evalSatClause`. -/
theorem evalSatClauseBool_eq_true_iff [DecidableEq C] {E : Finset (C × V)} {polarity : E → ℝ}
    (hp : IsSignPolarity polarity) {σ : V → Bool} {c : C} :
    evalSatClauseBool E polarity σ c = true ↔ evalSatClause E polarity σ c := by
  rw [evalSatClauseBool_eq_true_iff_exists, evalSatClause_iff_clauseEdges]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ hp.applyPolarityBool_eq_true_iff

/-- Under `IsSignPolarity`, `evalSatClauseBool` evaluates to `false` iff `evalSatClause` fails. -/
theorem evalSatClauseBool_eq_false_iff [DecidableEq C] {E : Finset (C × V)} {polarity : E → ℝ}
    (hp : IsSignPolarity polarity) {σ : V → Bool} {c : C} :
    evalSatClauseBool E polarity σ c = false ↔ ¬ evalSatClause E polarity σ c := by
  rw [← Bool.not_eq_true, evalSatClauseBool_eq_true_iff hp]

/-- Propositional CNF satisfaction requiring every clause $c \in C$ to be satisfied by $\sigma$. -/
def evalSatCNF (E : Finset (C × V)) (polarity : E → ℝ) (σ : V → Bool) : Prop :=
  ∀ c : C, evalSatClause E polarity σ c

/-- Definitional unfolding of `evalSatCNF`. -/
theorem evalSatCNF_def (E : Finset (C × V)) (polarity : E → ℝ) (σ : V → Bool) :
    evalSatCNF E polarity σ = (∀ c : C, evalSatClause E polarity σ c) := by rfl

@[simp, grind =] theorem evalSatCNF_iff {E : Finset (C × V)} {polarity : E → ℝ} {σ : V → Bool} :
    evalSatCNF E polarity σ ↔ ∀ c : C, evalSatClause E polarity σ c := by rfl

/-- Boolean CNF conjunction $\bigwedge_{c \in C} y_c$ across all clauses $c \in C$. -/
def evalSatCNFBool [Fintype C] [DecidableEq C] (E : Finset (C × V)) (polarity : E → ℝ)
    (σ : V → Bool) : Bool :=
  Finset.univ.inf (fun c ↦ evalSatClauseBool E polarity σ c)

/-- Definitional unfolding of `evalSatCNFBool`. -/
theorem evalSatCNFBool_def [Fintype C] [DecidableEq C] (E : Finset (C × V)) (polarity : E → ℝ)
    (σ : V → Bool) :
    evalSatCNFBool E polarity σ = Finset.univ.inf (fun c ↦ evalSatClauseBool E polarity σ c) := by
  rfl

/-- Under `IsSignPolarity`, Boolean CNF evaluation `evalSatCNFBool` agrees with propositional CNF
satisfaction `evalSatCNF`. -/
theorem evalSatCNFBool_eq_true_iff [Fintype C] [DecidableEq C] {E : Finset (C × V)}
    {polarity : E → ℝ} (hp : IsSignPolarity polarity) {σ : V → Bool} :
    evalSatCNFBool E polarity σ = true ↔ evalSatCNF E polarity σ := by
  rw [evalSatCNFBool_def, evalSatCNF_iff]
  change Finset.univ.inf _ = (⊤ : Bool) ↔ _
  rw [← top_le_iff, Finset.le_inf_iff]
  simp only [Finset.mem_univ, forall_true_left, top_le_iff]
  exact forall_congr' fun _ ↦ evalSatClauseBool_eq_true_iff hp

/-- Satisfiability of the bipartite CNF instance $(E, \mathrm{polarity})$. -/
def IsSatisfiableSatCNF (E : Finset (C × V)) (polarity : E → ℝ) : Prop :=
  ∃ σ : V → Bool, evalSatCNF E polarity σ

/-- Definitional unfolding of `IsSatisfiableSatCNF`. -/
theorem isSatisfiableSatCNF_def (E : Finset (C × V)) (polarity : E → ℝ) :
    IsSatisfiableSatCNF E polarity = (∃ σ : V → Bool, evalSatCNF E polarity σ) := by rfl

@[simp, grind =] theorem isSatisfiableSatCNF_iff {E : Finset (C × V)} {polarity : E → ℝ} :
    IsSatisfiableSatCNF E polarity ↔ ∃ σ : V → Bool, evalSatCNF E polarity σ := by rfl

/-- Under `IsSignPolarity`, `IsSatisfiableSatCNF` is equivalent to existence of a Boolean
assignment sending `evalSatCNFBool` to `true`. -/
theorem isSatisfiableSatCNF_iff_exists_evalSatCNFBool [Fintype C] [DecidableEq C]
    {E : Finset (C × V)} {polarity : E → ℝ} (hp : IsSignPolarity polarity) :
    IsSatisfiableSatCNF E polarity ↔ ∃ σ : V → Bool, evalSatCNFBool E polarity σ = true := by
  simp_rw [evalSatCNFBool_eq_true_iff hp, isSatisfiableSatCNF_iff]

end BipartiteCNF

/-! ### Section 3: Discrete Clause Constraint `satSetA`, Projection, and $k$-SAT Cardinality -/

section SatSetA

variable {C V : Type*}

/-- Euclidean search space $\mathbb{R}^{|E|}$ indexed by the bipartite clause–variable edge set
$E$. -/
abbrev SatSearchSpace (E : Finset (C × V)) : Type _ := EuclideanSpace ℝ E

/-- Discrete clause constraint set $A \subseteq \mathbb{R}^{|E|}$ consisting of $\pm 1$ edge
vectors that satisfy every clause $c \in C$. -/
def satSetA (E : Finset (C × V)) (polarity : E → ℝ) : Set (SatSearchSpace E) :=
  {x | (∀ e : E, x e = 1 ∨ x e = -1) ∧
    ∀ c : C, ∃ v : V, ∃ h : (c, v) ∈ E, polarity ⟨(c, v), h⟩ * x ⟨(c, v), h⟩ = 1}

/-- Definitional unfolding of `satSetA`. -/
theorem satSetA_def (E : Finset (C × V)) (polarity : E → ℝ) :
    satSetA E polarity =
      {x | (∀ e : E, x e = 1 ∨ x e = -1) ∧
        ∀ c : C, ∃ v : V, ∃ h : (c, v) ∈ E, polarity ⟨(c, v), h⟩ * x ⟨(c, v), h⟩ = 1} := by rfl

@[simp, grind =]
theorem mem_satSetA_iff {E : Finset (C × V)} {polarity : E → ℝ} {x : SatSearchSpace E} :
    x ∈ satSetA E polarity ↔
      (∀ e : E, x e = 1 ∨ x e = -1) ∧
        ∀ c : C, ∃ v : V, ∃ h : (c, v) ∈ E, polarity ⟨(c, v), h⟩ * x ⟨(c, v), h⟩ = 1 := by rfl

/-- Every vector in $\mathbb{R}^{|E|}$ with $\pm 1$ coordinates has squared Euclidean norm $|E|$. -/
theorem norm_sq_of_forall_eq_one_or_neg_one {E : Finset (C × V)} {x : SatSearchSpace E}
    (hx : ∀ e : E, x e = 1 ∨ x e = -1) : ‖x‖ ^ 2 = (E.card : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ e : E, ‖x e‖ ^ 2 = (1 : ℝ) := fun e ↦ by
    rcases hx e with h | h <;> simp [h]
  calc ∑ e : E, ‖x e‖ ^ 2
      = ∑ _e : E, (1 : ℝ) := Finset.sum_congr rfl fun e _ ↦ hterm e
    _ = (Fintype.card E : ℝ) := by simp
    _ = (E.card : ℝ) := by rw [Fintype.card_coe]

/-- Every point of `satSetA E polarity` has squared Euclidean norm $|E|$. -/
theorem norm_sq_of_mem_satSetA {E : Finset (C × V)} {polarity : E → ℝ} {x : SatSearchSpace E}
    (hx : x ∈ satSetA E polarity) : ‖x‖ ^ 2 = (E.card : ℝ) :=
  norm_sq_of_forall_eq_one_or_neg_one hx.1

/-- Root-mean-square length scale of `satSetA`: every $x \in A$ satisfies $\|x\| = \sqrt{|E|}$. -/
theorem norm_of_mem_satSetA {E : Finset (C × V)} {polarity : E → ℝ} {x : SatSearchSpace E}
    (hx : x ∈ satSetA E polarity) : ‖x‖ = √(E.card : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_of_mem_satSetA hx]

/-- The discrete clause constraint set `satSetA E polarity` is finite. -/
theorem finite_satSetA (E : Finset (C × V)) (polarity : E → ℝ) :
    (satSetA E polarity).Finite := by
  classical
  let f : (E → Bool) → SatSearchSpace E :=
    fun b ↦ WithLp.toLp 2 (fun e ↦ boolSign (b e))
  refine (Set.finite_range f).subset fun x hx ↦ ⟨fun e ↦ decide (x e = 1), ?_⟩
  ext e
  exact boolSign_decide_eq_one (hx.1 e)

/-- The discrete clause constraint set `satSetA E polarity` is compact. -/
theorem isCompact_satSetA (E : Finset (C × V)) (polarity : E → ℝ) :
    IsCompact (satSetA E polarity) :=
  (finite_satSetA E polarity).isCompact

/-- The discrete clause constraint set `satSetA E polarity` is closed in `SatSearchSpace E`. -/
theorem isClosed_satSetA (E : Finset (C × V)) (polarity : E → ℝ) :
    IsClosed (satSetA E polarity) :=
  (isCompact_satSetA E polarity).isClosed

/-- Under `IsSignPolarity`, `satSetA E polarity` is nonempty if and only if every clause $c \in C$
has at least one incident variable in $E$. -/
theorem nonempty_satSetA_iff {E : Finset (C × V)} {polarity : E → ℝ}
    (hp : IsSignPolarity polarity) :
    (satSetA E polarity).Nonempty ↔ ∀ c : C, ∃ v : V, (c, v) ∈ E := by
  constructor
  · rintro ⟨x, hx⟩ c
    obtain ⟨v, h, _⟩ := hx.2 c
    exact ⟨v, h⟩
  · intro hE
    refine ⟨WithLp.toLp 2 polarity, hp, fun c ↦ ?_⟩
    obtain ⟨v, h⟩ := hE c
    exact ⟨v, h, hp.mul_self_eq_one ⟨(c, v), h⟩⟩

/-- Whenever `satSetA E polarity` is nonempty, it admits a single-valued metric projection
selector on `SatSearchSpace E`. -/
theorem exists_isMetricProj_satSetA_of_nonempty {E : Finset (C × V)} {polarity : E → ℝ}
    (hne : (satSetA E polarity).Nonempty) :
    ∃ P_A : SatSearchSpace E → SatSearchSpace E,
      VariationalAnalysis.IsMetricProj (satSetA E polarity) P_A :=
  VariationalAnalysis.exists_isMetricProj_of_isClosed hne (isClosed_satSetA E polarity)

/-- Under `IsSignPolarity` and nonemptiness of every clause in $E$, `satSetA E polarity` admits a
single-valued metric projection selector. -/
theorem exists_isMetricProj_satSetA {E : Finset (C × V)} {polarity : E → ℝ}
    (hp : IsSignPolarity polarity) (hE : ∀ c : C, ∃ v : V, (c, v) ∈ E) :
    ∃ P_A : SatSearchSpace E → SatSearchSpace E,
      VariationalAnalysis.IsMetricProj (satSetA E polarity) P_A :=
  exists_isMetricProj_satSetA_of_nonempty ((nonempty_satSetA_iff hp).mpr hE)

private theorem norm_sub_sq_eq_sum_image_clauseEdges [DecidableEq C] (E : Finset (C × V))
    (x y : SatSearchSpace E) :
    ‖x - y‖ ^ 2 = ∑ c ∈ E.image Prod.fst, ∑ e ∈ clauseEdges E c, (x e - y e) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ e : E, ‖(x - y) e‖ ^ 2 = (x e - y e) ^ 2 := fun e ↦ by
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  simp_rw [hterm]
  have hmaps : ∀ e ∈ (Finset.univ : Finset E), e.1.1 ∈ E.image Prod.fst :=
    fun e _ ↦ Finset.mem_image_of_mem Prod.fst e.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [clauseEdges_def, Finset.attach_eq_univ]

/-- Clausewise decomposition of squared Euclidean distance on `SatSearchSpace E`:
$\|x - y\|^2 = \sum_{c \in C} \sum_{e \in E_c} (x_e - y_e)^2$. -/
theorem norm_sub_sq_eq_sum_clauseEdges [Fintype C] [DecidableEq C] (E : Finset (C × V))
    (x y : SatSearchSpace E) :
    ‖x - y‖ ^ 2 = ∑ c : C, ∑ e ∈ clauseEdges E c, (x e - y e) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ e : E, ‖(x - y) e‖ ^ 2 = (x e - y e) ^ 2 := fun e ↦ by
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise (Finset.univ : Finset E) (fun e : E ↦ e.1.1)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [clauseEdges_def, Finset.attach_eq_univ]

/-- Scalar $\pm 1$ rounding mapping $t \ge 0$ to $+1$ and $t < 0$ to $-1$. -/
def signRound (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

/-- Definitional unfolding of `signRound`. -/
theorem signRound_def (t : ℝ) : signRound t = if 0 ≤ t then (1 : ℝ) else -1 := by rfl

theorem signRound_of_nonneg {t : ℝ} (ht : 0 ≤ t) : signRound t = 1 := by simp [signRound_def, ht]

theorem signRound_of_neg {t : ℝ} (ht : t < 0) : signRound t = -1 := by
  simp [signRound_def, ht.not_ge]

/-- Every `signRound t` lies in $\{1, -1\}$. -/
theorem signRound_eq_one_or_neg_one (t : ℝ) : signRound t = 1 ∨ signRound t = -1 := by
  by_cases ht : 0 ≤ t
  · exact Or.inl (signRound_of_nonneg ht)
  · exact Or.inr (signRound_of_neg (lt_of_not_ge ht))

@[simp]
theorem sq_signRound (t : ℝ) : signRound t ^ 2 = 1 := by
  rcases signRound_eq_one_or_neg_one t with h | h <;> rw [h] <;> norm_num

/-- Product of $t$ with its rounded sign equals $|t|$. -/
theorem mul_signRound_eq_abs (t : ℝ) : t * signRound t = |t| := by
  by_cases ht : 0 ≤ t
  · rw [signRound_of_nonneg ht, mul_one, abs_of_nonneg ht]
  · have hlt : t < 0 := lt_of_not_ge ht
    rw [signRound_of_neg hlt, mul_neg_one, abs_of_neg hlt]

/-- Squared distance from $t$ to `signRound t` equals $(|t| - 1)^2$. -/
theorem sub_signRound_sq (t : ℝ) : (t - signRound t) ^ 2 = (|t| - 1) ^ 2 := by
  calc (t - signRound t) ^ 2
      = t ^ 2 - 2 * (t * signRound t) + signRound t ^ 2 := by ring
    _ = |t| ^ 2 - 2 * |t| + 1 := by rw [sq_abs, mul_signRound_eq_abs, sq_signRound]
    _ = (|t| - 1) ^ 2 := by ring

/-- Flipping `signRound t` to `-signRound t` increases squared distance from $t$ by $4 |t|$. -/
theorem sub_neg_signRound_sq (t : ℝ) :
    (t - (-signRound t)) ^ 2 = (t - signRound t) ^ 2 + 4 * |t| := by
  have hdiff : (t - (-signRound t)) ^ 2 - (t - signRound t) ^ 2 = 4 * (t * signRound t) := by ring
  rw [mul_signRound_eq_abs] at hdiff
  linarith

/-- Among $\pm 1$ signs, `signRound t` minimizes squared distance to $t$. -/
theorem sub_signRound_sq_le {t s : ℝ} (hs : s = 1 ∨ s = -1) :
    (t - signRound t) ^ 2 ≤ (t - s) ^ 2 := by
  have hcase : s = signRound t ∨ s = -signRound t := by
    rcases hs with rfl | rfl <;> rcases signRound_eq_one_or_neg_one t with h | h <;> simp [h]
  rcases hcase with rfl | rfl
  · exact le_rfl
  · rw [sub_neg_signRound_sq]
    linarith [abs_nonneg t]

/-- Predicate asserting that coordinatewise rounding `e ↦ signRound (x e)` already satisfies clause
$c \in C$. -/
def clauseRoundSatisfied [DecidableEq C] (E : Finset (C × V)) (polarity : E → ℝ)
    (x : SatSearchSpace E) (c : C) : Prop :=
  ∃ e ∈ clauseEdges E c, polarity e * signRound (x e) = 1

/-- Definitional unfolding of `clauseRoundSatisfied`. -/
theorem clauseRoundSatisfied_def [DecidableEq C] (E : Finset (C × V)) (polarity : E → ℝ)
    (x : SatSearchSpace E) (c : C) :
    clauseRoundSatisfied E polarity x c =
      (∃ e ∈ clauseEdges E c, polarity e * signRound (x e) = 1) := by rfl

@[simp, grind =]
theorem clauseRoundSatisfied_iff [DecidableEq C] {E : Finset (C × V)} {polarity : E → ℝ}
    {x : SatSearchSpace E} {c : C} :
    clauseRoundSatisfied E polarity x c ↔
      ∃ e ∈ clauseEdges E c, polarity e * signRound (x e) = 1 := by rfl

/-- When `clauseRoundSatisfied E polarity x c` fails under `IsSignPolarity`, every incident edge
$e \in E_c$ has `polarity e * signRound (x e) = -1`. -/
theorem polarity_mul_signRound_eq_neg_one_of_not_clauseRoundSatisfied [DecidableEq C]
    {E : Finset (C × V)} {polarity : E → ℝ} (hp : IsSignPolarity polarity)
    {x : SatSearchSpace E} {c : C} (hnot : ¬ clauseRoundSatisfied E polarity x c)
    {e : E} (he : e ∈ clauseEdges E c) : polarity e * signRound (x e) = -1 := by
  have hne : polarity e * signRound (x e) ≠ 1 := fun h1 ↦ hnot ⟨e, he, h1⟩
  have hor : polarity e * signRound (x e) = 1 ∨ polarity e * signRound (x e) = -1 := by
    rcases hp e with hp1 | hp1 <;> rcases signRound_eq_one_or_neg_one (x e) with hs1 | hs1 <;>
      rw [hp1, hs1] <;> norm_num
  exact hor.resolve_left hne

private theorem polarity_eq_neg_signRound_of_not_clauseRoundSatisfied [DecidableEq C]
    {E : Finset (C × V)} {polarity : E → ℝ} (hp : IsSignPolarity polarity)
    {x : SatSearchSpace E} {c : C} (hnot : ¬ clauseRoundSatisfied E polarity x c)
    {e : E} (he : e ∈ clauseEdges E c) : polarity e = -signRound (x e) := by
  have hprod := polarity_mul_signRound_eq_neg_one_of_not_clauseRoundSatisfied hp hnot he
  have hsq : signRound (x e) * signRound (x e) = 1 := by
    rcases signRound_eq_one_or_neg_one (x e) with h | h <;> rw [h] <;> norm_num
  calc polarity e
      = polarity e * (signRound (x e) * signRound (x e)) := by rw [hsq, mul_one]
    _ = (polarity e * signRound (x e)) * signRound (x e) := by ring
    _ = -signRound (x e) := by rw [hprod, neg_one_mul]

/-- When `clauseRoundSatisfied E polarity x c` fails under `IsSignPolarity`, every incident edge
$e \in E_c$ satisfies `polarity e * x e = -|x e|`. -/
theorem polarity_mul_eq_neg_abs_of_not_clauseRoundSatisfied [DecidableEq C]
    {E : Finset (C × V)} {polarity : E → ℝ} (hp : IsSignPolarity polarity)
    {x : SatSearchSpace E} {c : C} (hnot : ¬ clauseRoundSatisfied E polarity x c)
    {e : E} (he : e ∈ clauseEdges E c) : polarity e * x e = -|x e| := by
  rw [polarity_eq_neg_signRound_of_not_clauseRoundSatisfied hp hnot he, neg_mul, mul_comm,
    mul_signRound_eq_abs]

/-- When `clauseRoundSatisfied E polarity x c` fails under `IsSignPolarity`, minimizing $|x_e|$ on
$E_c$ is equivalent to maximizing $n_e x_e$. -/
theorem abs_le_iff_polarity_mul_le_of_not_clauseRoundSatisfied [DecidableEq C]
    {E : Finset (C × V)} {polarity : E → ℝ} (hp : IsSignPolarity polarity)
    {x : SatSearchSpace E} {c : C} (hnot : ¬ clauseRoundSatisfied E polarity x c)
    {e₁ e₂ : E} (he₁ : e₁ ∈ clauseEdges E c) (he₂ : e₂ ∈ clauseEdges E c) :
    |x e₁| ≤ |x e₂| ↔ polarity e₂ * x e₂ ≤ polarity e₁ * x e₁ := by
  rw [polarity_mul_eq_neg_abs_of_not_clauseRoundSatisfied hp hnot he₁,
    polarity_mul_eq_neg_abs_of_not_clauseRoundSatisfied hp hnot he₂, neg_le_neg_iff]

/-- Chosen edge $e^* \in E_c$ minimizing $|x_e|$ over a nonempty clause edge set `clauseEdges E c`.
-/
def clauseMinAbsEdge [DecidableEq C] (E : Finset (C × V)) (x : SatSearchSpace E) (c : C)
    (hc : (clauseEdges E c).Nonempty) : E :=
  (Finset.exists_min_image (clauseEdges E c) (fun e ↦ |x e|) hc).choose

/-- `clauseMinAbsEdge` belongs to `clauseEdges E c`. -/
theorem clauseMinAbsEdge_mem [DecidableEq C] (E : Finset (C × V)) (x : SatSearchSpace E) (c : C)
    (hc : (clauseEdges E c).Nonempty) : clauseMinAbsEdge E x c hc ∈ clauseEdges E c :=
  (Finset.exists_min_image (clauseEdges E c) (fun e ↦ |x e|) hc).choose_spec.1

/-- `clauseMinAbsEdge` minimizes `|x e|` over all `e ∈ clauseEdges E c`. -/
theorem abs_clauseMinAbsEdge_le [DecidableEq C] (E : Finset (C × V)) (x : SatSearchSpace E)
    (c : C) (hc : (clauseEdges E c).Nonempty) {e : E} (he : e ∈ clauseEdges E c) :
    |x (clauseMinAbsEdge E x c hc)| ≤ |x e| :=
  (Finset.exists_min_image (clauseEdges E c) (fun e ↦ |x e|) hc).choose_spec.2 e he

/-- Closed-form clausewise nearest-point projection selector `satProjA` onto `satSetA E polarity`:
on each clause $c$, rounds each edge to `signRound (x e)` if that already satisfies $c$, and
otherwise flips the single edge `clauseMinAbsEdge` of smallest $|x_e|$. -/
def satProjA [DecidableEq C] (E : Finset (C × V)) (polarity : E → ℝ) (x : SatSearchSpace E) :
    SatSearchSpace E := by
  classical
  exact WithLp.toLp 2 fun e : E ↦
    if clauseRoundSatisfied E polarity x e.1.1 then signRound (x e)
    else if e = clauseMinAbsEdge E x e.1.1 ⟨e, self_mem_clauseEdges e⟩ then -(signRound (x e))
    else signRound (x e)

/-- Definitional unfolding of `satProjA`. -/
theorem satProjA_def [DecidableEq C] (E : Finset (C × V)) (polarity : E → ℝ)
    (x : SatSearchSpace E) :
    satProjA E polarity x = (by
      classical
      exact WithLp.toLp 2 fun e : E ↦
        if clauseRoundSatisfied E polarity x e.1.1 then signRound (x e)
        else if e = clauseMinAbsEdge E x e.1.1 ⟨e, self_mem_clauseEdges e⟩ then -(signRound (x e))
        else signRound (x e)) := by rfl

/-- On any clause $c$ where `clauseRoundSatisfied E polarity x c` holds, `satProjA` agrees with
coordinatewise `signRound`. -/
theorem satProjA_apply_of_clauseRoundSatisfied [DecidableEq C] {E : Finset (C × V)}
    {polarity : E → ℝ} {x : SatSearchSpace E} {c : C}
    (hsat : clauseRoundSatisfied E polarity x c) {e : E} (he : e ∈ clauseEdges E c) :
    satProjA E polarity x e = signRound (x e) := by
  have hc : e.1.1 = c := mem_clauseEdges_iff.mp he
  have hsat' : clauseRoundSatisfied E polarity x e.1.1 := hc ▸ hsat
  rw [satProjA_def]
  dsimp only [WithLp.ofLp_toLp]
  simp only [hsat', ↓reduceIte]

/-- On any clause $c$ where `clauseRoundSatisfied E polarity x c` fails, `satProjA` flips only
`clauseMinAbsEdge E x c hc` and rounds all other edges of $E_c$. -/
theorem satProjA_apply_of_not_clauseRoundSatisfied [DecidableEq C] {E : Finset (C × V)}
    {polarity : E → ℝ} {x : SatSearchSpace E} {c : C} (hc : (clauseEdges E c).Nonempty)
    (hnot : ¬ clauseRoundSatisfied E polarity x c) {e : E} (he : e ∈ clauseEdges E c) :
    satProjA E polarity x e = (by
      classical
      exact if e = clauseMinAbsEdge E x c hc then -(signRound (x e)) else signRound (x e)) := by
  rcases e with ⟨⟨c', v⟩, hmem⟩
  have hcc : c' = c := mem_clauseEdges_iff.mp he
  subst hcc
  have hproof : (⟨⟨(c', v), hmem⟩, self_mem_clauseEdges ⟨(c', v), hmem⟩⟩ :
      (clauseEdges E c').Nonempty) = hc := Subsingleton.elim _ _
  rw [satProjA_def]
  dsimp only [WithLp.ofLp_toLp]
  rw [hproof]
  simp only [hnot, ↓reduceIte]

/-- Every coordinate of `satProjA E polarity x` lies in $\{1, -1\}$. -/
theorem satProjA_eq_one_or_neg_one [DecidableEq C] (E : Finset (C × V)) (polarity : E → ℝ)
    (x : SatSearchSpace E) (e : E) :
    satProjA E polarity x e = 1 ∨ satProjA E polarity x e = -1 := by
  classical
  by_cases hsat : clauseRoundSatisfied E polarity x e.1.1
  · rw [satProjA_apply_of_clauseRoundSatisfied hsat (self_mem_clauseEdges e)]
    exact signRound_eq_one_or_neg_one (x e)
  · rw [satProjA_apply_of_not_clauseRoundSatisfied ⟨e, self_mem_clauseEdges e⟩ hsat
      (self_mem_clauseEdges e)]
    split_ifs
    · rcases signRound_eq_one_or_neg_one (x e) with h | h <;> rw [h] <;> norm_num
    · exact signRound_eq_one_or_neg_one (x e)

/-- Exact single-clause squared distance of `satProjA` when `clauseRoundSatisfied` holds. -/
theorem sum_clauseEdges_sub_satProjA_sq_of_clauseRoundSatisfied [DecidableEq C]
    {E : Finset (C × V)} {polarity : E → ℝ} {x : SatSearchSpace E} {c : C}
    (hsat : clauseRoundSatisfied E polarity x c) :
    ∑ e ∈ clauseEdges E c, (x e - satProjA E polarity x e) ^ 2 =
      ∑ e ∈ clauseEdges E c, (x e - signRound (x e)) ^ 2 :=
  Finset.sum_congr rfl fun e he ↦ by rw [satProjA_apply_of_clauseRoundSatisfied hsat he]

/-- Exact single-clause squared distance of `satProjA` when `clauseRoundSatisfied` fails:
$\sum_{e \in E_c} (x_e - P_A(x)_e)^2 =
  \sum_{e \in E_c} (x_e - \mathrm{signRound}(x_e))^2 + 4 |x_{e^*}|$. -/
theorem sum_clauseEdges_sub_satProjA_sq_of_not_clauseRoundSatisfied [DecidableEq C]
    {E : Finset (C × V)} {polarity : E → ℝ} {x : SatSearchSpace E} {c : C}
    (hc : (clauseEdges E c).Nonempty) (hnot : ¬ clauseRoundSatisfied E polarity x c) :
    ∑ e ∈ clauseEdges E c, (x e - satProjA E polarity x e) ^ 2 =
      (∑ e ∈ clauseEdges E c, (x e - signRound (x e)) ^ 2) +
        4 * |x (clauseMinAbsEdge E x c hc)| := by
  classical
  let eStar := clauseMinAbsEdge E x c hc
  have heStar : eStar ∈ clauseEdges E c := clauseMinAbsEdge_mem E x c hc
  have hterm : ∀ e ∈ clauseEdges E c,
      (x e - satProjA E polarity x e) ^ 2 =
        (x e - signRound (x e)) ^ 2 + if e = eStar then 4 * |x eStar| else 0 := by
    intro e he
    rw [satProjA_apply_of_not_clauseRoundSatisfied hc hnot he]
    split_ifs with heq
    · subst heq
      exact sub_neg_signRound_sq (x eStar)
    · ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' _ eStar]
  simp [heStar, eStar]

/-- Single-clause optimality of `satProjA`: for every clause $c$ and every $\pm 1$ vector $a$
satisfying clause $c$, `satProjA` achieves at most the squared distance of $a$ on $E_c$. -/
theorem sum_clauseEdges_sub_satProjA_sq_le [DecidableEq C] {E : Finset (C × V)}
    {polarity : E → ℝ} (hp : IsSignPolarity polarity) (x : SatSearchSpace E) {c : C}
    {a : SatSearchSpace E} (ha_sign : ∀ e ∈ clauseEdges E c, a e = 1 ∨ a e = -1)
    (ha_sat : ∃ e ∈ clauseEdges E c, polarity e * a e = 1) :
    ∑ e ∈ clauseEdges E c, (x e - satProjA E polarity x e) ^ 2 ≤
      ∑ e ∈ clauseEdges E c, (x e - a e) ^ 2 := by
  classical
  obtain ⟨e₁, he₁, hsat₁⟩ := ha_sat
  have hc : (clauseEdges E c).Nonempty := ⟨e₁, he₁⟩
  by_cases hsat : clauseRoundSatisfied E polarity x c
  · rw [sum_clauseEdges_sub_satProjA_sq_of_clauseRoundSatisfied hsat]
    exact Finset.sum_le_sum fun e he ↦ sub_signRound_sq_le (ha_sign e he)
  · rw [sum_clauseEdges_sub_satProjA_sq_of_not_clauseRoundSatisfied hc hsat]
    have ha_e₁ : a e₁ = -signRound (x e₁) := by
      calc a e₁
          = (polarity e₁ * polarity e₁) * a e₁ := by rw [hp.mul_self_eq_one e₁, one_mul]
        _ = polarity e₁ * (polarity e₁ * a e₁) := by ring
        _ = polarity e₁ := by rw [hsat₁, mul_one]
        _ = -signRound (x e₁) := polarity_eq_neg_signRound_of_not_clauseRoundSatisfied hp hsat he₁
    have hsplit_round := (Finset.add_sum_erase (clauseEdges E c)
      (fun e ↦ (x e - signRound (x e)) ^ 2) he₁).symm
    have hsplit_a := (Finset.add_sum_erase (clauseEdges E c)
      (fun e ↦ (x e - a e) ^ 2) he₁).symm
    have herase_le : ∑ e ∈ (clauseEdges E c).erase e₁, (x e - signRound (x e)) ^ 2 ≤
        ∑ e ∈ (clauseEdges E c).erase e₁, (x e - a e) ^ 2 :=
      Finset.sum_le_sum fun e he ↦ sub_signRound_sq_le (ha_sign e (Finset.mem_of_mem_erase he))
    have he₁_eq : (x e₁ - a e₁) ^ 2 = (x e₁ - signRound (x e₁)) ^ 2 + 4 * |x e₁| := by
      rw [ha_e₁, sub_neg_signRound_sq]
    have hmin : |x (clauseMinAbsEdge E x c hc)| ≤ |x e₁| := abs_clauseMinAbsEdge_le E x c hc he₁
    linarith

/-- Under `IsSignPolarity` and nonemptiness of every clause in $E$, `satProjA E polarity x`
belongs to `satSetA E polarity`. -/
theorem satProjA_mem_satSetA [DecidableEq C] {E : Finset (C × V)} {polarity : E → ℝ}
    (hp : IsSignPolarity polarity) (hE : ∀ c : C, ∃ v : V, (c, v) ∈ E) (x : SatSearchSpace E) :
    satProjA E polarity x ∈ satSetA E polarity := by
  refine ⟨satProjA_eq_one_or_neg_one E polarity x, fun c ↦ ?_⟩
  obtain ⟨v₀, hv₀⟩ := hE c
  have hc : (clauseEdges E c).Nonempty := ⟨⟨(c, v₀), hv₀⟩, mem_clauseEdges_iff.mpr rfl⟩
  by_cases hsat : clauseRoundSatisfied E polarity x c
  · have ⟨⟨⟨c', v⟩, h⟩, he, hprod⟩ := hsat
    have hcc : c' = c := mem_clauseEdges_iff.mp he
    subst hcc
    refine ⟨v, h, ?_⟩
    rw [satProjA_apply_of_clauseRoundSatisfied hsat he]
    exact hprod
  · let eStar := clauseMinAbsEdge E x c hc
    have heStar : eStar ∈ clauseEdges E c := clauseMinAbsEdge_mem E x c hc
    have hneg := polarity_mul_signRound_eq_neg_one_of_not_clauseRoundSatisfied hp hsat heStar
    have hval : satProjA E polarity x eStar = -signRound (x eStar) := by
      rw [satProjA_apply_of_not_clauseRoundSatisfied hc hsat heStar]
      simp [eStar]
    rcases eStar with ⟨⟨c', v⟩, h⟩
    have hcc : c' = c := mem_clauseEdges_iff.mp heStar
    subst hcc
    refine ⟨v, h, ?_⟩
    rw [hval, mul_neg, hneg, neg_neg]

/-- Under `IsSignPolarity`, `satProjA` minimizes squared Euclidean distance to
`satSetA E polarity`. -/
theorem norm_sub_satProjA_sq_le [DecidableEq C] {E : Finset (C × V)}
    {polarity : E → ℝ} (hp : IsSignPolarity polarity) (x : SatSearchSpace E)
    {a : SatSearchSpace E} (ha : a ∈ satSetA E polarity) :
    ‖x - satProjA E polarity x‖ ^ 2 ≤ ‖x - a‖ ^ 2 := by
  classical
  rw [norm_sub_sq_eq_sum_image_clauseEdges, norm_sub_sq_eq_sum_image_clauseEdges]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  obtain ⟨v, h, hprod⟩ := ha.2 c
  exact sum_clauseEdges_sub_satProjA_sq_le hp x (fun e _ ↦ ha.1 e)
    ⟨⟨(c, v), h⟩, mem_clauseEdges_iff.mpr rfl, hprod⟩

/-- The closed-form clausewise operator `satProjA E polarity` is an exact metric projection
selector onto `satSetA E polarity` whenever `IsSignPolarity polarity` and every clause has at least
one incident variable. -/
theorem isMetricProj_satProjA [DecidableEq C] {E : Finset (C × V)}
    {polarity : E → ℝ} (hp : IsSignPolarity polarity) (hE : ∀ c : C, ∃ v : V, (c, v) ∈ E) :
    VariationalAnalysis.IsMetricProj (satSetA E polarity) (satProjA E polarity) := by
  rw [VariationalAnalysis.isMetricProj_iff]
  intro x
  rw [VariationalAnalysis.mem_nearestPts_iff]
  refine ⟨satProjA_mem_satSetA hp hE x, fun a ha ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, ← abs_of_nonneg (norm_nonneg (x - satProjA E polarity x)),
    ← abs_of_nonneg (norm_nonneg (x - a)), ← sq_le_sq]
  exact norm_sub_satProjA_sq_le hp x ha

/-- Predicate asserting that every clause $c \in C$ has exactly $k$ incident edges in $E$
(uniform $k$-SAT incidence structure). -/
def IsUniformKSat [DecidableEq C] (k : ℕ) (E : Finset (C × V)) : Prop :=
  ∀ c : C, (clauseEdges E c).card = k

/-- Definitional unfolding of `IsUniformKSat`. -/
theorem isUniformKSat_def [DecidableEq C] (k : ℕ) (E : Finset (C × V)) :
    IsUniformKSat k E = (∀ c : C, (clauseEdges E c).card = k) := by rfl

@[simp, grind =]
theorem isUniformKSat_iff [DecidableEq C] {k : ℕ} {E : Finset (C × V)} :
    IsUniformKSat k E ↔ ∀ c : C, (clauseEdges E c).card = k := by rfl

/-- Total edge count $|E| = |C| \cdot k$ of a uniform $k$-SAT bipartite graph. -/
theorem card_edges_of_isUniformKSat [Fintype C] [DecidableEq C] {k : ℕ} {E : Finset (C × V)}
    (hk : IsUniformKSat k E) : E.card = Fintype.card C * k := by
  have h1 : E.card = ∑ _e : E, (1 : ℕ) := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_coe]
  rw [h1, ← Finset.sum_fiberwise (Finset.univ : Finset E) (fun e : E ↦ e.1.1)]
  have hclause : ∀ c : C,
      (∑ _e ∈ Finset.univ.filter (fun e : E ↦ e.1.1 = c), (1 : ℕ)) = k := fun c ↦ by
    rw [Finset.sum_const, smul_eq_mul, mul_one, ← Finset.attach_eq_univ, ← clauseEdges_def, hk c]
  calc ∑ c : C, ∑ _e ∈ Finset.univ.filter (fun e : E ↦ e.1.1 = c), (1 : ℕ)
      = ∑ _c : C, k := Finset.sum_congr rfl fun c _ ↦ hclause c
    _ = Fintype.card C * k := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Exact cardinality `(satSetA E polarity).ncard = (2 ^ k - 1) ^ |C|` for any uniform $k$-SAT
instance with `IsSignPolarity polarity`. -/
theorem ncard_satSetA_of_isUniformKSat [Fintype C] [DecidableEq C] {k : ℕ}
    {E : Finset (C × V)} {polarity : E → ℝ} (hp : IsSignPolarity polarity)
    (hk : IsUniformKSat k E) :
    (satSetA E polarity).ncard = (2 ^ k - 1) ^ Fintype.card C := by
  classical
  let ClauseGood : C → Type _ := fun c ↦
    {f : clauseEdges E c → Bool // ∃ e : clauseEdges E c, polarity e.1 * boolSign (f e) = 1}
  have hcard_clause : ∀ c : C, Fintype.card (ClauseGood c) = 2 ^ k - 1 := by
    intro c
    let fBad : clauseEdges E c → Bool := fun e ↦ !(decide (polarity e.1 = 1))
    have hiff : ∀ f : clauseEdges E c → Bool,
        (∃ e : clauseEdges E c, polarity e.1 * boolSign (f e) = 1) ↔ f ≠ fBad := by
      intro f
      rw [ne_eq, funext_iff, not_forall]
      refine exists_congr fun e ↦ ?_
      rw [hp.mul_boolSign_eq_one_iff]
      rcases hp e.1 with h1 | h1 <;> cases hfe : f e <;> norm_num [fBad, h1, hfe]
    have hequiv : ClauseGood c ≃ {f : clauseEdges E c → Bool // f ≠ fBad} :=
      Equiv.subtypeEquivRight hiff
    have hcard_eq : Fintype.card {f : clauseEdges E c → Bool // f = fBad} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨fBad, rfl⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
    rw [Fintype.card_congr hequiv, Fintype.card_subtype_compl, hcard_eq,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hk c]
  let phi : (∀ c : C, ClauseGood c) → SatSearchSpace E := fun g ↦
    WithLp.toLp 2 (fun e : E ↦ boolSign ((g e.1.1).1 ⟨e, self_mem_clauseEdges e⟩))
  have hphi_inj : Function.Injective phi := by
    intro g₁ g₂ h
    ext c ⟨e, he⟩
    have hc : e.1.1 = c := mem_clauseEdges_iff.mp he
    subst hc
    exact boolSign_injective (congrArg (fun z : SatSearchSpace E ↦ z e) h)
  have hrange : Set.range phi = satSetA E polarity := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨fun e ↦ boolSign_eq_one_or_neg_one _, fun c ↦ ?_⟩
      obtain ⟨⟨⟨⟨c', v⟩, h⟩, he⟩, hprod⟩ := (g c).2
      have hcc : c' = c := mem_clauseEdges_iff.mp he
      subst hcc
      exact ⟨v, h, hprod⟩
    · intro hx
      refine ⟨fun c ↦ ⟨fun e ↦ decide (x e.1 = 1), ?_⟩, ?_⟩
      · obtain ⟨v, h, hprod⟩ := hx.2 c
        refine ⟨⟨⟨(c, v), h⟩, mem_clauseEdges_iff.mpr rfl⟩, ?_⟩
        rwa [boolSign_decide_eq_one (hx.1 ⟨(c, v), h⟩)]
      · ext e
        exact boolSign_decide_eq_one (hx.1 e)
  rw [← hrange, Set.ncard_range_of_injective hphi_inj, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp [hcard_clause]

/-- Exact $3$-SAT cardinality `(satSetA E polarity).ncard = 7 ^ |C|` when every clause has width
$3$ and `IsSignPolarity polarity`. -/
theorem ncard_satSetA_three_sat [Fintype C] [DecidableEq C] {E : Finset (C × V)}
    {polarity : E → ℝ} (hp : IsSignPolarity polarity) (h3 : IsUniformKSat 3 E) :
    (satSetA E polarity).ncard = 7 ^ Fintype.card C := by
  rw [ncard_satSetA_of_isUniformKSat hp h3]
  norm_num

end SatSetA

end Papers.arxiv_2106_05206
