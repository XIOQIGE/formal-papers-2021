module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beata Zjawin, Elie Wolfe, Robert W.
   Spekkens, "Restricted Hidden Cardinality Constraints in Causal Models", arXiv:2109.05656,
   https://arxiv.org/abs/2109.05656. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GraphicalModel.BayesianNetwork
public import Papers.arxiv_2109_05656.SpinExpectation

/-!
# Partially Observed Binary Confounded Causal Structures and Marginals

This module formalizes the 4-variable binary confounded causal structures (`ConfoundedFourVar`,
`fig2cDigraph`, `fig2dDigraph`), their acyclicity and $d$-separation properties, marginal and
conditional probabilities (`probZ`, `probZU`, `probXYZ`, `condProbXYGivenZ`), conditional
expectations (`condExpecXYGivenZ`, `condExpecXGivenZ`, `condExpecYGivenZ`, `condExpecXGivenZU`,
`condExpecYGivenZU`), and CPT decomposition for `fig2cDigraph` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_05656.ConfoundedFourVar`, `Papers.arxiv_2109_05656.fig2cDigraph`,
  `Papers.arxiv_2109_05656.fig2dDigraph`, `Papers.arxiv_2109_05656.isAcyclic_fig2cDigraph`,
  `Papers.arxiv_2109_05656.isAcyclic_fig2dDigraph`,
  `Papers.arxiv_2109_05656.dSeparated_fig2cDigraph`,
  `Papers.arxiv_2109_05656.not_dSeparated_fig2dDigraph`:
  4-variable causal DAGs with observed confounder $Z$, hidden binary confounder $U$, and observed
  pair $(X, Y)$, without and with the direct edge $X \to Y$.
- `Papers.arxiv_2109_05656.probZ`, `Papers.arxiv_2109_05656.probZU`,
  `Papers.arxiv_2109_05656.probXYZ`, `Papers.arxiv_2109_05656.condProbXYGivenZ`,
  `Papers.arxiv_2109_05656.condExpecXYGivenZ`, `Papers.arxiv_2109_05656.condExpecXGivenZ`,
  `Papers.arxiv_2109_05656.condExpecYGivenZ`, `Papers.arxiv_2109_05656.condExpecXGivenZU`,
  `Papers.arxiv_2109_05656.condExpecYGivenZU`,
  `Papers.arxiv_2109_05656.exists_cpt_decomposition_of_hasBayesianFactorization_fig2c`:
  marginal probabilities, conditional expectations, and CPT decomposition for `fig2cDigraph`.

## Source correspondence

- `example_long.tex`, Section 5 (lines 296–344) and
  `identifyingCI_long.tex` (Fig. 2(c) and Fig. 2(d)):
  `ConfoundedFourVar`, `fig2cDigraph`, `fig2dDigraph`, `isAcyclic_fig2cDigraph`,
  `isAcyclic_fig2dDigraph`, `dSeparated_fig2cDigraph`, `not_dSeparated_fig2dDigraph`,
  `probZ`, `probZU`, `probXYZ`, `condProbXYGivenZ`, `condExpecXYGivenZ`, `condExpecXGivenZ`,
  `condExpecYGivenZ`, `condExpecXGivenZU`, `condExpecYGivenZU`,
  `exists_cpt_decomposition_of_hasBayesianFactorization_fig2c`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2109_05656

/-! ### 1. Causal Structures with Observed and Unobserved Common Causes -/

section CausalStructures

/-- Four-variable causal vertex set `{X, Y, U, Z}` with observed pair `(X, Y)`, unobserved
confounder `U`, and observed confounder `Z`. -/
inductive ConfoundedFourVar : Type
  /-- Observed variable $X$. -/
  | X
  /-- Observed variable $Y$. -/
  | Y
  /-- Unobserved common cause $U$. -/
  | U
  /-- Observed common cause $Z$. -/
  | Z
  deriving DecidableEq

/-- Topological equivalence `Fin 4 ≃ ConfoundedFourVar` ordered `Z, U, X, Y`. -/
def confoundedFourVarEquivFinFour : Fin 4 ≃ ConfoundedFourVar where
  toFun
    | 0 => .Z
    | 1 => .U
    | 2 => .X
    | 3 => .Y
  invFun
    | .Z => 0
    | .U => 1
    | .X => 2
    | .Y => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv v := by cases v <;> rfl

/-- Forward evaluation of `confoundedFourVarEquivFinFour` at `0`. -/
@[simp] lemma confoundedFourVarEquivFinFour_zero : confoundedFourVarEquivFinFour 0 = .Z := rfl

/-- Forward evaluation of `confoundedFourVarEquivFinFour` at `1`. -/
@[simp] lemma confoundedFourVarEquivFinFour_one : confoundedFourVarEquivFinFour 1 = .U := rfl

/-- Forward evaluation of `confoundedFourVarEquivFinFour` at `2`. -/
@[simp] lemma confoundedFourVarEquivFinFour_two : confoundedFourVarEquivFinFour 2 = .X := rfl

/-- Forward evaluation of `confoundedFourVarEquivFinFour` at `3`. -/
@[simp] lemma confoundedFourVarEquivFinFour_three : confoundedFourVarEquivFinFour 3 = .Y := rfl

/-- Inverse evaluation of `confoundedFourVarEquivFinFour` at `.Z`. -/
@[simp] lemma confoundedFourVarEquivFinFour_symm_Z :
    confoundedFourVarEquivFinFour.symm .Z = 0 := rfl

/-- Inverse evaluation of `confoundedFourVarEquivFinFour` at `.U`. -/
@[simp] lemma confoundedFourVarEquivFinFour_symm_U :
    confoundedFourVarEquivFinFour.symm .U = 1 := rfl

/-- Inverse evaluation of `confoundedFourVarEquivFinFour` at `.X`. -/
@[simp] lemma confoundedFourVarEquivFinFour_symm_X :
    confoundedFourVarEquivFinFour.symm .X = 2 := rfl

/-- Inverse evaluation of `confoundedFourVarEquivFinFour` at `.Y`. -/
@[simp] lemma confoundedFourVarEquivFinFour_symm_Y :
    confoundedFourVarEquivFinFour.symm .Y = 3 := rfl

/-- Finite type instance on `ConfoundedFourVar`. -/
instance : Fintype ConfoundedFourVar :=
  Fintype.ofEquiv (Fin 4) confoundedFourVarEquivFinFour

/-- Nonemptiness of `ConfoundedFourVar`. -/
instance : Nonempty ConfoundedFourVar := ⟨.X⟩

/-- `ConfoundedFourVar` has cardinality `4`. -/
@[simp]
lemma card_confoundedFourVar : Fintype.card ConfoundedFourVar = 4 := by
  rw [Fintype.card_congr confoundedFourVarEquivFinFour.symm, Fintype.card_fin]

/-- Helper constructing a configuration `ConfoundedFourVar → SpinVal` from explicit values
`(x, y, u, z)`. -/
def mkConfig (x y u z : SpinVal) : ConfoundedFourVar → SpinVal
  | .X => x
  | .Y => y
  | .U => u
  | .Z => z

/-- Evaluation of `mkConfig x y u z` at `.X`. -/
@[simp] lemma mkConfig_X (x y u z : SpinVal) : mkConfig x y u z .X = x := rfl

/-- Evaluation of `mkConfig x y u z` at `.Y`. -/
@[simp] lemma mkConfig_Y (x y u z : SpinVal) : mkConfig x y u z .Y = y := rfl

/-- Evaluation of `mkConfig x y u z` at `.U`. -/
@[simp] lemma mkConfig_U (x y u z : SpinVal) : mkConfig x y u z .U = u := rfl

/-- Evaluation of `mkConfig x y u z` at `.Z`. -/
@[simp] lemma mkConfig_Z (x y u z : SpinVal) : mkConfig x y u z .Z = z := rfl

/-- Any configuration `ω : ConfoundedFourVar → SpinVal` equals `mkConfig (ω .X) (ω .Y) (ω .U)
(ω .Z)`. -/
@[simp]
lemma mkConfig_eta (ω : ConfoundedFourVar → SpinVal) :
    mkConfig (ω .X) (ω .Y) (ω .U) (ω .Z) = ω := by
  funext v; cases v <;> rfl

/-- Equivalence between 4-tuples `(x, y, u, z) : SpinVal × SpinVal × SpinVal × SpinVal` and
configurations `ConfoundedFourVar → SpinVal`. -/
def configEquivFourTuple :
    (SpinVal × SpinVal × SpinVal × SpinVal) ≃ (ConfoundedFourVar → SpinVal) where
  toFun t := mkConfig t.1 t.2.1 t.2.2.1 t.2.2.2
  invFun ω := (ω .X, ω .Y, ω .U, ω .Z)
  left_inv _ := rfl
  right_inv := mkConfig_eta

/-- Forward application of `configEquivFourTuple`. -/
@[simp]
lemma configEquivFourTuple_apply (t : SpinVal × SpinVal × SpinVal × SpinVal) :
    configEquivFourTuple t = mkConfig t.1 t.2.1 t.2.2.1 t.2.2.2 := rfl

/-- Inverse application of `configEquivFourTuple`. -/
@[simp]
lemma configEquivFourTuple_symm_apply (ω : ConfoundedFourVar → SpinVal) :
    configEquivFourTuple.symm ω = (ω .X, ω .Y, ω .U, ω .Z) := rfl

/-- Summation over `ConfoundedFourVar → SpinVal` expands as nested sums over `(x, y, u, z)`. -/
lemma sum_confoundedFourVar_config {M : Type*} [AddCommMonoid M]
    (f : (ConfoundedFourVar → SpinVal) → M) :
    (∑ ω : ConfoundedFourVar → SpinVal, f ω) =
      ∑ x : SpinVal, ∑ y : SpinVal, ∑ u : SpinVal, ∑ z : SpinVal,
        f (mkConfig x y u z) := by
  rw [← configEquivFourTuple.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rfl

/-- Partially observed common-cause DAG without direct causal influence between `X` and `Y`:
edges `U → X`, `U → Y`, `Z → X`, `Z → Y`. -/
def fig2cDigraph : Digraph ConfoundedFourVar where
  Adj a b := (a = .U ∨ a = .Z) ∧ (b = .X ∨ b = .Y)

/-- Definitional equality unfolding `fig2cDigraph`. -/
lemma fig2cDigraph_def :
    fig2cDigraph = ⟨fun a b ↦ (a = .U ∨ a = .Z) ∧ (b = .X ∨ b = .Y)⟩ := rfl

/-- Adjacency characterization of `fig2cDigraph`. -/
@[simp, grind =]
theorem fig2cDigraph_adj {a b : ConfoundedFourVar} :
    fig2cDigraph.Adj a b ↔ (a = .U ∨ a = .Z) ∧ (b = .X ∨ b = .Y) := .rfl

/-- Partially observed common-cause DAG with direct causal influence `X → Y`:
edges `U → X`, `U → Y`, `Z → X`, `Z → Y`, `X → Y`. -/
def fig2dDigraph : Digraph ConfoundedFourVar where
  Adj a b := ((a = .U ∨ a = .Z) ∧ (b = .X ∨ b = .Y)) ∨ (a = .X ∧ b = .Y)

/-- Definitional equality unfolding `fig2dDigraph`. -/
lemma fig2dDigraph_def :
    fig2dDigraph =
      ⟨fun a b ↦ ((a = .U ∨ a = .Z) ∧ (b = .X ∨ b = .Y)) ∨ (a = .X ∧ b = .Y)⟩ := rfl

/-- Adjacency characterization of `fig2dDigraph`. -/
@[simp, grind =]
theorem fig2dDigraph_adj {a b : ConfoundedFourVar} :
    fig2dDigraph.Adj a b ↔ ((a = .U ∨ a = .Z) ∧ (b = .X ∨ b = .Y)) ∨ (a = .X ∧ b = .Y) := .rfl

/-- `fig2cDigraph` is a spanning subdigraph of `fig2dDigraph`. -/
theorem fig2cDigraph_le_fig2dDigraph : fig2cDigraph ≤ fig2dDigraph :=
  fun _ _ h ↦ .inl h

/-- `fig2dDigraph` is acyclic. -/
theorem isAcyclic_fig2dDigraph : fig2dDigraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_equiv_fin]
  refine ⟨confoundedFourVarEquivFinFour.symm, fun u v huv ↦ ?_⟩
  cases u <;> cases v <;> simp at huv <;> decide

/-- `fig2cDigraph` is acyclic. -/
theorem isAcyclic_fig2cDigraph : fig2cDigraph.IsAcyclic :=
  isAcyclic_fig2dDigraph.anti fig2cDigraph_le_fig2dDigraph

private lemma toSimpleGraphInclusive_adj_iff {D : Digraph ConfoundedFourVar}
    {u v : ConfoundedFourVar} :
    D.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) := by
  simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]

/-- In `fig2cDigraph`, `{.X}` and `{.Y}` are d-separated by `{.Z, .U}`. -/
theorem dSeparated_fig2cDigraph :
    fig2cDigraph.DSeparated ({.X} : Set ConfoundedFourVar) {.Y} {.Z, .U} := by
  rw [Digraph.dSeparated_iff]
  rintro a rfl b rfl p hp
  cases p with
  | @cons _ w _ hadj q =>
    have hskel := (toSimpleGraphInclusive_adj_iff.mp hadj).2
    have hw_zu : w = .U ∨ w = .Z := by
      rcases hskel with hfw | hbw
      · simp at hfw
      · exact (fig2cDigraph_adj.mp hbw).1
    have hw_ne_Y : w ≠ .Y := by rintro rfl; simp at hw_zu
    have hq_pos : 0 < q.length := by
      cases q with
      | nil => exact (hw_ne_Y rfl).elim
      | cons _ _ => simp
    have hlen : 0 + 1 < (SimpleGraph.Walk.cons hadj q).length := by
      simpa using hq_pos
    have hnon : ¬ (fig2cDigraph.Adj ((SimpleGraph.Walk.cons hadj q).getVert 0)
        ((SimpleGraph.Walk.cons hadj q).getVert 1) ∧
        fig2cDigraph.Adj ((SimpleGraph.Walk.cons hadj q).getVert 2)
          ((SimpleGraph.Walk.cons hadj q).getVert 1)) := by
      rintro ⟨h01, -⟩
      simp at h01
    have hnotmem := (hp.1.2.2 0 hlen).2 hnon
    have hw_mem : w ∈ ({.Z, .U} : Set ConfoundedFourVar) := by
      rcases hw_zu with rfl | rfl <;> simp
    exact hnotmem (by simpa using hw_mem)

/-- In `fig2cDigraph`, `{.Z}` and `{.U}` are marginally d-separated given `∅`. -/
theorem dSeparated_fig2cDigraph_Z_U :
    fig2cDigraph.DSeparated ({.Z} : Set ConfoundedFourVar) {.U} ∅ := by
  rw [Digraph.dSeparated_iff]
  rintro a rfl b rfl p hp
  cases p with
  | @cons _ w _ hadj q =>
    have h01 : fig2cDigraph.Adj .Z w := by
      rcases (toSimpleGraphInclusive_adj_iff.mp hadj).2 with h | h
      · exact h
      · simp at h
    have hw_xy : w = .X ∨ w = .Y := (fig2cDigraph_adj.mp h01).2
    cases q with
    | nil => rcases hw_xy with h | h <;> cases h
    | @cons _ v _ hadj' q' =>
      have hv_adj : fig2cDigraph.Adj v w := by
        rcases (toSimpleGraphInclusive_adj_iff.mp hadj').2 with h | h
        · exfalso; rcases hw_xy with rfl | rfl <;> simp at h
        · exact h
      have hcol := (hp.1.2.2 0 (by simp)).1 (by simpa using And.intro h01 hv_adj)
      simp at hcol

/-- In `fig2dDigraph`, the direct edge `.X → .Y` prevents `{.Z, .U}` from d-separating
`{.X}` and `{.Y}`. -/
theorem not_dSeparated_fig2dDigraph :
    ¬ fig2dDigraph.DSeparated ({.X} : Set ConfoundedFourVar) {.Y} {.Z, .U} := by
  intro hsep
  have hadj : fig2dDigraph.toSimpleGraphInclusive.Adj .X .Y :=
    toSimpleGraphInclusive_adj_iff.mpr
      ⟨by decide, .inl (fig2dDigraph_adj.mpr (.inr ⟨rfl, rfl⟩))⟩
  let trail : fig2dDigraph.toSimpleGraphInclusive.Walk .X .Y := .cons hadj .nil
  refine hsep rfl rfl trail ⟨⟨by simp, by simp, fun k hk ↦ ?_⟩, ?_⟩
  · simp [trail] at hk
  · rw [SimpleGraph.Walk.isPath_def]
    change ([ConfoundedFourVar.X, ConfoundedFourVar.Y] : List ConfoundedFourVar).Nodup
    decide

end CausalStructures

/-! ### 2. Marginals, Conditional Expectations, and CPT Decomposition -/

section MarginalsAndConditionalExpectations

/-- Marginal probability $P(Z = z)$ for a function `p : (ConfoundedFourVar → SpinVal) → ℝ`. -/
def probZ (p : (ConfoundedFourVar → SpinVal) → ℝ) (z : SpinVal) : ℝ :=
  ∑ x : SpinVal, ∑ y : SpinVal, ∑ u : SpinVal, p (mkConfig x y u z)

/-- Definitional equality unfolding `probZ`. -/
lemma probZ_def (p : (ConfoundedFourVar → SpinVal) → ℝ) (z : SpinVal) :
    probZ p z = ∑ x : SpinVal, ∑ y : SpinVal, ∑ u : SpinVal, p (mkConfig x y u z) := rfl

/-- Marginal probability $P(U = u)$ for a function `p : (ConfoundedFourVar → SpinVal) → ℝ`. -/
def probU (p : (ConfoundedFourVar → SpinVal) → ℝ) (u : SpinVal) : ℝ :=
  ∑ x : SpinVal, ∑ y : SpinVal, ∑ z : SpinVal, p (mkConfig x y u z)

/-- Definitional equality unfolding `probU`. -/
lemma probU_def (p : (ConfoundedFourVar → SpinVal) → ℝ) (u : SpinVal) :
    probU p u = ∑ x : SpinVal, ∑ y : SpinVal, ∑ z : SpinVal, p (mkConfig x y u z) := rfl

/-- Joint marginal probability $P(Z = z, U = u)$. -/
def probZU (p : (ConfoundedFourVar → SpinVal) → ℝ) (z u : SpinVal) : ℝ :=
  ∑ x : SpinVal, ∑ y : SpinVal, p (mkConfig x y u z)

/-- Definitional equality unfolding `probZU`. -/
lemma probZU_def (p : (ConfoundedFourVar → SpinVal) → ℝ) (z u : SpinVal) :
    probZU p z u = ∑ x : SpinVal, ∑ y : SpinVal, p (mkConfig x y u z) := rfl

/-- Observed $(X, Y, Z)$-marginal probability $P(X = x, Y = y, Z = z)$ summing out `U`. -/
def probXYZ (p : (ConfoundedFourVar → SpinVal) → ℝ) (x y z : SpinVal) : ℝ :=
  ∑ u : SpinVal, p (mkConfig x y u z)

/-- Definitional equality unfolding `probXYZ`. -/
lemma probXYZ_def (p : (ConfoundedFourVar → SpinVal) → ℝ) (x y z : SpinVal) :
    probXYZ p x y z = ∑ u : SpinVal, p (mkConfig x y u z) := rfl

/-- Conditional joint distribution $P(X = x, Y = y \mid Z = z)$ for fixed $z$. -/
noncomputable def condProbXYGivenZ (p : (ConfoundedFourVar → SpinVal) → ℝ)
    (z x y : SpinVal) : ℝ :=
  probXYZ p x y z / probZ p z

/-- Definitional equality unfolding `condProbXYGivenZ`. -/
lemma condProbXYGivenZ_def (p : (ConfoundedFourVar → SpinVal) → ℝ) (z x y : SpinVal) :
    condProbXYGivenZ p z x y = probXYZ p x y z / probZ p z := rfl

/-- Connection between `probZ` and `ProbabilityTheory.cylinderMarginal` on `{.Z}`. -/
lemma probZ_eq_cylinderMarginal (p : (ConfoundedFourVar → SpinVal) → ℝ) (z : SpinVal) :
    probZ p z =
      ProbabilityTheory.cylinderMarginal p ({.Z} : Set ConfoundedFourVar)
        (mkConfig posSpin posSpin posSpin z) := by
  classical
  rw [ProbabilityTheory.cylinderMarginal_eq_sum, sum_confoundedFourVar_config, probZ_def]
  simp_rw [sum_spinVal]
  rcases z.cases with rfl | rfl <;>
    simp [posSpin_ne_negSpin, posSpin_ne_negSpin.symm]

/-- Connection between `probZU` and `ProbabilityTheory.cylinderMarginal` on `{.Z, .U}`. -/
lemma probZU_eq_cylinderMarginal (p : (ConfoundedFourVar → SpinVal) → ℝ) (z u : SpinVal) :
    probZU p z u =
      ProbabilityTheory.cylinderMarginal p ({.Z, .U} : Set ConfoundedFourVar)
        (mkConfig posSpin posSpin u z) := by
  classical
  rw [ProbabilityTheory.cylinderMarginal_eq_sum, sum_confoundedFourVar_config, probZU_def]
  simp_rw [sum_spinVal]
  rcases z.cases with rfl | rfl <;> rcases u.cases with rfl | rfl <;>
    simp [posSpin_ne_negSpin, posSpin_ne_negSpin.symm]

/-- Connection between `probXYZ` and `ProbabilityTheory.cylinderMarginal` on `{.X, .Y, .Z}`. -/
lemma probXYZ_eq_cylinderMarginal (p : (ConfoundedFourVar → SpinVal) → ℝ) (x y z : SpinVal) :
    probXYZ p x y z =
      ProbabilityTheory.cylinderMarginal p ({.X, .Y, .Z} : Set ConfoundedFourVar)
        (mkConfig x y posSpin z) := by
  classical
  rw [ProbabilityTheory.cylinderMarginal_eq_sum, sum_confoundedFourVar_config, probXYZ_def]
  simp_rw [sum_spinVal]
  rcases x.cases with rfl | rfl <;> rcases y.cases with rfl | rfl <;>
    rcases z.cases with rfl | rfl <;>
    simp [posSpin_ne_negSpin, posSpin_ne_negSpin.symm]

/-- `probZ p z` is determined by the `(X, Y, Z)`-marginal `probXYZ p`. -/
lemma probZ_eq_sum_probXYZ (p : (ConfoundedFourVar → SpinVal) → ℝ) (z : SpinVal) :
    probZ p z = ∑ x : SpinVal, ∑ y : SpinVal, probXYZ p x y z := rfl

/-- `probZ p z` equals `∑ u, probZU p z u`. -/
lemma probZ_eq_sum_probZU (p : (ConfoundedFourVar → SpinVal) → ℝ) (z : SpinVal) :
    probZ p z = ∑ u : SpinVal, probZU p z u := by
  simp only [probZ_def, probZU_def]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun y u ↦ p (mkConfig _ y u z))]
  exact Finset.sum_comm

/-- Nonnegativity of `probZ` for pointwise nonnegative `p`. -/
lemma probZ_nonneg {p : (ConfoundedFourVar → SpinVal) → ℝ} (hp : ∀ ω, 0 ≤ p ω) (z : SpinVal) :
    0 ≤ probZ p z :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hp _

/-- Nonnegativity of `probZU` for pointwise nonnegative `p`. -/
lemma probZU_nonneg {p : (ConfoundedFourVar → SpinVal) → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (z u : SpinVal) : 0 ≤ probZU p z u :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hp _

/-- Conditional expectation $\langle XY \mid Z = z \rangle_p$. -/
noncomputable def condExpecXYGivenZ (p : (ConfoundedFourVar → SpinVal) → ℝ) (z : SpinVal) : ℝ :=
  (∑ x, ∑ y, ∑ u, (valReal x * valReal y) * p (mkConfig x y u z)) / probZ p z

/-- Definitional equality unfolding `condExpecXYGivenZ`. -/
lemma condExpecXYGivenZ_def (p : (ConfoundedFourVar → SpinVal) → ℝ) (z : SpinVal) :
    condExpecXYGivenZ p z =
      (∑ x, ∑ y, ∑ u, (valReal x * valReal y) * p (mkConfig x y u z)) / probZ p z := rfl

/-- Conditional expectation $\langle X \mid Z = z \rangle_p$. -/
noncomputable def condExpecXGivenZ (p : (ConfoundedFourVar → SpinVal) → ℝ) (z : SpinVal) : ℝ :=
  (∑ x, ∑ y, ∑ u, valReal x * p (mkConfig x y u z)) / probZ p z

/-- Definitional equality unfolding `condExpecXGivenZ`. -/
lemma condExpecXGivenZ_def (p : (ConfoundedFourVar → SpinVal) → ℝ) (z : SpinVal) :
    condExpecXGivenZ p z = (∑ x, ∑ y, ∑ u, valReal x * p (mkConfig x y u z)) / probZ p z := rfl

/-- Conditional expectation $\langle Y \mid Z = z \rangle_p$. -/
noncomputable def condExpecYGivenZ (p : (ConfoundedFourVar → SpinVal) → ℝ) (z : SpinVal) : ℝ :=
  (∑ x, ∑ y, ∑ u, valReal y * p (mkConfig x y u z)) / probZ p z

/-- Definitional equality unfolding `condExpecYGivenZ`. -/
lemma condExpecYGivenZ_def (p : (ConfoundedFourVar → SpinVal) → ℝ) (z : SpinVal) :
    condExpecYGivenZ p z = (∑ x, ∑ y, ∑ u, valReal y * p (mkConfig x y u z)) / probZ p z := rfl

/-- Conditional expectation $\langle X \mid Z = z, U = u \rangle_p$. -/
noncomputable def condExpecXGivenZU (p : (ConfoundedFourVar → SpinVal) → ℝ) (z u : SpinVal) : ℝ :=
  (∑ x, ∑ y, valReal x * p (mkConfig x y u z)) / probZU p z u

/-- Definitional equality unfolding `condExpecXGivenZU`. -/
lemma condExpecXGivenZU_def (p : (ConfoundedFourVar → SpinVal) → ℝ) (z u : SpinVal) :
    condExpecXGivenZU p z u = (∑ x, ∑ y, valReal x * p (mkConfig x y u z)) / probZU p z u := rfl

/-- Conditional expectation $\langle Y \mid Z = z, U = u \rangle_p$. -/
noncomputable def condExpecYGivenZU (p : (ConfoundedFourVar → SpinVal) → ℝ) (z u : SpinVal) : ℝ :=
  (∑ x, ∑ y, valReal y * p (mkConfig x y u z)) / probZU p z u

/-- Definitional equality unfolding `condExpecYGivenZU`. -/
lemma condExpecYGivenZU_def (p : (ConfoundedFourVar → SpinVal) → ℝ) (z u : SpinVal) :
    condExpecYGivenZU p z u = (∑ x, ∑ y, valReal y * p (mkConfig x y u z)) / probZU p z u := rfl

private lemma weighted_sum_eq_of_probXYZ_eq {p q : (ConfoundedFourVar → SpinVal) → ℝ}
    (hmarg : ∀ x y z : SpinVal, probXYZ p x y z = probXYZ q x y z)
    (w : SpinVal → SpinVal → ℝ) (z : SpinVal) :
    (∑ x : SpinVal, ∑ y : SpinVal, ∑ u : SpinVal, w x y * p (mkConfig x y u z)) / probZ p z =
      (∑ x : SpinVal, ∑ y : SpinVal, ∑ u : SpinVal, w x y * q (mkConfig x y u z)) /
        probZ q z := by
  have hz : probZ p z = probZ q z := by simp only [probZ_eq_sum_probXYZ, hmarg]
  rw [hz]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact congrArg (w x y * ·) (hmarg x y z)

/-- All observed conditional expectations given $Z = z$ depend only on the $(X, Y, Z)$-marginal
`probXYZ p`. -/
lemma condExpec_eq_of_probXYZ_eq {p q : (ConfoundedFourVar → SpinVal) → ℝ}
    (hmarg : ∀ x y z : SpinVal, probXYZ p x y z = probXYZ q x y z) (z : SpinVal) :
    probZ p z = probZ q z ∧
      condExpecXYGivenZ p z = condExpecXYGivenZ q z ∧
      condExpecXGivenZ p z = condExpecXGivenZ q z ∧
      condExpecYGivenZ p z = condExpecYGivenZ q z :=
  ⟨by simp only [probZ_eq_sum_probXYZ, hmarg],
    weighted_sum_eq_of_probXYZ_eq hmarg (fun x y ↦ valReal x * valReal y) z,
    weighted_sum_eq_of_probXYZ_eq hmarg (fun x _ ↦ valReal x) z,
    weighted_sum_eq_of_probXYZ_eq hmarg (fun _ y ↦ valReal y) z⟩

private lemma abs_condExpec_weighted_le_one {p : (ConfoundedFourVar → SpinVal) → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (w : SpinVal → SpinVal → ℝ) (hw : ∀ x y, |w x y| = 1)
    {z : SpinVal} (hz : 0 < probZ p z) :
    |(∑ x : SpinVal, ∑ y : SpinVal, ∑ u : SpinVal, w x y * p (mkConfig x y u z)) /
        probZ p z| ≤ 1 := by
  rw [abs_div, abs_of_pos hz, div_le_one hz]
  have hbd : ∀ x : SpinVal, ∑ y : SpinVal, |∑ u : SpinVal, w x y * p (mkConfig x y u z)| ≤
      ∑ y : SpinVal, ∑ u : SpinVal, p (mkConfig x y u z) := fun x ↦
    Finset.sum_le_sum fun y _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq <|
      Finset.sum_congr rfl fun u _ ↦ by rw [abs_mul, hw x y, one_mul, abs_of_nonneg (hp _)]
  calc |∑ x : SpinVal, ∑ y : SpinVal, ∑ u : SpinVal, w x y * p (mkConfig x y u z)|
      ≤ ∑ x : SpinVal, |∑ y : SpinVal, ∑ u : SpinVal, w x y * p (mkConfig x y u z)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : SpinVal, ∑ y : SpinVal, |∑ u : SpinVal, w x y * p (mkConfig x y u z)| :=
        Finset.sum_le_sum fun x _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : SpinVal, ∑ y : SpinVal, ∑ u : SpinVal, p (mkConfig x y u z) :=
        Finset.sum_le_sum fun x _ ↦ hbd x
    _ = probZ p z := rfl

/-- Conditional expectation of `X` given `Z = z` lies in `[-1, 1]` for nonnegative `p` with
`0 < probZ p z`. -/
lemma abs_condExpecXGivenZ_le_one {p : (ConfoundedFourVar → SpinVal) → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) {z : SpinVal} (hz : 0 < probZ p z) :
    |condExpecXGivenZ p z| ≤ 1 :=
  abs_condExpec_weighted_le_one hp (fun x _ ↦ valReal x) (fun x _ ↦ abs_valReal x) hz

/-- Conditional expectation of `Y` given `Z = z` lies in `[-1, 1]` for nonnegative `p` with
`0 < probZ p z`. -/
lemma abs_condExpecYGivenZ_le_one {p : (ConfoundedFourVar → SpinVal) → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) {z : SpinVal} (hz : 0 < probZ p z) :
    |condExpecYGivenZ p z| ≤ 1 :=
  abs_condExpec_weighted_le_one hp (fun _ y ↦ valReal y) (fun _ y ↦ abs_valReal y) hz

private def zuParent {v : ConfoundedFourVar} (z u : SpinVal) :
    fig2cDigraph.inNeighborSet v → SpinVal :=
  fun w ↦ match w.1 with
    | .Z => z
    | .U => u
    | .X => posSpin
    | .Y => posSpin

private lemma zuParent_eq_mkConfig (x y u z : SpinVal) (v : ConfoundedFourVar) :
    (fun w : fig2cDigraph.inNeighborSet v ↦ mkConfig x y u z w.1) = zuParent z u := by
  funext w
  have hw : fig2cDigraph.Adj w.1 v := Digraph.mem_inNeighborSet_iff.mp w.2
  rcases (fig2cDigraph_adj.mp hw).1 with hu | hz
  · simp [zuParent, hu]
  · simp [zuParent, hz]

private lemma zuParent_Z_eq (z u : SpinVal) :
    zuParent (v := .Z) z u = zuParent posSpin posSpin := by
  funext w; have hw := Digraph.mem_inNeighborSet_iff.mp w.2; simp at hw

private lemma zuParent_U_eq (z u : SpinVal) :
    zuParent (v := .U) z u = zuParent posSpin posSpin := by
  funext w; have hw := Digraph.mem_inNeighborSet_iff.mp w.2; simp at hw

/-- Unpacking a Bayesian factorization over `fig2cDigraph` into four conditional probability
distribution families `kZ`, `kU`, `kX`, `kY` with `Z` and `U` independent. -/
lemma exists_cpt_decomposition_of_hasBayesianFactorization_fig2c
    {p : (ConfoundedFourVar → SpinVal) → ℝ}
    (hfac : ProbabilityTheory.HasBayesianFactorization fig2cDigraph p) :
    ∃ (kZ kU : SpinVal → ℝ) (kX kY : SpinVal → SpinVal → SpinVal → ℝ),
      ProbabilityTheory.IsProbDist kZ ∧
      ProbabilityTheory.IsProbDist kU ∧
      (∀ z u : SpinVal, ProbabilityTheory.IsProbDist (kX z u)) ∧
      (∀ z u : SpinVal, ProbabilityTheory.IsProbDist (kY z u)) ∧
      ∀ x y u z : SpinVal, p (mkConfig x y u z) = kZ z * kU u * kX z u x * kY z u y := by
  rcases ProbabilityTheory.hasBayesianFactorization_iff.mp hfac with ⟨K, hK, rfl⟩
  let kZ : SpinVal → ℝ := K .Z (zuParent posSpin posSpin)
  let kU : SpinVal → ℝ := K .U (zuParent posSpin posSpin)
  let kX : SpinVal → SpinVal → SpinVal → ℝ := fun z u ↦ K .X (zuParent z u)
  let kY : SpinVal → SpinVal → SpinVal → ℝ := fun z u ↦ K .Y (zuParent z u)
  refine ⟨kZ, kU, kX, kY, hK .Z _, hK .U _, fun z u ↦ hK .X _, fun z u ↦ hK .Y _,
    fun x y u z ↦ ?_⟩
  rw [ProbabilityTheory.bayesianJointDist_apply,
    ← confoundedFourVarEquivFinFour.prod_comp (fun v ↦
      K v (fun w ↦ mkConfig x y u z w.1) (mkConfig x y u z v)),
    Fin.prod_univ_four]
  dsimp only [confoundedFourVarEquivFinFour, Equiv.coe_fn_mk, mkConfig_Z, mkConfig_U,
    mkConfig_X, mkConfig_Y]
  rw [zuParent_eq_mkConfig x y u z .Z, zuParent_eq_mkConfig x y u z .U,
    zuParent_eq_mkConfig x y u z .X, zuParent_eq_mkConfig x y u z .Y,
    zuParent_Z_eq z u, zuParent_U_eq z u]

end MarginalsAndConditionalExpectations

end Papers.arxiv_2109_05656
