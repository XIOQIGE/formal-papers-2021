module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Peltre, "Belief Propagation as
   Diffusion", arXiv:2107.12230v1, https://arxiv.org/abs/2107.12230, DOI:
   https://doi.org/10.1007/978-3-030-80209-7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Hypergraphs, Microstate Sheaves, Marginals, and Graphical Models

Section 1 of *Belief Propagation as Diffusion* (`arXiv:2107.12230v1`, Olivier Peltre): finite
hypergraphs $(\Omega, K)$, microstate spaces $E_\alpha = \prod_{i \in \alpha} E_i$ with restriction
maps $\pi^{\beta\alpha} : E_\alpha \to E_\beta$, dual observable extensions $j_{\alpha\beta} :
A_\beta \to A_\alpha$ and partial integration (marginal) maps $\Sigma^{\beta\alpha} : A_\alpha^*
\to A_\beta^*$, and Gibbs / graphical models $\Delta_K \subseteq \Delta_\Omega$.

## Main declarations

- `Papers.arxiv_2107_12230.IsGraphHypergraph`, `IsSimplicialComplex`, `IsInterClosed`,
  `IsLatticeHypergraph`, `toHypergraph`, `isGraphHypergraph_iff_toHypergraph_isUniform`: structural
  predicates on finite face families $K \subseteq \mathcal{P}(\Omega)$ and bridge to `Hypergraph Ω`.
- `Papers.arxiv_2107_12230.Microstate`, `GlobalMicrostate`, `restrict`, `patchMicrostate`,
  `fiberEquiv`: microstate spaces $E_\alpha$, restriction projections $\pi^{\beta\alpha}$, and
  fiber decomposition $E_\alpha|_{x_\beta} \simeq E_{\alpha \setminus \beta}$.
- `Papers.arxiv_2107_12230.Observable`, `GlobalObservable`, `Potential0`, `extend`,
  `extendAlgHom`, `extendGlobalAlgHom`, `marginal`, `localBracket`, `duality_marginal_extend`:
  observable algebras $A_\alpha$, subalgebra extensions $j_{\alpha\beta}$, partial integration
  $\Sigma^{\beta\alpha}$, and adjoint duality.
- `Papers.arxiv_2107_12230.hamiltonian`, `partitionFn`, `freeEnergy`, `gibbsDist`,
  `IsGraphicalModel`, `isGraphicalModel_iff_exists_potential`, `convex_isProbDist`: graphical
  models and convexity of $\Delta_\Omega$.

## Source correspondence

- Introduction & Section 1 (`main.tex`, lines 78–160):
  - Global probability simplex (lines 85–88): `convex_isProbDist`.
  - Definition 1 & footnote 1 (lines 92–107): `IsGraphHypergraph`, `IsSimplicialComplex`,
    `IsInterClosed`, `IsLatticeHypergraph`, `toHypergraph`,
    `isGraphHypergraph_iff_toHypergraph_isUniform`.
  - Microstates & restrictions (lines 109–120): `Microstate`, `GlobalMicrostate`, `restrict`,
    `restrict_self`, `restrict_comp`, `restrict_surjective`, `patchMicrostate`, `fiberEquiv`.
  - Definition 2 (`\label{def-GM}`, lines 122–145): `hamiltonian`, `partitionFn`, `freeEnergy`,
    `gibbsDist`, `isProbDist_gibbsDist`, `IsGraphicalModel`,
    `isGraphicalModel_iff_exists_potential`.
  - Section 2–3 primitives (lines 207–244, 302–313, 357, 373–374): `marginal`, `marginal_self`,
    `marginal_comp`, `marginal_isProbDist`, `extend`, `extendAlgHom`, `extendGlobalAlgHom`,
    `extend_self`, `extend_comp`, `extend_injective`, `duality_marginal_extend`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2107_12230

/-! ### 1. Finite Hypergraphs and Structural Classes -/

section HypergraphClasses

variable {Ω : Type*}

/-- A finite hypergraph `K : Finset (Finset Ω)` is a *graph hypergraph* if every face has
cardinality `2` (2-uniform hyperedges). -/
def IsGraphHypergraph (K : Finset (Finset Ω)) : Prop :=
  ∀ α ∈ K, α.card = 2

/-- Definitional unfolding of `IsGraphHypergraph`. -/
lemma isGraphHypergraph_def (K : Finset (Finset Ω)) :
    IsGraphHypergraph K = ∀ α ∈ K, α.card = 2 := rfl

/-- Characterization of `IsGraphHypergraph`. -/
@[simp, grind =]
lemma isGraphHypergraph_iff {K : Finset (Finset Ω)} :
    IsGraphHypergraph K ↔ ∀ α ∈ K, α.card = 2 := Iff.rfl

/-- A finite hypergraph `K : Finset (Finset Ω)` is a *simple-graph complex* if every face has
cardinality at most `2` (edges, vertices, and optionally `∅`). -/
def IsSimpleGraphComplex (K : Finset (Finset Ω)) : Prop :=
  ∀ α ∈ K, α.card ≤ 2

/-- Definitional unfolding of `IsSimpleGraphComplex`. -/
lemma isSimpleGraphComplex_def (K : Finset (Finset Ω)) :
    IsSimpleGraphComplex K = ∀ α ∈ K, α.card ≤ 2 := rfl

/-- Characterization of `IsSimpleGraphComplex`. -/
@[simp, grind =]
lemma isSimpleGraphComplex_iff {K : Finset (Finset Ω)} :
    IsSimpleGraphComplex K ↔ ∀ α ∈ K, α.card ≤ 2 := Iff.rfl

/-- Every pure graph hypergraph is a simple-graph complex. -/
lemma IsGraphHypergraph.isSimpleGraphComplex {K : Finset (Finset Ω)}
    (h : IsGraphHypergraph K) : IsSimpleGraphComplex K :=
  fun α hα ↦ (h α hα).le

/-- A finite hypergraph `K : Finset (Finset Ω)` is a *simplicial complex* if it is downward
closed under subset inclusion. -/
def IsSimplicialComplex (K : Finset (Finset Ω)) : Prop :=
  ∀ ⦃α β : Finset Ω⦄, α ∈ K → β ⊆ α → β ∈ K

/-- Definitional unfolding of `IsSimplicialComplex`. -/
lemma isSimplicialComplex_def (K : Finset (Finset Ω)) :
    IsSimplicialComplex K = ∀ ⦃α β : Finset Ω⦄, α ∈ K → β ⊆ α → β ∈ K := rfl

/-- Characterization of `IsSimplicialComplex`. -/
@[simp, grind =]
lemma isSimplicialComplex_iff {K : Finset (Finset Ω)} :
    IsSimplicialComplex K ↔ ∀ ⦃α β : Finset Ω⦄, α ∈ K → β ⊆ α → β ∈ K := Iff.rfl

/-- A finite hypergraph `K : Finset (Finset Ω)` is *closed under intersection* (a semi-lattice) if
`α ∩ β ∈ K` whenever `α, β ∈ K`. -/
def IsInterClosed [DecidableEq Ω] (K : Finset (Finset Ω)) : Prop :=
  ∀ ⦃α β : Finset Ω⦄, α ∈ K → β ∈ K → α ∩ β ∈ K

/-- Definitional unfolding of `IsInterClosed`. -/
lemma isInterClosed_def [DecidableEq Ω] (K : Finset (Finset Ω)) :
    IsInterClosed K = ∀ ⦃α β : Finset Ω⦄, α ∈ K → β ∈ K → α ∩ β ∈ K := rfl

/-- Characterization of `IsInterClosed`. -/
@[simp, grind =]
lemma isInterClosed_iff [DecidableEq Ω] {K : Finset (Finset Ω)} :
    IsInterClosed K ↔ ∀ ⦃α β : Finset Ω⦄, α ∈ K → β ∈ K → α ∩ β ∈ K := Iff.rfl

/-- Every simplicial complex is closed under pairwise intersection. -/
lemma IsSimplicialComplex.isInterClosed [DecidableEq Ω] {K : Finset (Finset Ω)}
    (hK : IsSimplicialComplex K) : IsInterClosed K :=
  fun _ _ hα _ ↦ hK hα Finset.inter_subset_left

/-- A finite hypergraph `K : Finset (Finset Ω)` is a *lattice hypergraph* if it is closed under
both intersection and union. -/
def IsLatticeHypergraph [DecidableEq Ω] (K : Finset (Finset Ω)) : Prop :=
  IsInterClosed K ∧ ∀ ⦃α β : Finset Ω⦄, α ∈ K → β ∈ K → α ∪ β ∈ K

/-- Definitional unfolding of `IsLatticeHypergraph`. -/
lemma isLatticeHypergraph_def [DecidableEq Ω] (K : Finset (Finset Ω)) :
    IsLatticeHypergraph K =
      (IsInterClosed K ∧ ∀ ⦃α β : Finset Ω⦄, α ∈ K → β ∈ K → α ∪ β ∈ K) := rfl

/-- Characterization of `IsLatticeHypergraph`. -/
@[simp, grind =]
lemma isLatticeHypergraph_iff [DecidableEq Ω] {K : Finset (Finset Ω)} :
    IsLatticeHypergraph K ↔
      IsInterClosed K ∧ ∀ ⦃α β : Finset Ω⦄, α ∈ K → β ∈ K → α ∪ β ∈ K := Iff.rfl

/-- Every lattice hypergraph is closed under intersection. -/
lemma IsLatticeHypergraph.isInterClosed [DecidableEq Ω] {K : Finset (Finset Ω)}
    (hK : IsLatticeHypergraph K) : IsInterClosed K := hK.1

/-- Canonical bridge from a finite face collection `K : Finset (Finset Ω)` to Mathlib's
`Hypergraph Ω` with vertex set `Set.univ`. -/
def toHypergraph (K : Finset (Finset Ω)) : Hypergraph Ω where
  vertexSet := Set.univ
  edgeSet := {e : Set Ω | ∃ α ∈ K, (α : Set Ω) = e}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Membership of a coerced finset in `(toHypergraph K).edgeSet`. -/
@[simp]
lemma coe_mem_toHypergraph_edgeSet {K : Finset (Finset Ω)} {α : Finset Ω} :
    (α : Set Ω) ∈ (toHypergraph K).edgeSet ↔ α ∈ K :=
  ⟨fun ⟨_, hβ, h⟩ ↦ Finset.coe_injective h ▸ hβ, fun hα ↦ ⟨α, hα, rfl⟩⟩

/-- `IsGraphHypergraph K` holds if and only if `toHypergraph K` is `2`-uniform
(`Hypergraph.IsUniform 2`). -/
theorem isGraphHypergraph_iff_toHypergraph_isUniform {K : Finset (Finset Ω)} :
    IsGraphHypergraph K ↔ (toHypergraph K).IsUniform 2 := by
  rw [isGraphHypergraph_iff, Hypergraph.isUniform_def]
  constructor
  · rintro h e ⟨α, hα, rfl⟩
    exact ⟨α.finite_toSet, by simpa [Set.ncard_coe_finset] using h α hα⟩
  · intro h α hα
    have he := (h (α : Set Ω) ⟨α, hα, rfl⟩).2
    simpa [Set.ncard_coe_finset] using he

end HypergraphClasses

/-! ### 2. Microstate Spaces, Restrictions, and Fiber Decompositions -/

section Microstates

variable {Ω : Type*}

/-- Local microstate space $E_\alpha = \prod_{i \in \alpha} E_i$ on a face `α : Finset Ω`. -/
abbrev Microstate (E : Ω → Type*) (α : Finset Ω) : Type _ :=
  ∀ i : α, E i.1

/-- Global microstate space $E_\Omega = \prod_{i \in \Omega} E_i$. -/
abbrev GlobalMicrostate (E : Ω → Type*) : Type _ :=
  ∀ i : Ω, E i

/-- Canonical equivalence between `GlobalMicrostate E` and `Microstate E Finset.univ`. -/
def globalEquivUniv [Fintype Ω] (E : Ω → Type*) :
    GlobalMicrostate E ≃ Microstate E Finset.univ where
  toFun x i := x i.1
  invFun x i := x ⟨i, Finset.mem_univ i⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Restriction projection $\pi^{\beta\alpha} : E_\alpha \to E_\beta$ for `β ⊆ α`. -/
def restrict {E : Ω → Type*} {α β : Finset Ω} (hβα : β ⊆ α) (x : Microstate E α) :
    Microstate E β :=
  fun i ↦ x ⟨i.1, hβα i.2⟩

/-- Definitional unfolding of `restrict`. -/
lemma restrict_def {E : Ω → Type*} {α β : Finset Ω} (hβα : β ⊆ α) :
    restrict (E := E) hβα = fun x i ↦ x ⟨i.1, hβα i.2⟩ := rfl

/-- Pointwise evaluation of `restrict`. -/
@[simp, grind =]
lemma restrict_apply {E : Ω → Type*} {α β : Finset Ω} (hβα : β ⊆ α)
    (x : Microstate E α) (i : β) :
    restrict hβα x i = x ⟨i.1, hβα i.2⟩ := rfl

/-- Identity restriction $\pi^{\alpha\alpha} = \mathrm{id}$. -/
@[simp]
lemma restrict_self {E : Ω → Type*} {α : Finset Ω} (x : Microstate E α) :
    restrict Finset.Subset.rfl x = x := rfl

/-- Contravariant functoriality $\pi^{\gamma\beta} \circ \pi^{\beta\alpha} = \pi^{\gamma\alpha}$
for $\gamma \subseteq \beta \subseteq \alpha$. -/
lemma restrict_comp {E : Ω → Type*} {α β γ : Finset Ω} (hγβ : γ ⊆ β) (hβα : β ⊆ α)
    (x : Microstate E α) :
    restrict hγβ (restrict hβα x) = restrict (hγβ.trans hβα) x := rfl

/-- Global-to-face restriction $\pi^{\alpha\Omega} : E_\Omega \to E_\alpha$. -/
def restrictGlobal {E : Ω → Type*} (α : Finset Ω) (x : GlobalMicrostate E) :
    Microstate E α :=
  fun i ↦ x i.1

/-- Pointwise evaluation of `restrictGlobal`. -/
@[simp, grind =]
lemma restrictGlobal_apply {E : Ω → Type*} (α : Finset Ω) (x : GlobalMicrostate E) (i : α) :
    restrictGlobal α x i = x i.1 := rfl

/-- Compatibility $\pi^{\beta\alpha} \circ \pi^{\alpha\Omega} = \pi^{\beta\Omega}$. -/
lemma restrict_restrictGlobal {E : Ω → Type*} {α β : Finset Ω} (hβα : β ⊆ α)
    (x : GlobalMicrostate E) :
    restrict hβα (restrictGlobal α x) = restrictGlobal β x := rfl

/-- Combine a base microstate `y : Microstate E β` and a complementary microstate
`z : Microstate E (α \ β)` into `Microstate E α` when `β ⊆ α`. -/
def patchMicrostate [DecidableEq Ω] {E : Ω → Type*} {α β : Finset Ω} (_hβα : β ⊆ α)
    (y : Microstate E β) (z : Microstate E (α \ β)) : Microstate E α :=
  fun i ↦ if hi : i.1 ∈ β then y ⟨i.1, hi⟩ else z ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩

/-- Definitional unfolding of `patchMicrostate`. -/
lemma patchMicrostate_def [DecidableEq Ω] {E : Ω → Type*} {α β : Finset Ω} (hβα : β ⊆ α)
    (y : Microstate E β) (z : Microstate E (α \ β)) :
    patchMicrostate hβα y z =
      fun i ↦ if hi : i.1 ∈ β then y ⟨i.1, hi⟩ else z ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩ :=
  rfl

/-- Pointwise evaluation of `patchMicrostate`. -/
lemma patchMicrostate_apply [DecidableEq Ω] {E : Ω → Type*} {α β : Finset Ω} (hβα : β ⊆ α)
    (y : Microstate E β) (z : Microstate E (α \ β)) (i : α) :
    patchMicrostate hβα y z i =
      if hi : i.1 ∈ β then y ⟨i.1, hi⟩ else z ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩ :=
  rfl

/-- Evaluation of `patchMicrostate` on indices in `β`. -/
@[simp, grind =]
lemma patchMicrostate_of_mem [DecidableEq Ω] {E : Ω → Type*} {α β : Finset Ω} (hβα : β ⊆ α)
    (y : Microstate E β) (z : Microstate E (α \ β)) {i : α} (hi : i.1 ∈ β) :
    patchMicrostate hβα y z i = y ⟨i.1, hi⟩ :=
  dite_eq_left hi

/-- Evaluation of `patchMicrostate` on indices outside `β`. -/
@[simp, grind =]
lemma patchMicrostate_of_notMem [DecidableEq Ω] {E : Ω → Type*} {α β : Finset Ω} (hβα : β ⊆ α)
    (y : Microstate E β) (z : Microstate E (α \ β)) {i : α} (hi : i.1 ∉ β) :
    patchMicrostate hβα y z i = z ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩ :=
  dite_eq_right hi

/-- Restricting `patchMicrostate hβα y z` back to `β` recovers `y`. -/
@[simp]
lemma restrict_patchMicrostate [DecidableEq Ω] {E : Ω → Type*} {α β : Finset Ω} (hβα : β ⊆ α)
    (y : Microstate E β) (z : Microstate E (α \ β)) :
    restrict hβα (patchMicrostate hβα y z) = y := by
  ext i
  simp [i.2]

/-- Restricting `patchMicrostate hβα y z` to `α \ β` recovers `z`. -/
@[simp]
lemma restrict_sdiff_patchMicrostate [DecidableEq Ω] {E : Ω → Type*} {α β : Finset Ω}
    (hβα : β ⊆ α) (y : Microstate E β) (z : Microstate E (α \ β)) :
    restrict Finset.sdiff_subset (patchMicrostate hβα y z) = z := by
  ext i
  have hi : i.1 ∉ β := (Finset.mem_sdiff.mp i.2).2
  simp [hi]

/-- Product splitting equivalence `Microstate E α ≃ Microstate E β × Microstate E (α \ β)` for
`β ⊆ α`. -/
def splitMicrostateEquiv [DecidableEq Ω] (E : Ω → Type*) {α β : Finset Ω} (hβα : β ⊆ α) :
    Microstate E α ≃ Microstate E β × Microstate E (α \ β) where
  toFun x := (restrict hβα x, restrict Finset.sdiff_subset x)
  invFun p := patchMicrostate hβα p.1 p.2
  left_inv x := by
    ext i
    by_cases hi : i.1 ∈ β <;> simp [hi]
  right_inv p := by
    ext i
    · exact congrFun (restrict_patchMicrostate hβα p.1 p.2) i
    · exact congrFun (restrict_sdiff_patchMicrostate hβα p.1 p.2) i

/-- Fiber equivalence `{x : Microstate E α // restrict hβα x = y} ≃ Microstate E (α \ β)` for
`β ⊆ α`. -/
def fiberEquiv [DecidableEq Ω] {E : Ω → Type*} {α β : Finset Ω} (hβα : β ⊆ α)
    (y : Microstate E β) :
    {x : Microstate E α // restrict hβα x = y} ≃ Microstate E (α \ β) where
  toFun x := restrict Finset.sdiff_subset x.1
  invFun z := ⟨patchMicrostate hβα y z, restrict_patchMicrostate hβα y z⟩
  left_inv x := by
    ext i
    by_cases hi : i.1 ∈ β
    · have hx : restrict hβα x.1 ⟨i.1, hi⟩ = y ⟨i.1, hi⟩ := congrFun x.2 ⟨i.1, hi⟩
      simpa [hi] using hx.symm
    · simp [hi]
  right_inv z := restrict_sdiff_patchMicrostate hβα y z

/-- Surjectivity of $\pi^{\beta\alpha} : E_\alpha \to E_\beta$ when every local state space
$E_i$ is nonempty. -/
lemma restrict_surjective {E : Ω → Type*} [∀ i, Nonempty (E i)] {α β : Finset Ω}
    (hβα : β ⊆ α) : Function.Surjective (restrict (E := E) hβα) := by
  classical
  intro y
  exact ⟨patchMicrostate hβα y (fun _ ↦ Classical.arbitrary _), restrict_patchMicrostate hβα y _⟩

/-- Surjectivity of $\pi^{\alpha\Omega} : E_\Omega \to E_\alpha$ when every $E_i$ is nonempty. -/
lemma restrictGlobal_surjective {E : Ω → Type*} [∀ i, Nonempty (E i)] (α : Finset Ω) :
    Function.Surjective (restrictGlobal (E := E) α) := by
  classical
  intro y
  refine ⟨fun i ↦ if hi : i ∈ α then y ⟨i, hi⟩ else Classical.arbitrary _, funext fun i ↦ ?_⟩
  simp [restrictGlobal, i.2]

/-- Patch a local microstate `y : Microstate E α` into a reference global microstate
`xStar : GlobalMicrostate E` outside `α`. -/
def patchGlobal [DecidableEq Ω] {E : Ω → Type*} {α : Finset Ω} (y : Microstate E α)
    (xStar : GlobalMicrostate E) : GlobalMicrostate E :=
  fun i ↦ if hi : i ∈ α then y ⟨i, hi⟩ else xStar i

/-- Restricting `patchGlobal y xStar` to `α` recovers `y`. -/
@[simp]
lemma restrictGlobal_patchGlobal [DecidableEq Ω] {E : Ω → Type*} {α : Finset Ω}
    (y : Microstate E α) (xStar : GlobalMicrostate E) :
    restrictGlobal α (patchGlobal y xStar) = y := by
  ext i
  simp [patchGlobal, i.2]

/-- Restricting `patchGlobal y xStar` to `β` depends only on `y` over `β ∩ α` and `xStar` over
`β \ α`. -/
lemma restrictGlobal_patchGlobal_apply [DecidableEq Ω] {E : Ω → Type*} {α β : Finset Ω}
    (y : Microstate E α) (xStar : GlobalMicrostate E) (i : β) :
    restrictGlobal β (patchGlobal y xStar) i =
      if hi : i.1 ∈ α then y ⟨i.1, hi⟩ else xStar i.1 := rfl

end Microstates

/-! ### 3. Observable Algebras, Extensions, Marginals, and Duality -/

section ObservablesAndMarginals

variable {Ω : Type*}

/-- Space $A_\alpha = \mathbb{R}^{E_\alpha}$ of real-valued observables (or signed measures
$A_\alpha^*$) on $E_\alpha$. -/
abbrev Observable (E : Ω → Type*) (α : Finset Ω) : Type _ :=
  Microstate E α → ℝ

/-- Global observables $A_\Omega = \mathbb{R}^{E_\Omega}$ on $E_\Omega$. -/
abbrev GlobalObservable (E : Ω → Type*) : Type _ :=
  GlobalMicrostate E → ℝ

/-- Space $A_0 = \prod_{\alpha \in K} A_\alpha$ of local potentials (or $0$-densities $A_0^*$). -/
abbrev Potential0 (K : Finset (Finset Ω)) (E : Ω → Type*) : Type _ :=
  ∀ α : K, Observable E α.1

/-- Canonical extension $j_{\alpha\beta} : A_\beta \to A_\alpha$ pulling observables back along
$\pi^{\beta\alpha}$ for $\beta \subseteq \alpha$. -/
def extend {E : Ω → Type*} {α β : Finset Ω} (hβα : β ⊆ α) :
    Observable E β →ₗ[ℝ] Observable E α where
  toFun f x := f (restrict hβα x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation of `extend`. -/
@[simp, grind =]
lemma extend_apply {E : Ω → Type*} {α β : Finset Ω} (hβα : β ⊆ α)
    (f : Observable E β) (x : Microstate E α) :
    extend hβα f x = f (restrict hβα x) := rfl

/-- Identity extension $j_{\alpha\alpha} = \mathrm{id}$. -/
@[simp]
lemma extend_self {E : Ω → Type*} {α : Finset Ω} (f : Observable E α) :
    extend Finset.Subset.rfl f = f := rfl

/-- Functoriality $j_{\alpha\beta} \circ j_{\beta\gamma} = j_{\alpha\gamma}$ for
$\gamma \subseteq \beta \subseteq \alpha$. -/
lemma extend_comp {E : Ω → Type*} {α β γ : Finset Ω} (hγβ : γ ⊆ β) (hβα : β ⊆ α)
    (f : Observable E γ) :
    extend hβα (extend hγβ f) = extend (hγβ.trans hβα) f := rfl

/-- Extension $j_{\alpha\beta}$ is injective whenever all local state spaces $E_i$ are nonempty. -/
lemma extend_injective {E : Ω → Type*} [∀ i, Nonempty (E i)] {α β : Finset Ω} (hβα : β ⊆ α) :
    Function.Injective (extend (E := E) hβα) := by
  intro f g hfg
  ext y
  obtain ⟨x, rfl⟩ := restrict_surjective hβα y
  exact congrFun hfg x

/-- Global extension $j_{\Omega\alpha} : A_\alpha \to A_\Omega$ along $\pi^{\alpha\Omega}$. -/
def extendGlobal {E : Ω → Type*} (α : Finset Ω) :
    Observable E α →ₗ[ℝ] GlobalObservable E where
  toFun f x := f (restrictGlobal α x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation of `extendGlobal`. -/
@[simp, grind =]
lemma extendGlobal_apply {E : Ω → Type*} (α : Finset Ω) (f : Observable E α)
    (x : GlobalMicrostate E) :
    extendGlobal α f x = f (restrictGlobal α x) := rfl

/-- Compatibility $j_{\Omega\alpha} \circ j_{\alpha\beta} = j_{\Omega\beta}$. -/
lemma extendGlobal_comp {E : Ω → Type*} {α β : Finset Ω} (hβα : β ⊆ α)
    (f : Observable E β) :
    extendGlobal α (extend hβα f) = extendGlobal β f := rfl

/-- Global extension $j_{\Omega\alpha}$ is injective when every $E_i$ is nonempty. -/
lemma extendGlobal_injective {E : Ω → Type*} [∀ i, Nonempty (E i)] (α : Finset Ω) :
    Function.Injective (extendGlobal (E := E) α) := by
  intro f g hfg
  ext y
  obtain ⟨x, rfl⟩ := restrictGlobal_surjective α y
  exact congrFun hfg x

/-- Subalgebra extension homomorphism $j_{\alpha\beta} : A_\beta \to A_\alpha$ pulling back
$\mathbb{R}$-valued observables along $\pi^{\beta\alpha}$ for $\beta \subseteq \alpha$. -/
def extendAlgHom {E : Ω → Type*} {α β : Finset Ω} (hβα : β ⊆ α) :
    Observable E β →ₐ[ℝ] Observable E α where
  toFun := extend hβα
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Evaluation of `extendAlgHom` agrees with `extend`. -/
@[simp]
lemma extendAlgHom_apply {E : Ω → Type*} {α β : Finset Ω} (hβα : β ⊆ α) (f : Observable E β) :
    extendAlgHom hβα f = extend hβα f := rfl

/-- Global subalgebra extension homomorphism $j_{\Omega\alpha} : A_\alpha \to A_\Omega$. -/
def extendGlobalAlgHom {E : Ω → Type*} (α : Finset Ω) :
    Observable E α →ₐ[ℝ] GlobalObservable E where
  toFun := extendGlobal α
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Evaluation of `extendGlobalAlgHom` agrees with `extendGlobal`. -/
@[simp]
lemma extendGlobalAlgHom_apply {E : Ω → Type*} (α : Finset Ω) (f : Observable E α) :
    extendGlobalAlgHom α f = extendGlobal α f := rfl

/-- Partial integration / marginal map $\Sigma^{\beta\alpha} : A_\alpha^* \to A_\beta^*$ for
$\beta \subseteq \alpha$. -/
noncomputable def marginal {E : Ω → Type*} [∀ i, Fintype (E i)] {α β : Finset Ω}
    (hβα : β ⊆ α) : Observable E α →ₗ[ℝ] Observable E β where
  toFun μ y := by
    classical
    let _ : Fintype (Microstate E α) := Pi.instFintype
    exact ∑ x : Microstate E α, if restrict hβα x = y then μ x else 0
  map_add' μ₁ μ₂ := by
    classical
    ext y
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  map_smul' c μ := by
    classical
    ext y
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp

/-- Explicit conditional-sum formula for `marginal`. -/
lemma marginal_apply {E : Ω → Type*} [∀ i, Fintype (E i)] {α β : Finset Ω}
    (hβα : β ⊆ α) [DecidableEq (Microstate E β)] [Fintype (Microstate E α)]
    (μ : Observable E α) (y : Microstate E β) :
    marginal hβα μ y = ∑ x : Microstate E α, if restrict hβα x = y then μ x else 0 := by
  classical
  dsimp [marginal]
  convert @Fintype.sum_equiv _ _ _ Pi.instFintype ‹_› _ (Equiv.refl _) _ _ fun _ ↦ rfl

/-- Explicit filtered-sum formula for `marginal`. -/
lemma marginal_apply_filter {E : Ω → Type*} [∀ i, Fintype (E i)] {α β : Finset Ω}
    (hβα : β ⊆ α) [DecidableEq (Microstate E β)] [Fintype (Microstate E α)]
    (μ : Observable E α) (y : Microstate E β) :
    marginal hβα μ y = ∑ x ∈ Finset.univ.filter (restrict hβα · = y), μ x := by
  rw [marginal_apply, Finset.sum_filter]

/-- Fiber-sum formula $(\Sigma^{\beta\alpha} q_\alpha)(x_\beta) = \sum_{z \in E_{\alpha \setminus
\beta}} q_\alpha(x_\beta, z)$ over complementary microstates. -/
lemma marginal_eq_sum_fiber [DecidableEq Ω] {E : Ω → Type*} [∀ i, Fintype (E i)]
    {α β : Finset Ω} (hβα : β ⊆ α) [Fintype (Microstate E (α \ β))]
    (μ : Observable E α) (y : Microstate E β) :
    marginal hβα μ y = ∑ z : Microstate E (α \ β), μ (patchMicrostate hβα y z) := by
  classical
  let _ : Fintype (Microstate E α) := Pi.instFintype
  rw [marginal_apply_filter]
  let S := Finset.univ.filter (fun x : Microstate E α ↦ restrict hβα x = y)
  have hsub : (∑ x ∈ S, μ x) = ∑ x : {x : Microstate E α // restrict hβα x = y}, μ x.1 :=
    Finset.sum_subtype S (p := fun x ↦ restrict hβα x = y)
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) μ
  change (∑ x ∈ S, μ x) = _
  rw [hsub]
  refine Fintype.sum_equiv (fiberEquiv hβα y) _ _ fun x ↦ ?_
  have hpatch : patchMicrostate hβα y (fiberEquiv hβα y x) = x.1 :=
    congrArg Subtype.val ((fiberEquiv hβα y).left_inv x)
  rw [hpatch]

/-- Total mass is preserved by $\Sigma^{\beta\alpha}$: $\sum_{y} (\Sigma^{\beta\alpha} \mu)(y)
= \sum_{x} \mu(x)$. -/
lemma sum_marginal {E : Ω → Type*} [∀ i, Fintype (E i)] {α β : Finset Ω}
    (hβα : β ⊆ α) [Fintype (Microstate E β)] [Fintype (Microstate E α)] (μ : Observable E α) :
    ∑ y : Microstate E β, marginal hβα μ y = ∑ x : Microstate E α, μ x := by
  classical
  simp_rw [marginal_apply]
  rw [Finset.sum_comm]
  simp

/-- Identity marginal $\Sigma^{\alpha\alpha} = \mathrm{id}$. -/
@[simp]
lemma marginal_self {E : Ω → Type*} [∀ i, Fintype (E i)] {α : Finset Ω}
    (μ : Observable E α) :
    marginal Finset.Subset.rfl μ = μ := by
  classical
  let _ : Fintype (Microstate E α) := Pi.instFintype
  ext y
  rw [marginal_apply]
  change (∑ x : Microstate E α, if x = y then μ x else 0) = μ y
  rw [Finset.sum_ite_eq']
  simp

/-- Transitivity $\Sigma^{\gamma\beta} \circ \Sigma^{\beta\alpha} = \Sigma^{\gamma\alpha}$ for
$\gamma \subseteq \beta \subseteq \alpha$. -/
lemma marginal_comp {E : Ω → Type*} [∀ i, Fintype (E i)] {α β γ : Finset Ω}
    (hγβ : γ ⊆ β) (hβα : β ⊆ α) (μ : Observable E α) :
    marginal hγβ (marginal hβα μ) = marginal (hγβ.trans hβα) μ := by
  classical
  let _ : Fintype (Microstate E α) := Pi.instFintype
  let _ : Fintype (Microstate E β) := Pi.instFintype
  ext z
  simp_rw [marginal_apply]
  have hpull : ∀ y : Microstate E β,
      (if restrict hγβ y = z then ∑ x : Microstate E α, if restrict hβα x = y then μ x else 0
        else 0) =
      ∑ x : Microstate E α, if restrict hγβ y = z then if restrict hβα x = y then μ x else 0
        else 0 := fun y ↦ by split_ifs <;> simp
  simp_rw [hpull]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (restrict hβα x)]
  · by_cases h : restrict hγβ (restrict hβα x) = z
    · have h' : restrict (hγβ.trans hβα) x = z := h
      simp [h, h']
    · have h' : restrict (hγβ.trans hβα) x ≠ z := h
      simp [h, h']
  · intro y _ hy
    simp [hy.symm]
  · simp

/-- Marginals preserve finite probability distributions (`ProbabilityTheory.IsProbDist`). -/
lemma marginal_isProbDist {E : Ω → Type*} [∀ i, Fintype (E i)] {α β : Finset Ω}
    (hβα : β ⊆ α) [Fintype (Microstate E β)] [Fintype (Microstate E α)] {p : Observable E α}
    (hp : ProbabilityTheory.IsProbDist p) :
    ProbabilityTheory.IsProbDist (marginal hβα p) := by
  classical
  refine ⟨fun y ↦ ?_, ?_⟩
  · rw [marginal_apply]
    exact Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact hp.nonneg x; exact le_rfl]
  · rw [sum_marginal, hp.sum_eq_one]

/-- Marginals preserve strict positivity when every local state space $E_i$ is nonempty. -/
lemma marginal_pos {E : Ω → Type*} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    {α β : Finset Ω} (hβα : β ⊆ α) {p : Observable E α} (hp : ∀ x, 0 < p x)
    (y : Microstate E β) : 0 < marginal hβα p y := by
  classical
  let _ : Fintype (Microstate E α) := Pi.instFintype
  rw [marginal_apply]
  obtain ⟨x₀, hx₀⟩ := restrict_surjective hβα y
  refine Finset.sum_pos' (fun x _ ↦ by split_ifs <;> [exact (hp x).le; exact le_rfl]) ?_
  exact ⟨x₀, Finset.mem_univ _, by simp [hx₀, hp x₀]⟩

/-- Global marginal map $\Sigma^{\alpha\Omega} : A_\Omega^* \to A_\alpha^*$. -/
noncomputable def marginalGlobal [Finite Ω] {E : Ω → Type*} [∀ i, Fintype (E i)]
    (α : Finset Ω) : GlobalObservable E →ₗ[ℝ] Observable E α where
  toFun μ y := by
    classical
    let _ := Fintype.ofFinite Ω
    exact ∑ x : GlobalMicrostate E, if restrictGlobal α x = y then μ x else 0
  map_add' μ₁ μ₂ := by
    classical
    let _ := Fintype.ofFinite Ω
    ext y
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  map_smul' c μ := by
    classical
    let _ := Fintype.ofFinite Ω
    ext y
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp

/-- Explicit conditional-sum formula for `marginalGlobal`. -/
lemma marginalGlobal_apply [Finite Ω] {E : Ω → Type*} [∀ i, Fintype (E i)]
    (α : Finset Ω) [DecidableEq (Microstate E α)] [Fintype (GlobalMicrostate E)]
    (μ : GlobalObservable E) (y : Microstate E α) :
    marginalGlobal α μ y = ∑ x : GlobalMicrostate E, if restrictGlobal α x = y then μ x else 0 := by
  classical
  let _ := Fintype.ofFinite Ω
  dsimp [marginalGlobal]
  convert @Fintype.sum_equiv _ _ _ Pi.instFintype ‹_› _ (Equiv.refl _) _ _ fun _ ↦ rfl

/-- Compatibility $\Sigma^{\beta\alpha} \circ \Sigma^{\alpha\Omega} = \Sigma^{\beta\Omega}$. -/
lemma marginal_marginalGlobal [Finite Ω] {E : Ω → Type*} [∀ i, Fintype (E i)]
    {α β : Finset Ω} (hβα : β ⊆ α) (μ : GlobalObservable E) :
    marginal hβα (marginalGlobal α μ) = marginalGlobal β μ := by
  classical
  let _ := Fintype.ofFinite Ω
  let _ : Fintype (Microstate E α) := Pi.instFintype
  let _ : Fintype (GlobalMicrostate E) := Pi.instFintype
  ext z
  simp_rw [marginal_apply, marginalGlobal_apply]
  have hpull : ∀ y : Microstate E α,
      (if restrict hβα y = z then
        ∑ x : GlobalMicrostate E, if restrictGlobal α x = y then μ x else 0 else 0) =
      ∑ x : GlobalMicrostate E,
        if restrict hβα y = z then if restrictGlobal α x = y then μ x else 0 else 0 :=
    fun y ↦ by split_ifs <;> simp
  simp_rw [hpull]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (restrictGlobal α x)]
  · by_cases h : restrict hβα (restrictGlobal α x) = z
    · have h' : restrictGlobal β x = z := h
      simp [h, h']
    · have h' : restrictGlobal β x ≠ z := h
      simp [h, h']
  · intro y _ hy
    simp [hy.symm]
  · simp

/-- Global marginals preserve `ProbabilityTheory.IsProbDist`. -/
lemma marginalGlobal_isProbDist [Finite Ω] {E : Ω → Type*} [∀ i, Fintype (E i)]
    (α : Finset Ω) [Fintype (Microstate E α)] [Fintype (GlobalMicrostate E)]
    {p : GlobalObservable E} (hp : ProbabilityTheory.IsProbDist p) :
    ProbabilityTheory.IsProbDist (marginalGlobal α p) := by
  classical
  refine ⟨fun y ↦ ?_, ?_⟩
  · rw [marginalGlobal_apply]
    exact Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact hp.nonneg x; exact le_rfl]
  · simp_rw [marginalGlobal_apply]
    rw [Finset.sum_comm]
    calc ∑ x : GlobalMicrostate E, ∑ y : Microstate E α,
          (if restrictGlobal α x = y then p x else 0)
        = ∑ x : GlobalMicrostate E, p x := by simp
      _ = 1 := hp.sum_eq_one

/-- Local duality bracket $\langle \lambda_\alpha, f_\alpha \rangle = \sum_{x_\alpha}
\lambda_\alpha(x_\alpha) f_\alpha(x_\alpha)$. -/
noncomputable def localBracket {E : Ω → Type*} [∀ i, Fintype (E i)] (α : Finset Ω)
    (μ f : Observable E α) : ℝ := by
  classical
  let _ : Fintype (Microstate E α) := Pi.instFintype
  exact ∑ x : Microstate E α, μ x * f x

/-- Definitional unfolding of `localBracket`. -/
lemma localBracket_def {E : Ω → Type*} [∀ i, Fintype (E i)] (α : Finset Ω)
    [Fintype (Microstate E α)] (μ f : Observable E α) :
    localBracket α μ f = ∑ x : Microstate E α, μ x * f x := by
  classical
  dsimp [localBracket]
  exact @Fintype.sum_equiv _ _ ℝ Pi.instFintype ‹_› _
    (Equiv.refl (Microstate E α)) _ _ fun _ ↦ rfl

/-- Bilinearity of `localBracket` on the left (addition). -/
@[simp]
lemma localBracket_add_left {E : Ω → Type*} [∀ i, Fintype (E i)] (α : Finset Ω)
    (μ₁ μ₂ f : Observable E α) :
    localBracket α (μ₁ + μ₂) f = localBracket α μ₁ f + localBracket α μ₂ f := by
  classical
  let _ : Fintype (Microstate E α) := Pi.instFintype
  simp [localBracket_def, add_mul, Finset.sum_add_distrib]

/-- Bilinearity of `localBracket` on the right (addition). -/
@[simp]
lemma localBracket_add_right {E : Ω → Type*} [∀ i, Fintype (E i)] (α : Finset Ω)
    (μ f₁ f₂ : Observable E α) :
    localBracket α μ (f₁ + f₂) = localBracket α μ f₁ + localBracket α μ f₂ := by
  classical
  let _ : Fintype (Microstate E α) := Pi.instFintype
  simp [localBracket_def, mul_add, Finset.sum_add_distrib]

/-- Scalar multiplication on the left of `localBracket`. -/
@[simp]
lemma localBracket_smul_left {E : Ω → Type*} [∀ i, Fintype (E i)] (α : Finset Ω)
    (c : ℝ) (μ f : Observable E α) :
    localBracket α (c • μ) f = c * localBracket α μ f := by
  classical
  let _ : Fintype (Microstate E α) := Pi.instFintype
  simp [localBracket_def, Finset.mul_sum, mul_assoc]

/-- Scalar multiplication on the right of `localBracket`. -/
@[simp]
lemma localBracket_smul_right {E : Ω → Type*} [∀ i, Fintype (E i)] (α : Finset Ω)
    (c : ℝ) (μ f : Observable E α) :
    localBracket α μ (c • f) = c * localBracket α μ f := by
  classical
  let _ : Fintype (Microstate E α) := Pi.instFintype
  simp [localBracket_def, Finset.mul_sum, mul_left_comm]

/-- Symmetry of `localBracket`. -/
lemma localBracket_comm {E : Ω → Type*} [∀ i, Fintype (E i)] (α : Finset Ω)
    (μ f : Observable E α) :
    localBracket α μ f = localBracket α f μ := by
  classical
  let _ : Fintype (Microstate E α) := Pi.instFintype
  simp only [localBracket_def, mul_comm]

/-- Global duality bracket $\langle \lambda_\Omega, f_\Omega \rangle = \sum_{x_\Omega}
\lambda_\Omega(x_\Omega) f_\Omega(x_\Omega)$. -/
noncomputable def globalBracket [Finite Ω] {E : Ω → Type*} [∀ i, Fintype (E i)]
    (μ f : GlobalObservable E) : ℝ := by
  classical
  let _ := Fintype.ofFinite Ω
  let _ : Fintype (GlobalMicrostate E) := Pi.instFintype
  exact ∑ x : GlobalMicrostate E, μ x * f x

/-- Definitional unfolding of `globalBracket`. -/
lemma globalBracket_def [Finite Ω] {E : Ω → Type*} [∀ i, Fintype (E i)]
    [Fintype (GlobalMicrostate E)] (μ f : GlobalObservable E) :
    globalBracket μ f = ∑ x : GlobalMicrostate E, μ x * f x := by
  classical
  let _ := Fintype.ofFinite Ω
  dsimp [globalBracket]
  exact @Fintype.sum_equiv _ _ ℝ Pi.instFintype ‹_› _
    (Equiv.refl (GlobalMicrostate E)) _ _ fun _ ↦ rfl

/-- Duality between partial integration $\Sigma^{\beta\alpha}$ and observable extension
$j_{\alpha\beta}$: $\langle \Sigma^{\beta\alpha} \lambda_\alpha, f_\beta \rangle =
\langle \lambda_\alpha, j_{\alpha\beta} f_\beta \rangle$. -/
lemma duality_marginal_extend {E : Ω → Type*} [∀ i, Fintype (E i)] {α β : Finset Ω}
    (hβα : β ⊆ α) (μ : Observable E α) (f : Observable E β) :
    localBracket β (marginal hβα μ) f = localBracket α μ (extend hβα f) := by
  classical
  let _ : Fintype (Microstate E α) := Pi.instFintype
  let _ : Fintype (Microstate E β) := Pi.instFintype
  simp only [localBracket_def, marginal_apply, extend_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [ite_mul]

/-- Duality between global marginalization $\Sigma^{\alpha\Omega}$ and global extension
$j_{\Omega\alpha}$. -/
lemma duality_marginalGlobal_extendGlobal [Finite Ω] {E : Ω → Type*} [∀ i, Fintype (E i)]
    (α : Finset Ω) (μ : GlobalObservable E) (f : Observable E α) :
    localBracket α (marginalGlobal α μ) f = globalBracket μ (extendGlobal α f) := by
  classical
  let _ := Fintype.ofFinite Ω
  let _ : Fintype (GlobalMicrostate E) := Pi.instFintype
  let _ : Fintype (Microstate E α) := Pi.instFintype
  simp only [localBracket_def, globalBracket_def, marginalGlobal_apply, extendGlobal_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [ite_mul]

end ObservablesAndMarginals

/-! ### 4. Graphical Models -/

section GraphicalModels

variable {Ω : Type*}

/-- Global Hamiltonian $H_\Omega(x_\Omega) = \sum_{\alpha \in K} h_\alpha(x_\alpha)$ associated
to local potentials `h : Potential0 K E`. -/
def hamiltonian (K : Finset (Finset Ω)) (E : Ω → Type*) (h : Potential0 K E) :
    GlobalObservable E :=
  fun x ↦ ∑ α : K, h α (restrictGlobal α.1 x)

/-- Definitional unfolding of `hamiltonian`. -/
lemma hamiltonian_def (K : Finset (Finset Ω)) (E : Ω → Type*) (h : Potential0 K E) :
    hamiltonian K E h = fun x ↦ ∑ α : K, h α (restrictGlobal α.1 x) := rfl

/-- Pointwise evaluation of `hamiltonian`. -/
@[simp, grind =]
lemma hamiltonian_apply (K : Finset (Finset Ω)) (E : Ω → Type*) (h : Potential0 K E)
    (x : GlobalMicrostate E) :
    hamiltonian K E h x = ∑ α : K, h α (restrictGlobal α.1 x) := rfl

/-- Partition function $Z_\Omega(H) = \sum_{x_\Omega \in E_\Omega} e^{-H(x_\Omega)}$. -/
noncomputable def partitionFn [Finite Ω] {E : Ω → Type*} [∀ i, Fintype (E i)]
    (H : GlobalObservable E) : ℝ := by
  classical
  let _ := Fintype.ofFinite Ω
  let _ : Fintype (GlobalMicrostate E) := Pi.instFintype
  exact ∑ x : GlobalMicrostate E, Real.exp (-H x)

/-- Definitional unfolding of `partitionFn`. -/
lemma partitionFn_def [Finite Ω] {E : Ω → Type*} [∀ i, Fintype (E i)]
    [Fintype (GlobalMicrostate E)] (H : GlobalObservable E) :
    partitionFn H = ∑ x : GlobalMicrostate E, Real.exp (-H x) := by
  classical
  let _ := Fintype.ofFinite Ω
  dsimp [partitionFn]
  exact @Fintype.sum_equiv _ _ ℝ Pi.instFintype ‹_› _
    (Equiv.refl (GlobalMicrostate E)) _ _ fun _ ↦ rfl

/-- Strict positivity $Z_\Omega(H) > 0$ when every local state space $E_i$ is nonempty. -/
lemma partitionFn_pos [Finite Ω] {E : Ω → Type*} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (H : GlobalObservable E) : 0 < partitionFn H := by
  classical
  let _ := Fintype.ofFinite Ω
  let _ : Fintype (GlobalMicrostate E) := Pi.instFintype
  rw [partitionFn_def]
  exact Finset.sum_pos (fun x _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Free energy $F_\Omega(H) = -\ln Z_\Omega(H)$. -/
noncomputable def freeEnergy [Finite Ω] {E : Ω → Type*} [∀ i, Fintype (E i)]
    (H : GlobalObservable E) : ℝ :=
  -Real.log (partitionFn H)

/-- Definitional unfolding of `freeEnergy`. -/
lemma freeEnergy_def [Finite Ω] {E : Ω → Type*} [∀ i, Fintype (E i)]
    (H : GlobalObservable E) :
    freeEnergy H = -Real.log (partitionFn H) := rfl

/-- Gibbs distribution $p_\Omega(x) = \frac{1}{Z_\Omega} e^{-H(x)}$ associated to $H \in
A_\Omega$. -/
noncomputable def gibbsDist [Finite Ω] {E : Ω → Type*} [∀ i, Fintype (E i)]
    (H : GlobalObservable E) : GlobalObservable E :=
  fun x ↦ (partitionFn H)⁻¹ * Real.exp (-H x)

/-- Pointwise evaluation of `gibbsDist`. -/
@[simp, grind =]
lemma gibbsDist_apply [Finite Ω] {E : Ω → Type*} [∀ i, Fintype (E i)]
    (H : GlobalObservable E) (x : GlobalMicrostate E) :
    gibbsDist H x = (partitionFn H)⁻¹ * Real.exp (-H x) := rfl

/-- Every Gibbs distribution is strictly positive when all $E_i$ are nonempty. -/
lemma gibbsDist_pos [Finite Ω] {E : Ω → Type*} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (H : GlobalObservable E) (x : GlobalMicrostate E) : 0 < gibbsDist H x :=
  mul_pos (inv_pos.mpr (partitionFn_pos H)) (Real.exp_pos _)

/-- Every Gibbs distribution is a finite probability distribution when all $E_i$ are nonempty. -/
lemma isProbDist_gibbsDist [Finite Ω] {E : Ω → Type*} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    [Fintype (GlobalMicrostate E)] (H : GlobalObservable E) :
    ProbabilityTheory.IsProbDist (gibbsDist H) := by
  refine ⟨fun x ↦ (gibbsDist_pos H x).le, ?_⟩
  simp only [gibbsDist_apply, ← Finset.mul_sum, ← partitionFn_def]
  exact inv_mul_cancel₀ (partitionFn_pos H).ne'

/-- A probability distribution `p : GlobalObservable E` is a *graphical model* on `(Ω, K)` if it
is strictly positive and factorizes as $\frac{1}{Z_\Omega} \prod_{\alpha \in K} f_\alpha(x_\alpha)$
for positive local factors $f_\alpha$. -/
def IsGraphicalModel (K : Finset (Finset Ω)) (E : Ω → Type*)
    [Fintype (GlobalMicrostate E)] (p : GlobalObservable E) : Prop :=
  ProbabilityTheory.IsProbDist p ∧
    ∃ (f : Potential0 K E), (∀ α x, 0 < f α x) ∧
      ∃ Z > 0, ∀ x, p x = Z⁻¹ * ∏ α : K, f α (restrictGlobal α.1 x)

/-- Definitional unfolding of `IsGraphicalModel`. -/
lemma isGraphicalModel_def (K : Finset (Finset Ω)) (E : Ω → Type*)
    [Fintype (GlobalMicrostate E)] (p : GlobalObservable E) :
    IsGraphicalModel K E p =
      (ProbabilityTheory.IsProbDist p ∧
        ∃ (f : Potential0 K E), (∀ α x, 0 < f α x) ∧
          ∃ Z > 0, ∀ x, p x = Z⁻¹ * ∏ α : K, f α (restrictGlobal α.1 x)) := rfl

/-- Positive factorizations are equivalent to normalized Gibbs states of local Hamiltonians
$H_\Omega = \sum_\alpha h_\alpha$. -/
theorem isGraphicalModel_iff_exists_potential [Finite Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] [Fintype (GlobalMicrostate E)]
    {p : GlobalObservable E} :
    IsGraphicalModel K E p ↔ ∃ h : Potential0 K E, p = gibbsDist (hamiltonian K E h) := by
  constructor
  · rintro ⟨hp, f, hf_pos, Z, hZ, hfac⟩
    let h : Potential0 K E := fun α x ↦ -Real.log (f α x)
    refine ⟨h, funext fun x ↦ ?_⟩
    have hprod_eq (y : GlobalMicrostate E) :
        ∏ α : K, f α (restrictGlobal α.1 y) = Real.exp (-hamiltonian K E h y) := by
      simp only [hamiltonian_apply, h, Finset.sum_neg_distrib, neg_neg, Real.exp_sum]
      exact Finset.prod_congr rfl fun α _ ↦ (Real.exp_log (hf_pos α _)).symm
    have hZ_eq : Z = partitionFn (hamiltonian K E h) := by
      have hsum : ∑ y : GlobalMicrostate E, p y = 1 := hp.sum_eq_one
      simp_rw [hfac, hprod_eq, ← Finset.mul_sum, ← partitionFn_def] at hsum
      exact (inv_mul_eq_one₀ (ne_of_gt hZ)).mp hsum
    rw [gibbsDist_apply, hfac x, hprod_eq x, hZ_eq]
  · rintro ⟨h, rfl⟩
    refine ⟨isProbDist_gibbsDist _, fun α x ↦ Real.exp (-h α x),
      fun _ _ ↦ Real.exp_pos _, partitionFn (hamiltonian K E h),
      partitionFn_pos _, fun x ↦ ?_⟩
    simp only [gibbsDist_apply, hamiltonian_apply, ← Finset.sum_neg_distrib, Real.exp_sum]

/-- The simplex $\Delta_\Omega$ of global probability distributions on $E_\Omega$ is convex. -/
theorem convex_isProbDist {E : Ω → Type*} [Fintype (GlobalMicrostate E)] :
    Convex ℝ {p : GlobalObservable E | ProbabilityTheory.IsProbDist p} := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (hp.nonneg x)) (mul_nonneg hb (hq.nonneg x)), ?_⟩
  change ∑ x : GlobalMicrostate E, (a * p x + b * q x) = 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.sum_eq_one, hq.sum_eq_one,
    mul_one, mul_one, hab]

end GraphicalModels

end Papers.arxiv_2107_12230
