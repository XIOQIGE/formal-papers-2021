module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Lu, Qi Wu, "The rank of a signed graph
   in terms of girth", arXiv:2109.02830 (v1), https://arxiv.org/abs/2109.02830. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedGraph.Looped
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Core Definitions for Signed Simple Graph Rank, Switching, and Reduction

This module formalizes the core signed simple graph concepts from Section 1 of Yong Lu and Qi Wu,
*"The rank of a signed graph in terms of girth"* (`arXiv:2109.02830v1`), built on `SimpleGraph` and
`SimpleGraph.LoopedSignedGraph` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_02830.toLooped`: embeds a loopless signed simple graph `(G, σ)` into
  `SimpleGraph.LoopedSignedGraph`.
* `Papers.arxiv_2109_02830.signedAdjMatrix`, `signedAdjLin`, `signedRank`, `signedNullity`,
  `IsNonsingular`: the real signed adjacency matrix $A(G, \sigma)$, its associated linear map,
  rank $r(G, \sigma)$, nullity $\eta(G, \sigma)$, and nonsingularity ($\det A(G, \sigma) \neq 0$).
* `Papers.arxiv_2109_02830.posNeighborSet`, `negNeighborSet`, `walkSign`, `IsSignedBalanced`:
  positive/negative neighborhoods $N_+(v), N_-(v)$, walk/cycle signs, and signed balance.
* `Papers.arxiv_2109_02830.IsSwitchingEquiv`, `IsMultiple`, `IsMultipleFree`, `ReducesTo`,
  `IsReducedSubgraph`: switching equivalence, multiple vertices, and reduced signed graphs.

## Source correspondence

* Section 1 (`The_rank_of_a_signed_graph_in_terms_of_girth.tex`, lines 64–96), `arXiv:2109.02830v1`.

## Formalization notes

See `Papers/arxiv_2109_02830/README.md` (`## Formalization Notes`) for Section 2 hypothesis notes.
-/

public section

namespace Papers.arxiv_2109_02830

open SimpleGraph

/-! ### 1. Signed Simple Graphs, Adjacency Matrix, Rank, and Nullity -/

section Core

variable {V : Type*}

/-- Embed a loopless signed simple graph `(G, σ)` into `SimpleGraph.LoopedSignedGraph V` with
absent diagonal loops. -/
noncomputable def toLooped (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) : LoopedSignedGraph V :=
  LoopedSignedGraph.ofSimpleGraph G σ (fun _ ↦ none)

theorem toLooped_def (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) :
    toLooped G σ = LoopedSignedGraph.ofSimpleGraph G σ (fun _ ↦ none) := by rfl

@[simp]
theorem toSimpleGraph_toLooped (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) :
    (toLooped G σ).toSimpleGraph = G :=
  LoopedSignedGraph.toSimpleGraph_ofSimpleGraph G σ (fun _ ↦ none)

@[simp]
theorem loopWeight_toLooped (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) (v : V) :
    (toLooped G σ).loopWeight v = 0 := by
  simp [toLooped_def]

theorem edgeSign_toLooped_of_mem {G : SimpleGraph V} {σ : Sym2 V → ℤˣ} {e : Sym2 V}
    (he : e ∈ G.edgeSet) : (toLooped G σ).edgeSign e = σ e :=
  LoopedSignedGraph.edgeSign_ofSimpleGraph_of_mem he

theorem edgeSign_toLooped_of_adj {G : SimpleGraph V} {σ : Sym2 V → ℤˣ} {u v : V}
    (h : G.Adj u v) : (toLooped G σ).edgeSign s(u, v) = σ s(u, v) :=
  edgeSign_toLooped_of_mem (G.mem_edgeSet.mpr h)

/-- The real signed adjacency matrix $A(G, \sigma)$ of a signed simple graph `(G, σ)`. -/
noncomputable def signedAdjMatrix (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) : Matrix V V ℝ :=
  ((toLooped G σ).interactionMatrix).map (Int.cast : ℤ → ℝ)

theorem signedAdjMatrix_def (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) :
    signedAdjMatrix G σ = ((toLooped G σ).interactionMatrix).map (Int.cast : ℤ → ℝ) := by rfl

@[simp]
theorem signedAdjMatrix_apply_of_adj {G : SimpleGraph V} {σ : Sym2 V → ℤˣ} {u v : V}
    (h : G.Adj u v) : signedAdjMatrix G σ u v = ((σ s(u, v) : ℤ) : ℝ) := by
  have h' : (toLooped G σ).toSimpleGraph.Adj u v := by simpa using h
  rw [signedAdjMatrix_def, Matrix.map_apply, LoopedSignedGraph.interactionMatrix_apply,
    LoopedSignedGraph.matrixWeight_eq_edgeSign_of_adj _ h', edgeSign_toLooped_of_adj h]

@[simp]
theorem signedAdjMatrix_apply_of_not_adj {G : SimpleGraph V} {σ : Sym2 V → ℤˣ} {u v : V}
    (h : ¬ G.Adj u v) : signedAdjMatrix G σ u v = 0 := by
  by_cases huv : u = v
  · subst huv
    rw [signedAdjMatrix_def, Matrix.map_apply, LoopedSignedGraph.interactionMatrix_diag,
      loopWeight_toLooped, Int.cast_zero]
  · have h' : ¬ (toLooped G σ).toSimpleGraph.Adj u v := by simpa using h
    rw [signedAdjMatrix_def, Matrix.map_apply, LoopedSignedGraph.interactionMatrix_apply,
      LoopedSignedGraph.matrixWeight_eq_zero_of_ne_of_not_adj _ huv h', Int.cast_zero]

/-- Diagonal entries of $A(G, \sigma)$ vanish since $G$ is loopless. -/
theorem signedAdjMatrix_diag (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) (v : V) :
    signedAdjMatrix G σ v v = 0 :=
  signedAdjMatrix_apply_of_not_adj (G.loopless.irrefl v)

theorem signedAdjMatrix_apply (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) (u v : V) :
    signedAdjMatrix G σ u v =
      @ite _ (G.Adj u v) (Classical.propDecidable _) (((σ s(u, v) : ℤ) : ℝ)) 0 := by
  classical
  by_cases h : G.Adj u v <;> simp [h]

/-- The signed adjacency matrix $A(G, \sigma)$ is symmetric. -/
theorem isSymm_signedAdjMatrix (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) :
    (signedAdjMatrix G σ).IsSymm := by
  ext u v
  rw [Matrix.transpose_apply, signedAdjMatrix_def, Matrix.map_apply, Matrix.map_apply,
    LoopedSignedGraph.interactionMatrix_apply, LoopedSignedGraph.interactionMatrix_apply,
    LoopedSignedGraph.matrixWeight_symm]

/-- Restrict an edge signing `σ : Sym2 V → ℤˣ` to a vertex subset `S : Set V`. -/
def induceSign (σ : Sym2 V → ℤˣ) (S : Set V) : Sym2 S → ℤˣ :=
  fun e ↦ σ (e.map Subtype.val)

theorem induceSign_def (σ : Sym2 V → ℤˣ) (S : Set V) :
    induceSign σ S = fun e ↦ σ (e.map Subtype.val) := by rfl

@[simp]
theorem induceSign_mk (σ : Sym2 V → ℤˣ) (S : Set V) (u v : S) :
    induceSign σ S s(u, v) = σ s(u.1, v.1) := by rfl

@[simp]
theorem signedAdjMatrix_induce (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) (S : Set V) :
    signedAdjMatrix (G.induce S) (induceSign σ S) =
      (signedAdjMatrix G σ).submatrix Subtype.val Subtype.val := by
  ext u v
  by_cases h : G.Adj u.1 v.1 <;> simp [h]

/-- Linear endomorphism `x ↦ A(G, σ) x` on `V → ℝ`, defined without decidable-equality instances. -/
noncomputable def signedAdjLin [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) :
    (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x u := ∑ v : V, signedAdjMatrix G σ u v * x v
  map_add' x y := by
    ext u
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring

@[simp]
theorem signedAdjLin_apply [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) (x : V → ℝ) (u : V) :
    signedAdjLin G σ x u = ∑ v : V, signedAdjMatrix G σ u v * x v := by rfl

/-- The rank $r(G, \sigma)$ of a finite signed simple graph `(G, σ)`, defined as the rank of its
real signed adjacency matrix $A(G, \sigma)$. -/
noncomputable def signedRank [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) : ℕ :=
  (signedAdjMatrix G σ).rank

theorem signedRank_def [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) :
    signedRank G σ = (signedAdjMatrix G σ).rank := by rfl

/-- The nullity $\eta(G, \sigma)$ of a finite signed simple graph `(G, σ)`, defined as the
dimension of the kernel of $A(G, \sigma)$. -/
noncomputable def signedNullity [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (signedAdjLin G σ))

theorem signedNullity_def [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) :
    signedNullity G σ = Module.finrank ℝ (LinearMap.ker (signedAdjLin G σ)) := by rfl

/-- Rank-nullity identity $r(G, \sigma) + \eta(G, \sigma) = |V(G)|$ for a finite signed graph. -/
theorem signedRank_add_signedNullity [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) :
    signedRank G σ + signedNullity G σ = Fintype.card V := by
  classical
  have hlin : signedAdjLin G σ = Matrix.mulVecLin (signedAdjMatrix G σ) := by
    ext x u
    simp [Matrix.mulVec, dotProduct]
  rw [signedRank_def, signedNullity_def, hlin, Matrix.rank]
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (signedAdjMatrix G σ))
  rwa [Module.finrank_pi] at hrn

theorem signedRank_le_card [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) :
    signedRank G σ ≤ Fintype.card V := by
  have h := signedRank_add_signedNullity G σ
  omega

/-- A finite signed simple graph `(G, σ)` is *nonsingular* if $\det A(G, \sigma) \neq 0$. -/
def IsNonsingular [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) : Prop :=
  @Matrix.det V (Classical.decEq V) _ ℝ _ (signedAdjMatrix G σ) ≠ 0

theorem isNonsingular_def [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) :
    IsNonsingular G σ ↔
      @Matrix.det V (Classical.decEq V) _ ℝ _ (signedAdjMatrix G σ) ≠ 0 := by rfl

/-- `(G, σ)` is nonsingular if and only if $r(G, \sigma) = |V(G)|$. -/
theorem isNonsingular_iff_signedRank_eq_card [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) :
    IsNonsingular G σ ↔ signedRank G σ = Fintype.card V := by
  classical
  have hlin : signedAdjLin G σ = Matrix.mulVecLin (signedAdjMatrix G σ) := by
    ext x u
    simp [Matrix.mulVec, dotProduct]
  have hdet_eq : @Matrix.det V (Classical.decEq V) _ ℝ _ (signedAdjMatrix G σ) =
      (signedAdjMatrix G σ).det := by
    congr!
  rw [isNonsingular_def, hdet_eq, signedRank_def]
  constructor
  · exact Matrix.rank_of_det_ne_zero
  · intro hrk hdet
    have hzero : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (signedAdjMatrix G σ))) = 0 := by
      have hsum := signedRank_add_signedNullity G σ
      rw [signedRank_def, hrk, signedNullity_def, hlin] at hsum
      omega
    have hker : LinearMap.ker (Matrix.mulVecLin (signedAdjMatrix G σ)) = ⊥ :=
      Submodule.finrank_eq_zero.mp hzero
    have hinj : Function.Injective (Matrix.mulVecLin (signedAdjMatrix G σ)) :=
      LinearMap.ker_eq_bot.mp hker
    have hunit : IsUnit (signedAdjMatrix G σ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        ((Matrix.mulVec_injective_iff_isUnit).mp hinj)
    exact hunit.ne_zero hdet

/-- `(G, σ)` is nonsingular iff `signedAdjLin G σ` has trivial kernel. -/
theorem isNonsingular_iff_ker_eq_bot [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) :
    IsNonsingular G σ ↔ LinearMap.ker (signedAdjLin G σ) = ⊥ := by
  rw [isNonsingular_iff_signedRank_eq_card]
  have hsum := signedRank_add_signedNullity G σ
  rw [signedNullity_def] at hsum
  rw [← Submodule.finrank_eq_zero (R := ℝ)]
  omega

/-- Positive neighborhood $N_+(v)$ of `v` in `(G, σ)`. -/
def posNeighborSet (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) (v : V) : Set V :=
  {w : V | G.Adj v w ∧ σ s(v, w) = 1}

theorem posNeighborSet_def (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) (v : V) :
    posNeighborSet G σ v = {w : V | G.Adj v w ∧ σ s(v, w) = 1} := by rfl

@[simp]
theorem mem_posNeighborSet_iff {G : SimpleGraph V} {σ : Sym2 V → ℤˣ} {v w : V} :
    w ∈ posNeighborSet G σ v ↔ G.Adj v w ∧ σ s(v, w) = 1 := by rfl

/-- Negative neighborhood $N_-(v)$ of `v` in `(G, σ)`. -/
def negNeighborSet (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) (v : V) : Set V :=
  {w : V | G.Adj v w ∧ σ s(v, w) = -1}

theorem negNeighborSet_def (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) (v : V) :
    negNeighborSet G σ v = {w : V | G.Adj v w ∧ σ s(v, w) = -1} := by rfl

@[simp]
theorem mem_negNeighborSet_iff {G : SimpleGraph V} {σ : Sym2 V → ℤˣ} {v w : V} :
    w ∈ negNeighborSet G σ v ↔ G.Adj v w ∧ σ s(v, w) = -1 := by rfl

theorem posNeighborSet_union_negNeighborSet (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) (v : V) :
    posNeighborSet G σ v ∪ negNeighborSet G σ v = G.neighborSet v := by
  ext w
  simp only [Set.mem_union, mem_posNeighborSet_iff, mem_negNeighborSet_iff, mem_neighborSet]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hadj ↦ ?_⟩
  rcases Int.units_eq_one_or (σ s(v, w)) with h1 | h2
  · exact Or.inl ⟨hadj, h1⟩
  · exact Or.inr ⟨hadj, h2⟩

/-- Product of edge signs $\mathrm{sgn}(w, \sigma) = \prod_{e \in E(w)} \sigma(e)$ along a walk. -/
def walkSign (σ : Sym2 V → ℤˣ) {G : SimpleGraph V} {u v : V} (w : G.Walk u v) : ℤˣ :=
  (w.edges.map σ).prod

theorem walkSign_def (σ : Sym2 V → ℤˣ) {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    walkSign σ w = (w.edges.map σ).prod := by rfl

@[simp]
theorem walkSign_nil (σ : Sym2 V → ℤˣ) {G : SimpleGraph V} (u : V) :
    walkSign σ (Walk.nil : G.Walk u u) = 1 := by rfl

@[simp]
theorem walkSign_cons (σ : Sym2 V → ℤˣ) {G : SimpleGraph V} {u v w : V} (h : G.Adj u v)
    (p : G.Walk v w) : walkSign σ (Walk.cons h p) = σ s(u, v) * walkSign σ p := by rfl

@[simp]
theorem walkSign_append (σ : Sym2 V → ℤˣ) {G : SimpleGraph V} {u v w : V} (p : G.Walk u v)
    (q : G.Walk v w) : walkSign σ (p.append q) = walkSign σ p * walkSign σ q := by
  simp [walkSign_def]

@[simp]
theorem walkSign_reverse (σ : Sym2 V → ℤˣ) {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    walkSign σ p.reverse = walkSign σ p := by
  simp [walkSign_def]

private lemma toLooped_walkSign_eq (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) {u v : V}
    (w : G.Walk u v) :
    (toLooped G σ).walkSign (w.mapLe (toSimpleGraph_toLooped G σ).ge) = walkSign σ w := by
  induction w with
  | nil => rfl
  | @cons a b c hab p ih =>
    simp [Walk.map_cons, edgeSign_toLooped_of_adj hab, ih]

/-- A signed graph `(G, σ)` is *balanced* if every cycle in `G` has positive sign `1`. -/
def IsSignedBalanced (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) : Prop :=
  ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → walkSign σ c = 1

theorem isSignedBalanced_def (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) :
    IsSignedBalanced G σ ↔ ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → walkSign σ c = 1 := by rfl

/-- Agreement between `IsSignedBalanced` and `SimpleGraph.LoopedSignedGraph.IsBalanced`. -/
theorem isSignedBalanced_iff_toLooped (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) :
    IsSignedBalanced G σ ↔ (toLooped G σ).IsBalanced := by
  constructor
  · intro h u c hc
    let c' : G.Walk u u := c.mapLe (toSimpleGraph_toLooped G σ).le
    have hc' : c'.IsCycle := hc.mapLe _
    have hmap : c'.mapLe (toSimpleGraph_toLooped G σ).ge = c := by
      apply Walk.ext_support
      dsimp only [c']
      rw [Walk.support_mapLe_eq_support, Walk.support_mapLe_eq_support]
    rw [← hmap, toLooped_walkSign_eq]
    exact h c' hc'
  · intro h u c hc
    rw [← toLooped_walkSign_eq G σ c]
    exact h _ (hc.mapLe _)

/-- Harary's balance criterion for `(G, σ)`: balanced iff edge signs factor as `χ u * χ v`. -/
theorem isSignedBalanced_iff_exists_coloring (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) :
    IsSignedBalanced G σ ↔ ∃ χ : V → ℤˣ, ∀ ⦃u v : V⦄, G.Adj u v → σ s(u, v) = χ u * χ v := by
  rw [isSignedBalanced_iff_toLooped, LoopedSignedGraph.isBalanced_iff_exists_coloring]
  refine exists_congr fun χ ↦ ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ ?_⟩
  · have huv' : (toLooped G σ).toSimpleGraph.Adj u v := by simpa using huv
    have h1 := h huv'
    rwa [edgeSign_toLooped_of_adj huv] at h1
  · have huv' : G.Adj u v := by simpa using huv
    rw [edgeSign_toLooped_of_adj huv', h huv']

end Core

/-! ### 2. Switching Equivalence, Multiple Vertices, and Reduced Graphs -/

section SwitchingAndReduction

universe u v w

/-- Two signed graphs `(G₁, σ₁)` and `(G₂, σ₂)` are *switching equivalent* if there exist a graph
isomorphism `e : G₁ ≃g G₂` and a vertex signing `χ : V → ℤˣ` transforming `σ₁` into `σ₂`. -/
def IsSwitchingEquiv {V : Type u} {W : Type v} (G₁ : SimpleGraph V) (σ₁ : Sym2 V → ℤˣ)
    (G₂ : SimpleGraph W) (σ₂ : Sym2 W → ℤˣ) : Prop :=
  ∃ (e : G₁ ≃g G₂) (χ : V → ℤˣ),
    ∀ ⦃u v : V⦄, G₁.Adj u v → σ₂ s(e u, e v) = χ u * σ₁ s(u, v) * χ v

theorem isSwitchingEquiv_def {V : Type u} {W : Type v} (G₁ : SimpleGraph V) (σ₁ : Sym2 V → ℤˣ)
    (G₂ : SimpleGraph W) (σ₂ : Sym2 W → ℤˣ) :
    IsSwitchingEquiv G₁ σ₁ G₂ σ₂ ↔
      ∃ (e : G₁ ≃g G₂) (χ : V → ℤˣ),
        ∀ ⦃u v : V⦄, G₁.Adj u v → σ₂ s(e u, e v) = χ u * σ₁ s(u, v) * χ v := by rfl

theorem IsSwitchingEquiv.refl {V : Type u} (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) :
    IsSwitchingEquiv G σ G σ :=
  ⟨Iso.refl, fun _ ↦ 1, fun _ _ _ ↦ by simp⟩

theorem IsSwitchingEquiv.symm {V : Type u} {W : Type v} {G₁ : SimpleGraph V} {σ₁ : Sym2 V → ℤˣ}
    {G₂ : SimpleGraph W} {σ₂ : Sym2 W → ℤˣ} (h : IsSwitchingEquiv G₁ σ₁ G₂ σ₂) :
    IsSwitchingEquiv G₂ σ₂ G₁ σ₁ := by
  rcases h with ⟨e, χ, hχ⟩
  refine ⟨e.symm, fun x ↦ χ (e.symm x), fun x y hxy ↦ ?_⟩
  have hxy' : G₁.Adj (e.symm x) (e.symm y) := (e.symm.map_adj_iff).mpr hxy
  have h1 := hχ hxy'
  rw [RelIso.apply_symm_apply, RelIso.apply_symm_apply] at h1
  have hu : ∀ z : ℤˣ, z * z = 1 := fun z ↦ by
    rcases Int.units_eq_one_or z with hz | hz <;> simp [hz]
  calc σ₁ s(e.symm x, e.symm y)
      = (χ (e.symm x) * χ (e.symm x)) * σ₁ s(e.symm x, e.symm y) *
          (χ (e.symm y) * χ (e.symm y)) := by simp [hu]
    _ = χ (e.symm x) * (χ (e.symm x) * σ₁ s(e.symm x, e.symm y) * χ (e.symm y)) *
          χ (e.symm y) := by ac_rfl
    _ = χ (e.symm x) * σ₂ s(x, y) * χ (e.symm y) := by rw [← h1]

theorem IsSwitchingEquiv.trans {V : Type u} {W : Type v} {U : Type w}
    {G₁ : SimpleGraph V} {σ₁ : Sym2 V → ℤˣ}
    {G₂ : SimpleGraph W} {σ₂ : Sym2 W → ℤˣ} {G₃ : SimpleGraph U} {σ₃ : Sym2 U → ℤˣ}
    (h₁₂ : IsSwitchingEquiv G₁ σ₁ G₂ σ₂) (h₂₃ : IsSwitchingEquiv G₂ σ₂ G₃ σ₃) :
    IsSwitchingEquiv G₁ σ₁ G₃ σ₃ := by
  rcases h₁₂ with ⟨e₁, χ₁, h₁⟩
  rcases h₂₃ with ⟨e₂, χ₂, h₂⟩
  refine ⟨e₁.trans e₂, fun x ↦ χ₂ (e₁ x) * χ₁ x, fun x y hxy ↦ ?_⟩
  have hxy₂ : G₂.Adj (e₁ x) (e₁ y) := e₁.map_adj_iff.mpr hxy
  change σ₃ s(e₂ (e₁ x), e₂ (e₁ y)) = (χ₂ (e₁ x) * χ₁ x) * σ₁ s(x, y) * (χ₂ (e₁ y) * χ₁ y)
  rw [h₂ hxy₂, h₁ hxy]
  ac_rfl

/-- Switching equivalence preserves `signedRank`. -/
theorem IsSwitchingEquiv.signedRank_eq {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {σ₁ : Sym2 V → ℤˣ} {G₂ : SimpleGraph W} {σ₂ : Sym2 W → ℤˣ}
    (h : IsSwitchingEquiv G₁ σ₁ G₂ σ₂) : signedRank G₁ σ₁ = signedRank G₂ σ₂ := by
  classical
  rcases h with ⟨e, χ, hχ⟩
  rw [signedRank_def, signedRank_def]
  let D : Matrix V V ℝ := Matrix.diagonal fun x ↦ ((χ x : ℤ) : ℝ)
  have hmat : (signedAdjMatrix G₂ σ₂).submatrix e.toEquiv e.toEquiv =
      D * signedAdjMatrix G₁ σ₁ * D := by
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, D]
    by_cases hxy : G₁.Adj x y
    · have hxy₂ : G₂.Adj (e x) (e y) := e.map_adj_iff.mpr hxy
      change signedAdjMatrix G₂ σ₂ (e x) (e y) = _
      rw [signedAdjMatrix_apply_of_adj hxy₂, signedAdjMatrix_apply_of_adj hxy, hχ hxy]
      push_cast
      ring
    · have hxy₂ : ¬ G₂.Adj (e x) (e y) := fun hc ↦ hxy (e.map_adj_iff.mp hc)
      change signedAdjMatrix G₂ σ₂ (e x) (e y) = _
      simp [hxy, hxy₂]
  have hD : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun x _ ↦ ?_
    rcases Int.units_eq_one_or (χ x) with h1 | h2
    · simp [h1]
    · simp [h2]
  have hsub : ((signedAdjMatrix G₂ σ₂).submatrix e.toEquiv e.toEquiv).rank =
      (signedAdjMatrix G₂ σ₂).rank :=
    (signedAdjMatrix G₂ σ₂).rank_submatrix e.toEquiv e.toEquiv
  rw [← hsub, hmat, Matrix.rank_mul_eq_left_of_det_ne_zero D _ hD,
    Matrix.rank_mul_eq_right_of_det_ne_zero D _ hD]

private lemma walkSign_switching {V : Type u} {W : Type v} {G₁ : SimpleGraph V}
    {σ₁ : Sym2 V → ℤˣ} {G₂ : SimpleGraph W} {σ₂ : Sym2 W → ℤˣ} (e : G₁ ≃g G₂) (χ : V → ℤˣ)
    (hχ : ∀ ⦃x y : V⦄, G₁.Adj x y → σ₂ s(e x, e y) = χ x * σ₁ s(x, y) * χ y)
    {x y : V} (p : G₁.Walk x y) :
    walkSign σ₂ (p.map e.toHom) = χ x * walkSign σ₁ p * χ y := by
  have hu : ∀ z : ℤˣ, z * z = 1 := fun z ↦ by
    rcases Int.units_eq_one_or z with hz | hz <;> simp [hz]
  induction p with
  | nil => simp [hu]
  | @cons a b c hab q ih =>
    simp only [Walk.map_cons, walkSign_cons]
    change σ₂ s(e a, e b) * walkSign σ₂ (q.map e.toHom) = _
    rw [hχ hab, ih]
    calc (χ a * σ₁ s(a, b) * χ b) * (χ b * walkSign σ₁ q * χ c)
        = χ a * σ₁ s(a, b) * (χ b * χ b) * walkSign σ₁ q * χ c := by ac_rfl
      _ = χ a * (σ₁ s(a, b) * walkSign σ₁ q) * χ c := by simp [hu, mul_assoc]

private lemma isSignedBalanced_of_isSwitchingEquiv {V : Type u} {W : Type v}
    {G₁ : SimpleGraph V} {σ₁ : Sym2 V → ℤˣ} {G₂ : SimpleGraph W} {σ₂ : Sym2 W → ℤˣ}
    (h : IsSwitchingEquiv G₁ σ₁ G₂ σ₂) (hbal : IsSignedBalanced G₂ σ₂) :
    IsSignedBalanced G₁ σ₁ := by
  rcases h with ⟨e, χ, hχ⟩
  intro x c hc
  have hc' : (c.map e.toHom).IsCycle := hc.map e.injective
  have hw := walkSign_switching e χ hχ c
  rw [hbal (c.map e.toHom) hc'] at hw
  have hu : χ x * χ x = 1 := by rcases Int.units_eq_one_or (χ x) with hx | hx <;> simp [hx]
  calc walkSign σ₁ c
      = (χ x * χ x) * walkSign σ₁ c * (χ x * χ x) := by simp [hu]
    _ = χ x * (χ x * walkSign σ₁ c * χ x) * χ x := by ac_rfl
    _ = χ x * 1 * χ x := by rw [← hw]
    _ = 1 := by simp [hu]

/-- Switching equivalence preserves signed balance. -/
theorem IsSwitchingEquiv.isSignedBalanced_iff {V : Type u} {W : Type v}
    {G₁ : SimpleGraph V} {σ₁ : Sym2 V → ℤˣ} {G₂ : SimpleGraph W} {σ₂ : Sym2 W → ℤˣ}
    (h : IsSwitchingEquiv G₁ σ₁ G₂ σ₂) :
    IsSignedBalanced G₁ σ₁ ↔ IsSignedBalanced G₂ σ₂ :=
  ⟨isSignedBalanced_of_isSwitchingEquiv h.symm, isSignedBalanced_of_isSwitchingEquiv h⟩

/-- Vertex `x` is a *multiple* of vertex `y` in `(G, σ)` if `x ≠ y`, $N_G(x) = N_G(y)$, and
there is $k \in \{-1, 1\}$ such that $\sigma(xz) = k\,\sigma(yz)$ for every $z \in N_G(x)$. -/
def IsMultiple {V : Type u} (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) (x y : V) : Prop :=
  x ≠ y ∧ G.neighborSet x = G.neighborSet y ∧
    ∃ k : ℤˣ, ∀ z ∈ G.neighborSet x, σ s(x, z) = k * σ s(y, z)

theorem isMultiple_def {V : Type u} (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) (x y : V) :
    IsMultiple G σ x y ↔
      x ≠ y ∧ G.neighborSet x = G.neighborSet y ∧
        ∃ k : ℤˣ, ∀ z ∈ G.neighborSet x, σ s(x, z) = k * σ s(y, z) := by rfl

/-- A signed graph `(G, σ)` is *multiple-free* if no vertex is a multiple of another. -/
def IsMultipleFree {V : Type u} (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) : Prop :=
  ∀ x y : V, ¬ IsMultiple G σ x y

theorem isMultipleFree_def {V : Type u} (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) :
    IsMultipleFree G σ ↔ ∀ x y : V, ¬ IsMultiple G σ x y := by rfl

/-- Reflexive-transitive closure of deleting a single multiple vertex from `(G, σ)`. -/
inductive ReducesTo {V : Type u} (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) : Set V → Prop where
  /-- Zero deletions keep the full vertex set. -/
  | refl : ReducesTo G σ Set.univ
  /-- Deleting a vertex `x` that is a multiple of `y` in the current induced subgraph. -/
  | step {S : Set V} (hS : ReducesTo G σ S) {x y : S}
      (hxy : IsMultiple (G.induce S) (induceSign σ S) x y) :
      ReducesTo G σ (S \ {x.1})

/-- `S ⊆ V` induces a *reduced graph* of `(G, σ)` if `S` is obtained from `V` by successively
deleting multiple vertices and `(G[S], σ)` is multiple-free. -/
def IsReducedSubgraph {V : Type u} (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) (S : Set V) : Prop :=
  ReducesTo G σ S ∧ IsMultipleFree (G.induce S) (induceSign σ S)

theorem isReducedSubgraph_def {V : Type u} (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) (S : Set V) :
    IsReducedSubgraph G σ S ↔
      ReducesTo G σ S ∧ IsMultipleFree (G.induce S) (induceSign σ S) := by rfl

end SwitchingAndReduction

end Papers.arxiv_2109_02830
