module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monu Kadyan, Bikash Bhattacharjya,
   "Switching equivalence of Hermitian adjacency matrices of mixed graphs",
   arXiv:2103.13632 (revised 2023-02-16), https://arxiv.org/abs/2103.13632. Public domain
   dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_13632.MixedGraphs

import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Automorphism Group Actions and Switching Isomorphism

This module formalizes Section 5 (`main.tex:714-747`) of Monu Kadyan and Bikash Bhattacharjya,
*Switching equivalence of Hermitian adjacency matrices of mixed graphs* (`arXiv:2103.13632`),
developing isomorphisms and automorphisms of Hermitian gain graphs, permutation-matrix and
monomial-matrix characterizations of automorphisms and switching isomorphisms, the decomposition
of
the automorphism group of a mixed graph into directed and undirected parts, and the action of
$\mathrm{Aut}(G_A)$ on switching equivalence classes $\Omega_{\mathcal{M}}(A)$.

## Main declarations

- `Papers.arxiv_2103_13632.IsGainIso`, `Papers.arxiv_2103_13632.gainAut`,
  `Papers.arxiv_2103_13632.permMatrix`,
  `Papers.arxiv_2103_13632.mem_gainAut_iff_permMatrix_comm`: gain-graph isomorphism, gain-graph
  automorphism group $\mathrm{Aut}(G_A^\zeta)$, standard permutation matrices, and the
  commutation identity $\mathrm{Aut}(G_A^\zeta) = \{P \mid P A = A P\}$.
- `Papers.arxiv_2103_13632.IsSwitchingIso`,
  `Papers.arxiv_2103_13632.isSwitchingIso_iff_exists_monomial`: switching isomorphism of gain
  graphs and its monomial-matrix characterization $A = (D(\theta) P)^{-1} B (D(\theta) P)$.
- `Papers.arxiv_2103_13632.graphAut`, `Papers.arxiv_2103_13632.MixedGraph.aut`,
  `Papers.arxiv_2103_13632.MixedGraph.directedGraph`,
  `Papers.arxiv_2103_13632.MixedGraph.directedPart`,
  `Papers.arxiv_2103_13632.MixedGraph.undirectedSubgraph`,
  `Papers.arxiv_2103_13632.MixedGraph.hermitianMatrix_eq_add_parts`,
  `Papers.arxiv_2103_13632.MixedGraph.aut_eq_graphAut_inf_directedPart`,
  `Papers.arxiv_2103_13632.MixedGraph.aut_eq_directedPart_inf_undirectedSubgraph`: mixed-graph
  automorphisms and their intersections with the underlying, directed-part, and undirected-part
  automorphism groups.
- `Papers.arxiv_2103_13632.SameGraphGainSet`,
  `Papers.arxiv_2103_13632.GainSwitchingClasses`,
  `Papers.arxiv_2103_13632.reindexMatrix`,
  `Papers.arxiv_2103_13632.instMulActionGraphAutGainSwitchingClasses`,
  `Papers.arxiv_2103_13632.isSwitchingIso_iff_mem_orbit`: well-defined action of
  $\mathrm{Aut}(G_A)$ on $\Omega_{\mathcal{M}}(A)$ and the orbit characterization of switching
  isomorphism for matrices sharing the same underlying graph.
- `Papers.arxiv_2103_13632.exists_isSwitchingIso_matrixGraph_ne`: concrete counterexample on
  `Fin 3` showing that the hypothesis $G_A = G_B$ cannot be omitted from the orbit theorem.

## Source correspondence

- Gain-graph isomorphism and $\mathrm{Aut}(G_A^\zeta) = \{P \mid PA = AP\}$ (`main.tex:715-717`):
  `IsGainIso`, `gainAut`, `mem_gainAut_iff_permMatrix_comm`.
- Switching isomorphism and $(D(\theta) P)^{-1} B (D(\theta) P)$ (`main.tex:719`):
  `IsSwitchingIso`, `isSwitchingIso_iff_exists_monomial`.
- Mixed-graph decomposition $H(G^\phi) = H(G(S)^\phi) + H(G(E \setminus S))$ (`main.tex:721`):
  `MixedGraph.hermitianMatrix_eq_add_parts`.
- Automorphism intersection lemma (`main.tex:723-727`):
  `MixedGraph.aut_eq_graphAut_inf_directedPart`,
  `MixedGraph.aut_eq_directedPart_inf_undirectedSubgraph`.
- Action of $\mathrm{Aut}(G_A)$ on $\Omega_{\mathcal{M}}(A)$ (`main.tex:729-740`):
  `SameGraphGainSet`, `GainSwitchingClasses`, `IsSwitchingEquiv.reindexMatrix`,
  `instMulActionGraphAutGainSwitchingClasses`.
- Orbit characterization of switching isomorphism (`main.tex:741-747`):
  `isSwitchingIso_iff_mem_orbit`.

## Formalization notes

In `main.tex:741` (`arXiv:2103.13632`, Theorem 5.2), the theorem statement writes "If $A, B \in
\mathcal{H}_n(\Gamma)$, then the gain graphs $G_A^\zeta$ and $G_B^\zeta$ are switching isomorphic
if and only if $[A]$ and $[B]$ belong to the same orbit of $\Omega_{\mathcal{M}}(A)$ under the
action of $\mathrm{Aut}(G_A)$", omitting the hypothesis $G_A = G_B$ ($B \in \mathcal{M}(A)$).
Without $G_A = G_B$, $[B]$ is not an element of $\Omega_{\mathcal{M}}(A)$ (`main.tex:729-730`),
and two isomorphic single-edge graphs on `Fin 3` with distinct edge sets (`{0, 1}` vs `{1, 2}`)
are switching isomorphic while no $f \in \mathrm{Aut}(G_A)$ makes $f(A)$ switching equivalent to
$B$ (`exists_isSwitchingIso_matrixGraph_ne`). Adding `matrixGraph B = matrixGraph A` makes the
equivalence hold cleanly (`isSwitchingIso_iff_mem_orbit`).
-/

public section

namespace Papers.arxiv_2103_13632

open SimpleGraph

open Complex Matrix

section GainIsoAndPermMatrix

variable {V : Type*}

/-- Two matrices `A, B : Matrix V V ℂ` represent *isomorphic gain graphs* (`IsGainIso A B`) if
there is a vertex permutation `f : Equiv.Perm V` such that `B (f u) (f v) = A u v` for all
`u, v : V`. -/
@[expose] def IsGainIso (A B : Matrix V V ℂ) : Prop :=
  ∃ f : Equiv.Perm V, ∀ u v, B (f u) (f v) = A u v

theorem isGainIso_def (A B : Matrix V V ℂ) :
    IsGainIso A B = ∃ f : Equiv.Perm V, ∀ u v, B (f u) (f v) = A u v := rfl

@[simp, grind =]
theorem isGainIso_iff {A B : Matrix V V ℂ} :
    IsGainIso A B ↔ ∃ f : Equiv.Perm V, ∀ u v, B (f u) (f v) = A u v := Iff.rfl

namespace IsGainIso

/-- Gain-graph isomorphism is reflexive. -/
theorem refl (A : Matrix V V ℂ) : IsGainIso A A :=
  ⟨1, fun _ _ ↦ rfl⟩

/-- Gain-graph isomorphism is symmetric. -/
theorem symm {A B : Matrix V V ℂ} (h : IsGainIso A B) : IsGainIso B A := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f⁻¹, fun u v ↦ by simpa using (hf (f⁻¹ u) (f⁻¹ v)).symm⟩

/-- Gain-graph isomorphism is transitive. -/
theorem trans {A B C : Matrix V V ℂ} (h₁ : IsGainIso A B) (h₂ : IsGainIso B C) :
    IsGainIso A C := by
  obtain ⟨f₁, hf₁⟩ := h₁
  obtain ⟨f₂, hf₂⟩ := h₂
  exact ⟨f₂ * f₁, fun u v ↦ (hf₂ (f₁ u) (f₁ v)).trans (hf₁ u v)⟩

end IsGainIso

/-- Gain-graph isomorphism is an equivalence relation on `Matrix V V ℂ`. -/
theorem isGainIso_equivalence : Equivalence (IsGainIso (V := V)) :=
  ⟨IsGainIso.refl, IsGainIso.symm, IsGainIso.trans⟩

/-- The automorphism group $\mathrm{Aut}(G_A^\zeta)$ of the gain graph of `A`, consisting of all
permutations `f : Equiv.Perm V` satisfying `A (f u) (f v) = A u v` for all `u, v : V`. -/
@[expose] def gainAut (A : Matrix V V ℂ) : Subgroup (Equiv.Perm V) where
  carrier := {f : Equiv.Perm V | ∀ u v, A (f u) (f v) = A u v}
  one_mem' _ _ := rfl
  mul_mem' {f g} hf hg u v := (hf (g u) (g v)).trans (hg u v)
  inv_mem' {f} hf u v := by simpa using (hf (f⁻¹ u) (f⁻¹ v)).symm

theorem gainAut_def (A : Matrix V V ℂ) :
    (gainAut A : Set (Equiv.Perm V)) = {f : Equiv.Perm V | ∀ u v, A (f u) (f v) = A u v} := rfl

@[simp, grind =]
theorem mem_gainAut_iff {A : Matrix V V ℂ} {f : Equiv.Perm V} :
    f ∈ gainAut A ↔ ∀ u v, A (f u) (f v) = A u v := Iff.rfl

/-- The standard permutation matrix $P(f)$ associated to `f : Equiv.Perm V`, with `(i, j)` entry
`1` if `i = f j` and `0` otherwise (so $P(f) e_j = e_{f(j)}$). -/
@[expose] def permMatrix [DecidableEq V] (f : Equiv.Perm V) : Matrix V V ℂ :=
  Matrix.of fun i j ↦ if i = f j then 1 else 0

theorem permMatrix_def [DecidableEq V] (f : Equiv.Perm V) :
    permMatrix f = Matrix.of fun i j ↦ if i = f j then 1 else 0 := rfl

@[simp, grind =]
theorem permMatrix_apply [DecidableEq V] (f : Equiv.Perm V) (i j : V) :
    permMatrix f i j = if i = f j then 1 else 0 := rfl

@[simp]
theorem permMatrix_one [DecidableEq V] : permMatrix (1 : Equiv.Perm V) = 1 := by
  ext i j
  simp [permMatrix_apply, Matrix.one_apply]
  rfl

/-- Multiplication of permutation matrices respects group multiplication:
`permMatrix (f * g) = permMatrix f * permMatrix g`. -/
theorem permMatrix_mul [Fintype V] [DecidableEq V] (f g : Equiv.Perm V) :
    permMatrix (f * g) = permMatrix f * permMatrix g := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (g j)]
  · simp [permMatrix_apply]; rfl
  · intro k _ hk
    simp [permMatrix_apply, hk]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

/-- Right inverse identity `permMatrix f * permMatrix f⁻¹ = 1`. -/
theorem permMatrix_mul_inv_self [Fintype V] [DecidableEq V] (f : Equiv.Perm V) :
    permMatrix f * permMatrix f⁻¹ = 1 := by
  rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]

/-- Left inverse identity `permMatrix f⁻¹ * permMatrix f = 1`. -/
theorem permMatrix_inv_mul_self [Fintype V] [DecidableEq V] (f : Equiv.Perm V) :
    permMatrix f⁻¹ * permMatrix f = 1 := by
  rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one]

/-- Matrix inverse of `permMatrix f` equals `permMatrix f⁻¹`. -/
@[simp]
theorem permMatrix_inv [Fintype V] [DecidableEq V] (f : Equiv.Perm V) :
    (permMatrix f)⁻¹ = permMatrix f⁻¹ :=
  Matrix.inv_eq_right_inv (permMatrix_mul_inv_self f)

@[simp]
theorem permMatrix_mul_matrix_apply [Fintype V] [DecidableEq V]
    (f : Equiv.Perm V) (A : Matrix V V ℂ) (i j : V) :
    (permMatrix f * A) i j = A (f⁻¹ i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f⁻¹ i)]
  · simp [permMatrix_apply]
  · intro k _ hk
    have hne : i ≠ f k := fun h ↦ hk (by simpa using congrArg (⇑f⁻¹) h.symm)
    simp [permMatrix_apply, hne]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

@[simp]
theorem matrix_mul_permMatrix_apply [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (f : Equiv.Perm V) (i j : V) :
    (A * permMatrix f) i j = A i (f j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f j)]
  · simp [permMatrix_apply]
  · intro k _ hk
    simp [permMatrix_apply, hk]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

/-- **Permutation-matrix characterization of gain-graph automorphisms**: a permutation `f` belongs
to `gainAut A` if and only if its permutation matrix commutes with `A` (`P A = A P`). -/
theorem mem_gainAut_iff_permMatrix_comm [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (f : Equiv.Perm V) :
    f ∈ gainAut A ↔ permMatrix f * A = A * permMatrix f := by
  rw [mem_gainAut_iff, ← Matrix.ext_iff]
  simp only [permMatrix_mul_matrix_apply, matrix_mul_permMatrix_apply]
  refine ⟨fun h i j ↦ by simpa using (h (f⁻¹ i) j).symm,
    fun h u v ↦ by simpa using (h (f u) v).symm⟩

end GainIsoAndPermMatrix

section SwitchingIsomorphism

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two matrices `A, B` are *switching isomorphic* over `Γ : Subgroup Circle` if `A` is gain-graph
isomorphic to some matrix `C ∈ ℋ_V(Γ)` that is switching equivalent to `B`. -/
@[expose] def IsSwitchingIso (Γ : Subgroup Circle) (A B : Matrix V V ℂ) : Prop :=
  ∃ C, InHermitianGainSet Γ C ∧ IsGainIso A C ∧ IsSwitchingEquiv Γ C B

theorem isSwitchingIso_def (Γ : Subgroup Circle) (A B : Matrix V V ℂ) :
    IsSwitchingIso Γ A B =
      ∃ C, InHermitianGainSet Γ C ∧ IsGainIso A C ∧ IsSwitchingEquiv Γ C B := rfl

@[simp, grind =]
theorem isSwitchingIso_iff {Γ : Subgroup Circle} {A B : Matrix V V ℂ} :
    IsSwitchingIso Γ A B ↔
      ∃ C, InHermitianGainSet Γ C ∧ IsGainIso A C ∧ IsSwitchingEquiv Γ C B := Iff.rfl

private lemma switchMatrix_mul_permMatrix_inv {Γ : Subgroup Circle}
    (θ : V → Γ) (f : Equiv.Perm V) :
    (switchMatrix θ * permMatrix f)⁻¹ = permMatrix f⁻¹ * (switchMatrix θ)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  calc
    switchMatrix θ * permMatrix f * (permMatrix f⁻¹ * (switchMatrix θ)⁻¹)
      = switchMatrix θ * (permMatrix f * permMatrix f⁻¹) * (switchMatrix θ)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [permMatrix_mul_inv_self, mul_one, switchMatrix_mul_inv]

/-- **Monomial-matrix characterization of switching isomorphism**: for `B ∈ ℋ_V(Γ)`, `A` and `B`
are switching isomorphic over `Γ` if and only if there exist `f : Equiv.Perm V` and `θ : V → Γ`
such that `A = (D(θ) P(f))⁻¹ * B * (D(θ) P(f))`. -/
theorem isSwitchingIso_iff_exists_monomial {Γ : Subgroup Circle} {A B : Matrix V V ℂ}
    (hB : InHermitianGainSet Γ B) :
    IsSwitchingIso Γ A B ↔
      ∃ (f : Equiv.Perm V) (θ : V → Γ),
        A = (switchMatrix θ * permMatrix f)⁻¹ * B * (switchMatrix θ * permMatrix f) := by
  constructor
  · rintro ⟨C, -, ⟨f, hf⟩, hCB⟩
    obtain ⟨θ, rfl⟩ := isSwitchingEquiv_def.mp hCB.symm
    refine ⟨f, θ, ?_⟩
    rw [switchMatrix_mul_permMatrix_inv]
    ext u v
    have hassoc :
        permMatrix f⁻¹ * (switchMatrix θ)⁻¹ * B * (switchMatrix θ * permMatrix f) =
          permMatrix f⁻¹ * switchApply θ B * permMatrix f := by
      simp only [switchApply_def, Matrix.mul_assoc]
    rw [hassoc, matrix_mul_permMatrix_apply, permMatrix_mul_matrix_apply, inv_inv]
    exact (hf u v).symm
  · rintro ⟨f, θ, hEq⟩
    refine ⟨switchApply θ B, switchApply_inHermitianGainSet θ hB, ⟨f, fun u v ↦ ?_⟩,
      (IsSwitchingEquiv.symm (isSwitchingEquiv_def.mpr ⟨θ, rfl⟩))⟩
    rw [hEq, switchMatrix_mul_permMatrix_inv]
    have hassoc :
        permMatrix f⁻¹ * (switchMatrix θ)⁻¹ * B * (switchMatrix θ * permMatrix f) =
          permMatrix f⁻¹ * switchApply θ B * permMatrix f := by
      simp only [switchApply_def, Matrix.mul_assoc]
    rw [hassoc, matrix_mul_permMatrix_apply, permMatrix_mul_matrix_apply, inv_inv]

end SwitchingIsomorphism

section MixedGraphAutomorphisms

variable {V : Type*}

/-- The automorphism subgroup $\mathrm{Aut}(G) \le \mathrm{Perm}(V)$ of a simple graph `G`. -/
@[expose] def graphAut (G : SimpleGraph V) : Subgroup (Equiv.Perm V) where
  carrier := {f : Equiv.Perm V | ∀ u v, G.Adj (f u) (f v) ↔ G.Adj u v}
  one_mem' _ _ := Iff.rfl
  mul_mem' {f g} hf hg u v := (hf (g u) (g v)).trans (hg u v)
  inv_mem' {f} hf u v := by simpa using (hf (f⁻¹ u) (f⁻¹ v)).symm

theorem graphAut_def (G : SimpleGraph V) :
    (graphAut G : Set (Equiv.Perm V)) =
      {f : Equiv.Perm V | ∀ u v, G.Adj (f u) (f v) ↔ G.Adj u v} := rfl

@[simp, grind =]
theorem mem_graphAut_iff {G : SimpleGraph V} {f : Equiv.Perm V} :
    f ∈ graphAut G ↔ ∀ u v, G.Adj (f u) (f v) ↔ G.Adj u v := Iff.rfl

/-- Canonical bijection `(G ≃g G) ≃ graphAut G`. -/
@[expose] def graphAutEquiv (G : SimpleGraph V) : (G ≃g G) ≃ graphAut G where
  toFun φ := ⟨φ.toEquiv, fun _ _ ↦ φ.map_rel_iff⟩
  invFun f := ⟨f.1, (f.2 _ _)⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace MixedGraph

variable {G : SimpleGraph V}

/-- The automorphism group $\mathrm{Aut}(G^\phi) \le \mathrm{Perm}(V)$ of a mixed graph `M`,
defined as the automorphism group of its Hermitian adjacency matrix. -/
@[expose] noncomputable def aut (M : MixedGraph G) : Subgroup (Equiv.Perm V) :=
  gainAut M.hermitianMatrix

theorem aut_def (M : MixedGraph G) : M.aut = gainAut M.hermitianMatrix := rfl

/-- A permutation belongs to `M.aut` if and only if it preserves the directed-or-undirected edge
relation `M.rel`. -/
theorem mem_aut_iff (M : MixedGraph G) {f : Equiv.Perm V} :
    f ∈ M.aut ↔ ∀ u v, M.rel (f u) (f v) ↔ M.rel u v := by
  rw [aut_def, mem_gainAut_iff]
  have hrel : ∀ (x y : V),
      M.rel x y ↔ M.hermitianMatrix x y = 1 ∨ M.hermitianMatrix x y = Complex.I := fun x y ↦ by
    rw [hermitianMatrix_apply_eq_one_iff, hermitianMatrix_apply_eq_I_iff]
    exact ⟨fun h ↦ by by_cases h2 : M.rel y x <;> [exact Or.inl ⟨h, h2⟩; exact Or.inr ⟨h, h2⟩],
      fun h ↦ h.elim And.left And.left⟩
  constructor
  · intro hf u v
    rw [hrel (f u) (f v), hrel u v, hf u v]
  · intro hf u v
    by_cases h1 : M.rel u v <;> by_cases h2 : M.rel v u
    · rw [hermitianMatrix_apply_of_both ((hf u v).mpr h1) ((hf v u).mpr h2),
        hermitianMatrix_apply_of_both h1 h2]
    · rw [hermitianMatrix_apply_of_fwd ((hf u v).mpr h1) (mt (hf v u).mp h2),
        hermitianMatrix_apply_of_fwd h1 h2]
    · rw [hermitianMatrix_apply_of_bwd (mt (hf u v).mp h1) ((hf v u).mpr h2),
        hermitianMatrix_apply_of_bwd h1 h2]
    · have hn1 : ¬ G.Adj u v := by rw [← M.underlying_iff]; exact not_or.mpr ⟨h1, h2⟩
      have hn2 : ¬ G.Adj (f u) (f v) := by
        rw [← M.underlying_iff]
        exact not_or.mpr ⟨mt (hf u v).mp h1, mt (hf v u).mp h2⟩
      rw [hermitianMatrix_apply_of_not_adj hn2, hermitianMatrix_apply_of_not_adj hn1]

/-- The simple graph $G(S)$ on `V` formed by the directed edges of `M : MixedGraph G`. -/
@[expose] def directedGraph (M : MixedGraph G) : SimpleGraph V where
  Adj u v := M.IsDirectedEdge u v ∨ M.IsDirectedEdge v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ h.elim (fun h1 ↦ M.loopless u h1.1) (fun h1 ↦ M.loopless u h1.1)⟩

@[simp, grind =]
theorem directedGraph_adj (M : MixedGraph G) (u v : V) :
    M.directedGraph.Adj u v ↔
      M.IsDirectedEdge u v ∨ M.IsDirectedEdge v u := by rfl

/-- The purely directed mixed graph $G(S)^\phi$ on `M.directedGraph` retaining all directed edges
of `M`. -/
@[expose] def directedPart (M : MixedGraph G) : MixedGraph M.directedGraph where
  edgeSet := {p | M.IsDirectedEdge p.1 p.2}
  underlying_iff' _ _ := Iff.rfl

@[simp, grind =]
theorem directedPart_rel (M : MixedGraph G) (u v : V) :
    M.directedPart.rel u v ↔ M.IsDirectedEdge u v := by rfl

/-- The simple graph $G(E \setminus S)$ on `V` formed by the undirected edges of `M`. -/
@[expose] def undirectedSubgraph (M : MixedGraph G) : SimpleGraph V where
  Adj u v := M.IsUndirectedEdge u v
  symm := ⟨fun _ _ h ↦ ⟨h.2, h.1⟩⟩
  loopless := ⟨fun u h ↦ M.loopless u h.1⟩

@[simp, grind =]
theorem undirectedSubgraph_adj (M : MixedGraph G) (u v : V) :
    M.undirectedSubgraph.Adj u v ↔ M.IsUndirectedEdge u v := by rfl

/-- Decomposition of the Hermitian adjacency matrix into directed and undirected parts:
$H(G^\phi) = H(G(S)^\phi) + H(G(E \setminus S))$. -/
theorem hermitianMatrix_eq_add_parts (M : MixedGraph G) :
    M.hermitianMatrix =
      M.directedPart.hermitianMatrix + (undirected M.undirectedSubgraph).hermitianMatrix := by
  ext u v
  rw [Matrix.add_apply]
  by_cases h1 : M.rel u v <;> by_cases h2 : M.rel v u
  · have hnd : ¬ M.directedGraph.Adj u v := by
      simp [directedGraph_adj, isDirectedEdge_iff, h1, h2]
    have hud : M.undirectedSubgraph.Adj u v := ⟨h1, h2⟩
    rw [hermitianMatrix_apply_of_both h1 h2, hermitianMatrix_apply_of_not_adj hnd,
      hermitianMatrix_apply_of_both (M := undirected M.undirectedSubgraph) hud hud.symm, zero_add]
  · have hd1 : M.directedPart.rel u v := ⟨h1, h2⟩
    have hd2 : ¬ M.directedPart.rel v u := fun h ↦ h2 h.1
    have hnu : ¬ M.undirectedSubgraph.Adj u v := fun h ↦ h2 h.2
    rw [hermitianMatrix_apply_of_fwd h1 h2, hermitianMatrix_apply_of_fwd hd1 hd2,
      hermitianMatrix_apply_of_not_adj hnu, add_zero]
  · have hd1 : ¬ M.directedPart.rel u v := fun h ↦ h1 h.1
    have hd2 : M.directedPart.rel v u := ⟨h2, h1⟩
    have hnu : ¬ M.undirectedSubgraph.Adj u v := fun h ↦ h1 h.1
    rw [hermitianMatrix_apply_of_bwd h1 h2, hermitianMatrix_apply_of_bwd hd1 hd2,
      hermitianMatrix_apply_of_not_adj hnu, add_zero]
  · have hnG : ¬ G.Adj u v := by rw [← M.underlying_iff]; exact not_or.mpr ⟨h1, h2⟩
    have hnd : ¬ M.directedGraph.Adj u v := by
      simp [directedGraph_adj, isDirectedEdge_iff, h1, h2]
    have hnu : ¬ M.undirectedSubgraph.Adj u v := fun h ↦ h1 h.1
    rw [hermitianMatrix_apply_of_not_adj hnG, hermitianMatrix_apply_of_not_adj hnd,
      hermitianMatrix_apply_of_not_adj hnu, add_zero]

/-- **Automorphism intersection identity (first form)**:
$\mathrm{Aut}(G^\phi) = \mathrm{Aut}(G) \cap \mathrm{Aut}(G(S)^\phi)$. -/
theorem aut_eq_graphAut_inf_directedPart (M : MixedGraph G) :
    M.aut = graphAut G ⊓ M.directedPart.aut := by
  ext f
  simp only [Subgroup.mem_inf, mem_aut_iff, mem_graphAut_iff, directedPart_rel,
    isDirectedEdge_iff]
  constructor
  · intro hf
    refine ⟨fun u v ↦ ?_, fun u v ↦ by rw [hf u v, hf v u]⟩
    rw [← M.underlying_iff, ← M.underlying_iff, hf u v, hf v u]
  · rintro ⟨hG, hD⟩ u v
    have hrel_iff : ∀ x y, M.rel x y ↔ G.Adj x y ∧ ¬ (M.rel y x ∧ ¬ M.rel x y) := fun x y ↦ by
      rw [← M.underlying_iff]
      tauto
    rw [hrel_iff (f u) (f v), hrel_iff u v, hG u v, hD v u]

/-- **Automorphism intersection identity (second form)**:
$\mathrm{Aut}(G^\phi) = \mathrm{Aut}(G(S)^\phi) \cap \mathrm{Aut}(G(E \setminus S))$. -/
theorem aut_eq_directedPart_inf_undirectedSubgraph (M : MixedGraph G) :
    M.aut = M.directedPart.aut ⊓ graphAut M.undirectedSubgraph := by
  ext f
  simp only [Subgroup.mem_inf, mem_aut_iff, mem_graphAut_iff, directedPart_rel,
    undirectedSubgraph_adj, isDirectedEdge_iff, isUndirectedEdge_iff]
  constructor
  · intro hf
    exact ⟨fun u v ↦ by rw [hf u v, hf v u], fun u v ↦ by rw [hf u v, hf v u]⟩
  · rintro ⟨hD, hU⟩ u v
    have hrel_iff : ∀ x y, M.rel x y ↔ (M.rel x y ∧ ¬ M.rel y x) ∨ (M.rel x y ∧ M.rel y x) :=
      fun x y ↦ by by_cases h : M.rel y x <;> tauto
    rw [hrel_iff (f u) (f v), hrel_iff u v, hD u v, hU u v]

end MixedGraph

end MixedGraphAutomorphisms

section ReindexMatrix

variable {V : Type*}

/-- Reindexing a matrix `B` along a vertex permutation `f` (`(f(B))_{uv} = B_{f(u), f(v)}`). -/
@[expose] def reindexMatrix (f : Equiv.Perm V) (B : Matrix V V ℂ) : Matrix V V ℂ :=
  Matrix.of fun u v ↦ B (f u) (f v)

theorem reindexMatrix_def (f : Equiv.Perm V) (B : Matrix V V ℂ) :
    reindexMatrix f B = Matrix.of fun u v ↦ B (f u) (f v) := rfl

@[simp, grind =]
theorem reindexMatrix_apply (f : Equiv.Perm V) (B : Matrix V V ℂ) (u v : V) :
    reindexMatrix f B u v = B (f u) (f v) := rfl

@[simp]
theorem reindexMatrix_one (B : Matrix V V ℂ) : reindexMatrix 1 B = B := by
  ext u v; rfl

theorem reindexMatrix_reindexMatrix (f g : Equiv.Perm V) (B : Matrix V V ℂ) :
    reindexMatrix f (reindexMatrix g B) = reindexMatrix (g * f) B := by
  ext u v; rfl

/-- Reindexing preserves membership in `InHermitianGainSet Γ`. -/
theorem reindexMatrix_inHermitianGainSet {Γ : Subgroup Circle} {B : Matrix V V ℂ}
    (f : Equiv.Perm V) (hB : InHermitianGainSet Γ B) :
    InHermitianGainSet Γ (reindexMatrix f B) :=
  inHermitianGainSet_iff.mpr
    ⟨Matrix.ext fun u v ↦ by simp [Matrix.conjTranspose_apply, hB.isHermitian.apply],
      fun v ↦ hB.diag_eq_zero (f v), fun u v ↦ hB.entry_eq_zero_or_mem (f u) (f v)⟩

/-- If `f ∈ graphAut (matrixGraph A)` and `matrixGraph B = matrixGraph A`, then
`matrixGraph (reindexMatrix f B) = matrixGraph A`. -/
theorem matrixGraph_reindexMatrix_eq {Γ : Subgroup Circle} {A B : Matrix V V ℂ}
    (hB : InHermitianGainSet Γ B) (hG : matrixGraph B = matrixGraph A)
    {f : Equiv.Perm V} (hf : f ∈ graphAut (matrixGraph A)) :
    matrixGraph (reindexMatrix f B) = matrixGraph A := by
  ext u v
  rw [(reindexMatrix_inHermitianGainSet f hB).matrixGraph_adj_iff, reindexMatrix_apply,
    ← hB.matrixGraph_adj_iff, hG]
  exact (mem_graphAut_iff.mp hf) u v

/-- The set $\mathcal{M}(A)$ of matrices `B ∈ ℋ_V(Γ)` sharing the same underlying simple graph as
`A` (`matrixGraph B = matrixGraph A`). -/
abbrev SameGraphGainSet (Γ : Subgroup Circle) (A : Matrix V V ℂ) : Type _ :=
  {B : Matrix V V ℂ // InHermitianGainSet Γ B ∧ matrixGraph B = matrixGraph A}

end ReindexMatrix

section OrbitActionAndSwitchingIso

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Reindexing preserves switching equivalence: if `B` and `C` are switching equivalent over `Γ`,
then `reindexMatrix f B` and `reindexMatrix f C` are switching equivalent over `Γ`. -/
theorem IsSwitchingEquiv.reindexMatrix {Γ : Subgroup Circle} {B C : Matrix V V ℂ}
    (f : Equiv.Perm V) (h : IsSwitchingEquiv Γ B C) :
    IsSwitchingEquiv Γ (Papers.arxiv_2103_13632.reindexMatrix f B)
      (Papers.arxiv_2103_13632.reindexMatrix f C) := by
  rw [isSwitchingEquiv_iff_entrywise] at h ⊢
  obtain ⟨θ, hθ⟩ := h
  exact ⟨fun u ↦ θ (f u), fun u v ↦ hθ (f u) (f v)⟩

/-- Setoid of switching equivalence on `SameGraphGainSet Γ A`. -/
@[expose] def sameGraphSwitchingSetoid (Γ : Subgroup Circle) (A : Matrix V V ℂ) :
    Setoid (SameGraphGainSet Γ A) where
  r B₁ B₂ := IsSwitchingEquiv Γ B₁.1 B₂.1
  iseqv := ⟨fun B ↦ IsSwitchingEquiv.refl B.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The quotient $\Omega_{\mathcal{M}}(A)$ of switching equivalence classes in $\mathcal{M}(A)$. -/
abbrev GainSwitchingClasses (Γ : Subgroup Circle) (A : Matrix V V ℂ) : Type _ :=
  Quotient (sameGraphSwitchingSetoid Γ A)

/-- Quotient constructor `[B] ∈ Ω_ℳ(A)` for `B : SameGraphGainSet Γ A`. -/
@[expose] def gainSwitchingClassMk {Γ : Subgroup Circle} {A : Matrix V V ℂ}
    (B : SameGraphGainSet Γ A) : GainSwitchingClasses Γ A :=
  Quotient.mk (sameGraphSwitchingSetoid Γ A) B

/-- Left group action of `graphAut (matrixGraph A)` on `GainSwitchingClasses Γ A`, acting on
representatives via `g • [B] = [reindexMatrix g⁻¹ B]`. -/
noncomputable instance instMulActionGraphAutGainSwitchingClasses
    (Γ : Subgroup Circle) (A : Matrix V V ℂ) :
    MulAction (graphAut (matrixGraph A)) (GainSwitchingClasses Γ A) where
  smul g := Quotient.map'
    (fun B ↦ ⟨reindexMatrix g.1⁻¹ B.1, reindexMatrix_inHermitianGainSet g.1⁻¹ B.2.1,
      matrixGraph_reindexMatrix_eq B.2.1 B.2.2 (Subgroup.inv_mem _ g.2)⟩)
    (fun _ _ h ↦ h.reindexMatrix g.1⁻¹)
  one_smul q := Quotient.inductionOn q fun B ↦
    Quotient.sound (show IsSwitchingEquiv Γ (reindexMatrix (1 : Equiv.Perm V)⁻¹ B.1) B.1 by
      simpa using IsSwitchingEquiv.refl B.1)
  mul_smul g₁ g₂ q := Quotient.inductionOn q fun B ↦
    Quotient.sound (show IsSwitchingEquiv Γ (reindexMatrix (g₁.1 * g₂.1)⁻¹ B.1)
      (reindexMatrix g₁.1⁻¹ (reindexMatrix g₂.1⁻¹ B.1)) by
      rw [reindexMatrix_reindexMatrix, _root_.mul_inv_rev]
      exact IsSwitchingEquiv.refl _)

@[simp]
theorem smul_gainSwitchingClassMk {Γ : Subgroup Circle} {A : Matrix V V ℂ}
    (g : graphAut (matrixGraph A)) (B : SameGraphGainSet Γ A) :
    g • gainSwitchingClassMk B =
      gainSwitchingClassMk ⟨reindexMatrix g.1⁻¹ B.1,
        reindexMatrix_inHermitianGainSet g.1⁻¹ B.2.1,
        matrixGraph_reindexMatrix_eq B.2.1 B.2.2 (Subgroup.inv_mem _ g.2)⟩ := rfl

/-- Orbit membership in `GainSwitchingClasses Γ A` under `graphAut (matrixGraph A)` expressed via
`reindexMatrix f`. -/
theorem mem_orbit_gainSwitchingClasses_iff {Γ : Subgroup Circle} {A : Matrix V V ℂ}
    (X Y : SameGraphGainSet Γ A) :
    gainSwitchingClassMk Y ∈
        MulAction.orbit (graphAut (matrixGraph A)) (gainSwitchingClassMk X) ↔
      ∃ f ∈ graphAut (matrixGraph A), IsSwitchingEquiv Γ (reindexMatrix f X.1) Y.1 := by
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    rw [smul_gainSwitchingClassMk] at hg
    exact ⟨g.1⁻¹, Subgroup.inv_mem _ g.2, Quotient.exact hg⟩
  · rintro ⟨f, hf, hsw⟩
    refine ⟨⟨f⁻¹, Subgroup.inv_mem _ hf⟩, ?_⟩
    rw [smul_gainSwitchingClassMk]
    apply Quotient.sound
    change IsSwitchingEquiv Γ (reindexMatrix f⁻¹⁻¹ X.1) Y.1
    simpa [inv_inv] using hsw

/-- **Orbit characterization of switching isomorphism**: for matrices `A, B ∈ ℋ_V(Γ)` sharing the
same underlying simple graph (`matrixGraph B = matrixGraph A`), the gain graphs of `A` and `B` are
switching isomorphic over `Γ` if and only if `[A]` and `[B]` belong to the same orbit of
`GainSwitchingClasses Γ A` under `graphAut (matrixGraph A)`. -/
theorem isSwitchingIso_iff_mem_orbit {Γ : Subgroup Circle} {A B : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A) (hB : InHermitianGainSet Γ B)
    (hG : matrixGraph B = matrixGraph A) :
    IsSwitchingIso Γ A B ↔
      gainSwitchingClassMk (Γ := Γ) (A := A) ⟨B, hB, hG⟩ ∈
        MulAction.orbit (graphAut (matrixGraph A))
          (gainSwitchingClassMk (Γ := Γ) (A := A) ⟨A, hA, rfl⟩) := by
  rw [mem_orbit_gainSwitchingClasses_iff]
  constructor
  · rintro ⟨C, hC, ⟨f, hf⟩, hCB⟩
    have hC_eq : C = reindexMatrix f⁻¹ A := by
      ext u v
      simpa using hf (f⁻¹ u) (f⁻¹ v)
    have hCG : matrixGraph C = matrixGraph A := hCB.matrixGraph_eq.trans hG
    have hfinv : f⁻¹ ∈ graphAut (matrixGraph A) := by
      rw [mem_graphAut_iff]
      intro u v
      rw [hA.matrixGraph_adj_iff, ← reindexMatrix_apply f⁻¹ A u v, ← hC_eq,
        ← hC.matrixGraph_adj_iff, hCG]
    exact ⟨f⁻¹, hfinv, hC_eq ▸ hCB⟩
  · rintro ⟨f, _, hsw⟩
    exact ⟨reindexMatrix f A, reindexMatrix_inHermitianGainSet f hA,
      ⟨f⁻¹, fun u v ↦ by simp⟩, hsw⟩

/-- Adjacency matrix of the single-edge graph `{0, 1}` on `Fin 3`. -/
def edge01Matrix : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 1 | 1, 0 => 1
    | _, _ => 0

/-- Adjacency matrix of the single-edge graph `{1, 2}` on `Fin 3`. -/
def edge12Matrix : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 2 | 2, 1 => 1
    | _, _ => 0

/-- **Sharpness witness for `isSwitchingIso_iff_mem_orbit`**: for every gain subgroup
`Γ : Subgroup Circle`, `edge01Matrix` and `edge12Matrix` on `Fin 3` both belong to `ℋ_3(Γ)` and
are switching isomorphic, yet `matrixGraph edge12Matrix ≠ matrixGraph edge01Matrix` and no
automorphism `f ∈ graphAut (matrixGraph edge01Matrix)` makes `reindexMatrix f edge01Matrix`
switching equivalent to `edge12Matrix`. -/
theorem exists_isSwitchingIso_matrixGraph_ne (Γ : Subgroup Circle) :
    InHermitianGainSet Γ edge01Matrix ∧
      InHermitianGainSet Γ edge12Matrix ∧
      IsSwitchingIso Γ edge01Matrix edge12Matrix ∧
      matrixGraph edge12Matrix ≠ matrixGraph edge01Matrix ∧
      ¬ ∃ f ∈ graphAut (matrixGraph edge01Matrix),
        IsSwitchingEquiv Γ (reindexMatrix f edge01Matrix) edge12Matrix := by
  have h01 : InHermitianGainSet Γ edge01Matrix := by
    refine inHermitianGainSet_iff.mpr
      ⟨?_, fun v ↦ by fin_cases v <;> simp [edge01Matrix], fun u v ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [edge01Matrix]
    · fin_cases u <;> fin_cases v <;>
        [exact Or.inl rfl; exact Or.inr ⟨1, rfl⟩; exact Or.inl rfl;
         exact Or.inr ⟨1, rfl⟩; exact Or.inl rfl; exact Or.inl rfl;
         exact Or.inl rfl; exact Or.inl rfl; exact Or.inl rfl]
  have h12 : InHermitianGainSet Γ edge12Matrix := by
    refine inHermitianGainSet_iff.mpr
      ⟨?_, fun v ↦ by fin_cases v <;> simp [edge12Matrix], fun u v ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [edge12Matrix]
    · fin_cases u <;> fin_cases v <;>
        [exact Or.inl rfl; exact Or.inl rfl; exact Or.inl rfl;
         exact Or.inl rfl; exact Or.inl rfl; exact Or.inr ⟨1, rfl⟩;
         exact Or.inl rfl; exact Or.inr ⟨1, rfl⟩; exact Or.inl rfl]
  have hiso : IsGainIso edge01Matrix edge12Matrix := by
    have hs1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
    refine ⟨Equiv.swap 0 2, fun u v ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp [edge01Matrix, edge12Matrix, hs1]
  have hsw_iso : IsSwitchingIso Γ edge01Matrix edge12Matrix :=
    ⟨edge12Matrix, h12, hiso, IsSwitchingEquiv.refl _⟩
  have hneG : matrixGraph edge12Matrix ≠ matrixGraph edge01Matrix := by
    intro hEq
    have hadj : (matrixGraph edge12Matrix).Adj 1 2 :=
      h12.matrixGraph_adj_iff.mpr (by simp [edge12Matrix])
    rw [hEq, h01.matrixGraph_adj_iff] at hadj
    exact hadj (by simp [edge01Matrix])
  refine ⟨h01, h12, hsw_iso, hneG, ?_⟩
  rintro ⟨f, hf, hsw⟩
  have hG1 := matrixGraph_reindexMatrix_eq h01 rfl hf
  exact hneG (hsw.matrixGraph_eq.symm.trans hG1)

end OrbitActionAndSwitchingIso

attribute [nolint defsWithUnderscore] GainSwitchingClasses IsGainIso IsSwitchingIso MixedGraph.aut
  MixedGraph.directedGraph MixedGraph.directedPart MixedGraph.undirectedSubgraph SameGraphGainSet
  edge01Matrix edge12Matrix gainAut gainSwitchingClassMk graphAut graphAutEquiv
  instMulActionGraphAutGainSwitchingClasses permMatrix reindexMatrix sameGraphSwitchingSetoid

end Papers.arxiv_2103_13632

