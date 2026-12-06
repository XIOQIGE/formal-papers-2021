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

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import Papers.arxiv_2103_13632.Cospectrality
public import Papers.arxiv_2103_13632.CycleCounting
public import Papers.arxiv_2103_13632.Foundations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Mixed Graphs, Switching Equivalence Classes, and Cyclomatic Bounds

This module formalizes the first half of Section 3 (`main.tex:403-430`) together with the mixed
graph preliminaries from Section 1 (`main.tex:88-105`) of Monu Kadyan and Bikash Bhattacharjya,
*Switching equivalence of Hermitian adjacency matrices of mixed graphs* (`arXiv:2103.13632`),
developing mixed graphs $\mathcal{M}(G)$ with gains in the fourth-roots subgroup
$\Gamma_4 = \{1, -1, \mathbf{i}, -\mathbf{i}\} \le \mathbb{T}$, their Hermitian adjacency
matrices,
switching equivalence classes $\Omega_{\mathcal{M}}(G)$, the cospectrality characterization of
balanced mixed graphs, and sharp bounds on $|\Omega_{\mathcal{M}}(G)|$ in terms of the cyclomatic
number.

## Main declarations

- `Papers.arxiv_2103_13632.fourthRootsSubgroup`, `Papers.arxiv_2103_13632.fourthRootCircle`,
  `Papers.arxiv_2103_13632.fourthRootEquiv`,
  `Papers.arxiv_2103_13632.card_fourthRootsSubgroup`:
  the fourth-roots subgroup $\Gamma_4 = \{1, -1, \mathbf{i}, -\mathbf{i}\}$ of the unit circle.
- `Papers.arxiv_2103_13632.MixedGraph`, `Papers.arxiv_2103_13632.MixedGraph.undirected`,
  `Papers.arxiv_2103_13632.MixedGraph.hermitianMatrix`,
  `Papers.arxiv_2103_13632.MixedGraph.ofHermitianMatrix`,
  `Papers.arxiv_2103_13632.MixedGraph.edgeGainEquiv`,
  `Papers.arxiv_2103_13632.MixedGraph.card_eq_three_pow`: mixed graphs on a base simple graph
  `G`, their Hermitian adjacency matrices, canonical bijection with `{1, i, -i}^{E(G)}`, and
  cardinality `3 ^ |E(G)|`.
- `Papers.arxiv_2103_13632.MixedGraph.IsSwitchingEquiv`,
  `Papers.arxiv_2103_13632.MixedGraph.switchingSetoid`,
  `Papers.arxiv_2103_13632.SwitchingClasses`,
  `Papers.arxiv_2103_13632.MixedGraph.switchingClass`,
  `Papers.arxiv_2103_13632.MixedGraph.IsBalanced`,
  `Papers.arxiv_2103_13632.MixedGraph.IsNegative`,
  `Papers.arxiv_2103_13632.MixedGraph.IsImaginary`: switching equivalence on mixed graphs and
  balanced, negative, and imaginary mixed graphs.
- `Papers.arxiv_2103_13632.MixedGraph.isSwitchingEquiv_iff_forall_fundamentalCycle`:
  fundamental-cycle characterization of switching equivalence on mixed graphs.
- `Papers.arxiv_2103_13632.MixedGraph.isBalanced_iff_isCospectral_undirected`,
  `Papers.arxiv_2103_13632.MixedGraph.isBalanced_iff_isCospectral_adjMatrix`: characterization
  of
  balanced mixed graphs via cospectrality with the underlying undirected graph.
- `Papers.arxiv_2103_13632.three_pow_cyclomaticNumber_le_card_switchingClasses`,
  `Papers.arxiv_2103_13632.card_switchingClasses_le_four_pow_cyclomaticNumber`,
  `Papers.arxiv_2103_13632.card_switchingClasses_eq_four_pow_of_two_private_edges`: lower and
  upper bounds on $|\Omega_{\mathcal{M}}(G)|$ and equality under the two-private-edge condition.

## Source correspondence

- Section 1 (`main.tex:88-105`): `MixedGraph`, `MixedGraph.hermitianMatrix`,
  `MixedGraph.edgeGainEquiv`, `MixedGraph.card_eq_three_pow`.
- Section 3 (`main.tex:404-407`): `MixedGraph.IsSwitchingEquiv`, `SwitchingClasses`,
  `MixedGraph.switchingClass`, `MixedGraph.IsBalanced`, `MixedGraph.IsNegative`,
  `MixedGraph.IsImaginary`.
- Theorem 3.1 (`main.tex:411-413`):
  `MixedGraph.isSwitchingEquiv_iff_forall_fundamentalCycle`.
- Theorem 3.2 (`main.tex:416-420`):
  `MixedGraph.isBalanced_iff_isCospectral_undirected`,
  `MixedGraph.isBalanced_iff_isCospectral_adjMatrix`.
- Theorem 3.3 (`main.tex:423-430`):
  `three_pow_cyclomaticNumber_le_card_switchingClasses`,
  `card_switchingClasses_le_four_pow_cyclomaticNumber`,
  `card_switchingClasses_eq_four_pow_of_two_private_edges`.
-/

public section

namespace Papers.arxiv_2103_13632

open SimpleGraph

open Complex Matrix

section FourthRootsSubgroup

private lemma complex_ne_of_im_ne {a b : ℂ} (h : a.im ≠ b.im) : a ≠ b :=
  fun hab ↦ h (congrArg Complex.im hab)

/-- The imaginary unit `i` as an element of the unit circle `Circle`. -/
@[expose] def circleI : Circle :=
  ⟨Complex.I, by simp [Submonoid.unitSphere]⟩

@[simp]
theorem coe_circleI : (circleI : ℂ) = Complex.I :=
  rfl

/-- The fourth-roots-of-unity subgroup $\Gamma_4 = \{1, -1, \mathbf{i}, -\mathbf{i}\}$ of the
unit circle `Circle`. -/
@[expose] def fourthRootsSubgroup : Subgroup Circle where
  carrier := {z : Circle | (z : ℂ) = 1 ∨ (z : ℂ) = -1 ∨ (z : ℂ) = Complex.I ∨
    (z : ℂ) = -Complex.I}
  one_mem' := Or.inl Circle.coe_one
  mul_mem' := by
    intro a b ha hb
    change (a : ℂ) = 1 ∨ (a : ℂ) = -1 ∨ (a : ℂ) = Complex.I ∨ (a : ℂ) = -Complex.I at ha
    change (b : ℂ) = 1 ∨ (b : ℂ) = -1 ∨ (b : ℂ) = Complex.I ∨ (b : ℂ) = -Complex.I at hb
    change ((a * b : Circle) : ℂ) = 1 ∨ ((a * b : Circle) : ℂ) = -1 ∨
      ((a * b : Circle) : ℂ) = Complex.I ∨ ((a * b : Circle) : ℂ) = -Complex.I
    rw [Circle.coe_mul]
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
      simp [ha, hb]
  inv_mem' := by
    intro a ha
    change (a : ℂ) = 1 ∨ (a : ℂ) = -1 ∨ (a : ℂ) = Complex.I ∨ (a : ℂ) = -Complex.I at ha
    change ((a⁻¹ : Circle) : ℂ) = 1 ∨ ((a⁻¹ : Circle) : ℂ) = -1 ∨
      ((a⁻¹ : Circle) : ℂ) = Complex.I ∨ ((a⁻¹ : Circle) : ℂ) = -Complex.I
    rw [Circle.coe_inv_eq_conj]
    rcases ha with ha | ha | ha | ha <;> simp [ha]

theorem fourthRootsSubgroup_def {z : Circle} :
    z ∈ fourthRootsSubgroup ↔
      (z : ℂ) = 1 ∨ (z : ℂ) = -1 ∨ (z : ℂ) = Complex.I ∨ (z : ℂ) = -Complex.I :=
  Iff.rfl

@[simp, grind =]
theorem mem_fourthRootsSubgroup {z : Circle} :
    z ∈ fourthRootsSubgroup ↔
      (z : ℂ) = 1 ∨ (z : ℂ) = -1 ∨ (z : ℂ) = Complex.I ∨ (z : ℂ) = -Complex.I :=
  Iff.rfl

/-- `-1` belongs to `fourthRootsSubgroup`. -/
theorem neg_one_mem_fourthRootsSubgroup : (-1 : Circle) ∈ fourthRootsSubgroup := by
  simp [mem_fourthRootsSubgroup]

/-- `circleI` belongs to `fourthRootsSubgroup`. -/
theorem circleI_mem_fourthRootsSubgroup : circleI ∈ fourthRootsSubgroup := by
  simp [mem_fourthRootsSubgroup]

/-- `-circleI` belongs to `fourthRootsSubgroup`. -/
theorem neg_circleI_mem_fourthRootsSubgroup : -circleI ∈ fourthRootsSubgroup := by
  simp [mem_fourthRootsSubgroup]

/-- Map from `Fin 4` to `fourthRootsSubgroup` matching `fourthRoot` (`0 ↦ 1`, `1 ↦ -1`, `2 ↦ i`,
`3 ↦ -i`). -/
@[expose] noncomputable def fourthRootCircle : Fin 4 → fourthRootsSubgroup
  | 0 => 1
  | 1 => ⟨-1, neg_one_mem_fourthRootsSubgroup⟩
  | 2 => ⟨circleI, circleI_mem_fourthRootsSubgroup⟩
  | 3 => ⟨-circleI, neg_circleI_mem_fourthRootsSubgroup⟩

theorem fourthRootCircle_def (k : Fin 4) :
    fourthRootCircle k = match k with
      | 0 => 1
      | 1 => ⟨-1, neg_one_mem_fourthRootsSubgroup⟩
      | 2 => ⟨circleI, circleI_mem_fourthRootsSubgroup⟩
      | 3 => ⟨-circleI, neg_circleI_mem_fourthRootsSubgroup⟩ :=
  rfl

@[simp, grind =]
theorem coe_fourthRootCircle (k : Fin 4) :
    ((fourthRootCircle k : Circle) : ℂ) = fourthRoot k := by
  fin_cases k <;> simp [fourthRootCircle]

/-- Membership in `fourthRootsSubgroup` expressed via `fourthRoot : Fin 4 → ℂ`. -/
theorem mem_fourthRootsSubgroup_iff_exists_fourthRoot {z : Circle} :
    z ∈ fourthRootsSubgroup ↔ ∃ k : Fin 4, (z : ℂ) = fourthRoot k := by
  rw [mem_fourthRootsSubgroup]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
    · exact ⟨2, by simpa using h⟩
    · exact ⟨3, by simpa using h⟩
  · rintro ⟨k, hk⟩
    fin_cases k <;> simp at hk ⊢ <;> simp [hk]

/-- Explicit equivalence `Fin 4 ≃ fourthRootsSubgroup` realizing `fourthRootCircle`. -/
@[expose] noncomputable def fourthRootEquiv : Fin 4 ≃ fourthRootsSubgroup :=
  Equiv.ofBijective fourthRootCircle ⟨by
    intro i j hij
    apply fourthRoot_injective
    have hc := congrArg (fun x : fourthRootsSubgroup ↦ ((x : Circle) : ℂ)) hij
    simpa [coe_fourthRootCircle] using hc, by
    intro z
    obtain ⟨k, hk⟩ := mem_fourthRootsSubgroup_iff_exists_fourthRoot.mp z.2
    refine ⟨k, Subtype.ext (Circle.coe_injective ?_)⟩
    rw [coe_fourthRootCircle, hk]⟩

@[simp]
theorem fourthRootEquiv_apply (k : Fin 4) : fourthRootEquiv k = fourthRootCircle k :=
  rfl

@[simp]
theorem fourthRootEquiv_symm_apply_fourthRootCircle (k : Fin 4) :
    fourthRootEquiv.symm (fourthRootCircle k) = k :=
  fourthRootEquiv.left_inv k

/-- Canonical finiteness instance on `fourthRootsSubgroup`. -/
noncomputable instance instFintypeFourthRootsSubgroup : Fintype fourthRootsSubgroup :=
  Fintype.ofEquiv (Fin 4) fourthRootEquiv

@[simp]
theorem card_fourthRootsSubgroup : Fintype.card fourthRootsSubgroup = 4 := by
  rw [Fintype.card_congr fourthRootEquiv.symm, Fintype.card_fin]

/-- Every element of `mixedGainFinset = {1, i, -i}` lies in `fourthRootsSubgroup`. -/
theorem mixedGainFinset_subset_fourthRootsSubgroup {z : ℂ} (hz : z ∈ mixedGainFinset) :
    ∃ g : fourthRootsSubgroup, (g : ℂ) = z := by
  rcases mem_mixedGainFinset.mp hz with rfl | rfl | rfl
  · exact ⟨1, rfl⟩
  · exact ⟨⟨circleI, circleI_mem_fourthRootsSubgroup⟩, rfl⟩
  · exact ⟨⟨-circleI, neg_circleI_mem_fourthRootsSubgroup⟩, rfl⟩

/-- `mixedGainFinset` consists precisely of the elements of `fourthRootsSubgroup` other than
`-1`. -/
theorem mem_mixedGainFinset_iff_fourthRootsSubgroup {z : ℂ} :
    z ∈ mixedGainFinset ↔ (∃ g : fourthRootsSubgroup, (g : ℂ) = z) ∧ z ≠ -1 := by
  constructor
  · intro hz
    refine ⟨mixedGainFinset_subset_fourthRootsSubgroup hz, ?_⟩
    rintro rfl
    exact neg_one_notMem_mixedGainFinset hz
  · rintro ⟨⟨g, hg⟩, hne⟩
    subst hg
    rcases mem_fourthRootsSubgroup.mp g.2 with h | h | h | h
    · simp [h]
    · exact absurd h hne
    · simp [h]
    · simp [h]

end FourthRootsSubgroup

section MixedGraphDef

variable {V : Type*} {G : SimpleGraph V}

/-- A mixed graph `M` with underlying simple graph `G`, represented by a directed edge set
`edgeSet` whose symmetrization equals `G.Adj`. Adjacent pairs `(u, v)` carry an undirected edge
when both `M.rel u v` and `M.rel v u`, and a directed edge `u → v` when
`M.rel u v ∧ ¬ M.rel v u`. -/
structure MixedGraph {V : Type*} (G : SimpleGraph V) where
  /-- Directed edge set `E(G^φ) ⊆ V × V`. -/
  edgeSet : Set (V × V)
  /-- Every pair of adjacent vertices in `G` has at least one directed edge, and non-adjacent
  vertices have none. -/
  underlying_iff' : ∀ u v, ((u, v) ∈ edgeSet ∨ (v, u) ∈ edgeSet) ↔ G.Adj u v

namespace MixedGraph

/-- Directed edge relation `(u, v) ∈ E(G^φ)`. -/
@[expose] def rel (M : MixedGraph G) (u v : V) : Prop :=
  (u, v) ∈ M.edgeSet

/-- Every pair of adjacent vertices in `G` has at least one directed edge, and non-adjacent
vertices have none. -/
theorem underlying_iff (M : MixedGraph G) (u v : V) :
    (M.rel u v ∨ M.rel v u) ↔ G.Adj u v :=
  M.underlying_iff' u v

@[ext]
theorem ext {M₁ M₂ : MixedGraph G} (h : ∀ u v, M₁.rel u v ↔ M₂.rel u v) : M₁ = M₂ := by
  cases M₁
  cases M₂
  congr 1
  ext ⟨u, v⟩
  exact h u v

/-- A mixed graph has no self-loops. -/
theorem loopless (M : MixedGraph G) (u : V) : ¬ M.rel u u := fun h ↦
  G.loopless.irrefl u ((M.underlying_iff u u).mp (Or.inl h))

/-- Every directed edge of `M` lies over an undirected edge of `G`. -/
theorem adj_of_rel (M : MixedGraph G) {u v : V} (h : M.rel u v) : G.Adj u v :=
  (M.underlying_iff u v).mp (Or.inl h)

/-- Endpoints of any directed edge of `M` are distinct. -/
theorem ne_of_rel (M : MixedGraph G) {u v : V} (h : M.rel u v) : u ≠ v :=
  (M.adj_of_rel h).ne

/-- The trivial partial orientation `MixedGraph.undirected G` in which every edge of `G` is
undirected. -/
@[expose] def undirected (G : SimpleGraph V) : MixedGraph G where
  edgeSet := {p | G.Adj p.1 p.2}
  underlying_iff' u v := by simp [G.adj_comm]

theorem undirected_def (G : SimpleGraph V) :
    (undirected G).rel = G.Adj :=
  rfl

@[simp, grind =]
theorem undirected_rel (G : SimpleGraph V) (u v : V) :
    (undirected G).rel u v ↔ G.Adj u v :=
  Iff.rfl

/-- Predicate asserting that `{u, v}` is an undirected edge of the mixed graph `M`. -/
@[expose] def IsUndirectedEdge (M : MixedGraph G) (u v : V) : Prop :=
  M.rel u v ∧ M.rel v u

theorem isUndirectedEdge_def (M : MixedGraph G) (u v : V) :
    M.IsUndirectedEdge u v ↔ M.rel u v ∧ M.rel v u := by rfl

@[simp, grind =]
theorem isUndirectedEdge_iff (M : MixedGraph G) (u v : V) :
    M.IsUndirectedEdge u v ↔ M.rel u v ∧ M.rel v u := by rfl

/-- Predicate asserting that `(u, v)` is a directed edge `u → v` of the mixed graph `M`. -/
@[expose] def IsDirectedEdge (M : MixedGraph G) (u v : V) : Prop :=
  M.rel u v ∧ ¬ M.rel v u

theorem isDirectedEdge_def (M : MixedGraph G) (u v : V) :
    M.IsDirectedEdge u v ↔ M.rel u v ∧ ¬ M.rel v u := by rfl

@[simp, grind =]
theorem isDirectedEdge_iff (M : MixedGraph G) (u v : V) :
    M.IsDirectedEdge u v ↔ M.rel u v ∧ ¬ M.rel v u := by rfl

/-- The Hermitian adjacency matrix $H(G^\phi)$ of a mixed graph `M : MixedGraph G`:
entry `(u, v)` is `1` if both `(u, v)` and `(v, u)` are edges, `i` if `(u, v)` is a directed
edge, `-i` if `(v, u)` is a directed edge, and `0` otherwise. -/
@[expose] noncomputable def hermitianMatrix (M : MixedGraph G) : Matrix V V ℂ := by
  classical
  exact Matrix.of fun u v ↦
    if M.rel u v then (if M.rel v u then 1 else Complex.I)
    else (if M.rel v u then -Complex.I else 0)

theorem hermitianMatrix_def (M : MixedGraph G) :
    M.hermitianMatrix = by
      classical
      exact Matrix.of fun u v ↦
        if M.rel u v then (if M.rel v u then 1 else Complex.I)
        else (if M.rel v u then -Complex.I else 0) := by
  classical exact Eq.refl M.hermitianMatrix

/-- On an undirected edge `{u, v}`, `M.hermitianMatrix u v = 1`. -/
theorem hermitianMatrix_apply_of_both {M : MixedGraph G} {u v : V}
    (h₁ : M.rel u v) (h₂ : M.rel v u) : M.hermitianMatrix u v = 1 := by
  classical
  change (if M.rel u v then (if M.rel v u then 1 else Complex.I)
    else (if M.rel v u then -Complex.I else 0)) = 1
  simp [h₁, h₂]

/-- On a forward directed edge `u → v`, `M.hermitianMatrix u v = i`. -/
theorem hermitianMatrix_apply_of_fwd {M : MixedGraph G} {u v : V}
    (h₁ : M.rel u v) (h₂ : ¬ M.rel v u) : M.hermitianMatrix u v = Complex.I := by
  classical
  change (if M.rel u v then (if M.rel v u then 1 else Complex.I)
    else (if M.rel v u then -Complex.I else 0)) = Complex.I
  simp [h₁, h₂]

/-- On a backward directed edge `v → u`, `M.hermitianMatrix u v = -i`. -/
theorem hermitianMatrix_apply_of_bwd {M : MixedGraph G} {u v : V}
    (h₁ : ¬ M.rel u v) (h₂ : M.rel v u) : M.hermitianMatrix u v = -Complex.I := by
  classical
  change (if M.rel u v then (if M.rel v u then 1 else Complex.I)
    else (if M.rel v u then -Complex.I else 0)) = -Complex.I
  simp [h₁, h₂]

/-- Off the edges of `G`, `M.hermitianMatrix u v = 0`. -/
theorem hermitianMatrix_apply_of_not_adj {M : MixedGraph G} {u v : V}
    (h : ¬ G.Adj u v) : M.hermitianMatrix u v = 0 := by
  classical
  have h1 : ¬ M.rel u v := fun hrel ↦ h (M.adj_of_rel hrel)
  have h2 : ¬ M.rel v u := fun hrel ↦ h (M.adj_of_rel hrel).symm
  change (if M.rel u v then (if M.rel v u then 1 else Complex.I)
    else (if M.rel v u then -Complex.I else 0)) = 0
  simp [h1, h2]

/-- Entry `(u, v)` of `M.hermitianMatrix` equals `1` iff `{u, v}` is an undirected edge. -/
theorem hermitianMatrix_apply_eq_one_iff (M : MixedGraph G) (u v : V) :
    M.hermitianMatrix u v = 1 ↔ M.rel u v ∧ M.rel v u := by
  constructor
  · intro h
    by_cases h1 : M.rel u v <;> by_cases h2 : M.rel v u
    · exact ⟨h1, h2⟩
    · rw [hermitianMatrix_apply_of_fwd h1 h2] at h
      exact absurd h (complex_ne_of_im_ne (by norm_num))
    · rw [hermitianMatrix_apply_of_bwd h1 h2] at h
      exact absurd h (complex_ne_of_im_ne (by norm_num))
    · have hadj : ¬ G.Adj u v := by rw [← M.underlying_iff]; exact not_or.mpr ⟨h1, h2⟩
      rw [hermitianMatrix_apply_of_not_adj hadj] at h
      norm_num at h
  · rintro ⟨h1, h2⟩
    exact hermitianMatrix_apply_of_both h1 h2

/-- Entry `(u, v)` of `M.hermitianMatrix` equals `i` iff `u → v` is a directed edge. -/
theorem hermitianMatrix_apply_eq_I_iff (M : MixedGraph G) (u v : V) :
    M.hermitianMatrix u v = Complex.I ↔ M.rel u v ∧ ¬ M.rel v u := by
  constructor
  · intro h
    by_cases h1 : M.rel u v <;> by_cases h2 : M.rel v u
    · rw [hermitianMatrix_apply_of_both h1 h2] at h
      exact absurd h (complex_ne_of_im_ne (by norm_num))
    · exact ⟨h1, h2⟩
    · rw [hermitianMatrix_apply_of_bwd h1 h2] at h
      exact absurd h (complex_ne_of_im_ne (by norm_num))
    · have hadj : ¬ G.Adj u v := by rw [← M.underlying_iff]; exact not_or.mpr ⟨h1, h2⟩
      rw [hermitianMatrix_apply_of_not_adj hadj] at h
      exact absurd h (complex_ne_of_im_ne (by norm_num))
  · rintro ⟨h1, h2⟩
    exact hermitianMatrix_apply_of_fwd h1 h2

/-- Entry `(u, v)` of `M.hermitianMatrix` equals `-i` iff `v → u` is a directed edge. -/
theorem hermitianMatrix_apply_eq_neg_I_iff (M : MixedGraph G) (u v : V) :
    M.hermitianMatrix u v = -Complex.I ↔ ¬ M.rel u v ∧ M.rel v u := by
  constructor
  · intro h
    by_cases h1 : M.rel u v <;> by_cases h2 : M.rel v u
    · rw [hermitianMatrix_apply_of_both h1 h2] at h
      exact absurd h (complex_ne_of_im_ne (by norm_num))
    · rw [hermitianMatrix_apply_of_fwd h1 h2] at h
      exact absurd h (complex_ne_of_im_ne (by norm_num))
    · exact ⟨h1, h2⟩
    · have hadj : ¬ G.Adj u v := by rw [← M.underlying_iff]; exact not_or.mpr ⟨h1, h2⟩
      rw [hermitianMatrix_apply_of_not_adj hadj] at h
      exact absurd h (complex_ne_of_im_ne (by norm_num))
  · rintro ⟨h1, h2⟩
    exact hermitianMatrix_apply_of_bwd h1 h2

/-- Entry `(u, v)` of `M.hermitianMatrix` equals `0` iff `u` and `v` are non-adjacent in `G`. -/
theorem hermitianMatrix_apply_eq_zero_iff (M : MixedGraph G) (u v : V) :
    M.hermitianMatrix u v = 0 ↔ ¬ G.Adj u v := by
  constructor
  · intro h hadj
    rcases (M.underlying_iff u v).mpr hadj with h1 | h2
    · by_cases h2 : M.rel v u
      · rw [hermitianMatrix_apply_of_both h1 h2] at h; norm_num at h
      · rw [hermitianMatrix_apply_of_fwd h1 h2] at h
        exact complex_ne_of_im_ne (by norm_num) h
    · by_cases h1 : M.rel u v
      · rw [hermitianMatrix_apply_of_both h1 h2] at h; norm_num at h
      · rw [hermitianMatrix_apply_of_bwd h1 h2] at h
        exact complex_ne_of_im_ne (by norm_num) h
  · exact hermitianMatrix_apply_of_not_adj

@[simp]
theorem hermitianMatrix_diag (M : MixedGraph G) (u : V) :
    M.hermitianMatrix u u = 0 :=
  hermitianMatrix_apply_of_not_adj (M := M) (G.loopless.irrefl u)

/-- The Hermitian adjacency matrix `M.hermitianMatrix` is Hermitian. -/
theorem hermitianMatrix_isHermitian (M : MixedGraph G) : M.hermitianMatrix.IsHermitian := by
  ext u v
  rw [Matrix.conjTranspose_apply]
  by_cases h1 : M.rel u v <;> by_cases h2 : M.rel v u
  · rw [hermitianMatrix_apply_of_both h2 h1, hermitianMatrix_apply_of_both h1 h2, star_one]
  · rw [hermitianMatrix_apply_of_bwd h2 h1, hermitianMatrix_apply_of_fwd h1 h2]; simp
  · rw [hermitianMatrix_apply_of_fwd h2 h1, hermitianMatrix_apply_of_bwd h1 h2]; simp
  · have hadj1 : ¬ G.Adj u v := by rw [← M.underlying_iff]; exact not_or.mpr ⟨h1, h2⟩
    have hadj2 : ¬ G.Adj v u := fun h ↦ hadj1 h.symm
    rw [hermitianMatrix_apply_of_not_adj hadj2, hermitianMatrix_apply_of_not_adj hadj1, star_zero]

/-- For every edge `G.Adj u v`, `M.hermitianMatrix u v` belongs to `mixedGainFinset = {1, i, -i}`.
-/
theorem hermitianMatrix_apply_mem_mixedGainFinset (M : MixedGraph G) {u v : V} (h : G.Adj u v) :
    M.hermitianMatrix u v ∈ mixedGainFinset := by
  rcases (M.underlying_iff u v).mpr h with h1 | h2
  · by_cases h2 : M.rel v u
    · rw [hermitianMatrix_apply_of_both h1 h2]; exact one_mem_mixedGainFinset
    · rw [hermitianMatrix_apply_of_fwd h1 h2]; exact I_mem_mixedGainFinset
  · by_cases h1 : M.rel u v
    · rw [hermitianMatrix_apply_of_both h1 h2]; exact one_mem_mixedGainFinset
    · rw [hermitianMatrix_apply_of_bwd h1 h2]; exact neg_I_mem_mixedGainFinset

/-- The Hermitian adjacency matrix `M.hermitianMatrix` belongs to $\mathcal{H}_V(\Gamma_4)$. -/
theorem hermitianMatrix_inHermitianGainSet (M : MixedGraph G) :
    InHermitianGainSet fourthRootsSubgroup M.hermitianMatrix := by
  refine inHermitianGainSet_iff.mpr
    ⟨M.hermitianMatrix_isHermitian, M.hermitianMatrix_diag, fun u v ↦ ?_⟩
  by_cases h : G.Adj u v
  · exact Or.inr (mixedGainFinset_subset_fourthRootsSubgroup
      (M.hermitianMatrix_apply_mem_mixedGainFinset h))
  · exact Or.inl (hermitianMatrix_apply_of_not_adj h)

/-- The underlying simple graph of `M.hermitianMatrix` equals `G`. -/
@[simp]
theorem matrixGraph_hermitianMatrix (M : MixedGraph G) :
    matrixGraph M.hermitianMatrix = G := by
  ext u v
  rw [M.hermitianMatrix_inHermitianGainSet.matrixGraph_adj_iff, ne_eq,
    hermitianMatrix_apply_eq_zero_iff, not_not]

/-- A mixed graph `M : MixedGraph G` is uniquely determined by `M.hermitianMatrix`. -/
theorem hermitianMatrix_injective :
    Function.Injective (MixedGraph.hermitianMatrix (G := G)) := by
  intro M₁ M₂ hmat
  ext u v
  have heq := congrFun (congrFun hmat u) v
  have hrel (M : MixedGraph G) :
      M.rel u v ↔ M.hermitianMatrix u v = 1 ∨ M.hermitianMatrix u v = Complex.I := by
    rw [hermitianMatrix_apply_eq_one_iff, hermitianMatrix_apply_eq_I_iff]
    constructor
    · intro h
      by_cases h2 : M.rel v u <;> [exact Or.inl ⟨h, h2⟩; exact Or.inr ⟨h, h2⟩]
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  rw [hrel M₁, hrel M₂, heq]

/-- Reconstruct the unique mixed graph on `G` realizing a matrix `A ∈ H_V(Γ_4)` whose underlying
graph is `G` and whose edge entries lie in `{1, i, -i}`. -/
def ofHermitianMatrix {A : Matrix V V ℂ}
    (hA : InHermitianGainSet fourthRootsSubgroup A)
    (hG : matrixGraph A = G)
    (hmix : ∀ u v, G.Adj u v → A u v ∈ mixedGainFinset) : MixedGraph G where
  edgeSet := {p | A p.1 p.2 = 1 ∨ A p.1 p.2 = Complex.I}
  underlying_iff' u v := by
    constructor
    · rintro ((h | h) | (h | h))
      · rw [← hG, hA.matrixGraph_adj_iff, h]; norm_num
      · rw [← hG, hA.matrixGraph_adj_iff, h]; exact Complex.I_ne_zero
      · rw [G.adj_comm, ← hG, hA.matrixGraph_adj_iff, h]; norm_num
      · rw [G.adj_comm, ← hG, hA.matrixGraph_adj_iff, h]; exact Complex.I_ne_zero
    · intro hadj
      rcases mem_mixedGainFinset.mp (hmix u v hadj) with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · refine Or.inr (Or.inr ?_)
        rw [← hA.conj_eq_swap u v, h]
        simp

/-- The Hermitian matrix of `MixedGraph.ofHermitianMatrix hA hG hmix` recovers `A`. -/
@[simp]
theorem hermitianMatrix_ofHermitianMatrix {A : Matrix V V ℂ}
    (hA : InHermitianGainSet fourthRootsSubgroup A)
    (hG : matrixGraph A = G)
    (hmix : ∀ u v, G.Adj u v → A u v ∈ mixedGainFinset) :
    (ofHermitianMatrix hA hG hmix).hermitianMatrix = A := by
  ext u v
  let M := ofHermitianMatrix hA hG hmix
  by_cases hadj : G.Adj u v
  · have hswap : A v u = star (A u v) := (hA.conj_eq_swap u v).symm
    rcases mem_mixedGainFinset.mp (hmix u v hadj) with h | h | h
    · have h1 : M.rel u v := Or.inl h
      have h2 : M.rel v u := Or.inl (by simp [hswap, h])
      rw [hermitianMatrix_apply_of_both h1 h2, h]
    · have h1 : M.rel u v := Or.inr h
      have h2 : ¬ M.rel v u := by
        change ¬ (A v u = 1 ∨ A v u = Complex.I)
        rw [hswap, h, Complex.star_def, Complex.conj_I]
        push Not
        exact ⟨complex_ne_of_im_ne (by norm_num), complex_ne_of_im_ne (by norm_num)⟩
      rw [hermitianMatrix_apply_of_fwd h1 h2, h]
    · have h1 : ¬ M.rel u v := by
        change ¬ (A u v = 1 ∨ A u v = Complex.I)
        rw [h]
        push Not
        exact ⟨complex_ne_of_im_ne (by norm_num), complex_ne_of_im_ne (by norm_num)⟩
      have h2 : M.rel v u := Or.inr (by simp [hswap, h])
      rw [hermitianMatrix_apply_of_bwd h1 h2, h]
  · have h0 : A u v = 0 := by
      by_contra hne
      exact hadj (hG ▸ hA.matrixGraph_adj_iff.mpr hne)
    rw [hermitianMatrix_apply_of_not_adj hadj, h0]

/-- Existence and uniqueness of a `MixedGraph G` realizing a given Hermitian matrix in
$\mathcal{H}_V(\Gamma_4)$ with underlying graph `G` and entries in `{1, i, -i}`. -/
theorem existsUnique_hermitianMatrix_eq {A : Matrix V V ℂ}
    (hA : InHermitianGainSet fourthRootsSubgroup A)
    (hG : matrixGraph A = G)
    (hmix : ∀ u v, G.Adj u v → A u v ∈ mixedGainFinset) :
    ∃! M : MixedGraph G, M.hermitianMatrix = A :=
  ⟨ofHermitianMatrix hA hG hmix, hermitianMatrix_ofHermitianMatrix hA hG hmix, fun _ hM ↦
    hermitianMatrix_injective (hM.trans (hermitianMatrix_ofHermitianMatrix hA hG hmix).symm)⟩

/-- For the undirected mixed graph `MixedGraph.undirected G`, its Hermitian adjacency matrix is
the ordinary adjacency matrix `G.adjMatrix ℂ`. -/
theorem hermitianMatrix_undirected [DecidableRel G.Adj] :
    (undirected G).hermitianMatrix = G.adjMatrix ℂ := by
  ext u v
  rw [SimpleGraph.adjMatrix_apply]
  split_ifs with h
  · exact hermitianMatrix_apply_of_both h h.symm
  · exact hermitianMatrix_apply_of_not_adj h

/-- A Hermitian matrix vanishing outside `G` with edge entries in `mixedGainFinset` belongs to
`InHermitianGainSet fourthRootsSubgroup`. -/
theorem inHermitianGainSet_of_mixed {A : Matrix V V ℂ}
    (hH : A.IsHermitian) (h0 : ∀ u v, ¬ G.Adj u v → A u v = 0)
    (hmix : ∀ u v, G.Adj u v → A u v ∈ mixedGainFinset) :
    InHermitianGainSet fourthRootsSubgroup A := by
  refine inHermitianGainSet_iff.mpr ⟨hH, fun v ↦ h0 v v (G.loopless.irrefl v), fun u v ↦ ?_⟩
  by_cases h : G.Adj u v
  · exact Or.inr (mixedGainFinset_subset_fourthRootsSubgroup (hmix u v h))
  · exact Or.inl (h0 u v h)

/-- A matrix in `InHermitianGainSet fourthRootsSubgroup` vanishing outside `G` with edge entries
in `mixedGainFinset` has `matrixGraph A = G`. -/
theorem matrixGraph_of_mixed {A : Matrix V V ℂ}
    (hA : InHermitianGainSet fourthRootsSubgroup A)
    (h0 : ∀ u v, ¬ G.Adj u v → A u v = 0)
    (hmix : ∀ u v, G.Adj u v → A u v ∈ mixedGainFinset) :
    matrixGraph A = G := by
  ext u v
  rw [hA.matrixGraph_adj_iff]
  by_cases h : G.Adj u v
  · have hne : A u v ≠ 0 := by
      intro hz
      rcases mem_mixedGainFinset.mp (hz ▸ hmix u v h) with h1 | h1 | h1
      · norm_num at h1
      · exact complex_ne_of_im_ne (by norm_num) h1.symm
      · exact complex_ne_of_im_ne (by norm_num) h1.symm
    simp [h, hne]
  · simp [h, h0 u v h]

/-- Equivalence between `MixedGraph G` and assignments of gains in `{1, i, -i}` to the edges of
`G`. -/
noncomputable def edgeGainEquiv (G : SimpleGraph V) :
    MixedGraph G ≃ (G.edgeSet → mixedGainFinset) := by
  classical
  have hrep : ∀ e : G.edgeSet, ∃ p : V × V, s(p.1, p.2) = e.1 ∧ G.Adj p.1 p.2 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨(u, v), rfl, G.mem_edgeSet.mp he⟩
  let rep : G.edgeSet → V × V := fun e ↦ (hrep e).choose
  have hrep_eq : ∀ e : G.edgeSet, s((rep e).1, (rep e).2) = e.1 :=
    fun e ↦ (hrep e).choose_spec.1
  have hrep_adj : ∀ e : G.edgeSet, G.Adj (rep e).1 (rep e).2 :=
    fun e ↦ (hrep e).choose_spec.2
  have hrep_ne : ∀ e : G.edgeSet, (rep e).1 ≠ (rep e).2 :=
    fun e ↦ (hrep_adj e).ne
  let toFun : MixedGraph G → (G.edgeSet → mixedGainFinset) := fun M e ↦
    ⟨M.hermitianMatrix (rep e).1 (rep e).2,
      M.hermitianMatrix_apply_mem_mixedGainFinset (hrep_adj e)⟩
  let invFun : (G.edgeSet → mixedGainFinset) → MixedGraph G := fun f ↦
    let A : Matrix V V ℂ := Matrix.of fun u v ↦
      if h : G.Adj u v then
        let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr h⟩
        if u = (rep e).1 then (f e : ℂ) else star (f e : ℂ)
      else 0
    have hA_herm : A.IsHermitian := by
      ext u v
      rw [Matrix.conjTranspose_apply]
      by_cases h : G.Adj u v
      · have hs : G.Adj v u := h.symm
        let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr h⟩
        have heq : (⟨s(v, u), G.mem_edgeSet.mpr hs⟩ : G.edgeSet) = e := Subtype.ext Sym2.eq_swap
        simp only [A, Matrix.of_apply, h, hs, ↓reduceDIte, heq]
        rcases Sym2.eq_iff.mp (hrep_eq e).symm with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · have hvn : v ≠ (rep e).1 := hv ▸ (hrep_ne e).symm
          rw [ite_eq_right hvn, ite_eq_left hu, star_star]
        · have hun : u ≠ (rep e).1 := hu ▸ (hrep_ne e).symm
          rw [ite_eq_left hv, ite_eq_right hun]
      · have hs : ¬ G.Adj v u := fun hs ↦ h hs.symm
        simp [A, h, hs]
    have hA_0 : ∀ u v, ¬ G.Adj u v → A u v = 0 := fun u v h ↦ by simp [A, h]
    have hA_mix : ∀ u v, G.Adj u v → A u v ∈ mixedGainFinset := fun u v h ↦ by
      simp only [A, Matrix.of_apply, h, ↓reduceDIte]
      split_ifs
      · exact (f _).2
      · exact star_mem_mixedGainFinset_iff.mpr (f _).2
    have hA_in := inHermitianGainSet_of_mixed hA_herm hA_0 hA_mix
    have hA_graph := matrixGraph_of_mixed hA_in hA_0 hA_mix
    ofHermitianMatrix hA_in hA_graph hA_mix
  refine ⟨toFun, invFun, fun M ↦ ?_, fun f ↦ ?_⟩
  · apply hermitianMatrix_injective
    rw [hermitianMatrix_ofHermitianMatrix]
    ext u v
    by_cases h : G.Adj u v
    · let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr h⟩
      simp only [Matrix.of_apply, h, ↓reduceDIte, toFun]
      rcases Sym2.eq_iff.mp (hrep_eq e).symm with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [ite_eq_left hu, ← hu, ← hv]
      · have hvu : u ≠ (rep e).1 := hu ▸ (hrep_ne e).symm
        rw [ite_eq_right hvu, ← hv, ← hu]
        exact M.hermitianMatrix_isHermitian.apply u v
    · simp only [Matrix.of_apply, h, ↓reduceDIte]
      exact (hermitianMatrix_apply_of_not_adj h).symm
  · ext e
    have hadje := hrep_adj e
    have heq : (⟨s((rep e).1, (rep e).2), G.mem_edgeSet.mpr hadje⟩ : G.edgeSet) = e :=
      Subtype.ext (hrep_eq e)
    simp only [toFun, invFun, hermitianMatrix_ofHermitianMatrix, Matrix.of_apply, hadje,
      ↓reduceDIte, heq, ↓reduceIte]

/-- Finiteness instance on `MixedGraph G` when `G` has finitely many edges. -/
noncomputable instance instFintypeMixedGraph [Fintype G.edgeSet] : Fintype (MixedGraph G) := by
  classical
  exact Fintype.ofEquiv (G.edgeSet → mixedGainFinset) (edgeGainEquiv G).symm

/-- The number of distinct mixed graphs with underlying simple graph `G` of size `m` is `3^m`. -/
theorem card_eq_three_pow (G : SimpleGraph V) [Fintype G.edgeSet] :
    Nat.card (MixedGraph G) = 3 ^ G.edgeFinset.card := by
  classical
  rw [Nat.card_congr (edgeGainEquiv G), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_coe, card_mixedGainFinset, SimpleGraph.card_edgeSet]

end MixedGraph

end MixedGraphDef

section MixedSwitchingAndCycleClasses

variable {V : Type*} {G : SimpleGraph V}

namespace MixedGraph

/-- Two mixed graphs `M₁, M₂ : MixedGraph G` are switching equivalent if their Hermitian
adjacency matrices are switching equivalent over `fourthRootsSubgroup`. -/
@[expose] def IsSwitchingEquiv [Fintype V] [DecidableEq V] (M₁ M₂ : MixedGraph G) : Prop :=
  Papers.arxiv_2103_13632.IsSwitchingEquiv fourthRootsSubgroup
    M₁.hermitianMatrix M₂.hermitianMatrix

theorem isSwitchingEquiv_def [Fintype V] [DecidableEq V] {M₁ M₂ : MixedGraph G} :
    M₁.IsSwitchingEquiv M₂ ↔
      Papers.arxiv_2103_13632.IsSwitchingEquiv fourthRootsSubgroup
        M₁.hermitianMatrix M₂.hermitianMatrix :=
  Iff.rfl

@[simp, grind =]
theorem isSwitchingEquiv_iff [Fintype V] [DecidableEq V] {M₁ M₂ : MixedGraph G} :
    M₁.IsSwitchingEquiv M₂ ↔
      Papers.arxiv_2103_13632.IsSwitchingEquiv fourthRootsSubgroup
        M₁.hermitianMatrix M₂.hermitianMatrix :=
  Iff.rfl

namespace IsSwitchingEquiv

variable [Fintype V] [DecidableEq V]

/-- Switching equivalence on `MixedGraph G` is reflexive. -/
theorem refl (M : MixedGraph G) : M.IsSwitchingEquiv M :=
  Papers.arxiv_2103_13632.IsSwitchingEquiv.refl M.hermitianMatrix

/-- Switching equivalence on `MixedGraph G` is symmetric. -/
theorem symm {M₁ M₂ : MixedGraph G} (h : M₁.IsSwitchingEquiv M₂) :
    M₂.IsSwitchingEquiv M₁ :=
  Papers.arxiv_2103_13632.IsSwitchingEquiv.symm h

/-- Switching equivalence on `MixedGraph G` is transitive. -/
theorem trans {M₁ M₂ M₃ : MixedGraph G}
    (h₁ : M₁.IsSwitchingEquiv M₂) (h₂ : M₂.IsSwitchingEquiv M₃) :
    M₁.IsSwitchingEquiv M₃ :=
  Papers.arxiv_2103_13632.IsSwitchingEquiv.trans h₁ h₂

/-- Switching equivalent mixed graphs are cospectral. -/
theorem isCospectral {M₁ M₂ : MixedGraph G} (h : M₁.IsSwitchingEquiv M₂) :
    IsCospectral M₁.hermitianMatrix M₂.hermitianMatrix :=
  Papers.arxiv_2103_13632.IsSwitchingEquiv.isCospectral h

end IsSwitchingEquiv

/-- Switching equivalence is an equivalence relation on `MixedGraph G`. -/
theorem isSwitchingEquiv_equivalence [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Equivalence (IsSwitchingEquiv (G := G)) :=
  ⟨IsSwitchingEquiv.refl, IsSwitchingEquiv.symm, IsSwitchingEquiv.trans⟩

/-- The setoid on `MixedGraph G` induced by switching equivalence. -/
@[expose] def switchingSetoid [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Setoid (MixedGraph G) where
  r := IsSwitchingEquiv
  iseqv := isSwitchingEquiv_equivalence G

@[simp]
theorem switchingSetoid_r [Fintype V] [DecidableEq V] {M₁ M₂ : MixedGraph G} :
    (switchingSetoid G).r M₁ M₂ ↔ M₁.IsSwitchingEquiv M₂ :=
  Iff.rfl

/-- The switching equivalence class `[M]` of a mixed graph `M : MixedGraph G`. -/
@[expose] def switchingClass [Fintype V] [DecidableEq V] (M : MixedGraph G) :
    Set (MixedGraph G) :=
  {N | M.IsSwitchingEquiv N}

theorem switchingClass_def [Fintype V] [DecidableEq V] (M : MixedGraph G) :
    M.switchingClass = {N | M.IsSwitchingEquiv N} :=
  rfl

@[simp, grind =]
theorem mem_switchingClass_iff [Fintype V] [DecidableEq V] {M N : MixedGraph G} :
    N ∈ M.switchingClass ↔ M.IsSwitchingEquiv N :=
  Iff.rfl

/-- A mixed graph `M : MixedGraph G` is *balanced* if every cycle of `G` has gain `1`. -/
@[expose] def IsBalanced (M : MixedGraph G) : Prop :=
  Papers.arxiv_2103_13632.IsBalanced M.hermitianMatrix

theorem isBalanced_def (M : MixedGraph G) :
    M.IsBalanced ↔ Papers.arxiv_2103_13632.IsBalanced M.hermitianMatrix := by rfl

@[simp, grind =]
theorem isBalanced_iff (M : MixedGraph G) :
    M.IsBalanced ↔ Papers.arxiv_2103_13632.IsBalanced M.hermitianMatrix := by rfl

/-- Direct characterization of balanced mixed graphs in terms of cycles of `G`. -/
theorem isBalanced_iff_forall_cycle (M : MixedGraph G) :
    M.IsBalanced ↔ ∀ (u : V) (c : G.Walk u u), c.IsCycle → walkGain M.hermitianMatrix c = 1 := by
  rw [isBalanced_iff, Papers.arxiv_2103_13632.isBalanced_iff, M.matrixGraph_hermitianMatrix]

/-- Characterization of balanced mixed graphs in terms of real gains of cycles of `G`. -/
theorem isBalanced_iff_forall_realGain_eq_one (M : MixedGraph G) :
    M.IsBalanced ↔ ∀ (u : V) (c : G.Walk u u), c.IsCycle → realGain M.hermitianMatrix c = 1 := by
  rw [isBalanced_iff_forall_cycle]
  refine forall_congr' fun u ↦ forall_congr' fun c ↦ forall_congr' fun _ ↦ ?_
  have hnorm : ‖walkGain M.hermitianMatrix c‖ = 1 := by
    have h1 := norm_walkGain_eq_one M.hermitianMatrix_inHermitianGainSet
      (c.mapLe M.matrixGraph_hermitianMatrix.ge)
    simpa using h1
  exact (realGain_eq_one_iff hnorm).symm

/-- Every walk in the undirected mixed graph `MixedGraph.undirected G` has gain `1`. -/
theorem walkGain_undirected (G : SimpleGraph V) {u v : V} (w : G.Walk u v) :
    walkGain (undirected G).hermitianMatrix w = 1 := by
  induction w with
  | nil => rfl
  | cons hab q ih =>
    rw [walkGain_cons,
      hermitianMatrix_apply_of_both ((undirected_rel G _ _).mpr hab)
        ((undirected_rel G _ _).mpr hab.symm),
      ih, one_mul]

/-- The undirected mixed graph `MixedGraph.undirected G` is balanced. -/
theorem undirected_isBalanced (G : SimpleGraph V) : (undirected G).IsBalanced :=
  (isBalanced_iff_forall_cycle _).mpr fun _ c _ ↦ walkGain_undirected G c

/-- **Cospectrality characterization of balanced mixed graphs**: a mixed graph `M : MixedGraph G`
is balanced if and only if its Hermitian adjacency matrix is cospectral with that of the
undirected graph `MixedGraph.undirected G`. -/
theorem isBalanced_iff_isCospectral_undirected [Fintype V] [DecidableEq V] (M : MixedGraph G) :
    M.IsBalanced ↔ IsCospectral (undirected G).hermitianMatrix M.hermitianMatrix := by
  rw [isBalanced_iff, ← isCospectral_iff_isBalanced_of_isBalanced
    (undirected G).hermitianMatrix_inHermitianGainSet M.hermitianMatrix_inHermitianGainSet
    (undirected G).matrixGraph_hermitianMatrix M.matrixGraph_hermitianMatrix
    (undirected_isBalanced G)]

/-- **Cospectrality characterization of balanced mixed graphs via `G.adjMatrix ℂ`**: a mixed graph
`M : MixedGraph G` is balanced if and only if `G.adjMatrix ℂ` and `M.hermitianMatrix` are
cospectral. -/
theorem isBalanced_iff_isCospectral_adjMatrix [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (M : MixedGraph G) :
    M.IsBalanced ↔ IsCospectral (G.adjMatrix ℂ) M.hermitianMatrix := by
  rw [isBalanced_iff_isCospectral_undirected M, hermitianMatrix_undirected]

/-- A mixed graph `M : MixedGraph G` is *negative* if every cycle of `G` has gain `-1`. -/
@[expose] def IsNegative (M : MixedGraph G) : Prop :=
  ∀ (u : V) (c : G.Walk u u), c.IsCycle → walkGain M.hermitianMatrix c = -1

theorem isNegative_def (M : MixedGraph G) :
    M.IsNegative ↔
      ∀ (u : V) (c : G.Walk u u), c.IsCycle → walkGain M.hermitianMatrix c = -1 := by rfl

@[simp, grind =]
theorem isNegative_iff (M : MixedGraph G) :
    M.IsNegative ↔
      ∀ (u : V) (c : G.Walk u u), c.IsCycle → walkGain M.hermitianMatrix c = -1 := by rfl

/-- A mixed graph `M : MixedGraph G` is *imaginary* if every cycle of `G` has gain `i` or `-i`. -/
@[expose] def IsImaginary (M : MixedGraph G) : Prop :=
  ∀ (u : V) (c : G.Walk u u), c.IsCycle →
    walkGain M.hermitianMatrix c = Complex.I ∨ walkGain M.hermitianMatrix c = -Complex.I

theorem isImaginary_def (M : MixedGraph G) :
    M.IsImaginary ↔ ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      walkGain M.hermitianMatrix c = Complex.I ∨
        walkGain M.hermitianMatrix c = -Complex.I := by rfl

@[simp, grind =]
theorem isImaginary_iff (M : MixedGraph G) :
    M.IsImaginary ↔ ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      walkGain M.hermitianMatrix c = Complex.I ∨
        walkGain M.hermitianMatrix c = -Complex.I := by rfl

/-- **Fundamental-cycle characterization of switching equivalence on mixed graphs**:
two mixed graphs `M₁, M₂ : MixedGraph G` are switching equivalent if and only if they assign the
same gain to every fundamental cycle with respect to a maximal forest `F` of `G`. -/
theorem isSwitchingEquiv_iff_forall_fundamentalCycle [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} (M₁ M₂ : MixedGraph G) (hF : IsMaximalForest G F) :
    M₁.IsSwitchingEquiv M₂ ↔
      ∀ u v (huv : G.Adj u v) (hnf : ¬ F.Adj u v),
        walkGain M₁.hermitianMatrix (fundamentalCycleOfForest hF huv hnf) =
          walkGain M₂.hermitianMatrix (fundamentalCycleOfForest hF huv hnf) :=
  Papers.arxiv_2103_13632.isSwitchingEquiv_iff_forall_fundamentalCycle
    M₁.hermitianMatrix_inHermitianGainSet M₂.hermitianMatrix_inHermitianGainSet
    M₁.matrixGraph_hermitianMatrix M₂.matrixGraph_hermitianMatrix hF

/-- Two mixed graphs on `G` are switching equivalent if and only if they assign the same gain to
every cycle of `G`. -/
theorem isSwitchingEquiv_iff_forall_cycle [Fintype V] [DecidableEq V]
    (M₁ M₂ : MixedGraph G) :
    M₁.IsSwitchingEquiv M₂ ↔
      ∀ (u : V) (c : G.Walk u u), c.IsCycle →
        walkGain M₁.hermitianMatrix c = walkGain M₂.hermitianMatrix c :=
  Papers.arxiv_2103_13632.isSwitchingEquiv_iff_forall_cycle
    M₁.hermitianMatrix_inHermitianGainSet M₂.hermitianMatrix_inHermitianGainSet
    M₁.matrixGraph_hermitianMatrix M₂.matrixGraph_hermitianMatrix

end MixedGraph

/-- The quotient type $\Omega_{\mathcal{M}}(G)$ of switching equivalence classes of mixed graphs
with underlying graph `G`. -/
abbrev SwitchingClasses [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Type _ :=
  Quotient (MixedGraph.switchingSetoid G)

end MixedSwitchingAndCycleClasses

section SwitchingClassBounds

variable {V : Type*}

private def reachableEquivConnectedComponent {G F : SimpleGraph V}
    (hreach : F.Reachable = G.Reachable) : F.ConnectedComponent ≃ G.ConnectedComponent where
  toFun c := Quot.liftOn c G.connectedComponentMk fun _ _ h ↦
    ConnectedComponent.sound (hreach ▸ h)
  invFun c := Quot.liftOn c F.connectedComponentMk fun _ _ h ↦
    ConnectedComponent.sound (hreach.symm ▸ h)
  left_inv c := c.ind fun _ ↦ rfl
  right_inv c := c.ind fun _ ↦ rfl

/-- For any maximal forest `F` of a finite graph `G`, the number of non-forest edges equals the
cyclomatic number `G.cyclomaticNumber`. -/
theorem card_sdiff_edgeFinset_of_isMaximalForest [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    [Fintype G.edgeSet] [Fintype F.edgeSet] (hF : IsMaximalForest G F) :
    (G.edgeFinset \ F.edgeFinset).card = G.cyclomaticNumber := by
  have hsub : F.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact edgeSet_mono hF.1 he
  have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
  have hF0 : F.cyclomaticNumber = 0 := cyclomaticNumber_eq_zero_iff_isAcyclic.mpr hF.2.1
  have hFadd := F.cyclomaticNumber_add_card_verts
  have hGadd := G.cyclomaticNumber_add_card_verts
  have hcomp : Nat.card F.ConnectedComponent = Nat.card G.ConnectedComponent :=
    Nat.card_congr (reachableEquivConnectedComponent hF.2.2)
  rw [hF0, zero_add, hcomp] at hFadd
  omega

private lemma walkGain_mapLe_reverse {G F : SimpleGraph V} (hle : F ≤ G) {A : Matrix V V ℂ}
    (hA : A.IsHermitian) {u v : V} (p : F.Walk u v) :
    walkGain A (p.reverse.mapLe hle) = star (walkGain A (p.mapLe hle)) := by
  have hrev : (p.mapLe hle).reverse = p.reverse.mapLe hle := by
    induction p with
    | nil => rfl
    | @cons a b c hab q ih =>
      simp [Walk.mapLe, Walk.reverse_cons, Walk.map_append, ih]
  rw [← hrev]
  exact walkGain_reverse hA (p.mapLe hle)

private lemma walkGain_fundamentalCycleOfForest_symm {G F : SimpleGraph V} {A : Matrix V V ℂ}
    (hA : A.IsHermitian) (hF : IsMaximalForest G F) {u v : V} (huv : G.Adj u v)
    (hnf : ¬ F.Adj u v) :
    walkGain A (fundamentalCycleOfForest hF huv.symm (fun h ↦ hnf h.symm)) =
      star (walkGain A (fundamentalCycleOfForest hF huv hnf)) := by
  rw [fundamentalCycleOfForest_def, fundamentalCycleOfForest_def, walkGain_cons, walkGain_cons]
  have hpath : uniqueForestPath hF huv.symm.reachable =
      (uniqueForestPath hF huv.reachable).reverse :=
    (uniqueForestPath_unique hF huv.symm.reachable
      (uniqueForestPath_isPath hF huv.reachable).reverse).symm
  rw [hpath, walkGain_mapLe_reverse hF.1 hA, ← hA.apply v u, star_mul, star_star, mul_comm]

private lemma walkGain_fundamentalCycleOfForest_eq_of_sym2 {G F : SimpleGraph V}
    {A B : Matrix V V ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hF : IsMaximalForest G F) {a b u v : V} (hab : G.Adj a b) (hnab : ¬ F.Adj a b)
    (huv : G.Adj u v) (hnuv : ¬ F.Adj u v) (hsym : s(u, v) = s(a, b))
    (heq : walkGain A (fundamentalCycleOfForest hF hab hnab) =
      walkGain B (fundamentalCycleOfForest hF hab hnab)) :
    walkGain A (fundamentalCycleOfForest hF huv hnuv) =
      walkGain B (fundamentalCycleOfForest hF huv hnuv) := by
  rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact heq
  · rw [walkGain_fundamentalCycleOfForest_symm hA hF hab hnab,
      walkGain_fundamentalCycleOfForest_symm hB hF hab hnab, heq]

private lemma walkGain_eq_one_of_forall_mem_edges_eq_one {G F : SimpleGraph V} (hle : F ≤ G)
    {A : Matrix V V ℂ} {u v : V} (p : F.Walk u v)
    (h1 : ∀ a b, F.Adj a b → s(a, b) ∈ p.edges → A a b = 1) :
    walkGain A (p.mapLe hle) = 1 := by
  induction p with
  | nil => simp [Walk.mapLe]
  | @cons a b c hab q ih =>
    rw [Walk.mapLe, Walk.map_cons, walkGain_cons]
    simp only [Hom.ofLE_apply]
    rw [h1 a b hab (by simp), one_mul]
    exact ih fun x y hxy hmem ↦ h1 x y hxy (by simp [hmem])

private lemma exists_pair_walkGain_eq_of_mem_edges {G F : SimpleGraph V} (hle : F ≤ G)
    {u v : V} (p : F.Walk u v) (hp : p.IsPath) {f : Sym2 V} (hf : f ∈ p.edges) :
    ∃ x y : V, F.Adj x y ∧ s(x, y) = f ∧
      ∀ (A : Matrix V V ℂ), (∀ a b, F.Adj a b → s(a, b) ∈ p.edges → s(a, b) ≠ f → A a b = 1) →
        walkGain A (p.mapLe hle) = A x y := by
  induction p with
  | nil => simp at hf
  | @cons a b c hab q ih =>
    have hnot : s(a, b) ∉ q.edges := ((Walk.isTrail_cons hab q).mp hp.isTrail).2
    rw [Walk.edges_cons, List.mem_cons] at hf
    rcases hf with rfl | hfq
    · refine ⟨a, b, hab, rfl, fun A hA ↦ ?_⟩
      rw [Walk.mapLe, Walk.map_cons, walkGain_cons]
      simp only [Hom.ofLE_apply]
      rw [walkGain_eq_one_of_forall_mem_edges_eq_one hle q fun x y hxy hmem ↦
          hA x y hxy (by simp [hmem]) (fun heq ↦ hnot (by rwa [← heq])),
        mul_one]
    · have hne : s(a, b) ≠ f := fun heq ↦ hnot (heq ▸ hfq)
      obtain ⟨x, y, hxy, hsym, hwalk⟩ := ih hp.of_cons hfq
      refine ⟨x, y, hxy, hsym, fun A hA ↦ ?_⟩
      rw [Walk.mapLe, Walk.map_cons, walkGain_cons]
      simp only [Hom.ofLE_apply]
      rw [hA a b hab (by simp) hne, one_mul]
      exact hwalk A fun i j hij hmem hne' ↦ hA i j hij (by simp [hmem]) hne'

private noncomputable def fundamentalCycleGainElem {G F : SimpleGraph V}
    (hF : IsMaximalForest G F) (M : MixedGraph G) {u v : V}
    (huv : G.Adj u v) (hnf : ¬ F.Adj u v) : fourthRootsSubgroup :=
  (walkGain_mem_subgroup M.hermitianMatrix_inHermitianGainSet
    ((fundamentalCycleOfForest hF huv hnf).mapLe M.matrixGraph_hermitianMatrix.ge)).choose

private lemma coe_fundamentalCycleGainElem {G F : SimpleGraph V}
    (hF : IsMaximalForest G F) (M : MixedGraph G) {u v : V}
    (huv : G.Adj u v) (hnf : ¬ F.Adj u v) :
    ((fundamentalCycleGainElem hF M huv hnf : Circle) : ℂ) =
      walkGain M.hermitianMatrix (fundamentalCycleOfForest hF huv hnf) := by
  have h := (walkGain_mem_subgroup M.hermitianMatrix_inHermitianGainSet
    ((fundamentalCycleOfForest hF huv hnf).mapLe M.matrixGraph_hermitianMatrix.ge)).choose_spec
  simpa [fundamentalCycleGainElem] using h

private noncomputable def switchingClassesMapToFun [Fintype V] [DecidableEq V]
    {G F : SimpleGraph V} (hF : IsMaximalForest G F) [Fintype G.edgeSet] [Fintype F.edgeSet]
    (rep : ↑(G.edgeFinset \ F.edgeFinset) → V × V)
    (hadj : ∀ e : ↑(G.edgeFinset \ F.edgeFinset), G.Adj (rep e).1 (rep e).2)
    (hnf : ∀ e : ↑(G.edgeFinset \ F.edgeFinset), ¬ F.Adj (rep e).1 (rep e).2) :
    SwitchingClasses G → (↑(G.edgeFinset \ F.edgeFinset) → fourthRootsSubgroup) :=
  Quotient.lift
    (fun M e ↦ fundamentalCycleGainElem hF M (hadj e) (hnf e))
    (fun M₁ M₂ hsw ↦ by
      funext e
      apply Subtype.ext
      apply Circle.coe_injective
      rw [coe_fundamentalCycleGainElem, coe_fundamentalCycleGainElem]
      exact (M₁.isSwitchingEquiv_iff_forall_fundamentalCycle M₂ hF).mp hsw
        (rep e).1 (rep e).2 (hadj e) (hnf e))

private lemma switchingClassesMapToFun_injective [Fintype V] [DecidableEq V]
    {G F : SimpleGraph V} (hF : IsMaximalForest G F) [Fintype G.edgeSet] [Fintype F.edgeSet]
    (rep : ↑(G.edgeFinset \ F.edgeFinset) → V × V)
    (hrep : ∀ e : ↑(G.edgeFinset \ F.edgeFinset), s((rep e).1, (rep e).2) = e.1)
    (hadj : ∀ e : ↑(G.edgeFinset \ F.edgeFinset), G.Adj (rep e).1 (rep e).2)
    (hnf : ∀ e : ↑(G.edgeFinset \ F.edgeFinset), ¬ F.Adj (rep e).1 (rep e).2) :
    Function.Injective (switchingClassesMapToFun hF rep hadj hnf) := by
  intro q₁ q₂ hq
  induction q₁ using Quotient.inductionOn with
  | h M₁ =>
    induction q₂ using Quotient.inductionOn with
    | h M₂ =>
      apply Quotient.sound
      change M₁.IsSwitchingEquiv M₂
      rw [M₁.isSwitchingEquiv_iff_forall_fundamentalCycle M₂ hF]
      intro u v huv hnuv
      let e : ↑(G.edgeFinset \ F.edgeFinset) :=
        ⟨s(u, v), Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr huv,
          fun hmem ↦ hnuv (mem_edgeFinset.mp hmem)⟩⟩
      have heq : walkGain M₁.hermitianMatrix (fundamentalCycleOfForest hF (hadj e) (hnf e)) =
          walkGain M₂.hermitianMatrix (fundamentalCycleOfForest hF (hadj e) (hnf e)) := by
        have h := congrArg (fun x : fourthRootsSubgroup ↦ ((x : Circle) : ℂ)) (congrFun hq e)
        simpa [switchingClassesMapToFun, coe_fundamentalCycleGainElem] using h
      exact walkGain_fundamentalCycleOfForest_eq_of_sym2
        M₁.hermitianMatrix_isHermitian M₂.hermitianMatrix_isHermitian hF
        (hadj e) (hnf e) huv hnuv (hrep e).symm heq

private lemma exists_chord_rep [DecidableEq V] {G F : SimpleGraph V}
    [Fintype G.edgeSet] [Fintype F.edgeSet] (e : ↑(G.edgeFinset \ F.edgeFinset)) :
    ∃ p : V × V, s(p.1, p.2) = e.1 ∧ G.Adj p.1 p.2 ∧ ¬ F.Adj p.1 p.2 := by
  rcases e with ⟨e, he⟩
  have heG : e ∈ G.edgeSet := mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1
  have heF : e ∉ F.edgeSet := fun h ↦ (Finset.mem_sdiff.mp he).2 (mem_edgeFinset.mpr h)
  induction e using Sym2.ind with
  | _ u v => exact ⟨(u, v), rfl, G.mem_edgeSet.mp heG, fun h ↦ heF (F.mem_edgeSet.mpr h)⟩

private noncomputable def chordRep [DecidableEq V] {G F : SimpleGraph V}
    [Fintype G.edgeSet] [Fintype F.edgeSet] (e : ↑(G.edgeFinset \ F.edgeFinset)) : V × V :=
  (exists_chord_rep e).choose

private lemma chordRep_eq [DecidableEq V] {G F : SimpleGraph V}
    [Fintype G.edgeSet] [Fintype F.edgeSet] (e : ↑(G.edgeFinset \ F.edgeFinset)) :
    s((chordRep e).1, (chordRep e).2) = e.1 :=
  (exists_chord_rep e).choose_spec.1

private lemma chordRep_adj [DecidableEq V] {G F : SimpleGraph V}
    [Fintype G.edgeSet] [Fintype F.edgeSet] (e : ↑(G.edgeFinset \ F.edgeFinset)) :
    G.Adj (chordRep e).1 (chordRep e).2 :=
  (exists_chord_rep e).choose_spec.2.1

private lemma chordRep_not_adj [DecidableEq V] {G F : SimpleGraph V}
    [Fintype G.edgeSet] [Fintype F.edgeSet] (e : ↑(G.edgeFinset \ F.edgeFinset)) :
    ¬ F.Adj (chordRep e).1 (chordRep e).2 :=
  (exists_chord_rep e).choose_spec.2.2

private lemma fintypeCard_chord [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    [Fintype G.edgeSet] [Fintype F.edgeSet] [Fintype ↑(G.edgeFinset \ F.edgeFinset)]
    (hF : IsMaximalForest G F) :
    Fintype.card ↑(G.edgeFinset \ F.edgeFinset) = G.cyclomaticNumber := by
  convert Fintype.card_coe (G.edgeFinset \ F.edgeFinset) |>.trans
    (card_sdiff_edgeFinset_of_isMaximalForest hF)

/-- **Lower bound on switching equivalence classes**: a graph `G` with cyclomatic number
`ν(G) = m - n + c` has at least `3 ^ ν(G)` switching equivalence classes of mixed graphs. -/
theorem three_pow_cyclomaticNumber_le_card_switchingClasses [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    3 ^ G.cyclomaticNumber ≤ Nat.card (SwitchingClasses G) := by
  classical
  obtain ⟨F, hF⟩ := exists_isMaximalForest G
  let chord := ↑(G.edgeFinset \ F.edgeFinset)
  let rep : chord → V × V := chordRep
  have hrep_eq : ∀ e : chord, s((rep e).1, (rep e).2) = e.1 := chordRep_eq
  have hadj : ∀ e : chord, G.Adj (rep e).1 (rep e).2 := chordRep_adj
  have hnf : ∀ e : chord, ¬ F.Adj (rep e).1 (rep e).2 := chordRep_not_adj
  have hne : ∀ e : chord, (rep e).1 ≠ (rep e).2 := fun e ↦ (hadj e).ne
  let mkMixed : (chord → mixedGainFinset) → MixedGraph G := fun f ↦
    let A : Matrix V V ℂ := Matrix.of fun u v ↦
      if h : G.Adj u v then
        if hFuv : F.Adj u v then 1
        else
          let e : chord := ⟨s(u, v), Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr h,
            fun hf ↦ hFuv (mem_edgeFinset.mp hf)⟩⟩
          if u = (rep e).2 then (f e : ℂ) else star (f e : ℂ)
      else 0
    have hA_herm : A.IsHermitian := by
      ext u v
      rw [Matrix.conjTranspose_apply]
      by_cases h : G.Adj u v
      · by_cases hFuv : F.Adj u v
        · simp [A, h, h.symm, hFuv, hFuv.symm]
        · have hs : G.Adj v u := h.symm
          have hFvu : ¬ F.Adj v u := fun h' ↦ hFuv h'.symm
          let e : chord := ⟨s(u, v), Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr h,
            fun hf ↦ hFuv (mem_edgeFinset.mp hf)⟩⟩
          have he_swap : (⟨s(v, u), Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr hs,
              fun hf ↦ hFvu (mem_edgeFinset.mp hf)⟩⟩ : chord) = e := Subtype.ext Sym2.eq_swap
          simp only [A, Matrix.of_apply, h, hs, hFuv, hFvu, ↓reduceDIte, he_swap]
          rcases Sym2.eq_iff.mp (hrep_eq e).symm with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · have hun : u ≠ (rep e).2 := hu ▸ hne e
            rw [ite_eq_left hv, ite_eq_right hun]
          · have hvn : v ≠ (rep e).2 := hv ▸ hne e
            rw [ite_eq_right hvn, ite_eq_left hu, star_star]
      · have hs : ¬ G.Adj v u := fun hs ↦ h hs.symm
        simp [A, h, hs]
    have hA_0 : ∀ u v, ¬ G.Adj u v → A u v = 0 := fun u v h ↦ by simp [A, h]
    have hA_mix : ∀ u v, G.Adj u v → A u v ∈ mixedGainFinset := fun u v h ↦ by
      simp only [A, Matrix.of_apply, h, ↓reduceDIte]
      split_ifs
      · exact one_mem_mixedGainFinset
      · exact (f _).2
      · exact star_mem_mixedGainFinset_iff.mpr (f _).2
    have hA_in := MixedGraph.inHermitianGainSet_of_mixed hA_herm hA_0 hA_mix
    have hA_graph := MixedGraph.matrixGraph_of_mixed hA_in hA_0 hA_mix
    MixedGraph.ofHermitianMatrix hA_in hA_graph hA_mix
  let ψ : (chord → mixedGainFinset) → SwitchingClasses G := fun f ↦ Quotient.mk _ (mkMixed f)
  have hψ_inj : Function.Injective ψ := by
    intro f₁ f₂ hfeq
    have hsw : (mkMixed f₁).IsSwitchingEquiv (mkMixed f₂) := Quotient.exact hfeq
    funext e
    have hgain := (mkMixed f₁).isSwitchingEquiv_iff_forall_fundamentalCycle (mkMixed f₂) hF |>.mp
      hsw (rep e).1 (rep e).2 (hadj e) (hnf e)
    have heval (f : chord → mixedGainFinset) :
        walkGain (mkMixed f).hermitianMatrix (fundamentalCycleOfForest hF (hadj e) (hnf e)) =
          (f e : ℂ) := by
      rw [fundamentalCycleOfForest_def, walkGain_cons,
        walkGain_eq_one_of_forall_mem_edges_eq_one hF.1 _ (fun a b hab _ ↦ by
          have hGab : G.Adj a b := hF.1 hab
          simp only [mkMixed, MixedGraph.hermitianMatrix_ofHermitianMatrix, Matrix.of_apply,
            hGab, hab, ↓reduceDIte]),
        mul_one]
      have hadje : G.Adj (rep e).2 (rep e).1 := (hadj e).symm
      have hnfe : ¬ F.Adj (rep e).2 (rep e).1 := fun h' ↦ hnf e h'.symm
      have he_eq : (⟨s((rep e).2, (rep e).1), Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr hadje,
          fun hf ↦ hnfe (mem_edgeFinset.mp hf)⟩⟩ : chord) = e :=
        Subtype.ext (Sym2.eq_swap.trans (hrep_eq e))
      simp only [mkMixed, MixedGraph.hermitianMatrix_ofHermitianMatrix, Matrix.of_apply,
        hadje, hnfe, ↓reduceDIte, he_eq, ↓reduceIte]
    rw [heval f₁, heval f₂] at hgain
    exact Subtype.ext hgain
  have hcard : Nat.card (chord → mixedGainFinset) = 3 ^ G.cyclomaticNumber := by
    dsimp [chord]
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, card_mixedGainFinset,
      fintypeCard_chord hF]
  rw [← hcard]
  exact Nat.card_le_card_of_injective ψ hψ_inj

/-- **Upper bound on switching equivalence classes**: a graph `G` with cyclomatic number
`ν(G) = m - n + c` has at most `4 ^ ν(G)` switching equivalence classes of mixed graphs. -/
theorem card_switchingClasses_le_four_pow_cyclomaticNumber [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    Nat.card (SwitchingClasses G) ≤ 4 ^ G.cyclomaticNumber := by
  classical
  obtain ⟨F, hF⟩ := exists_isMaximalForest G
  let Φ := switchingClassesMapToFun hF chordRep chordRep_adj chordRep_not_adj
  have hΦ := switchingClassesMapToFun_injective hF chordRep chordRep_eq chordRep_adj
    chordRep_not_adj
  have hcard : Nat.card (↑(G.edgeFinset \ F.edgeFinset) → fourthRootsSubgroup) =
      4 ^ G.cyclomaticNumber := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, card_fourthRootsSubgroup, fintypeCard_chord hF]
  rw [← hcard]
  exact Nat.card_le_card_of_injective Φ hΦ

private noncomputable def splitGainLeft (g : fourthRootsSubgroup) : mixedGainFinset := by
  classical
  exact if (g : ℂ) = 1 then ⟨1, one_mem_mixedGainFinset⟩
    else if (g : ℂ) = -1 then ⟨Complex.I, I_mem_mixedGainFinset⟩
    else if (g : ℂ) = Complex.I then ⟨Complex.I, I_mem_mixedGainFinset⟩
    else ⟨-Complex.I, neg_I_mem_mixedGainFinset⟩

private noncomputable def splitGainRight (g : fourthRootsSubgroup) : mixedGainFinset := by
  classical
  exact if (g : ℂ) = 1 then ⟨1, one_mem_mixedGainFinset⟩
    else if (g : ℂ) = -1 then ⟨Complex.I, I_mem_mixedGainFinset⟩
    else ⟨1, one_mem_mixedGainFinset⟩

private lemma splitGain_mul (g : fourthRootsSubgroup) :
    (splitGainLeft g : ℂ) * (splitGainRight g : ℂ) = (g : ℂ) := by
  classical
  rcases mem_fourthRootsSubgroup.mp g.2 with hk | hk | hk | hk
  · simp [splitGainLeft, splitGainRight, hk]
  · have hne : (-1 : ℂ) ≠ 1 := by norm_num
    simp [splitGainLeft, splitGainRight, hk, hne]
  · have hne1 : Complex.I ≠ 1 := complex_ne_of_im_ne (by norm_num)
    have hne2 : Complex.I ≠ -1 := complex_ne_of_im_ne (by norm_num)
    simp [splitGainLeft, splitGainRight, hk, hne1, hne2]
  · have hne1 : -Complex.I ≠ 1 := complex_ne_of_im_ne (by norm_num)
    have hne2 : -Complex.I ≠ -1 := complex_ne_of_im_ne (by norm_num)
    have hne3 : -Complex.I ≠ Complex.I := complex_ne_of_im_ne (by norm_num)
    simp [splitGainLeft, splitGainRight, hk, hne1, hne2, hne3]

/-- **Upper-bound equality criterion for switching equivalence classes**: if each fundamental
cycle of `G` with respect to a maximal forest `F` has at least two edges that lie on no other
fundamental cycle with respect to `F`, then
`Nat.card (SwitchingClasses G) = 4 ^ G.cyclomaticNumber`. -/
theorem card_switchingClasses_eq_four_pow_of_two_private_edges [Fintype V] [DecidableEq V]
    {G F : SimpleGraph V} [Fintype G.edgeSet] (hF : IsMaximalForest G F)
    (hpriv : ∀ u v (huv : G.Adj u v) (hnf : ¬ F.Adj u v),
      ∃ e₁ e₂ : Sym2 V, e₁ ≠ e₂ ∧
        e₁ ∈ (fundamentalCycleOfForest hF huv hnf).edges ∧
        e₂ ∈ (fundamentalCycleOfForest hF huv hnf).edges ∧
        ∀ u' v' (huv' : G.Adj u' v') (hnf' : ¬ F.Adj u' v'),
          s(u', v') ≠ s(u, v) →
            e₁ ∉ (fundamentalCycleOfForest hF huv' hnf').edges ∧
            e₂ ∉ (fundamentalCycleOfForest hF huv' hnf').edges) :
    Nat.card (SwitchingClasses G) = 4 ^ G.cyclomaticNumber := by
  classical
  let chord := ↑(G.edgeFinset \ F.edgeFinset)
  let rep : chord → V × V := chordRep
  have hrep_eq : ∀ e : chord, s((rep e).1, (rep e).2) = e.1 := chordRep_eq
  have hadj : ∀ e : chord, G.Adj (rep e).1 (rep e).2 := chordRep_adj
  have hnf : ∀ e : chord, ¬ F.Adj (rep e).1 (rep e).2 := chordRep_not_adj
  have hne : ∀ e : chord, (rep e).1 ≠ (rep e).2 := fun e ↦ (hadj e).ne
  have hpriv_ex : ∀ e : chord,
      ∃ f : Sym2 V, f ≠ e.1 ∧ f ∈ (uniqueForestPath hF (hadj e).reachable).edges ∧
        ∀ e' : chord, e' ≠ e → f ∉ (uniqueForestPath hF (hadj e').reachable).edges := by
    intro e
    obtain ⟨e₁, e₂, he12, he1, he2, hother⟩ := hpriv (rep e).1 (rep e).2 (hadj e) (hnf e)
    have hpick : ∃ f : Sym2 V, f ≠ e.1 ∧
        f ∈ (fundamentalCycleOfForest hF (hadj e) (hnf e)).edges ∧
        ∀ u' v' (huv' : G.Adj u' v') (hnf' : ¬ F.Adj u' v'),
          s(u', v') ≠ s((rep e).1, (rep e).2) →
            f ∉ (fundamentalCycleOfForest hF huv' hnf').edges := by
      by_cases h1 : e₁ = e.1
      · refine ⟨e₂, fun h ↦ he12 (h1.trans h.symm), he2, fun u' v' huv' hnf' hs ↦ ?_⟩
        exact (hother u' v' huv' hnf' hs).2
      · refine ⟨e₁, h1, he1, fun u' v' huv' hnf' hs ↦ ?_⟩
        exact (hother u' v' huv' hnf' hs).1
    obtain ⟨f, hfne, hfc, hfo⟩ := hpick
    refine ⟨f, hfne, ?_, fun e' hee' hmem ↦ ?_⟩
    · rw [mem_edges_fundamentalCycleOfForest_iff, hrep_eq e] at hfc
      exact hfc.resolve_left hfne
    · have hs : s((rep e').1, (rep e').2) ≠ s((rep e).1, (rep e).2) := by
        rw [hrep_eq e', hrep_eq e]
        exact Subtype.coe_ne_coe.mpr hee'
      apply hfo (rep e').1 (rep e').2 (hadj e') (hnf e') hs
      rw [mem_edges_fundamentalCycleOfForest_iff]
      exact Or.inr hmem
  let priv : chord → Sym2 V := fun e ↦ (hpriv_ex e).choose
  have hpriv_mem : ∀ e : chord, priv e ∈ (uniqueForestPath hF (hadj e).reachable).edges :=
    fun e ↦ (hpriv_ex e).choose_spec.2.1
  have hpriv_disj : ∀ e e' : chord, e' ≠ e →
      priv e ∉ (uniqueForestPath hF (hadj e').reachable).edges :=
    fun e e' hee' ↦ (hpriv_ex e).choose_spec.2.2 e' hee'
  have hpriv_inj : Function.Injective priv := by
    intro e₁ e₂ heq
    by_contra hne'
    exact hpriv_disj e₁ e₂ (Ne.symm hne') (heq ▸ hpriv_mem e₂)
  have hpriv_edgeSet : ∀ e : chord, priv e ∈ F.edgeSet := fun e ↦
    (uniqueForestPath hF (hadj e).reachable).edges_subset_edgeSet (hpriv_mem e)
  have hpair_ex : ∀ e : chord, ∃ xy : V × V,
      F.Adj xy.1 xy.2 ∧ s(xy.1, xy.2) = priv e ∧
      ∀ (A : Matrix V V ℂ),
        (∀ a b, F.Adj a b → s(a, b) ∈ (uniqueForestPath hF (hadj e).reachable).edges →
          s(a, b) ≠ priv e → A a b = 1) →
        walkGain A ((uniqueForestPath hF (hadj e).reachable).mapLe hF.1) = A xy.1 xy.2 := by
    intro e
    obtain ⟨x, y, hxy, hsym, hwalk⟩ := exists_pair_walkGain_eq_of_mem_edges hF.1
      (uniqueForestPath hF (hadj e).reachable) (uniqueForestPath_isPath hF (hadj e).reachable)
      (hpriv_mem e)
    exact ⟨(x, y), hxy, hsym, hwalk⟩
  let xy : chord → V × V := fun e ↦ (hpair_ex e).choose
  have hxy_adj : ∀ e : chord, F.Adj (xy e).1 (xy e).2 := fun e ↦ (hpair_ex e).choose_spec.1
  have hxy_eq : ∀ e : chord, s((xy e).1, (xy e).2) = priv e :=
    fun e ↦ (hpair_ex e).choose_spec.2.1
  have hxy_ne : ∀ e : chord, (xy e).1 ≠ (xy e).2 := fun e ↦ (hxy_adj e).ne
  have hxy_walk : ∀ e : chord, ∀ (A : Matrix V V ℂ),
      (∀ a b, F.Adj a b → s(a, b) ∈ (uniqueForestPath hF (hadj e).reachable).edges →
        s(a, b) ≠ priv e → A a b = 1) →
      walkGain A ((uniqueForestPath hF (hadj e).reachable).mapLe hF.1) = A (xy e).1 (xy e).2 :=
    fun e ↦ (hpair_ex e).choose_spec.2.2
  let Φ := switchingClassesMapToFun hF rep hadj hnf
  have hΦ_inj : Function.Injective Φ := switchingClassesMapToFun_injective hF rep hrep_eq hadj hnf
  have hΦ_surj : Function.Surjective Φ := by
    intro t
    let A : Matrix V V ℂ := Matrix.of fun u v ↦
      if h : G.Adj u v then
        if hch : s(u, v) ∈ G.edgeFinset \ F.edgeFinset then
          let e : chord := ⟨s(u, v), hch⟩
          if u = (rep e).2 then (splitGainLeft (t e) : ℂ) else star (splitGainLeft (t e) : ℂ)
        else if hpr : ∃ e : chord, s(u, v) = priv e then
          let e : chord := hpr.choose
          if u = (xy e).1 then (splitGainRight (t e) : ℂ) else star (splitGainRight (t e) : ℂ)
        else 1
      else 0
    have hA_herm : A.IsHermitian := by
      ext u v
      rw [Matrix.conjTranspose_apply]
      by_cases h : G.Adj u v
      · have hs : G.Adj v u := h.symm
        by_cases hch : s(u, v) ∈ G.edgeFinset \ F.edgeFinset
        · have hch' : s(v, u) ∈ G.edgeFinset \ F.edgeFinset := Sym2.eq_swap ▸ hch
          let e : chord := ⟨s(u, v), hch⟩
          have he_swap : (⟨s(v, u), hch'⟩ : chord) = e := Subtype.ext Sym2.eq_swap
          simp only [A, Matrix.of_apply, h, hs, hch, hch', ↓reduceDIte, he_swap]
          rcases Sym2.eq_iff.mp (hrep_eq e).symm with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · have hun : u ≠ (rep e).2 := hu ▸ hne e
            rw [ite_eq_left hv, ite_eq_right hun]
          · have hvn : v ≠ (rep e).2 := hv ▸ hne e
            rw [ite_eq_right hvn, ite_eq_left hu, star_star]
        · have hch' : s(v, u) ∉ G.edgeFinset \ F.edgeFinset := fun h' ↦ hch (Sym2.eq_swap ▸ h')
          by_cases hpr : ∃ e : chord, s(u, v) = priv e
          · have hpr' : ∃ e : chord, s(v, u) = priv e := by
              obtain ⟨e, he⟩ := hpr; exact ⟨e, Sym2.eq_swap.trans he⟩
            let e : chord := hpr.choose
            have he' : hpr'.choose = e :=
              hpriv_inj (hpr'.choose_spec.symm.trans (Sym2.eq_swap.trans hpr.choose_spec))
            simp only [A, Matrix.of_apply, h, hs, hch, hch', hpr, hpr', ↓reduceDIte, he']
            rcases Sym2.eq_iff.mp (hpr.choose_spec.trans (hxy_eq e).symm) with
              ⟨hu, hv⟩ | ⟨hu, hv⟩
            · have hvn : v ≠ (xy e).1 := hv ▸ (hxy_ne e).symm
              rw [ite_eq_right hvn, ite_eq_left hu, star_star]
            · have hun : u ≠ (xy e).1 := hu ▸ (hxy_ne e).symm
              rw [ite_eq_left hv, ite_eq_right hun]
          · have hpr' : ¬ ∃ e : chord, s(v, u) = priv e := by
              rintro ⟨e, he⟩; exact hpr ⟨e, Sym2.eq_swap.trans he⟩
            simp only [A, Matrix.of_apply, h, hs, hch, hch', hpr, hpr', ↓reduceDIte, star_one]
      · have hs : ¬ G.Adj v u := fun hs ↦ h hs.symm
        simp [A, h, hs]
    have hA_0 : ∀ u v, ¬ G.Adj u v → A u v = 0 := fun u v h ↦ by simp [A, h]
    have hA_mix : ∀ u v, G.Adj u v → A u v ∈ mixedGainFinset := fun u v h ↦ by
      simp only [A, Matrix.of_apply, h, ↓reduceDIte]
      split_ifs
      · exact (splitGainLeft _).2
      · exact star_mem_mixedGainFinset_iff.mpr (splitGainLeft _).2
      · exact (splitGainRight _).2
      · exact star_mem_mixedGainFinset_iff.mpr (splitGainRight _).2
      · exact one_mem_mixedGainFinset
    have hA_in := MixedGraph.inHermitianGainSet_of_mixed hA_herm hA_0 hA_mix
    have hA_graph := MixedGraph.matrixGraph_of_mixed hA_in hA_0 hA_mix
    let M := MixedGraph.ofHermitianMatrix hA_in hA_graph hA_mix
    refine ⟨Quotient.mk _ M, ?_⟩
    funext e
    apply Subtype.ext
    apply Circle.coe_injective
    have hleft : A (rep e).2 (rep e).1 = (splitGainLeft (t e) : ℂ) := by
      have hadje : G.Adj (rep e).2 (rep e).1 := (hadj e).symm
      have hch : s((rep e).2, (rep e).1) ∈ G.edgeFinset \ F.edgeFinset := by
        rw [Sym2.eq_swap, hrep_eq e]
        exact e.2
      have he_eq : (⟨s((rep e).2, (rep e).1), hch⟩ : chord) = e :=
        Subtype.ext (Sym2.eq_swap.trans (hrep_eq e))
      simp only [A, Matrix.of_apply, hadje, hch, ↓reduceDIte, he_eq, ↓reduceIte]
    have hright : walkGain A ((uniqueForestPath hF (hadj e).reachable).mapLe hF.1) =
        (splitGainRight (t e) : ℂ) := by
      rw [hxy_walk e A]
      · have hGab : G.Adj (xy e).1 (xy e).2 := hF.1 (hxy_adj e)
        have hch : s((xy e).1, (xy e).2) ∉ G.edgeFinset \ F.edgeFinset := by
          intro hmem
          have hfF : priv e ∈ F.edgeSet := hpriv_edgeSet e
          exact (Finset.mem_sdiff.mp hmem).2 (mem_edgeFinset.mpr (hxy_eq e ▸ hfF))
        have hpr : ∃ e' : chord, s((xy e).1, (xy e).2) = priv e' := ⟨e, hxy_eq e⟩
        have hpr_eq : hpr.choose = e := hpriv_inj (hpr.choose_spec.symm.trans (hxy_eq e))
        simp only [A, Matrix.of_apply, hGab, hch, hpr, ↓reduceDIte, hpr_eq, ↓reduceIte]
      · intro a b hab hmem hne_priv
        have hGab : G.Adj a b := hF.1 hab
        have hch : s(a, b) ∉ G.edgeFinset \ F.edgeFinset := by
          intro hm
          exact (Finset.mem_sdiff.mp hm).2 (mem_edgeFinset.mpr hab)
        have hpr : ¬ ∃ e' : chord, s(a, b) = priv e' := by
          rintro ⟨e', he'⟩
          have hee' : e' ≠ e := fun h ↦ hne_priv (he'.trans (congrArg priv h))
          exact hpriv_disj e' e hee'.symm (he' ▸ hmem)
        simp only [A, Matrix.of_apply, hGab, hch, hpr, ↓reduceDIte]
    have hgain : walkGain M.hermitianMatrix (fundamentalCycleOfForest hF (hadj e) (hnf e)) =
        (t e : ℂ) := by
      rw [MixedGraph.hermitianMatrix_ofHermitianMatrix, fundamentalCycleOfForest_def, walkGain_cons,
        hleft, hright, splitGain_mul]
    simpa [Φ, switchingClassesMapToFun, coe_fundamentalCycleGainElem] using hgain
  have hbij : Function.Bijective Φ := ⟨hΦ_inj, hΦ_surj⟩
  rw [Nat.card_congr (Equiv.ofBijective Φ hbij), Nat.card_eq_fintype_card, Fintype.card_fun,
    card_fourthRootsSubgroup, fintypeCard_chord hF]

end SwitchingClassBounds

attribute [nolint defsWithUnderscore] MixedGraph.IsBalanced MixedGraph.IsDirectedEdge
  MixedGraph.IsImaginary MixedGraph.IsNegative MixedGraph.IsSwitchingEquiv
  MixedGraph.IsUndirectedEdge MixedGraph.edgeGainEquiv MixedGraph.edgeSet
  MixedGraph.hermitianMatrix MixedGraph.instFintypeMixedGraph MixedGraph.ofHermitianMatrix
  MixedGraph.rel MixedGraph.switchingClass MixedGraph.switchingSetoid MixedGraph.undirected
  SwitchingClasses circleI fourthRootCircle fourthRootEquiv fourthRootsSubgroup
  instFintypeFourthRootsSubgroup

end Papers.arxiv_2103_13632
