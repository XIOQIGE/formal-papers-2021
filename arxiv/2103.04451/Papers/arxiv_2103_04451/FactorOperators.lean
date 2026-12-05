module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Crespelle, Matthieu Latapy, Thi
   Ha Duong Phan, "On the Termination of Some Biclique Operators on Multipartite Graphs",
   arXiv:2103.04451v1, https://arxiv.org/abs/2103.04451v1, DOI:
   https://doi.org/10.1016/j.dam.2015.02.006. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04451.PartiteGraph

/-!
# Biclique Factorisation Operators and Iterated Multipartite Series

Formalizes generic factorisation, iterated factorisation series, series termination,
equivariance under part-preserving isomorphisms, and the weak-factor, factor, and clean-factor
operators.

## Main declarations

- `maximalCandidates`, `factorise`, `PartiteGraphAt`, `factorSeries`, `SeriesTerminates`,
  `IsFactorEquivariant`.
- `weakFactorCandidates`, `factorCandidates`, `cleanFactorCandidates`, `weakFactorGraph`,
  `factorGraph`, `cleanFactorGraph`.
- `isFactorEquivariant_weakFactorCandidates`, `isFactorEquivariant_factorCandidates`,
  `isFactorEquivariant_cleanFactorCandidates`.

## Source correspondence

- `Multipartie.tex` (`arXiv:2103.04451v1`):
  Definition 2 (lines 299–308), Definition 3 (lines 313–316),
  Definition 4 (lines 319–321), Definition 5 (lines 345–349),
  Definition 6 (lines 374–378), and Definition 7 (lines 400–417).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_04451

open SimpleGraph

universe u

/-! ### 4. Generic factorisation, iterated series, termination, and equivariance -/

/-- Inclusion-maximal elements of `cand : Set (Finset V)` on a finite vertex type `V`. -/
noncomputable def maximalCandidates {V : Type*} [Fintype V] (cand : Set (Finset V)) :
    Finset (Finset V) := by classical exact Finset.univ.filter fun X ↦ Maximal (· ∈ cand) X

lemma maximalCandidates_def {V : Type*} [Fintype V] (cand : Set (Finset V))
    [DecidablePred fun X : Finset V ↦ Maximal (· ∈ cand) X] :
    maximalCandidates cand = Finset.univ.filter fun X ↦ Maximal (· ∈ cand) X := by
  ext; classical simp [maximalCandidates]

@[simp, grind =] theorem mem_maximalCandidates_iff {V : Type*} [Fintype V]
    {cand : Set (Finset V)} {X : Finset V} :
    X ∈ maximalCandidates cand ↔ X ∈ cand ∧ ∀ Y ∈ cand, X ⊆ Y → Y ⊆ X := by
  classical simp only [maximalCandidates]; rw [Finset.mem_filter]; simp [Maximal]

/-- `maximalCandidates cand` is nonempty if and only if `cand` is nonempty. -/
theorem maximalCandidates_nonempty_iff {V : Type*} [Fintype V] {cand : Set (Finset V)} :
    (maximalCandidates cand).Nonempty ↔ cand.Nonempty := by
  classical
  refine ⟨fun ⟨X, hX⟩ ↦ ⟨X, (mem_maximalCandidates_iff.mp hX).1⟩, fun ⟨X₀, hX₀⟩ ↦ ?_⟩
  obtain ⟨X, hXS, hmax⟩ := (Finset.univ.filter (· ∈ cand)).exists_max_image Finset.card
    ⟨X₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX₀⟩⟩
  exact ⟨X, mem_maximalCandidates_iff.mpr ⟨(Finset.mem_filter.mp hXS).2, fun Y hY hXY ↦
    (Finset.eq_of_subset_of_card_le hXY
      (hmax Y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY⟩))).symm.subset⟩⟩

/-- One-step factorisation of `G : OrderedPartiteGraph V k` with respect to `cand`. -/
noncomputable def factorise {V : Type u} [Fintype V] {k : ℕ} (G : OrderedPartiteGraph V k)
    (cand : Set (Finset V)) (hne : (maximalCandidates cand).Nonempty) :
    OrderedPartiteGraph (V ⊕ { X : Finset V // X ∈ maximalCandidates cand }) (k + 1) where
  graph := { Adj := fun a b ↦ match a, b with
               | .inl u, .inl v => G.graph.Adj u v | .inl y, .inr X => y ∈ X.1
               | .inr X, .inl y => y ∈ X.1 | .inr _, .inr _ => False
             symm := ⟨fun a b h ↦ by cases a <;> cases b <;> first | exact h.symm | exact h⟩
             loopless := ⟨fun a h ↦ by
               cases a with | inl _ => exact G.graph.loopless.irrefl _ h | inr _ => exact h⟩ }
  part := Fin.lastCases (Set.range Sum.inr) (fun j ↦ Sum.inl '' G.part j)
  part_nonempty i := by
    refine Fin.lastCases (let ⟨X, hX⟩ := hne; ⟨.inr ⟨X, hX⟩, by simp⟩) (fun j ↦ ?_) i
    exact let ⟨v, hv⟩ := G.part_nonempty j; ⟨.inl v, by simp [hv]⟩
  part_disjoint i₁ i₂ hne' := by
    revert i₂ hne'; refine Fin.lastCases (fun i₂ ↦ ?_) (fun j₁ i₂ ↦ ?_) i₁ <;>
      refine Fin.lastCases (fun h ↦ ?_) (fun j₂ h ↦ ?_) i₂
    · exact (h rfl).elim
    · simp [Set.disjoint_left]
    · simp [Set.disjoint_left]
    · simp only [Fin.lastCases_castSucc, Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
      cases Sum.inl_injective heq
      exact Set.disjoint_left.mp (G.part_disjoint fun h' ↦ h (congrArg Fin.castSucc h')) hu hv
  iUnion_part := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    cases x with | inl v => exact let ⟨j, hj⟩ := G.exists_mem_part v; ⟨j.castSucc, by simp [hj]⟩
                 | inr _ => exact ⟨Fin.last k, by simp⟩
  not_adj_of_mem_part {i u v} hu hv := by
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last] at hu hv; rcases hu with ⟨_, rfl⟩; rcases hv with ⟨_, rfl⟩; simp
    | cast j =>
      rw [Fin.lastCases_castSucc] at hu hv; rcases hu with ⟨_, hu', rfl⟩
      rcases hv with ⟨_, hv', rfl⟩; exact G.not_adj_of_mem_part hu' hv'

section FactoriseSimp
variable {V : Type u} [Fintype V] {k : ℕ} {G : OrderedPartiteGraph V k}
  {cand : Set (Finset V)} {hne : (maximalCandidates cand).Nonempty}

@[simp] theorem factorise_adj_inl_inl (u v : V) :
    (factorise G cand hne).graph.Adj (Sum.inl u) (Sum.inl v) ↔ G.graph.Adj u v := Iff.rfl

@[simp] theorem factorise_adj_inl_inr (y : V)
    (X : { X : Finset V // X ∈ maximalCandidates cand }) :
    (factorise G cand hne).graph.Adj (Sum.inl y) (Sum.inr X) ↔ y ∈ X.1 := Iff.rfl

@[simp] theorem factorise_adj_inr_inl
    (X : { X : Finset V // X ∈ maximalCandidates cand }) (y : V) :
    (factorise G cand hne).graph.Adj (Sum.inr X) (Sum.inl y) ↔ y ∈ X.1 := Iff.rfl

@[simp] theorem factorise_adj_inr_inr
    (X₁ X₂ : { X : Finset V // X ∈ maximalCandidates cand }) :
    ¬ (factorise G cand hne).graph.Adj (Sum.inr X₁) (Sum.inr X₂) := not_false

@[simp] theorem factorise_part_castSucc (j : Fin k) :
    (factorise G cand hne).part j.castSucc = Sum.inl '' G.part j := by
  dsimp only [factorise]; rw [Fin.lastCases_castSucc]

@[simp] theorem factorise_part_last :
    (factorise G cand hne).part (Fin.last k) = Set.range Sum.inr := by
  dsimp only [factorise]; rw [Fin.lastCases_last]

/-- Part `i` of `factorise G cand hne` when `i < k`. -/
theorem factorise_part_of_lt {i : Fin (k + 1)} (hi : i.1 < k) :
    (factorise G cand hne).part i = Sum.inl '' G.part ⟨i.1, hi⟩ := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin k, i = j.castSucc := ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
  exact factorise_part_castSucc j
end FactoriseSimp

/-- Bundled finite ordered `k`-partite graph for iterated series. -/
structure PartiteGraphAt (k : ℕ) : Type (u + 1) where
  /-- Vertex type at this step of the series. -/ Vertex : Type u
  /-- Finiteness of `Vertex`. -/ [fintype : Fintype Vertex]
  /-- Ordered `k`-partite graph structure on `Vertex`. -/ graph : OrderedPartiteGraph Vertex k

/-- Canonical `Fintype` instance on `PartiteGraphAt.Vertex`. -/
instance instFintypePartiteGraphAtVertex {k : ℕ} (P : PartiteGraphAt k) : Fintype P.Vertex :=
  P.fintype

/-- The iterated factorisation series starting from a `2`-partite graph `H`. -/
noncomputable def factorSeries
    (cand : ∀ {V : Type u} [Fintype V] {k : ℕ}, OrderedPartiteGraph V k → Set (Finset V))
    {W₀ : Type u} [Fintype W₀] (H : OrderedPartiteGraph W₀ 2) :
    (i : ℕ) → Option (PartiteGraphAt.{u} (i + 1))
  | 0 => none | 1 => some ⟨W₀, H⟩
  | i + 2 => match factorSeries cand H (i + 1) with
    | none => none
    | some P => by
      classical
      exact if hne : (maximalCandidates (cand P.graph)).Nonempty then
        some ⟨P.Vertex ⊕ { X : Finset P.Vertex // X ∈ maximalCandidates (cand P.graph) },
          factorise P.graph (cand P.graph) hne⟩ else none

section FactorSeriesLemmas
variable {cand : ∀ {V : Type u} [Fintype V] {k : ℕ}, OrderedPartiteGraph V k → Set (Finset V)}
  {W₀ : Type u} [Fintype W₀] {H : OrderedPartiteGraph W₀ 2}

@[simp] theorem factorSeries_zero : factorSeries cand H 0 = none := rfl

@[simp] theorem factorSeries_one : factorSeries cand H 1 = some ⟨W₀, H⟩ := rfl

/-- If step `i + 1` of `factorSeries` is `none`, then step `i + 2` is `none`. -/
theorem factorSeries_succ_succ_of_none {i : ℕ} (h : factorSeries cand H (i + 1) = none) :
    factorSeries cand H (i + 2) = none := by simp [factorSeries, h]

/-- If step `i + 1` is `some P` with no maximal candidates, step `i + 2` is `none`. -/
theorem factorSeries_succ_succ_of_not_nonempty {i : ℕ} {P : PartiteGraphAt (i + 2)}
    (h : factorSeries cand H (i + 1) = some P)
    (hne : ¬ (maximalCandidates (cand P.graph)).Nonempty) :
    factorSeries cand H (i + 2) = none := by classical simp [factorSeries, h, hne]

/-- If step `i + 1` is `some P` and maximal candidates are nonempty, step `i + 2` applies
`factorise`. -/
theorem factorSeries_succ_succ_of_nonempty {i : ℕ} {P : PartiteGraphAt (i + 2)}
    (h : factorSeries cand H (i + 1) = some P)
    (hne : (maximalCandidates (cand P.graph)).Nonempty)
    [Fintype (P.Vertex ⊕ { X : Finset P.Vertex // X ∈ maximalCandidates (cand P.graph) })] :
    factorSeries cand H (i + 2) =
      some ⟨P.Vertex ⊕ { X : Finset P.Vertex // X ∈ maximalCandidates (cand P.graph) },
        factorise P.graph (cand P.graph) hne⟩ := by
  classical simp only [factorSeries, h, hne, ↓reduceDIte, Option.some.injEq]
  congr 1; exact Subsingleton.elim _ _

/-- Once `factorSeries` becomes `none` at `m ≥ 1`, all subsequent entries `n ≥ m` are `none`. -/
theorem factorSeries_eq_none_of_le {m n : ℕ} (hm : factorSeries cand H m = none) (hm1 : 1 ≤ m)
    (hmn : m ≤ n) : factorSeries cand H n = none := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  induction d with
  | zero => exact hm
  | succ d ih => obtain ⟨p, hp⟩ : ∃ p, m + d = p + 1 := ⟨m + d - 1, by omega⟩
                 rw [show m + (d + 1) = p + 2 by omega]
                 exact factorSeries_succ_succ_of_none (hp ▸ ih (by omega))
end FactorSeriesLemmas

/-- A factorisation series terminates if `factorSeries cand H (i + 1) = none` for some `i ≥ 1`. -/
def SeriesTerminates
    (cand : ∀ {V : Type u} [Fintype V] {k : ℕ}, OrderedPartiteGraph V k → Set (Finset V))
    {W₀ : Type u} [Fintype W₀] (H : OrderedPartiteGraph W₀ 2) : Prop :=
  ∃ i ≥ 1, factorSeries cand H (i + 1) = none

/-- A candidate operator `cand` is equivariant if it commutes with `Finset.map` along any
`PartiteIso`. -/
def IsFactorEquivariant
    (cand : ∀ {V : Type u} [Fintype V] {k : ℕ}, OrderedPartiteGraph V k → Set (Finset V)) :
    Prop :=
  ∀ ⦃V₁ V₂ : Type u⦄ [Fintype V₁] [Fintype V₂] {k : ℕ}
    {G₁ : OrderedPartiteGraph V₁ k} {G₂ : OrderedPartiteGraph V₂ k}
    (e : PartiteIso G₁ G₂) (X : Finset V₁), X.map e.toEquiv.toEmbedding ∈ cand G₂ ↔ X ∈ cand G₁

section CandOps
variable {cand : ∀ {V : Type u} [Fintype V] {k : ℕ}, OrderedPartiteGraph V k → Set (Finset V)}

lemma seriesTerminates_def {W₀ : Type u} [Fintype W₀] {H : OrderedPartiteGraph W₀ 2} :
    SeriesTerminates cand H = (∃ i ≥ 1, factorSeries cand H (i + 1) = none) := rfl

@[simp, grind =] theorem seriesTerminates_iff
    {W₀ : Type u} [Fintype W₀] {H : OrderedPartiteGraph W₀ 2} :
    SeriesTerminates cand H ↔ ∃ i ≥ 1, factorSeries cand H (i + 1) = none := Iff.rfl

lemma isFactorEquivariant_def :
    IsFactorEquivariant cand =
      (∀ ⦃V₁ V₂ : Type u⦄ [Fintype V₁] [Fintype V₂] {k : ℕ}
        {G₁ : OrderedPartiteGraph V₁ k} {G₂ : OrderedPartiteGraph V₂ k}
        (e : PartiteIso G₁ G₂) (X : Finset V₁),
        X.map e.toEquiv.toEmbedding ∈ cand G₂ ↔ X ∈ cand G₁) := rfl
end CandOps

/-- Mapping a candidate set along an equivalence commutes with taking `maximalCandidates`. -/
theorem mem_maximalCandidates_map_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) {cand₁ : Set (Finset V₁)} {cand₂ : Set (Finset V₂)}
    (hcand : ∀ X : Finset V₁, X.map e.toEmbedding ∈ cand₂ ↔ X ∈ cand₁) (X : Finset V₁) :
    X.map e.toEmbedding ∈ maximalCandidates cand₂ ↔ X ∈ maximalCandidates cand₁ := by
  simp only [mem_maximalCandidates_iff, hcand]
  refine ⟨fun ⟨hX, hmax⟩ ↦ ⟨hX, fun Y hY hXY ↦ Finset.map_subset_map.mp
    (hmax _ ((hcand Y).mpr hY) (Finset.map_subset_map.mpr hXY))⟩, fun ⟨hX, hmax⟩ ↦ ⟨hX, ?_⟩⟩
  intro Y' hY' hXY'
  have hmap : (Y'.map e.symm.toEmbedding).map e.toEmbedding = Y' := by
    ext; simp [Finset.mem_map_equiv]
  rw [← hmap] at hY' hXY' ⊢
  exact Finset.map_subset_map.mpr (hmax _ ((hcand _).mp hY') (Finset.map_subset_map.mp hXY'))

section EquivOps
variable {cand : ∀ {V : Type u} [Fintype V] {k : ℕ}, OrderedPartiteGraph V k → Set (Finset V)}

/-- Equivariant candidate operators preserve membership in `maximalCandidates`. -/
theorem IsFactorEquivariant.mem_maximalCandidates_iff (hcand : IsFactorEquivariant cand)
    {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] {k : ℕ}
    {G₁ : OrderedPartiteGraph V₁ k} {G₂ : OrderedPartiteGraph V₂ k}
    (e : PartiteIso G₁ G₂) (X : Finset V₁) :
    X.map e.toEquiv.toEmbedding ∈ maximalCandidates (cand G₂) ↔
      X ∈ maximalCandidates (cand G₁) := mem_maximalCandidates_map_iff e.toEquiv (hcand e) X

/-- Equivariant candidate operators preserve nonemptiness of `maximalCandidates`. -/
theorem IsFactorEquivariant.maximalCandidates_nonempty_iff (hcand : IsFactorEquivariant cand)
    {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] {k : ℕ}
    {G₁ : OrderedPartiteGraph V₁ k} {G₂ : OrderedPartiteGraph V₂ k} (e : PartiteIso G₁ G₂) :
    (maximalCandidates (cand G₂)).Nonempty ↔ (maximalCandidates (cand G₁)).Nonempty := by
  rw [Papers.arxiv_2103_04451.maximalCandidates_nonempty_iff,
    Papers.arxiv_2103_04451.maximalCandidates_nonempty_iff]
  refine ⟨fun ⟨Y', hY'⟩ ↦ ⟨Y'.map e.toEquiv.symm.toEmbedding, (hcand e _).mp ?_⟩,
    fun ⟨X, hX⟩ ↦ ⟨X.map e.toEquiv.toEmbedding, (hcand e X).mpr hX⟩⟩
  have hmap : (Y'.map e.toEquiv.symm.toEmbedding).map e.toEquiv.toEmbedding = Y' := by
    ext; simp [Finset.mem_map_equiv]
  exact hmap.symm ▸ hY'

/-- Transporting `factorise` along a `PartiteIso` when the candidate sets correspond. -/
def PartiteIso.factorise {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {k : ℕ}
    {G₁ : OrderedPartiteGraph V₁ k} {G₂ : OrderedPartiteGraph V₂ k}
    (e : PartiteIso G₁ G₂) {cand₁ : Set (Finset V₁)} {cand₂ : Set (Finset V₂)}
    (hcand : ∀ X : Finset V₁, X.map e.toEquiv.toEmbedding ∈ cand₂ ↔ X ∈ cand₁)
    (hne₁ : (maximalCandidates cand₁).Nonempty) (hne₂ : (maximalCandidates cand₂).Nonempty) :
    PartiteIso (Papers.arxiv_2103_04451.factorise G₁ cand₁ hne₁)
      (Papers.arxiv_2103_04451.factorise G₂ cand₂ hne₂) :=
  let hmax := mem_maximalCandidates_map_iff e.toEquiv hcand
  { toFun := Sum.map e fun X ↦ ⟨X.1.map e.toEquiv.toEmbedding, (hmax X.1).mpr X.2⟩
    invFun := Sum.map e.symm fun Y ↦ ⟨Y.1.map e.toEquiv.symm.toEmbedding, (hmax _).mp (by
      have h : (Y.1.map e.toEquiv.symm.toEmbedding).map e.toEquiv.toEmbedding = Y.1 := by
        ext; simp [Finset.mem_map_equiv]
      exact h.symm ▸ Y.2)⟩
    left_inv := fun x ↦ by cases x with
      | inl _ => simp | inr _ => exact congrArg Sum.inr (Subtype.ext (by ext; simp))
    right_inv := fun y ↦ by cases y with
      | inl _ => simp | inr _ => exact congrArg Sum.inr (Subtype.ext (by
        ext; simp [Finset.mem_map_equiv]))
    map_rel_iff' := fun {a b} ↦ by cases a <;> cases b <;> simp
    map_part := fun i x ↦ by
      revert x; refine Fin.lastCases (fun x ↦ ?_) (fun j x ↦ ?_) i <;> cases x <;> simp }

/-- `factorise` commutes with `PartiteIso` under any equivariant candidate operator. -/
def factorisePartiteIso (hcand : IsFactorEquivariant cand)
    {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] {k : ℕ}
    {G₁ : OrderedPartiteGraph V₁ k} {G₂ : OrderedPartiteGraph V₂ k}
    (e : PartiteIso G₁ G₂) (hne₁ : (maximalCandidates (cand G₁)).Nonempty) :
    PartiteIso (factorise G₁ (cand G₁) hne₁)
      (factorise G₂ (cand G₂) ((hcand.maximalCandidates_nonempty_iff e).mpr hne₁)) :=
  e.factorise (hcand e) hne₁ _

/-- An equivariant `factorSeries` yields part-preservingly isomorphic graphs at every step. -/
theorem IsFactorEquivariant.factorSeries_partiteIso (hcand : IsFactorEquivariant cand)
    {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂]
    {H₁ : OrderedPartiteGraph W₁ 2} {H₂ : OrderedPartiteGraph W₂ 2} (e : PartiteIso H₁ H₂) :
    ∀ m : ℕ, ((factorSeries cand H₁ m).isSome ↔ (factorSeries cand H₂ m).isSome) ∧
      ∀ P₁ P₂, factorSeries cand H₁ m = some P₁ → factorSeries cand H₂ m = some P₂ →
        Nonempty (PartiteIso P₁.graph P₂.graph) := by
  intro m; induction m with
  | zero => simp
  | succ m ih => cases m with
    | zero => refine ⟨by simp, fun P₁ P₂ h₁ h₂ ↦ ?_⟩
              simp only [factorSeries, Option.some.injEq] at h₁ h₂
              cases h₁; cases h₂; exact ⟨e⟩
    | succ m => cases h₁ : factorSeries cand H₁ (m + 1) with
      | none =>
        have h₂ : factorSeries cand H₂ (m + 1) = none := Option.not_isSome_iff_eq_none.mp
          fun hs ↦ by have := (ih.1).mpr hs; rw [h₁] at this; simp at this
        rw [factorSeries_succ_succ_of_none h₁, factorSeries_succ_succ_of_none h₂]; simp
      | some P₁ =>
        obtain ⟨P₂, h₂⟩ := Option.isSome_iff_exists.mp ((ih.1).mp (by rw [h₁]; simp))
        obtain ⟨eP⟩ := ih.2 P₁ P₂ h₁ h₂; have heff := hcand.maximalCandidates_nonempty_iff eP
        by_cases hne₁ : (maximalCandidates (cand P₁.graph)).Nonempty
        · have hs₁ := factorSeries_succ_succ_of_nonempty h₁ hne₁
          have hs₂ := factorSeries_succ_succ_of_nonempty h₂ (heff.mpr hne₁)
          refine ⟨by simp [hs₁, hs₂], fun Q₁ Q₂ hQ₁ hQ₂ ↦ ?_⟩
          rw [hs₁, Option.some.injEq] at hQ₁; rw [hs₂, Option.some.injEq] at hQ₂
          cases hQ₁; cases hQ₂; exact ⟨eP.factorise (hcand eP) hne₁ (heff.mpr hne₁)⟩
        · rw [factorSeries_succ_succ_of_not_nonempty h₁ hne₁,
            factorSeries_succ_succ_of_not_nonempty h₂ fun h ↦ hne₁ (heff.mp h)]; simp

/-- Equivariant `factorSeries` preserves termination under `PartiteIso`. -/
theorem IsFactorEquivariant.seriesTerminates_iff_of_partiteIso (hcand : IsFactorEquivariant cand)
    {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂]
    {H₁ : OrderedPartiteGraph W₁ 2} {H₂ : OrderedPartiteGraph W₂ 2} (e : PartiteIso H₁ H₂) :
    SeriesTerminates cand H₁ ↔ SeriesTerminates cand H₂ := by
  simp only [seriesTerminates_iff, ← Option.not_isSome_iff_eq_none]
  exact exists_congr fun i ↦ and_congr_right fun _ ↦
    not_congr (hcand.factorSeries_partiteIso e (i + 1)).1
end EquivOps

/-! ### 5. Weak-factor, factor, and clean-factor operators -/

section Operators

variable {V : Type u} [Fintype V] {k : ℕ}

/-- The candidate set `V^+_k(G)` for the weak-factor operator. -/
noncomputable def weakFactorCandidates (G : OrderedPartiteGraph V k) : Set (Finset V) := by
  classical exact if hk : 2 ≤ k then
    { X | ∃ S : Finset V, (S : Set V) ⊆ G.part ⟨k - 1, by omega⟩ ∧ 2 ≤ S.card ∧
      2 ≤ (G.commonNbrFinset S).card ∧ (X : Set V) = (S : Set V) ∪ G.commonNbrFinset S } else ∅

theorem mem_weakFactorCandidates_iff {G : OrderedPartiteGraph V k} (hk : 2 ≤ k) {X : Finset V} :
    X ∈ weakFactorCandidates G ↔
      ∃ S : Finset V, (S : Set V) ⊆ G.part ⟨k - 1, by omega⟩ ∧ 2 ≤ S.card ∧
        2 ≤ (G.commonNbrFinset S).card ∧ (X : Set V) = (S : Set V) ∪ G.commonNbrFinset S := by
  classical simp [weakFactorCandidates, hk]

theorem mem_weakFactorCandidates_iff_union [DecidableEq V] {G : OrderedPartiteGraph V k}
    (hk : 2 ≤ k) {X : Finset V} :
    X ∈ weakFactorCandidates G ↔
      ∃ S : Finset V, (S : Set V) ⊆ G.part ⟨k - 1, by omega⟩ ∧ 2 ≤ S.card ∧
        2 ≤ (G.commonNbrFinset S).card ∧ X = S ∪ G.commonNbrFinset S := by
  simp only [mem_weakFactorCandidates_iff hk, ← Finset.coe_union, Finset.coe_inj]

/-- If `X ∈ weakFactorCandidates G`, then `2 ≤ k`. -/
theorem two_le_of_mem_weakFactorCandidates {G : OrderedPartiteGraph V k} {X : Finset V}
    (hX : X ∈ weakFactorCandidates G) : 2 ≤ k := by
  classical by_contra hk; simp [weakFactorCandidates, hk] at hX

private lemma disjoint_part_commonNbrFinset {G : OrderedPartiteGraph V k} {i : Fin k}
    {S : Finset V} (hSsub : (S : Set V) ⊆ G.part i) (hSne : S.Nonempty) :
    Disjoint (G.part i) (G.commonNbrFinset S : Set V) := by
  rw [Set.disjoint_left]; intro w hw hcom; obtain ⟨x, hx⟩ := hSne
  exact G.not_adj_of_mem_part (hSsub hx) hw ((G.mem_commonNbrFinset.mp hcom) x hx)

private lemma mk_upperBiclique {G : OrderedPartiteGraph V k} (hk : 2 ≤ k) {A : Finset V}
    (hAsub : (A : Set V) ⊆ G.part ⟨k - 1, by omega⟩) (hAc : 2 ≤ A.card)
    (hcom : 2 ≤ (G.commonNbrFinset A).card) :
    G.IsNonSimpleUpperBiclique hk A (G.commonNbrFinset A) :=
  have hdisj := disjoint_part_commonNbrFinset hAsub (Finset.card_pos.mp (by omega))
  ⟨⟨Set.disjoint_of_subset_left hAsub hdisj, fun a ha b hb ↦ (G.mem_commonNbrFinset.mp hb) a ha⟩,
    hAsub, fun b hb hm ↦ Set.disjoint_left.mp hdisj hm hb, hAc, hcom⟩

/-- Maximal weak-factor candidates correspond to maximal non-simple upper bicliques of `G`. -/
theorem mem_weakFactorCandidates_maximal_iff_isNonSimpleUpperBiclique
    {G : OrderedPartiteGraph V k} (hk : 2 ≤ k) {X : Finset V} :
    X ∈ maximalCandidates (weakFactorCandidates G) ↔
      ∃ A B : Finset V,
        Maximal (fun p : Finset V × Finset V ↦ G.IsNonSimpleUpperBiclique hk p.1 p.2) (A, B) ∧
        (X : Set V) = (A : Set V) ∪ B := by
  classical
  have hsub : ∀ {A B : Finset V},
      G.IsNonSimpleUpperBiclique hk A B → B ⊆ G.commonNbrFinset A := fun h b hb ↦
    G.mem_commonNbrFinset.mpr fun a ha ↦ h.1.2 a ha b hb
  rw [mem_maximalCandidates_iff, mem_weakFactorCandidates_iff hk]; constructor
  · rintro ⟨⟨S, hSsub, hScard, hcom, hX⟩, hmax⟩
    have hbic := mk_upperBiclique hk hSsub hScard hcom
    refine ⟨S, G.commonNbrFinset S, ⟨hbic, fun ⟨A', B'⟩ hbic' ⟨hAA', hBB'⟩ ↦ ?_⟩, hX⟩
    have hYX : (A' : Set V) ∪ G.commonNbrFinset A' ⊆ (S : Set V) ∪ G.commonNbrFinset S := by
      rw [← Finset.coe_union, ← hX]; exact Finset.coe_subset.mpr (hmax (A' ∪ G.commonNbrFinset A')
        ((mem_weakFactorCandidates_iff hk).mpr ⟨A', hbic'.2.1, hbic'.2.2.2.1,
          le_trans hbic'.2.2.2.2 (Finset.card_le_card (hsub hbic')), Finset.coe_union _ _⟩)
        fun v hv ↦ by have hv' : v ∈ (X : Set V) := hv; rw [hX] at hv'
                      exact hv'.elim (fun h ↦ Finset.mem_union_left _ (hAA' h))
                        (fun h ↦ Finset.mem_union_right _ (hsub hbic' (hBB' h))))
    exact ⟨fun a ha ↦ (hYX (Or.inl ha)).elim id fun hb ↦ absurd (hbic'.2.1 ha) (hbic.2.2.1 a hb),
      fun b hb ↦ (hYX (Or.inr (hsub hbic' hb))).elim
        (fun hbS ↦ absurd (hSsub hbS) (hbic'.2.2.1 b hb)) id⟩
  · rintro ⟨A, B, ⟨hbic, hmax⟩, hX⟩
    have hBeq : B = G.commonNbrFinset A := Finset.Subset.antisymm (hsub hbic)
      (hmax (y := (A, G.commonNbrFinset A)) (mk_upperBiclique hk hbic.2.1 hbic.2.2.2.1
        (le_trans hbic.2.2.2.2 (Finset.card_le_card (hsub hbic)))) ⟨Finset.Subset.rfl, hsub hbic⟩).2
    subst hBeq; refine ⟨⟨A, hbic.2.1, hbic.2.2.2.1, hbic.2.2.2.2, hX⟩, fun Y hY hXY ↦ ?_⟩
    obtain ⟨A', hA'sub, hA'card, hcom', hYeq⟩ := (mem_weakFactorCandidates_iff hk).mp hY
    have hbicA' := mk_upperBiclique hk hA'sub hA'card hcom'
    have hXY' : (A : Set V) ∪ G.commonNbrFinset A ⊆ (A' : Set V) ∪ G.commonNbrFinset A' := by
      rw [← hX, ← hYeq]; exact Finset.coe_subset.mpr hXY
    have hback := hmax (y := (A', G.commonNbrFinset A')) hbicA'
      ⟨fun a ha ↦ (hXY' (Or.inl ha)).elim id fun hc ↦ absurd (hbic.2.1 ha) (hbicA'.2.2.1 a hc),
       fun b hb ↦ (hXY' (Or.inr hb)).elim (fun hb' ↦ absurd (hA'sub hb') (hbic.2.2.1 b hb)) id⟩
    rw [← Finset.coe_subset, hYeq, hX]; exact Set.union_subset_union hback.1 hback.2

/-- The candidate set `V^\circ_k(G)` for the factor operator. -/
noncomputable def factorCandidates (G : OrderedPartiteGraph V k) : Set (Finset V) := by
  classical exact if hk : 2 ≤ k then
    { X ∈ weakFactorCandidates G | 2 ≤ (G.commonLevelNbrFinset
      (X.filter (· ∈ G.part ⟨k - 1, by omega⟩)) ⟨k - 2, by omega⟩).card } else ∅

private lemma filter_part_eq_of_weakFactor {G : OrderedPartiteGraph V k} {i : Fin k}
    {S X : Finset V} [DecidablePred (· ∈ G.part i)] (hSsub : (S : Set V) ⊆ G.part i)
    (hSne : S.Nonempty) (hX : (X : Set V) = (S : Set V) ∪ G.commonNbrFinset S) :
    X.filter (· ∈ G.part i) = S := by
  have hdisj := disjoint_part_commonNbrFinset hSsub hSne
  ext v; simp only [Finset.mem_filter]; refine ⟨fun ⟨hvX, hvi⟩ ↦ ?_, fun hvS ↦ ⟨?_, hSsub hvS⟩⟩
  · have hv' : v ∈ (X : Set V) := hvX; rw [hX] at hv'
    exact hv'.elim id fun hcom ↦ absurd hcom (Set.disjoint_left.mp hdisj hvi)
  · rw [← Finset.mem_coe, hX]; exact Or.inl hvS

private lemma mem_refined_cand_iff {G : OrderedPartiteGraph V k} (hk : 2 ≤ k) {i : Fin k}
    (hi : i.1 = k - 1) [DecidablePred (· ∈ G.part i)] {X : Finset V} (P : Finset V → Prop) :
    (X ∈ weakFactorCandidates G ∧ P (X.filter (· ∈ G.part i))) ↔
      ∃ S : Finset V, (S : Set V) ⊆ G.part ⟨k - 1, by omega⟩ ∧ 2 ≤ S.card ∧
        2 ≤ (G.commonNbrFinset S).card ∧ (X : Set V) = (S : Set V) ∪ G.commonNbrFinset S ∧
        P S := by
  have hflt {S : Finset V} (hS : (S : Set V) ⊆ G.part ⟨k - 1, by omega⟩) (hSc : 2 ≤ S.card)
      (hX : (X : Set V) = (S : Set V) ∪ G.commonNbrFinset S) : X.filter (· ∈ G.part i) = S :=
    filter_part_eq_of_weakFactor ((Fin.ext hi : i = ⟨k - 1, by omega⟩) ▸ hS)
      (Finset.card_pos.mp (by omega)) hX
  refine ⟨fun ⟨hXw, hP⟩ ↦ let ⟨S, hS, hSc, hcom, hX⟩ := (mem_weakFactorCandidates_iff hk).mp hXw
      ⟨S, hS, hSc, hcom, hX, by rwa [hflt hS hSc hX] at hP⟩,
    fun ⟨S, hS, hSc, hcom, hX, hP⟩ ↦
      ⟨(mem_weakFactorCandidates_iff hk).mpr ⟨S, hS, hSc, hcom, hX⟩, by rwa [hflt hS hSc hX]⟩⟩

theorem mem_factorCandidates_iff {G : OrderedPartiteGraph V k} (hk : 2 ≤ k) {X : Finset V} :
    X ∈ factorCandidates G ↔
      ∃ S : Finset V, (S : Set V) ⊆ G.part ⟨k - 1, by omega⟩ ∧ 2 ≤ S.card ∧
        2 ≤ (G.commonNbrFinset S).card ∧ (X : Set V) = (S : Set V) ∪ G.commonNbrFinset S ∧
        2 ≤ (G.commonLevelNbrFinset S ⟨k - 2, by omega⟩).card := by
  classical
  simp only [factorCandidates, hk, ↓reduceDIte, Set.mem_ofPred_eq]
  exact mem_refined_cand_iff hk rfl fun S ↦ 2 ≤ (G.commonLevelNbrFinset S ⟨k - 2, by omega⟩).card

/-- The candidate set `V^*_k(G)` for the clean-factor operator. -/
noncomputable def cleanFactorCandidates (G : OrderedPartiteGraph V k) : Set (Finset V) := by
  classical exact if hk1 : k < 2 then ∅ else if hk2 : k = 2 then weakFactorCandidates G
    else if hk3 : k = 3 then
      { X ∈ weakFactorCandidates G | let S := X.filter (· ∈ G.part ⟨2, by omega⟩)
        2 ≤ (G.commonLevelNbrFinset S ⟨1, by omega⟩).card ∧
        2 ≤ (G.commonLevelNbrFinset S ⟨0, by omega⟩).card }
    else if hk4 : k = 4 then
      { X ∈ weakFactorCandidates G | let S := X.filter (· ∈ G.part ⟨3, by omega⟩)
        2 ≤ (G.commonLevelNbrFinset S ⟨2, by omega⟩).card ∧
        2 ≤ (G.commonLevelNbrFinset S ⟨1, by omega⟩).card ∧
        ∀ x ∈ S, ∀ y ∈ S, G.levelNbr ⟨0, by omega⟩ x = G.levelNbr ⟨0, by omega⟩ y }
    else
      { X ∈ weakFactorCandidates G | let S := X.filter (· ∈ G.part ⟨k - 1, by omega⟩)
        2 ≤ (G.commonLevelNbrFinset S ⟨k - 2, by omega⟩).card ∧
        (∀ x ∈ S, ∀ y ∈ S, G.levelNbr ⟨k - 3, by omega⟩ x = G.levelNbr ⟨k - 3, by omega⟩ y) ∧
        2 ≤ (G.commonLevelNbrFinset S ⟨1, by omega⟩).card }

theorem mem_cleanFactorCandidates_two_iff {G : OrderedPartiteGraph V 2} {X : Finset V} :
    X ∈ cleanFactorCandidates G ↔ X ∈ weakFactorCandidates G := by
  classical simp [cleanFactorCandidates]

theorem mem_cleanFactorCandidates_three_iff {G : OrderedPartiteGraph V 3} {X : Finset V} :
    X ∈ cleanFactorCandidates G ↔
      ∃ S : Finset V, (S : Set V) ⊆ G.part 2 ∧ 2 ≤ S.card ∧ 2 ≤ (G.commonNbrFinset S).card ∧
        (X : Set V) = (S : Set V) ∪ G.commonNbrFinset S ∧
        2 ≤ (G.commonLevelNbrFinset S 1).card ∧ 2 ≤ (G.commonLevelNbrFinset S 0).card := by
  classical
  simp only [cleanFactorCandidates, show ¬ (3 < 2) by omega, show (3 : ℕ) ≠ 2 by omega,
    ↓reduceDIte, Set.mem_ofPred_eq]
  simpa [and_assoc] using mem_refined_cand_iff (G := G) (by omega) (i := 2) rfl fun S ↦
    2 ≤ (G.commonLevelNbrFinset S 1).card ∧ 2 ≤ (G.commonLevelNbrFinset S 0).card

theorem mem_cleanFactorCandidates_four_iff {G : OrderedPartiteGraph V 4} {X : Finset V} :
    X ∈ cleanFactorCandidates G ↔
      ∃ S : Finset V, (S : Set V) ⊆ G.part 3 ∧ 2 ≤ S.card ∧ 2 ≤ (G.commonNbrFinset S).card ∧
        (X : Set V) = (S : Set V) ∪ G.commonNbrFinset S ∧
        2 ≤ (G.commonLevelNbrFinset S 2).card ∧ 2 ≤ (G.commonLevelNbrFinset S 1).card ∧
        ∀ x ∈ S, ∀ y ∈ S, G.levelNbr 0 x = G.levelNbr 0 y := by
  classical
  simp only [cleanFactorCandidates, show ¬ (4 < 2) by omega, show (4 : ℕ) ≠ 2 by omega,
    show (4 : ℕ) ≠ 3 by omega, ↓reduceDIte, Set.mem_ofPred_eq]
  simpa [and_assoc] using mem_refined_cand_iff (G := G) (by omega) (i := 3) rfl fun S ↦
    2 ≤ (G.commonLevelNbrFinset S 2).card ∧ 2 ≤ (G.commonLevelNbrFinset S 1).card ∧
      ∀ x ∈ S, ∀ y ∈ S, G.levelNbr 0 x = G.levelNbr 0 y

theorem mem_cleanFactorCandidates_five_le_iff {G : OrderedPartiteGraph V k} (hk : 5 ≤ k)
    {X : Finset V} :
    X ∈ cleanFactorCandidates G ↔
      ∃ S : Finset V, (S : Set V) ⊆ G.part ⟨k - 1, by omega⟩ ∧ 2 ≤ S.card ∧
        2 ≤ (G.commonNbrFinset S).card ∧ (X : Set V) = (S : Set V) ∪ G.commonNbrFinset S ∧
        2 ≤ (G.commonLevelNbrFinset S ⟨k - 2, by omega⟩).card ∧
        (∀ x ∈ S, ∀ y ∈ S, G.levelNbr ⟨k - 3, by omega⟩ x = G.levelNbr ⟨k - 3, by omega⟩ y) ∧
        2 ≤ (G.commonLevelNbrFinset S ⟨1, by omega⟩).card := by
  classical
  simp only [cleanFactorCandidates, show ¬ (k < 2) by omega, show k ≠ 2 by omega,
    show k ≠ 3 by omega, show k ≠ 4 by omega, ↓reduceDIte, Set.mem_ofPred_eq]
  simpa [and_assoc] using mem_refined_cand_iff (G := G) (by omega) (i := ⟨k - 1, by omega⟩) rfl
    fun S ↦ 2 ≤ (G.commonLevelNbrFinset S ⟨k - 2, by omega⟩).card ∧
      (∀ x ∈ S, ∀ y ∈ S, G.levelNbr ⟨k - 3, by omega⟩ x = G.levelNbr ⟨k - 3, by omega⟩ y) ∧
      2 ≤ (G.commonLevelNbrFinset S ⟨1, by omega⟩).card

/-- Every clean-factor candidate is a factor candidate. -/
theorem cleanFactorCandidates_subset_factorCandidates (G : OrderedPartiteGraph V k) :
    cleanFactorCandidates G ⊆ factorCandidates G := by
  intro X hX; rcases Nat.lt_trichotomy k 2 with hk | rfl | hk
  · classical simp [cleanFactorCandidates, hk] at hX
  · obtain ⟨S, hS, hSc, hcom, hXeq⟩ :=
      (mem_weakFactorCandidates_iff (by omega)).mp (mem_cleanFactorCandidates_two_iff.mp hX)
    refine (mem_factorCandidates_iff (by omega)).mpr ⟨S, hS, hSc, hcom, hXeq, le_trans hcom
      (Finset.card_le_card fun w hw ↦ ?_)⟩
    obtain ⟨j, hj⟩ := G.exists_mem_part w; fin_cases j
    · exact G.mem_commonLevelNbrFinset.mpr ⟨hj, G.mem_commonNbrFinset.mp hw⟩
    · exact absurd hw (Set.disjoint_left.mp
        (disjoint_part_commonNbrFinset hS (Finset.card_pos.mp (by omega))) hj)
  · by_cases h3 : k = 3
    · subst h3; obtain ⟨S, hS, hSc, hcom, hXeq, h1, _⟩ := mem_cleanFactorCandidates_three_iff.mp hX
      exact (mem_factorCandidates_iff (by omega)).mpr ⟨S, hS, hSc, hcom, hXeq, h1⟩
    · by_cases h4 : k = 4
      · subst h4; obtain ⟨S, hS, hSc, hcom, hXeq, h2, _⟩ := mem_cleanFactorCandidates_four_iff.mp hX
        exact (mem_factorCandidates_iff (by omega)).mpr ⟨S, hS, hSc, hcom, hXeq, h2⟩
      · obtain ⟨S, hS, hSc, hcom, hXeq, h2, _⟩ :=
          (mem_cleanFactorCandidates_five_le_iff (by omega)).mp hX
        exact (mem_factorCandidates_iff (by omega)).mpr ⟨S, hS, hSc, hcom, hXeq, h2⟩

/-- Every factor candidate is a weak-factor candidate. -/
theorem factorCandidates_subset_weakFactorCandidates (G : OrderedPartiteGraph V k) :
    factorCandidates G ⊆ weakFactorCandidates G := by
  intro X hX; classical by_cases hk : 2 ≤ k
  · obtain ⟨S, hSsub, hSc, hcom, hXeq, _⟩ := (mem_factorCandidates_iff hk).mp hX
    exact (mem_weakFactorCandidates_iff hk).mpr ⟨S, hSsub, hSc, hcom, hXeq⟩
  · simp [factorCandidates, hk] at hX

/-- Effectiveness of `weakFactorCandidates` implies `2 ≤ k`. -/
theorem two_le_of_maximalCandidates_weakFactorCandidates_nonempty {G : OrderedPartiteGraph V k}
    (hne : (maximalCandidates (weakFactorCandidates G)).Nonempty) : 2 ≤ k :=
  let ⟨_, hX⟩ := maximalCandidates_nonempty_iff.mp hne; two_le_of_mem_weakFactorCandidates hX

/-- One-step weak-factor graph `G^+` when `weakFactorCandidates` is effective. -/
noncomputable def weakFactorGraph (G : OrderedPartiteGraph V k)
    (hne : (maximalCandidates (weakFactorCandidates G)).Nonempty) : OrderedPartiteGraph
    (V ⊕ { X : Finset V // X ∈ maximalCandidates (weakFactorCandidates G) }) (k + 1) :=
  factorise G (weakFactorCandidates G) hne

lemma weakFactorGraph_def (G : OrderedPartiteGraph V k)
    (hne : (maximalCandidates (weakFactorCandidates G)).Nonempty) :
    weakFactorGraph G hne = factorise G (weakFactorCandidates G) hne := rfl

/-- One-step factor graph `G^\circ` when `factorCandidates` is effective. -/
noncomputable def factorGraph (G : OrderedPartiteGraph V k)
    (hne : (maximalCandidates (factorCandidates G)).Nonempty) : OrderedPartiteGraph
    (V ⊕ { X : Finset V // X ∈ maximalCandidates (factorCandidates G) }) (k + 1) :=
  factorise G (factorCandidates G) hne

lemma factorGraph_def (G : OrderedPartiteGraph V k)
    (hne : (maximalCandidates (factorCandidates G)).Nonempty) :
    factorGraph G hne = factorise G (factorCandidates G) hne := rfl

/-- One-step clean-factor graph `G^*` when `cleanFactorCandidates` is effective. -/
noncomputable def cleanFactorGraph (G : OrderedPartiteGraph V k)
    (hne : (maximalCandidates (cleanFactorCandidates G)).Nonempty) : OrderedPartiteGraph
    (V ⊕ { X : Finset V // X ∈ maximalCandidates (cleanFactorCandidates G) }) (k + 1) :=
  factorise G (cleanFactorCandidates G) hne

lemma cleanFactorGraph_def (G : OrderedPartiteGraph V k)
    (hne : (maximalCandidates (cleanFactorCandidates G)).Nonempty) :
    cleanFactorGraph G hne = factorise G (cleanFactorCandidates G) hne := rfl
end Operators

section Equivariance
private lemma map_levelNbr_forall_eq_iff {V₁ V₂ : Type*} {k : ℕ}
    {G₁ : OrderedPartiteGraph V₁ k} {G₂ : OrderedPartiteGraph V₂ k}
    (e : PartiteIso G₁ G₂) (S : Finset V₁) (i : Fin k) :
    (∀ x ∈ S.map e.toEquiv.toEmbedding, ∀ y ∈ S.map e.toEquiv.toEmbedding,
      G₂.levelNbr i x = G₂.levelNbr i y) ↔
    (∀ x ∈ S, ∀ y ∈ S, G₁.levelNbr i x = G₁.levelNbr i y) := by
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, PartiteIso.coe_toEquiv,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ by
    rw [e.map_levelNbr i x, e.map_levelNbr i y,
      (Set.image_injective.mpr (EquivLike.injective e)).eq_iff]

private lemma map_weakFactor_transfer_with {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {k : ℕ}
    {G₁ : OrderedPartiteGraph V₁ k} {G₂ : OrderedPartiteGraph V₂ k}
    (e : PartiteIso G₁ G₂) (X : Finset V₁) (i : Fin k) {P : Finset V₁ → Prop} {Q : Finset V₂ → Prop}
    (hPQ : ∀ S : Finset V₁, Q (S.map e.toEquiv.toEmbedding) ↔ P S) :
    (∃ S' : Finset V₂, (S' : Set V₂) ⊆ G₂.part i ∧ 2 ≤ S'.card ∧
      2 ≤ (G₂.commonNbrFinset S').card ∧
      (X.map e.toEquiv.toEmbedding : Set V₂) = (S' : Set V₂) ∪ G₂.commonNbrFinset S' ∧ Q S') ↔
    (∃ S : Finset V₁, (S : Set V₁) ⊆ G₁.part i ∧ 2 ≤ S.card ∧ 2 ≤ (G₁.commonNbrFinset S).card ∧
      (X : Set V₁) = (S : Set V₁) ∪ G₁.commonNbrFinset S ∧ P S) := by
  let f := e.toEquiv.toEmbedding
  have htr (S : Finset V₁) : ((S.map f : Set V₂) ⊆ G₂.part i ∧ 2 ≤ (S.map f).card ∧
      2 ≤ (G₂.commonNbrFinset (S.map f)).card ∧ ((X.map f : Finset V₂) : Set V₂) =
        (S.map f : Set V₂) ∪ G₂.commonNbrFinset (S.map f)) ↔
      ((S : Set V₁) ⊆ G₁.part i ∧ 2 ≤ S.card ∧ 2 ≤ (G₁.commonNbrFinset S).card ∧
        (X : Set V₁) = (S : Set V₁) ∪ G₁.commonNbrFinset S) := by
    rw [e.map_commonNbrFinset S, Finset.coe_map, Finset.coe_map, Finset.coe_map, Finset.card_map,
      Finset.card_map]; simp only [f, Equiv.coe_toEmbedding, PartiteIso.coe_toEquiv]
    rw [show (e '' (S : Set V₁) ⊆ G₂.part i) ↔ ((S : Set V₁) ⊆ G₁.part i) by
      simp only [Set.image_subset_iff]; exact forall₂_congr fun _ _ ↦ e.map_part_iff,
      ← Set.image_union, (Set.image_injective.mpr (EquivLike.injective e)).eq_iff]
  refine ⟨fun ⟨S', h1, h2, h3, h4, h5⟩ ↦ ?_, fun ⟨S, h1, h2, h3, h4, h5⟩ ↦ ?_⟩
  · let S := S'.map e.toEquiv.symm.toEmbedding
    have hmap : S.map f = S' := by ext; simp [S, f, Finset.mem_map_equiv]
    rw [← hmap] at h1 h2 h3 h4 h5
    obtain ⟨g1, g2, g3, g4⟩ := (htr S).mp ⟨h1, h2, h3, h4⟩; exact ⟨S, g1, g2, g3, g4, (hPQ S).mp h5⟩
  · obtain ⟨g1, g2, g3, g4⟩ := (htr S).mpr ⟨h1, h2, h3, h4⟩
    exact ⟨S.map f, g1, g2, g3, g4, (hPQ S).mpr h5⟩

/-- `weakFactorCandidates` is equivariant under `PartiteIso`. -/
theorem isFactorEquivariant_weakFactorCandidates : IsFactorEquivariant
    (fun {V} [Fintype V] {k} (G : OrderedPartiteGraph V k) ↦ weakFactorCandidates G) := by
  intro V₁ V₂ _ _ k G₁ G₂ e X; by_cases hk : 2 ≤ k
  · rw [mem_weakFactorCandidates_iff hk, mem_weakFactorCandidates_iff hk]
    simpa only [and_true] using map_weakFactor_transfer_with e X ⟨k - 1, by omega⟩
      (P := fun _ ↦ True) (Q := fun _ ↦ True) (fun _ ↦ Iff.rfl)
  · classical simp [weakFactorCandidates, hk]

/-- `factorCandidates` is equivariant under `PartiteIso`. -/
theorem isFactorEquivariant_factorCandidates : IsFactorEquivariant
    (fun {V} [Fintype V] {k} (G : OrderedPartiteGraph V k) ↦ factorCandidates G) := by
  intro V₁ V₂ _ _ k G₁ G₂ e X; by_cases hk : 2 ≤ k
  · rw [mem_factorCandidates_iff hk, mem_factorCandidates_iff hk]
    exact map_weakFactor_transfer_with e X ⟨k - 1, by omega⟩
      fun S ↦ by rw [e.map_commonLevelNbrFinset, Finset.card_map]
  · classical simp [factorCandidates, hk]

/-- `cleanFactorCandidates` is equivariant under `PartiteIso`. -/
theorem isFactorEquivariant_cleanFactorCandidates : IsFactorEquivariant
    (fun {V} [Fintype V] {k} (G : OrderedPartiteGraph V k) ↦ cleanFactorCandidates G) := by
  intro V₁ V₂ _ _ k G₁ G₂ e X; rcases Nat.lt_trichotomy k 2 with hk | rfl | hk
  · classical simp [cleanFactorCandidates, hk]
  · simp only [mem_cleanFactorCandidates_two_iff]
    exact isFactorEquivariant_weakFactorCandidates e X
  · by_cases h3 : k = 3
    · subst h3; rw [mem_cleanFactorCandidates_three_iff, mem_cleanFactorCandidates_three_iff]
      exact map_weakFactor_transfer_with e X 2
        fun S ↦ by simp only [e.map_commonLevelNbrFinset, Finset.card_map]
    · by_cases h4 : k = 4
      · subst h4; rw [mem_cleanFactorCandidates_four_iff, mem_cleanFactorCandidates_four_iff]
        exact map_weakFactor_transfer_with e X 3 fun S ↦ by
          simp only [e.map_commonLevelNbrFinset, Finset.card_map, map_levelNbr_forall_eq_iff]
      · have hk5 : 5 ≤ k := by omega
        rw [mem_cleanFactorCandidates_five_le_iff hk5, mem_cleanFactorCandidates_five_le_iff hk5]
        exact map_weakFactor_transfer_with e X ⟨k - 1, by omega⟩ fun S ↦ by
          simp only [e.map_commonLevelNbrFinset, Finset.card_map, map_levelNbr_forall_eq_iff]
end Equivariance

end Papers.arxiv_2103_04451
