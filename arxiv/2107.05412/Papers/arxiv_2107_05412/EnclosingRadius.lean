module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián Burella Pérez, Sydney Hauke, Umberto
   Lupo, Matteo Caorsi, Alberto Dassatti, "giotto-ph: A Python Library for High-Performance
   Computation of Persistent Homology of Vietoris-Rips Filtrations", arXiv:2107.05412,
   https://arxiv.org/abs/2107.05412. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05412.Filtrations
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cone
public import TauCeti.AlgebraicTopology.SimplicialComplex.IsCone
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone
public import TauCeti.AlgebraicTopology.Singular.Contractible
import Mathlib.Tactic.Linarith
import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap

/-!
# Enclosing Radius, Cone Acyclicity, and Pre-EC Thresholding (`arXiv:2107.05412`)

This module formalizes the enclosing-radius optimization stated in Section 1.2 (item 3,
`main.tex:144`) and Section 2.2 ("Support for enclosing radius", `main.tex:226`) of
`arXiv:2107.05412`:

1. For a nonempty finite metric space `(X, d)`, the **minimum enclosing radius** computed from
   its distance matrix is `enclosingRadius X = min_x max_y dist x y` (`main.tex:226`).
2. At every filtration value `t ≥ enclosingRadius X`, the Vietoris–Rips complex `vrComplex X t`
   is a **simplicial cone** (`PreAbstractSimplicialComplex.IsCone`) over an enclosing center
   `x₀ ∈ X`, hence is collapsible, has contractible geometric realization, and has vanishing
   reduced singular homology in every degree (`H_q = 0` for `q ≥ 1` and `dim H_0 = 1`), as well
   as vanishing positive-degree ordered simplicial homology (`main.tex:226`).
3. Thresholding the distance graph `WeightedGraph.ofMetric X` at `enclosingRadius X` prior to
   enumeration or Edge Collapser (`enclosingThresholdedGraph X`, `main.tex:144, 226`) yields a
   flag filtration whose inclusion into `vrComplex X` induces an isomorphism on singular homology
   in **every** degree `q : ℕ` at **every** filtration scale `t : ℝ`, commuting naturally with
   all filtration transition maps `s ≤ t`.

## Main definitions

* `Papers.arxiv_2107_05412.eccentricity`: maximum distance from a point `x` in a finite metric
  space.
* `Papers.arxiv_2107_05412.enclosingRadius`: minimum enclosing radius `min_x max_y dist x y`.
* `Papers.arxiv_2107_05412.enclosingThresholdedGraph`: distance graph thresholded at
  `enclosingRadius X`.
* `Papers.arxiv_2107_05412.ComplexPolyhedron`: ambient realization subspace of a
  `PreAbstractSimplicialComplex`.
* `Papers.arxiv_2107_05412.polyhedronInclusion`: continuous inclusion induced by `P ≤ Q`.

## Main results

* `Papers.arxiv_2107_05412.enclosingRadius_le_iff`: characterization
  `enclosingRadius X ≤ r ↔ ∃ x₀, ∀ y, dist x₀ y ≤ r`.
* `Papers.arxiv_2107_05412.vrComplex_isCone_of_enclosingRadius_le`: above `enclosingRadius X`,
  `vrComplex X t` is a simplicial cone.
* `Papers.arxiv_2107_05412.vrComplex_reducedHomology_isZero`: reduced singular homology of
  `vrComplex X t` vanishes in every degree for `t ≥ enclosingRadius X`.
* `Papers.arxiv_2107_05412.vrOrderedSimplicialHomology_isZero`: ordered simplicial homology
  vanishes in every positive degree for `t ≥ enclosingRadius X`.
* `Papers.arxiv_2107_05412.enclosingThreshold_isIso_homology`: thresholding the distance graph
  at `enclosingRadius X` induces a homology isomorphism at every filtration parameter `t : ℝ` and
  every degree `q : ℕ`, naturally with respect to filtration transition maps `s ≤ t`.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology AbstractSimplicialComplex

namespace Papers.arxiv_2107_05412

universe u v w

/-- The geometric realization (polyhedron) of any `PreAbstractSimplicialComplex V`, realized as
the support-defined subspace of the ambient weak realization of `⊤ : AbstractSimplicialComplex V`.
This handles arbitrary sublevel complexes uniformly, including empty or vertex-filtered ones. -/
abbrev ComplexPolyhedron {V : Type u} (P : PreAbstractSimplicialComplex V) : Type u :=
  {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex V) //
    x.1.support ∈ P}

/-- Continuous inclusion between polyhedra induced by an inclusion `P ≤ Q` of simplicial
complexes. -/
def polyhedronInclusion {V : Type u} {P Q : PreAbstractSimplicialComplex V} (h : P ≤ Q) :
    C(ComplexPolyhedron P, ComplexPolyhedron Q) where
  toFun x := ⟨x.1, h x.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

@[simp]
theorem polyhedronInclusion_val {V : Type u} {P Q : PreAbstractSimplicialComplex V} (h : P ≤ Q)
    (x : ComplexPolyhedron P) :
    (polyhedronInclusion h x).1 = x.1 := by
  rfl

theorem polyhedronInclusion_refl {V : Type u} (P : PreAbstractSimplicialComplex V) :
    polyhedronInclusion (le_refl P) = ContinuousMap.id (ComplexPolyhedron P) := by
  ext x
  rfl

theorem polyhedronInclusion_comp {V : Type u} {P Q R : PreAbstractSimplicialComplex V}
    (hPQ : P ≤ Q) (hQR : Q ≤ R) :
    (polyhedronInclusion hQR).comp (polyhedronInclusion hPQ) =
      polyhedronInclusion (hPQ.trans hQR) := by
  ext x
  rfl

/-- Naturality of the singular homology functor on inclusions of simplicial complexes: any
commutative square of subcomplex inclusions commutes on singular homology. -/
theorem singularHomologyMap_polyhedronInclusion_comp {V : Type u}
    {P Q S : PreAbstractSimplicialComplex V} (hPQ : P ≤ Q) (hQS : Q ≤ S)
    {C : Type v} [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
    [CategoryWithHomology C] (R : C) (q : ℕ) :
    ((singularHomologyFunctor C q).obj R).map (TopCat.ofHom (polyhedronInclusion hPQ)) ≫
      ((singularHomologyFunctor C q).obj R).map (TopCat.ofHom (polyhedronInclusion hQS)) =
    ((singularHomologyFunctor C q).obj R).map
      (TopCat.ofHom (polyhedronInclusion (hPQ.trans hQS))) := by
  rw [← Functor.map_comp]
  rfl

/-- An inclusion between equal pre-abstract simplicial complexes induces an isomorphism on
singular homology in every degree. -/
theorem isIso_singularHomologyMap_polyhedronInclusion_of_eq {V : Type u}
    {P Q : PreAbstractSimplicialComplex V} (hEq : P = Q)
    {C : Type v} [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
    [CategoryWithHomology C] (R : C) (q : ℕ) :
    IsIso (((singularHomologyFunctor C q).obj R).map
      (TopCat.ofHom (polyhedronInclusion (le_of_eq hEq)))) := by
  subst hEq
  have hid :
      TopCat.ofHom (polyhedronInclusion (le_refl P)) = 𝟙 (TopCat.of (ComplexPolyhedron P)) :=
    rfl
  rw [hid, CategoryTheory.Functor.map_id]
  infer_instance

/-- Every pre-abstract simplicial cone has a contractible polyhedron (`ComplexPolyhedron P`),
constructed by restricting `TauCeti`'s affine cone contraction on `⊤`. -/
theorem contractibleSpace_complexPolyhedron_of_isCone {V : Type u} [DecidableEq V]
    {P : PreAbstractSimplicialComplex V} {v : V}
    (h : PreAbstractSimplicialComplex.IsCone P v) :
    ContractibleSpace (ComplexPolyhedron P) := by
  have hTop : PreAbstractSimplicialComplex.IsCone
      (⊤ : AbstractSimplicialComplex V).toPreAbstractSimplicialComplex v :=
    ⟨Finset.singleton_nonempty v, fun σ _ => Finset.insert_nonempty v σ⟩
  let HTop := AbstractSimplicialComplex.coneContraction hTop
  let apex : ComplexPolyhedron P :=
    ⟨AbstractSimplicialComplex.vertex ⊤ v, by
      rw [AbstractSimplicialComplex.support_vertex]
      exact h.apex_mem⟩
  have hmem :
      ∀ (t : unitInterval) (x : ComplexPolyhedron P), (HTop (t, x.1)).1.support ∈ P := by
    intro t x
    by_cases ht0 : (t : ℝ) = 0
    · have ht0' : t = 0 := Subtype.ext ht0
      subst ht0'
      have h0 : HTop (0, x.1) = x.1 := HTop.apply_zero x.1
      rw [h0]
      exact x.2
    · by_cases ht1 : (t : ℝ) = 1
      · have ht1' : t = 1 := Subtype.ext ht1
        subst ht1'
        have h1 : HTop (1, x.1) = AbstractSimplicialComplex.vertex ⊤ v := HTop.apply_one x.1
        rw [h1, AbstractSimplicialComplex.support_vertex]
        exact h.apex_mem
      · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        have h1t_pos : 0 < 1 - (t : ℝ) := sub_pos.mpr (lt_of_le_of_ne t.2.2 ht1)
        have hsupp : (HTop (t, x.1)).1.support = insert v x.1.1.support := by
          ext w
          simp only [Finsupp.mem_support_iff, Finset.mem_insert, HTop,
            AbstractSimplicialComplex.coneContraction_val, Finsupp.add_apply, Finsupp.smul_apply,
            smul_eq_mul, Finsupp.single_apply]
          have hnonneg : 0 ≤ x.1.1 w := AbstractSimplicialComplex.Realization.nonneg ⊤ x.1 w
          by_cases hw : v = w
          · subst hw
            simp only [ite_true, mul_one, true_or, iff_true]
            linarith [mul_nonneg h1t_pos.le hnonneg]
          · simp only [hw, ite_false, mul_zero, add_zero, Ne.symm hw, false_or]
            constructor
            · intro hne hx0
              exact hne (by simp [hx0])
            · intro hne
              exact mul_ne_zero h1t_pos.ne' hne
        rw [hsupp]
        exact h.insert_mem x.2
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨apex, ⟨{
    toFun := fun p => ⟨HTop (p.1, p.2.1), hmem p.1 p.2⟩
    continuous_toFun :=
      (HTop.continuous.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk _
    map_zero_left := fun x => Subtype.ext (HTop.apply_zero x.1)
    map_one_left := fun x => Subtype.ext (HTop.apply_one x.1)
  }⟩⟩

/-- The eccentricity of a point `x` in a nonempty finite metric space: the largest distance from
`x` to any point of `X`. -/
def eccentricity {X : Type u} [Fintype X] [Nonempty X] [PseudoMetricSpace X] (x : X) : ℝ :=
  (Finset.univ : Finset X).sup' Finset.univ_nonempty fun y => dist x y

/-- The **minimum enclosing radius** of a nonempty finite metric space `(X, d)`, computed directly
from the distance matrix as `min_{x ∈ X} max_{y ∈ X} dist x y` (`main.tex:226`). -/
def enclosingRadius (X : Type u) [Fintype X] [Nonempty X] [PseudoMetricSpace X] : ℝ :=
  (Finset.univ : Finset X).inf' Finset.univ_nonempty fun x => eccentricity x

/-- The weighted distance graph of `X` thresholded at `enclosingRadius X`, formalizing
`giotto-ph`'s pre-EC enclosing-radius thresholding step (`main.tex:144, 226`). -/
def enclosingThresholdedGraph (X : Type u) [Fintype X] [Nonempty X] [PseudoMetricSpace X] :
    WeightedGraph X :=
  (WeightedGraph.ofMetric X).threshold (enclosingRadius X : WithTop ℝ)

section EnclosingRadius

variable {X : Type u} [Fintype X] [Nonempty X] [PseudoMetricSpace X]

theorem dist_le_eccentricity (x y : X) : dist x y ≤ eccentricity x :=
  Finset.le_sup' (fun z : X => dist x z) (Finset.mem_univ y)

theorem eccentricity_le_iff {x : X} {r : ℝ} :
    eccentricity x ≤ r ↔ ∀ y : X, dist x y ≤ r := by
  simp only [eccentricity, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]

theorem eccentricity_nonneg (x : X) : 0 ≤ eccentricity x := by
  simpa [dist_self] using dist_le_eccentricity x x

theorem enclosingRadius_le_eccentricity (x : X) : enclosingRadius X ≤ eccentricity x :=
  Finset.inf'_le (fun z : X => eccentricity z) (Finset.mem_univ x)

theorem enclosingRadius_nonneg : 0 ≤ enclosingRadius X :=
  Finset.le_inf' Finset.univ_nonempty (fun x : X => eccentricity x) fun x _ =>
    eccentricity_nonneg x

/-- There exists an enclosing center `x₀ ∈ X` attaining `enclosingRadius X`: every point
`y ∈ X` lies within distance `enclosingRadius X` of `x₀`. -/
theorem exists_enclosingCenter :
    ∃ x₀ : X, ∀ y : X, dist x₀ y ≤ enclosingRadius X := by
  obtain ⟨x₀, _, hx₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun x : X => eccentricity x)
  refine ⟨x₀, fun y => ?_⟩
  change dist x₀ y ≤ Finset.univ.inf' Finset.univ_nonempty fun x : X => eccentricity x
  rw [hx₀]
  exact dist_le_eccentricity x₀ y

/-- Exact characterization of the minimum enclosing radius: `enclosingRadius X ≤ r` if and only
if some closed metric ball of radius `r` centered at a point of `X` encloses all of `X`. -/
theorem enclosingRadius_le_iff {r : ℝ} :
    enclosingRadius X ≤ r ↔ ∃ x₀ : X, ∀ y : X, dist x₀ y ≤ r := by
  constructor
  · intro hr
    obtain ⟨x₀, hx₀⟩ := exists_enclosingCenter (X := X)
    exact ⟨x₀, fun y => (hx₀ y).trans hr⟩
  · rintro ⟨x₀, hx₀⟩
    exact (enclosingRadius_le_eccentricity x₀).trans (eccentricity_le_iff.mpr hx₀)

/-- The minimum enclosing radius is bounded above by the diameter of `X`. -/
theorem enclosingRadius_le_diam :
    enclosingRadius X ≤ Metric.diam (Set.univ : Set X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine enclosingRadius_le_iff.mpr ⟨x₀, fun y => ?_⟩
  exact Metric.dist_le_diam_of_mem Set.finite_univ.isBounded (Set.mem_univ x₀) (Set.mem_univ y)

/-- The diameter of `X` is at most twice its minimum enclosing radius. -/
theorem diam_le_two_mul_enclosingRadius :
    Metric.diam (Set.univ : Set X) ≤ 2 * enclosingRadius X := by
  obtain ⟨x₀, hx₀⟩ := exists_enclosingCenter (X := X)
  refine Metric.diam_le_of_forall_dist_le (by linarith [enclosingRadius_nonneg (X := X)]) ?_
  intro u _ v _
  calc
    dist u v ≤ dist u x₀ + dist x₀ v := dist_triangle u x₀ v
    _ = dist x₀ u + dist x₀ v := by rw [dist_comm u x₀]
    _ ≤ enclosingRadius X + enclosingRadius X := add_le_add (hx₀ u) (hx₀ v)
    _ = 2 * enclosingRadius X := by ring

/-- **Cone Theorem (`main.tex:226`):** At any filtration value `t ≥ enclosingRadius X`, the
Vietoris–Rips complex `vrComplex X t` is a simplicial cone over an enclosing center `x₀`. -/
theorem vrComplex_isCone_of_enclosingRadius_le [DecidableEq X] {t : ℝ}
    (ht : enclosingRadius X ≤ t) :
    ∃ x₀ : X, PreAbstractSimplicialComplex.IsCone (vrComplex X t) x₀ := by
  obtain ⟨x₀, hx₀⟩ := exists_enclosingCenter (X := X)
  have ht0 : 0 ≤ t := (enclosingRadius_nonneg (X := X)).trans ht
  refine ⟨x₀, ⟨?_, ?_⟩⟩
  · rw [mem_vrComplex_iff]
    refine ⟨Finset.singleton_nonempty x₀, fun u hu v hv => ?_⟩
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv, dist_self]
    exact ht0
  · intro σ hσ
    rw [mem_vrComplex_iff] at hσ ⊢
    refine ⟨Finset.insert_nonempty x₀ σ, fun u hu v hv => ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | huσ <;>
      rcases Finset.mem_insert.mp hv with rfl | hvσ
    · simpa [dist_self] using ht0
    · exact (hx₀ v).trans ht
    · rw [dist_comm]
      exact (hx₀ u).trans ht
    · exact hσ.2 u huσ v hvσ

/-- Above `enclosingRadius X`, `vrComplex X t` is combinatorially collapsible to a point. -/
theorem vrComplex_collapsible_of_enclosingRadius_le {t : ℝ} (ht : enclosingRadius X ≤ t) :
    PreAbstractSimplicialComplex.Collapsible (vrComplex X t) := by
  classical
  obtain ⟨x₀, hcone⟩ := vrComplex_isCone_of_enclosingRadius_le (X := X) ht
  exact hcone.collapsible (Set.toFinite _)

/-- Above `enclosingRadius X`, the geometric realization of `vrAbstractComplex X` is
contractible (`main.tex:226`). -/
theorem vrAbstractComplex_contractible_of_enclosingRadius_le {t : ℝ}
    (ht : enclosingRadius X ≤ t) :
    ContractibleSpace (AbstractSimplicialComplex.Realization
      (vrAbstractComplex X ((enclosingRadius_nonneg (X := X)).trans ht))) := by
  classical
  obtain ⟨x₀, hcone⟩ := vrComplex_isCone_of_enclosingRadius_le (X := X) ht
  rw [← vrAbstractComplex_toPre ((enclosingRadius_nonneg (X := X)).trans ht)] at hcone
  exact AbstractSimplicialComplex.contractibleSpace_realization_of_isCone hcone

/-- Above `enclosingRadius X`, the polyhedron `ComplexPolyhedron (vrComplex X t)` is
contractible. -/
theorem vrComplex_polyhedron_contractible_of_enclosingRadius_le {t : ℝ}
    (ht : enclosingRadius X ≤ t) :
    ContractibleSpace (ComplexPolyhedron (vrComplex X t)) := by
  classical
  obtain ⟨x₀, hcone⟩ := vrComplex_isCone_of_enclosingRadius_le (X := X) ht
  exact contractibleSpace_complexPolyhedron_of_isCone hcone

/-- **Vanishing Reduced Homology Above Enclosing Radius (`main.tex:226`):** For any
`t ≥ enclosingRadius X`, every reduced singular homology group of the Vietoris–Rips complex
`vrComplex X t` is zero. -/
theorem vrComplex_reducedHomology_isZero {t : ℝ} (ht : enclosingRadius X ≤ t)
    {C : Type v} [Category.{w} C] [Limits.HasCoproducts.{u} C] [Abelian C]
    (R : C) (q : ℕ) :
    Limits.IsZero ((TauCeti.reducedSingularHomologyFunctor R q).obj
      (TopCat.of (ComplexPolyhedron (vrComplex X t)))) := by
  have : ContractibleSpace (ComplexPolyhedron (vrComplex X t)) :=
    vrComplex_polyhedron_contractible_of_enclosingRadius_le ht
  exact TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace R
    (TopCat.of (ComplexPolyhedron (vrComplex X t))) q

/-- **Vanishing Positive-Degree Homology Above Enclosing Radius (`main.tex:226`):** For any
`t ≥ enclosingRadius X` and every positive degree `q ≠ 0`, the singular homology of
`vrComplex X t` is zero. -/
theorem vrComplex_homology_isZero_of_ne_zero {t : ℝ} (ht : enclosingRadius X ≤ t)
    {C : Type v} [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
    [CategoryWithHomology C] (R : C) {q : ℕ} (hq : q ≠ 0) :
    Limits.IsZero (((singularHomologyFunctor C q).obj R).obj
      (TopCat.of (ComplexPolyhedron (vrComplex X t)))) := by
  have : ContractibleSpace (ComplexPolyhedron (vrComplex X t)) :=
    vrComplex_polyhedron_contractible_of_enclosingRadius_le ht
  exact TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace R
    (TopCat.of (ComplexPolyhedron (vrComplex X t))) hq

private theorem exactAt_orderedSimplicialChainComplex_of_isCone {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {x₀ : ι}
    (hcone : PreAbstractSimplicialComplex.IsCone K.toPreAbstractSimplicialComplex x₀)
    (R : Type v) [Ring R] (n : ℕ) :
    (TauCeti.orderedSimplicialChainComplex K R).ExactAt (n + 1) := by
  let coneOp (k : ℕ) :
      TauCeti.OrderedSimplicialChain K R k →ₗ[R]
        TauCeti.OrderedSimplicialChain K R (k + 1) :=
    Finsupp.linearCombination R fun c : AbstractSimplicialComplex.RealizationCell K k =>
      TauCeti.OrderedSimplicialChain.tupleChain (K := K) R (Fin.cons x₀ c.vertexEmbedding)
  have hcone_single :
      ∀ (k : ℕ) (c : AbstractSimplicialComplex.RealizationCell K k) (a : R),
        coneOp k (Finsupp.single c a) =
          a • TauCeti.OrderedSimplicialChain.tupleChain (K := K) R
            (Fin.cons x₀ c.vertexEmbedding) := by
    intro k c a
    simp [coneOp]
  have hhom :
      ∀ (c : AbstractSimplicialComplex.RealizationCell K (n + 1)) (a : R),
        TauCeti.OrderedSimplicialChain.boundary R (n + 1)
            (coneOp (n + 1) (Finsupp.single c a)) +
          coneOp n (TauCeti.OrderedSimplicialChain.boundary R n (Finsupp.single c a)) =
        Finsupp.single c a := by
    intro c a
    have himg : Finset.univ.image (Fin.cons x₀ c.vertexEmbedding) ∈ K := by
      have heq : Finset.univ.image (Fin.cons x₀ c.vertexEmbedding) = insert x₀ c.1.1 := by
        ext w
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          ← c.image_vertexEmbedding]
        constructor
        · rintro ⟨j, rfl⟩
          refine Fin.cases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) j
        · rintro (rfl | ⟨i, rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨i.succ, rfl⟩
      rw [heq]
      exact hcone.insert_mem c.1.2
    rw [hcone_single, map_smul, TauCeti.OrderedSimplicialChain.boundary_tupleChain himg,
      Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero]
    have h0 : Fin.cons x₀ c.vertexEmbedding ∘ Fin.succ = c.vertexEmbedding := by
      funext i; rfl
    rw [h0, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding,
      TauCeti.OrderedSimplicialChain.boundary_single, map_sum, smul_add,
      Finsupp.smul_single, smul_eq_mul, mul_one, add_assoc]
    have hcancel :
        a • (∑ i : Fin (n + 2), (-1 : R) ^ ((i : ℕ) + 1) •
            TauCeti.OrderedSimplicialChain.tupleChain (K := K) R
              (Fin.cons x₀ c.vertexEmbedding ∘ i.succ.succAbove)) +
          ∑ j : Fin (n + 2), coneOp n ((-1 : R) ^ (j : ℕ) • Finsupp.single (c.face j) a) = 0 := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hcomp :
          Fin.cons x₀ c.vertexEmbedding ∘ j.succ.succAbove =
            Fin.cons x₀ (c.face j).vertexEmbedding := by
        funext i
        refine Fin.cases rfl (fun k => ?_) i
        have hss : j.succ.succAbove k.succ = (j.succAbove k).succ := by
          ext
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> simp <;> omega
        simp only [Function.comp_apply, hss, Fin.cons_succ]
        rw [AbstractSimplicialComplex.RealizationCell.vertexEmbedding_face]
        rfl
      rw [hcomp, map_smul, hcone_single, smul_smul, smul_smul,
        pow_succ, mul_neg_one, mul_neg,
        ((Commute.neg_one_left a).pow_left (j : ℕ)).eq, neg_smul, neg_add_cancel]
    have hcancel' :
        a • (∑ i : Fin (n + 2), (-1 : R) ^ (i.succ : ℕ) •
            TauCeti.OrderedSimplicialChain.tupleChain (K := K) R
              (Fin.cons x₀ c.vertexEmbedding ∘ i.succ.succAbove)) +
          ∑ j : Fin (n + 2), coneOp n ((-1 : R) ^ (j : ℕ) • Finsupp.single (c.face j) a) = 0 := by
      simpa only [Fin.val_succ] using hcancel
    rw [hcancel', add_zero]
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
  refine (TauCeti.exact_orderedSimplicialChainComplex_d_iff R _
    (eqToIso (TauCeti.orderedSimplicialChainComplex_X R n))
    (g' := TauCeti.OrderedSimplicialChain.boundary R n) (by simp)).2 fun z hz => ?_
  refine ⟨coneOp (n + 1) z, ?_⟩
  have hsum :
      TauCeti.OrderedSimplicialChain.boundary R (n + 1) (coneOp (n + 1) z) +
        coneOp n (TauCeti.OrderedSimplicialChain.boundary R n z) = z := by
    conv_lhs => rw [← z.sum_single]
    conv_rhs => rw [← z.sum_single]
    simp only [Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => hhom c (z c)
  rw [hz, map_zero, add_zero] at hsum
  exact hsum

/-- **Vanishing Positive-Degree Ordered Simplicial Homology (`main.tex:226`):** For any linear
order on `X`, any ring `R`, any `t ≥ enclosingRadius X`, and any `q ≠ 0`, the ordered simplicial
homology `(orderedSimplicialChainComplex (vrAbstractComplex X _) R).homology q` is zero. -/
theorem vrOrderedSimplicialHomology_isZero [LinearOrder X] {t : ℝ} (ht : enclosingRadius X ≤ t)
    (R : Type v) [Ring R] {q : ℕ} (hq : q ≠ 0) :
    Limits.IsZero
      ((TauCeti.orderedSimplicialChainComplex
        (vrAbstractComplex X ((enclosingRadius_nonneg (X := X)).trans ht)) R).homology q) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  obtain ⟨x₀, hcone⟩ := vrComplex_isCone_of_enclosingRadius_le (X := X) ht
  rw [← vrAbstractComplex_toPre ((enclosingRadius_nonneg (X := X)).trans ht)] at hcone
  exact (exactAt_orderedSimplicialChainComplex_of_isCone hcone R m).isZero_homology

@[simp]
theorem enclosingThresholdedGraph_vertexWeight (x : X) :
    (enclosingThresholdedGraph X).vertexWeight x = ((0 : ℝ) : WithTop ℝ) := by
  have hr : (WeightedGraph.ofMetric X).vertexWeight x ≤ (enclosingRadius X : WithTop ℝ) := by
    rw [WeightedGraph.ofMetric_vertexWeight]
    exact WithTop.coe_le_coe.mpr (enclosingRadius_nonneg (X := X))
  rw [enclosingThresholdedGraph, (WeightedGraph.ofMetric X).threshold_vertexWeight_of_le hr,
    WeightedGraph.ofMetric_vertexWeight]

theorem enclosingThresholdedGraph_edgeWeight_of_le {x y : X}
    (h : dist x y ≤ enclosingRadius X) :
    (enclosingThresholdedGraph X).edgeWeight x y = ((dist x y : ℝ) : WithTop ℝ) := by
  have hr : (WeightedGraph.ofMetric X).edgeWeight x y ≤ (enclosingRadius X : WithTop ℝ) := by
    rw [WeightedGraph.ofMetric_edgeWeight]
    exact WithTop.coe_le_coe.mpr h
  rw [enclosingThresholdedGraph, (WeightedGraph.ofMetric X).threshold_edgeWeight_of_le hr,
    WeightedGraph.ofMetric_edgeWeight]

theorem enclosingThresholdedGraph_edgeWeight_of_gt {x y : X}
    (h : enclosingRadius X < dist x y) :
    (enclosingThresholdedGraph X).edgeWeight x y = ⊤ := by
  have hr : (enclosingRadius X : WithTop ℝ) < (WeightedGraph.ofMetric X).edgeWeight x y := by
    rw [WeightedGraph.ofMetric_edgeWeight]
    exact WithTop.coe_lt_coe.mpr h
  rw [enclosingThresholdedGraph, (WeightedGraph.ofMetric X).threshold_edgeWeight_of_gt hr]

/-- At every scale `t : ℝ`, the thresholded flag complex is a subcomplex of `vrComplex X t`. -/
theorem enclosingThreshold_flagComplex_le (t : ℝ) :
    (enclosingThresholdedGraph X).flagComplex (t : WithTop ℝ) ≤ vrComplex X t := by
  by_cases ht : 0 ≤ t
  · rw [vrComplex_eq_flagComplex ht]
    exact (WeightedGraph.ofMetric X).flagComplex_threshold_le _ _
  · have hlt : t < 0 := lt_of_not_ge ht
    intro σ hσ
    have hσ' := (WeightedGraph.mem_flagComplex_iff _ _).mp hσ
    obtain ⟨x, hx⟩ := hσ'.1
    have h0 : ((0 : ℝ) : WithTop ℝ) ≤ (t : WithTop ℝ) := by
      simpa [enclosingThresholdedGraph_vertexWeight] using hσ'.2.1 x hx
    have hle : (0 : ℝ) ≤ t := WithTop.coe_le_coe.mp h0
    linarith

/-- Below or at `enclosingRadius X`, the thresholded flag complex equals `vrComplex X t`. -/
theorem enclosingThreshold_flagComplex_eq_of_le {t : ℝ} (ht : t ≤ enclosingRadius X) :
    (enclosingThresholdedGraph X).flagComplex (t : WithTop ℝ) = vrComplex X t := by
  by_cases ht0 : 0 ≤ t
  · rw [vrComplex_eq_flagComplex ht0, enclosingThresholdedGraph,
      WeightedGraph.flagComplex_threshold_eq_of_le _ (WithTop.coe_le_coe.mpr ht)]
  · have hlt : t < 0 := lt_of_not_ge ht0
    refine le_antisymm (enclosingThreshold_flagComplex_le (X := X) t) ?_
    rw [vrComplex_eq_bot_of_lt_zero hlt]
    exact bot_le

/-- Above or at `enclosingRadius X`, the thresholded flag complex stabilizes at the cone
`vrComplex X (enclosingRadius X)`. -/
theorem enclosingThreshold_flagComplex_eq_of_ge {t : ℝ} (ht : enclosingRadius X ≤ t) :
    (enclosingThresholdedGraph X).flagComplex (t : WithTop ℝ) =
      vrComplex X (enclosingRadius X) := by
  rw [enclosingThresholdedGraph,
    WeightedGraph.flagComplex_threshold_eq_of_ge _ (WithTop.coe_le_coe.mpr ht),
    ← vrComplex_eq_flagComplex (enclosingRadius_nonneg (X := X))]

/-- **Enclosing-Radius Thresholding Persistence-Homology Equivalence (`main.tex:144, 226`):**
For every filtration scale `t : ℝ` and every homology degree `q : ℕ`, the inclusion of the
enclosing-radius-thresholded flag complex into `vrComplex X t` induces an isomorphism on
singular homology in every coefficient category `C`. -/
theorem enclosingThreshold_isIso_homology (t : ℝ)
    {C : Type v} [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
    [CategoryWithHomology C] (R : C) (q : ℕ) :
    IsIso (((singularHomologyFunctor C q).obj R).map
      (TopCat.ofHom (polyhedronInclusion (enclosingThreshold_flagComplex_le (X := X) t)))) := by
  by_cases ht : t ≤ enclosingRadius X
  · have hEq : (enclosingThresholdedGraph X).flagComplex (t : WithTop ℝ) = vrComplex X t :=
      enclosingThreshold_flagComplex_eq_of_le ht
    exact isIso_singularHomologyMap_polyhedronInclusion_of_eq hEq R q
  · have hge : enclosingRadius X ≤ t := le_of_not_ge ht
    have hEq : (enclosingThresholdedGraph X).flagComplex (t : WithTop ℝ) =
        vrComplex X (enclosingRadius X) :=
      enclosingThreshold_flagComplex_eq_of_ge hge
    have : ContractibleSpace
        (ComplexPolyhedron ((enclosingThresholdedGraph X).flagComplex (t : WithTop ℝ))) := by
      rw [hEq]
      exact vrComplex_polyhedron_contractible_of_enclosingRadius_le (le_refl _)
    have : ContractibleSpace (ComplexPolyhedron (vrComplex X t)) :=
      vrComplex_polyhedron_contractible_of_enclosingRadius_le hge
    exact TauCeti.isIso_singularHomologyFunctor_map_of_contractibleSpace R
      (TopCat.ofHom (polyhedronInclusion (enclosingThreshold_flagComplex_le (X := X) t))) q

/-- **Naturality of the Enclosing-Radius Persistence Equivalence (`main.tex:226`):** For any two
filtration scales `s ≤ t`, the homology isomorphisms induced by enclosing-radius thresholding
commute with the persistence transition maps `s ↪ t`. -/
theorem enclosingThreshold_homology_naturality {s t : ℝ} (hst : s ≤ t)
    {C : Type v} [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
    [CategoryWithHomology C] (R : C) (q : ℕ) :
    ((singularHomologyFunctor C q).obj R).map
        (TopCat.ofHom (polyhedronInclusion
          ((enclosingThresholdedGraph X).flagComplex_mono (WithTop.coe_le_coe.mpr hst)))) ≫
      ((singularHomologyFunctor C q).obj R).map
        (TopCat.ofHom (polyhedronInclusion (enclosingThreshold_flagComplex_le (X := X) t))) =
    ((singularHomologyFunctor C q).obj R).map
        (TopCat.ofHom (polyhedronInclusion (enclosingThreshold_flagComplex_le (X := X) s))) ≫
      ((singularHomologyFunctor C q).obj R).map
        (TopCat.ofHom (polyhedronInclusion (vrComplex_mono (X := X) hst))) := by
  rw [singularHomologyMap_polyhedronInclusion_comp, singularHomologyMap_polyhedronInclusion_comp]

end EnclosingRadius

end Papers.arxiv_2107_05412
