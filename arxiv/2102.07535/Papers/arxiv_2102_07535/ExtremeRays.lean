module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Avis, Sergio Hernández-Cuenca, "On
   the foundations and extremal structure of the holographic entropy cone", arXiv:2102.07535,
   https://arxiv.org/abs/2102.07535, DOI: https://doi.org/10.1016/j.dam.2022.11.016. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07535.Defs
public import Papers.arxiv_2102_07535.Symmetry
public import Papers.arxiv_2102_07535.Polyhedrality
public import PaperLib.Geometry.Convex.PolyhedralCone.AdjacentRays
public import PaperLib.AlgebraicGeometry.AnalyticMinimalModel.ExtremalContraction
public import PaperLib.Optimization.Conic.PolyhedralDecomposition
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Convex.Cone.Face.Generation
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl
import TauCeti.Geometry.Convex.Cone.Relations

/-!
# Extreme Rays, Lifting, and Realizability Bounds for the Holographic Entropy Cone

Formalization of Section 3 and equation (5.6) of Avis and Hernández-Cuenca (2021),
*On the foundations and extremal structure of the holographic entropy cone* (`arXiv:2102.07535`),
under standard Lean axioms:
- Polyhedrality of the lifted cone $P_{N,n}$ (`liftedCone_dualFG`, `liftedCone_fg`), trivial
  negative $S$-rays (`trivialNegSRay`) and edge rays (`trivialEdgeRay`), exact
  characterization of extreme trivial edge rays (`isExtremalRayGen_trivialEdgeRay_iff`), and an
  explicit erratum counterexample for edges between extended terminals
  (`not_isExtremalRayGen_trivialEdgeRay_extTerm`).
- Theorem 2 (`thm1`): projection of non-trivial extreme rays of $P_{N,n}$ to $H_{N,n}$ and lifting
  of extreme rays of $H_{N,n}$ to non-trivial extreme rays of $P_{N,n}$, plus Corollary 3
  (`cor:V-des`, `hecCone_eq_hull_proj_nontrivial_extremalRays`).
- Theorem 3 (`direct`): slice polyhedron `slicePolyhedron`, Minkowski–Weyl decomposition, and
  existence of extreme points (`exists_vertex_slicePolyhedron_realizing`,
  `exists_vertex_slicePolyhedron`).
- Proposition 3 (`zero`): zero-extension of bulk vertices (`zeroExtendWeight`,
  `contractBulkWeight`).
- Proposition 4 (`raylift`): Case-1 erratum counterexample on `trivialNegSRay` and sharp repair
  for extreme rays with $w \ne 0$ (`isExtremalRayGen_zeroLiftPair`).
- Proposition 5 (`hlift`): zero-lifting of extreme rays of $H_n$ (`isExtremalRayGen_zeroLiftSVec`,
  complementing `hecCone_eq_map_projSVec`).
- Equation (5.6): conic Carathéodory bound on $m(n)$ in terms of $m_{\mathrm{ext}}(n)$
  (`minRealizationNum_le_caratheodory`).
-/

public section

namespace Papers.arxiv_2102_07535

open scoped BigOperators PointedCone Pointwise

private noncomputable def projSCoord {n N : ℕ} (I : TermSet n) :
    Module.Dual ℝ (SVec n × Weight N) :=
  (LinearMap.proj (R := ℝ) I).comp (LinearMap.fst ℝ (SVec n) (Weight N))

private noncomputable def projWCoord {n N : ℕ} (e : Edge N) :
    Module.Dual ℝ (SVec n × Weight N) :=
  (LinearMap.proj (R := ℝ) e).comp (LinearMap.snd ℝ (SVec n) (Weight N))

private lemma single_one_nonneg {α : Type*} [DecidableEq α] (a b : α) :
    0 ≤ (Pi.single a (1 : ℝ) : α → ℝ) b := by by_cases h : b = a <;> simp [h]

private lemma eq_zero_of_add_eq_zero_nonneg {α : Type*} {f g : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hfg : f + g = 0) : f = 0 := by
  ext x; have h0 : f x + g x = 0 := by simpa using congrFun hfg x
  simp only [Pi.zero_apply]; linarith [hf x, hg x]

private lemma eq_zero_of_add_eq_zero_nonpos {α : Type*} {f g : α → ℝ}
    (hf : ∀ x, f x ≤ 0) (hg : ∀ x, g x ≤ 0) (hfg : f + g = 0) : f = 0 := by
  ext x; have h0 : f x + g x = 0 := by simpa using congrFun hfg x
  simp only [Pi.zero_apply]; linarith [hf x, hg x]

private lemma exists_pos_smul_of_mem_ray {V : Type*} [AddCommGroup V] [Module ℝ V]
    {p x : V} (hx0 : x ≠ 0) (hx : x ∈ ℝ ∙₊ p) : ∃ c : ℝ, 0 < c ∧ p = c • x := by
  obtain ⟨r, hr0, hrp⟩ := PointedCone.mem_hull_singleton.mp hx
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 fun h0 ↦ hx0 (by rw [← hrp, ← h0, zero_smul])
  exact ⟨r⁻¹, inv_pos.mpr hr_pos, by rw [← hrp, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]⟩

private lemma isExtremalRayGen_iff_add_mem_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    {C : PointedCone ℝ V} {v : V} (hv : v ∈ C) (hv0 : v ≠ 0) :
    C.IsExtremalRayGen v ↔ ∀ ⦃x y : V⦄, x ∈ C → y ∈ C → x + y ∈ (ℝ ∙₊ v) → x ∈ (ℝ ∙₊ v) :=
  (PointedCone.isExtremalRayGen_iff_forall_add_mem hv hv0).trans
    ⟨fun h _ _ hx hy hxy ↦ (h hx hy hxy).1,
     fun h x y hx hy hxy ↦ ⟨h hx hy hxy, h hy hx (add_comm y x ▸ hxy)⟩⟩

private lemma exists_mem_ray_of_sum_eq_extremalRayGen {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    {C : PointedCone ℝ V} {S : V} (hS : C.IsExtremalRayGen S)
    {s : Finset ι} {f : ι → V} (hf : ∀ i ∈ s, f i ∈ C) (hsum : ∑ i ∈ s, f i = S) :
    ∃ i ∈ s, ∃ t : ℝ, 0 < t ∧ S = t • f i := by
  classical
  have ⟨i, his, hine⟩ : ∃ i ∈ s, f i ≠ 0 := by
    by_contra hno; push Not at hno; exact hS.ne_zero (hsum.symm.trans (Finset.sum_eq_zero hno))
  obtain ⟨t, ht, hSeq⟩ := exists_pos_smul_of_mem_ray hine <|
    (isExtremalRayGen_iff_add_mem_left hS.mem hS.ne_zero).mp hS (hf i his)
      (C.sum_mem fun j hj ↦ hf j (Finset.mem_of_mem_erase hj))
      (by rw [(Finset.add_sum_erase s f his).trans hsum]; exact PointedCone.subset_hull rfl)
  exact ⟨i, his, t, ht, hSeq⟩

/-! ### 1. Polyhedrality of $P_{N,n}$ and trivial rays (Section 3.1) -/

/-- The lifted cone $P_{N, n}$ ($n < N$) is dually finitely generated. -/
theorem liftedCone_dualFG {n N : ℕ} (h : n < N) :
    (liftedCone h).DualFG
      (LinearMap.id : Module.Dual ℝ (SVec n × Weight N) →ₗ[ℝ]
        Module.Dual ℝ (SVec n × Weight N)) := by
  classical
  let s₁ := (Finset.univ : Finset (Edge N)).image (projWCoord (n := n) (N := N))
  let s₂ := ((Finset.univ : Finset (TermSet n × Finset (Fin N))).filter
      fun q ↦ IsCutFor h q.1 q.2).image
    fun q ↦ (cutWeightLM q.2).comp (LinearMap.snd ℝ (SVec n) (Weight N)) - projSCoord q.1
  suffices liftedCone h = PointedCone.dual LinearMap.id ((s₁ ∪ s₂ : Finset _) : Set _) from
    this ▸ PointedCone.DualFG.dual_of_finset _ (s₁ ∪ s₂)
  ext ⟨S, w⟩; rw [PointedCone.mem_dual, mem_liftedCone_iff]
  refine ⟨fun ⟨hcut, hw⟩ φ hφ ↦ ?_, fun hAll ↦ ⟨fun I W hW ↦ by
      simpa [projSCoord] using hAll (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(I, W), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩, rfl⟩)),
    fun e ↦ hAll (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩))⟩⟩
  rcases Finset.mem_union.mp (SetLike.mem_coe.mp hφ) with hφ1 | hφ2
  · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hφ1; exact hw e
  · obtain ⟨⟨I, W⟩, hq, rfl⟩ := Finset.mem_image.mp hφ2
    simpa [projSCoord] using hcut I W (Finset.mem_filter.mp hq).2

/-- The lifted cone $P_{N, n}$ ($n < N$) is finitely generated (polyhedral). -/
theorem liftedCone_fg {n N : ℕ} (h : n < N) : (liftedCone h).FG :=
  PointedCone.fg_iff_dualFG.mpr (liftedCone_dualFG h)

/-- Trivial negative $S$-ray generator $(-1_I, 0)$ in $P_{N,n}$. -/
def trivialNegSRay {n N : ℕ} (I : TermSet n) : SVec n × Weight N := (-Pi.single I (1 : ℝ), 0)

/-- Definitional unfolding of `trivialNegSRay`. -/
theorem trivialNegSRay_def {n N : ℕ} (I : TermSet n) :
    (trivialNegSRay I : SVec n × Weight N) = (-Pi.single I (1 : ℝ), 0) := by rfl

/-- First coordinate of `trivialNegSRay`. -/
@[simp] theorem trivialNegSRay_fst {n N : ℕ} (I : TermSet n) :
    (trivialNegSRay I : SVec n × Weight N).1 = -Pi.single I (1 : ℝ) := by rfl

/-- Second coordinate of `trivialNegSRay`. -/
@[simp] theorem trivialNegSRay_snd {n N : ℕ} (I : TermSet n) :
    (trivialNegSRay I : SVec n × Weight N).2 = 0 := by rfl

/-- Trivial edge-weight ray generator $(0, 1_e)$ in $P_{N,n}$. -/
def trivialEdgeRay {n N : ℕ} (e : Edge N) : SVec n × Weight N := (0, Pi.single e (1 : ℝ))

/-- Definitional unfolding of `trivialEdgeRay`. -/
theorem trivialEdgeRay_def {n N : ℕ} (e : Edge N) :
    (trivialEdgeRay e : SVec n × Weight N) = (0, Pi.single e (1 : ℝ)) := by rfl

/-- First coordinate of `trivialEdgeRay`. -/
@[simp] theorem trivialEdgeRay_fst {n N : ℕ} (e : Edge N) :
    (trivialEdgeRay e : SVec n × Weight N).1 = 0 := by rfl

/-- Second coordinate of `trivialEdgeRay`. -/
@[simp] theorem trivialEdgeRay_snd {n N : ℕ} (e : Edge N) :
    (trivialEdgeRay e : SVec n × Weight N).2 = Pi.single e (1 : ℝ) := by rfl

/-- Every `trivialNegSRay I` belongs to $P_{N, n}$. -/
theorem trivialNegSRay_mem_liftedCone {n N : ℕ} (h : n < N) (I : TermSet n) :
    (trivialNegSRay I : SVec n × Weight N) ∈ liftedCone h :=
  (mem_liftedCone_iff h _).mpr ⟨fun J _ _ ↦ by
    simpa [trivialNegSRay_fst, trivialNegSRay_snd, cutWeight_zero] using single_one_nonneg I J,
    fun _ ↦ le_refl 0⟩

/-- Every `trivialEdgeRay e` belongs to $P_{N, n}$. -/
theorem trivialEdgeRay_mem_liftedCone {n N : ℕ} (h : n < N) (e : Edge N) :
    (trivialEdgeRay e : SVec n × Weight N) ∈ liftedCone h :=
  (mem_liftedCone_iff h _).mpr
    ⟨fun _ W _ ↦ cutWeight_nonneg (single_one_nonneg e) W, single_one_nonneg e⟩

/-- Every negative $S$-ray $(-1_I, 0)$ is an extreme ray generator of $P_{N, n}$. -/
theorem isExtremalRayGen_trivialNegSRay {n N : ℕ} (h : n < N) (I : TermSet n) :
    (liftedCone h).IsExtremalRayGen (trivialNegSRay I) := by
  have hne : (trivialNegSRay I : SVec n × Weight N) ≠ 0 := fun h0 ↦ by
    have hI := congrFun (congrArg Prod.fst h0) I; simp at hI
  rw [isExtremalRayGen_iff_add_mem_left (trivialNegSRay_mem_liftedCone h I) hne]
  rintro ⟨S₁, w₁⟩ ⟨S₂, w₂⟩ h1 h2 hsum
  obtain ⟨c, _, hceq⟩ := PointedCone.mem_hull_singleton.mp hsum
  have hw_sum : w₁ + w₂ = 0 := by simpa [trivialNegSRay_snd] using (congrArg Prod.snd hceq).symm
  have hw1 : w₁ = 0 := eq_zero_of_add_eq_zero_nonneg
    ((mem_liftedCone_iff h _).mp h1).2 ((mem_liftedCone_iff h _).mp h2).2 hw_sum
  have hw2 : w₂ = 0 := eq_zero_of_add_eq_zero_nonneg ((mem_liftedCone_iff h _).mp h2).2
    ((mem_liftedCone_iff h _).mp h1).2 (add_comm w₁ w₂ ▸ hw_sum)
  have hSle (p : SVec n × Weight N) (hp : p ∈ liftedCone h) (hpw : p.2 = 0) (J : TermSet n) :
      p.1 J ≤ 0 := by
    simpa [hpw, cutWeight_zero] using
      ((mem_liftedCone_iff h p).mp hp).1 J _ (image_termVert_isCutFor h J)
  have hS1_le := hSle (S₁, w₁) h1 hw1; have hS2_le := hSle (S₂, w₂) h2 hw2
  have hS_sum : S₁ + S₂ = c • (-Pi.single I (1 : ℝ)) := by
    simpa [trivialNegSRay_fst] using (congrArg Prod.fst hceq).symm
  refine PointedCone.mem_hull_singleton.mpr
    ⟨-S₁ I, neg_nonneg.mpr (hS1_le I), Prod.ext ?_ (by simp [hw1])⟩
  ext J; by_cases hJI : J = I
  · subst hJI; simp
  · have h0 := congrFun hS_sum J
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_eq_of_ne hJI, neg_zero,
      smul_eq_mul, mul_zero] at h0
    simp [Pi.single_eq_of_ne hJI, show S₁ J = 0 by linarith [hS1_le J, hS2_le J]]

/-- **Characterization of extreme trivial edge rays (Erratum on Section 3.1)**:
the edge ray $(0, 1_e)$ is an extreme ray of $P_{N, n}$ if and only if $e$ is not an edge
between two extended terminals (i.e., $e$ is incident to at least one bulk vertex). -/
theorem isExtremalRayGen_trivialEdgeRay_iff {n N : ℕ} (h : n < N) (e : Edge N) :
    (liftedCone h).IsExtremalRayGen (trivialEdgeRay e) ↔
      ¬ (∃ i j : Fin (n + 1), e.1 = s(extTermVert h i, extTermVert h j)) := by
  classical
  constructor
  · intro hext ⟨i, j, heij⟩
    have hij : i ≠ j := by rintro rfl; exact e.2 (heij ▸ Sym2.mk_isDiag_iff.mpr rfl)
    obtain ⟨k, y, hyne, heky⟩ : ∃ (k : Fin n) (y : Fin (n + 1)),
        y ≠ k.castSucc ∧ e.1 = s(termVert h k, extTermVert h y) := by
      by_cases hi : i.1 < n
      · exact ⟨⟨i.1, hi⟩, j, fun h0 ↦ hij (Fin.ext (by simpa using congrArg Fin.val h0.symm)),
          by rw [heij, ← extTermVert_castSucc h ⟨i.1, hi⟩]; rfl⟩
      · have hj : j.1 < n := by
          have := i.2; have := j.2; by_contra; exact hij (Fin.ext (by omega))
        exact ⟨⟨j.1, hj⟩, i, fun h0 ↦ hij (Fin.ext (by simpa using congrArg Fin.val h0)),
          by rw [heij, Sym2.eq_swap, ← extTermVert_castSucc h ⟨j.1, hj⟩]; rfl⟩
    let w₀ : Weight N := Pi.single e (1 : ℝ); let S₀ : SVec n := sVecOfWeight h w₀
    have hp1 : (S₀, w₀) ∈ liftedCone h := mem_liftedCone_of_isValidPair ⟨single_one_nonneg e, rfl⟩
    have hp2 : (-S₀, (0 : Weight N)) ∈ liftedCone h := (mem_liftedCone_iff h _).mpr
      ⟨fun I _ _ ↦ by
        simpa [S₀, sVecOfWeight_apply, cutWeight_zero] using
          minCutWeight_nonneg h (single_one_nonneg e) I, fun _ ↦ le_refl 0⟩
    have hmem := (isExtremalRayGen_iff_add_mem_left
      (trivialEdgeRay_mem_liftedCone h e) hext.ne_zero).mp hext hp1 hp2
      ((by ext <;> simp [trivialEdgeRay, w₀] : (S₀, w₀) + (-S₀, 0) = trivialEdgeRay e) ▸
        PointedCone.subset_hull (Set.mem_singleton _))
    obtain ⟨c, _, hceq⟩ := PointedCone.mem_hull_singleton.mp hmem
    have hS0 : S₀ = 0 := by simpa [trivialEdgeRay_fst] using (congrArg Prod.fst hceq).symm
    let I₀ : TermSet n := ⟨{k}, Finset.singleton_nonempty k⟩
    have h1_le : 1 ≤ S₀ I₀ := by
      dsimp only [S₀]; rw [sVecOfWeight_apply, le_minCutWeight_iff]; intro W hW
      have hy_not : extTermVert h y ∉ W := by
        by_cases hy : y.1 < n
        · rw [show y = (⟨y.1, hy⟩ : Fin n).castSucc from Fin.ext rfl, extTermVert_castSucc,
            hW.2]
          simp only [I₀, Finset.mem_singleton]
          exact fun h0 ↦ hyne (Fin.ext (by simpa using congrArg Fin.val h0))
        · rw [show y = Fin.last n from Fin.ext (by simp; omega), extTermVert_last]; exact hW.1
      have hcr : crossesCut W e := (crossesCut_iff W e).mpr
        ⟨termVert h k, extTermVert h y, heky, (hW.2 k).mpr (Finset.mem_singleton_self k), hy_not⟩
      rw [cutWeight_eq_sum_indicator]
      refine (by simp [w₀, hcr] : (1 : ℝ) ≤ if crossesCut W e then w₀ e else 0).trans
        (Finset.single_le_sum (f := fun e' ↦ if crossesCut W e' then w₀ e' else 0)
          (fun e' _ ↦ by split_ifs <;> first | exact single_one_nonneg e e' | exact le_refl 0)
          (Finset.mem_univ e))
    have h01 := congrFun hS0 I₀; rw [Pi.zero_apply] at h01; linarith
  · intro hnotext
    have hne : (trivialEdgeRay e : SVec n × Weight N) ≠ 0 := fun h0 ↦ by
      have he := congrFun (congrArg Prod.snd h0) e; simp at he
    rw [isExtremalRayGen_iff_add_mem_left (trivialEdgeRay_mem_liftedCone h e) hne]
    rintro ⟨S₁, w₁⟩ ⟨S₂, w₂⟩ h1 h2 hsum
    obtain ⟨c, _, hceq⟩ := PointedCone.mem_hull_singleton.mp hsum
    obtain ⟨u, v, heuv, hv_bulk⟩ :
        ∃ u v : Fin N, e.1 = s(u, v) ∧ ∀ i : Fin (n + 1), extTermVert h i ≠ v := by
      rcases e with ⟨e₀, _⟩; induction e₀ using Sym2.ind with | _ a b =>
        by_cases ha : ∃ i : Fin (n + 1), extTermVert h i = a
        · obtain ⟨i, rfl⟩ := ha
          exact ⟨extTermVert h i, b, rfl, fun j hj ↦ hnotext ⟨i, j, by rw [hj]⟩⟩
        · exact ⟨b, a, Sym2.eq_swap, fun i hi ↦ ha ⟨i, hi⟩⟩
    have hv_sink : v ≠ sinkVert (by omega) := (extTermVert_last h ▸ hv_bulk (Fin.last n)).symm
    have hv_term (k : Fin n) : v ≠ termVert h k :=
      (extTermVert_castSucc h k ▸ hv_bulk k.castSucc).symm
    have hw_sum : w₁ + w₂ = c • Pi.single e (1 : ℝ) := by
      simpa [trivialEdgeRay_snd] using (congrArg Prod.snd hceq).symm
    have hw_eq {wa wb : Weight N} (hab : wa + wb = c • Pi.single e (1 : ℝ))
        (ha : ∀ e', 0 ≤ wa e') (hb : ∀ e', 0 ≤ wb e') : wa = wa e • Pi.single e (1 : ℝ) :=
      funext fun e' ↦ if he' : e' = e then by subst he'; simp else by
        have h0 := congrFun hab e'
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne he', smul_eq_mul,
          mul_zero] at h0
        simp [Pi.single_eq_of_ne he', show wa e' = 0 by linarith [ha e', hb e']]
    have hw1_eq :=
      hw_eq hw_sum ((mem_liftedCone_iff h _).mp h1).2 ((mem_liftedCone_iff h _).mp h2).2
    have hw2_eq := hw_eq (add_comm w₁ w₂ ▸ hw_sum)
      ((mem_liftedCone_iff h _).mp h2).2 ((mem_liftedCone_iff h _).mp h1).2
    have hS_le (I : TermSet n) : S₁ I ≤ 0 ∧ S₂ I ≤ 0 := by
      let W₀ := I.1.image (termVert h); have hW₀ := image_termVert_isCutFor h I
      have hv_notW₀ : v ∉ W₀ := fun hm ↦
        let ⟨k, _, hk⟩ := Finset.mem_image.mp hm; hv_term k hk.symm
      let W : Finset (Fin N) := if u ∈ W₀ then insert v W₀ else W₀
      have hW : IsCutFor h I W := by
        dsimp only [W]; split_ifs
        · exact ⟨by simpa [W₀, hv_sink.symm] using hW₀.1,
            fun k ↦ by simpa [W₀, (hv_term k).symm] using hW₀.2 k⟩
        · exact hW₀
      have hnc : ¬ crossesCut W e := by
        rw [crossesCut_iff]; rintro ⟨x, y, hxy, hx, hy⟩
        dsimp only [W] at hx hy; split_ifs at hx hy with hu
        · rcases Sym2.eq_iff.mp (hxy.symm.trans heuv) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hy (Finset.mem_insert_self _ _)
          · exact hy (Finset.mem_insert_of_mem hu)
        · rcases Sym2.eq_iff.mp (hxy.symm.trans heuv) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hu hx
          · exact hv_notW₀ hx
      have hc0 (c₀ : ℝ) : cutWeight (c₀ • Pi.single e (1 : ℝ)) W = 0 := by
        rw [cutWeight_smul, cutWeight_eq_sum_indicator, Finset.sum_eq_zero (fun e' _ ↦
          if he' : e' = e then by simp [he', hnc] else by simp [Pi.single_eq_of_ne he']),
          mul_zero]
      have h1I := ((mem_liftedCone_iff h _).mp h1).1 I W hW
      have h2I := ((mem_liftedCone_iff h _).mp h2).1 I W hW
      rw [hw1_eq, hc0] at h1I; rw [hw2_eq, hc0] at h2I; exact ⟨h1I, h2I⟩
    have hS1 := eq_zero_of_add_eq_zero_nonpos (fun I ↦ (hS_le I).1) (fun I ↦ (hS_le I).2)
      (by simpa [trivialEdgeRay_fst] using (congrArg Prod.fst hceq).symm)
    exact PointedCone.mem_hull_singleton.mpr ⟨w₁ e, ((mem_liftedCone_iff h _).mp h1).2 e,
      Prod.ext (by simp [hS1]) hw1_eq.symm⟩

/-- **Erratum (Section 3.1)**: Any edge ray $(0, 1_e)$ for an edge between two distinct extended
terminals fails to be an extreme ray of $P_{N,n}$. -/
theorem not_isExtremalRayGen_trivialEdgeRay_of_extTerm {n N : ℕ} (h : n < N) {e : Edge N}
    {i j : Fin (n + 1)} (he : e.1 = s(extTermVert h i, extTermVert h j)) :
    ¬ (liftedCone h).IsExtremalRayGen (trivialEdgeRay e) :=
  (isExtremalRayGen_trivialEdgeRay_iff h e).not.mpr (not_not.mpr ⟨i, j, he⟩)

/-- **Erratum witness (Section 3.1)**: for any $n \ge 1$ and $n < N$, the edge ray $(0, 1_e)$ for
the edge $e = \{0, N-1\}$ between terminal $0$ and the sink is not an extreme ray of $P_{N,n}$. -/
theorem not_isExtremalRayGen_trivialEdgeRay_extTerm {n N : ℕ} (hn : 1 ≤ n) (h : n < N) :
    ¬ (liftedCone h).IsExtremalRayGen
      (trivialEdgeRay (mkEdge (termVert_ne_sinkVert h ⟨0, hn⟩))) :=
  not_isExtremalRayGen_trivialEdgeRay_of_extTerm h (i := (⟨0, hn⟩ : Fin n).castSucc)
    (j := Fin.last n) (by rw [mkEdge_val, extTermVert_castSucc, extTermVert_last])

/-- Predicate identifying positive scalar multiples of trivial rays $(-1_I, 0)$ and $(0, 1_e)$. -/
def IsTrivialRayGen {n N : ℕ} (p : SVec n × Weight N) : Prop :=
  (∃ (I : TermSet n) (c : ℝ), 0 < c ∧ p = c • trivialNegSRay I) ∨
    (∃ (e : Edge N) (c : ℝ), 0 < c ∧ p = c • trivialEdgeRay e)

/-- Definitional unfolding of `IsTrivialRayGen`. -/
theorem isTrivialRayGen_def {n N : ℕ} (p : SVec n × Weight N) :
    IsTrivialRayGen p =
      ((∃ (I : TermSet n) (c : ℝ), 0 < c ∧ p = c • trivialNegSRay I) ∨
        (∃ (e : Edge N) (c : ℝ), 0 < c ∧ p = c • trivialEdgeRay e)) := by rfl

/-- Characterization of `IsTrivialRayGen`. -/
theorem isTrivialRayGen_iff {n N : ℕ} (p : SVec n × Weight N) :
    IsTrivialRayGen p ↔
      (∃ (I : TermSet n) (c : ℝ), 0 < c ∧ p = c • trivialNegSRay I) ∨
        (∃ (e : Edge N) (c : ℝ), 0 < c ∧ p = c • trivialEdgeRay e) := Iff.rfl

/-- Every extreme ray generator $p$ of $P_{N,n}$ with $p_2 = 0$ is a positive multiple of
`trivialNegSRay I` for some $I$. -/
theorem exists_trivialNegSRay_of_snd_eq_zero {n N : ℕ} (h : n < N) {p : SVec n × Weight N}
    (hp : (liftedCone h).IsExtremalRayGen p) (hp2 : p.2 = 0) :
    ∃ (I : TermSet n) (c : ℝ), 0 < c ∧ p = c • trivialNegSRay I := by
  have hp1_le (I : TermSet n) : p.1 I ≤ 0 := by
    simpa [hp2, cutWeight_zero] using
      ((mem_liftedCone_iff h p).mp hp.mem).1 I _ (image_termVert_isCutFor h I)
  have ⟨I₀, hI₀⟩ : ∃ I₀ : TermSet n, p.1 I₀ < 0 := by
    by_contra hno; push Not at hno
    exact hp.ne_zero (Prod.ext (funext fun I ↦ le_antisymm (hp1_le I) (hno I)) hp2)
  let c₀ : ℝ := -p.1 I₀; have hc₀ : 0 < c₀ := neg_pos.mpr hI₀
  let y : SVec n × Weight N := (p.1 + c₀ • Pi.single I₀ (1 : ℝ), 0)
  have hy : y ∈ liftedCone h := (mem_liftedCone_iff h _).mpr ⟨fun J _ _ ↦ by
      simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cutWeight_zero]
      exact if hJI : J = I₀ then by subst hJI; simp [c₀]
        else by simp [Pi.single_eq_of_ne hJI, hp1_le J], fun _ ↦ le_refl 0⟩
  have hmem := (isExtremalRayGen_iff_add_mem_left hp.mem hp.ne_zero).mp hp
    ((liftedCone h).smul_mem hc₀.le (trivialNegSRay_mem_liftedCone h I₀)) hy (by
      rw [show c₀ • trivialNegSRay I₀ + y = p from
        Prod.ext (by ext I; simp [trivialNegSRay_fst, y]) (by simp [trivialNegSRay_snd, y, hp2])]
      exact PointedCone.subset_hull (Set.mem_singleton p))
  obtain ⟨r, hr_pos, hrp⟩ := exists_pos_smul_of_mem_ray (fun h0 ↦ by
    have hI := congrFun (congrArg Prod.fst h0) I₀; simp [trivialNegSRay_fst] at hI; linarith)
    hmem
  exact ⟨I₀, r * c₀, mul_pos hr_pos hc₀, by rw [hrp, smul_smul]⟩

/-- Every extreme ray generator $p$ of $P_{N,n}$ with $p_1 = 0$ is a positive multiple of
`trivialEdgeRay e` for some $e$. -/
theorem exists_trivialEdgeRay_of_fst_eq_zero {n N : ℕ} (h : n < N) {p : SVec n × Weight N}
    (hp : (liftedCone h).IsExtremalRayGen p) (hp1 : p.1 = 0) :
    ∃ (e : Edge N) (c : ℝ), 0 < c ∧ p = c • trivialEdgeRay e := by
  have hp2_ge : ∀ e : Edge N, 0 ≤ p.2 e := ((mem_liftedCone_iff h p).mp hp.mem).2
  have ⟨e₀, he₀⟩ : ∃ e₀ : Edge N, 0 < p.2 e₀ := by
    by_contra hno; push Not at hno
    exact hp.ne_zero (Prod.ext hp1 (funext fun e ↦ le_antisymm (hno e) (hp2_ge e)))
  let c₀ : ℝ := p.2 e₀
  let y : SVec n × Weight N := (0, p.2 - c₀ • Pi.single e₀ (1 : ℝ))
  have hyw (e : Edge N) : 0 ≤ y.2 e := by
    simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact if hee : e = e₀ then by subst hee; simp [c₀]
      else by simp [Pi.single_eq_of_ne hee, hp2_ge e]
  have hy : y ∈ liftedCone h :=
    (mem_liftedCone_iff h _).mpr ⟨fun _ W _ ↦ by simpa [y] using cutWeight_nonneg hyw W, hyw⟩
  have hmem := (isExtremalRayGen_iff_add_mem_left hp.mem hp.ne_zero).mp hp
    ((liftedCone h).smul_mem he₀.le (trivialEdgeRay_mem_liftedCone h e₀)) hy (by
      rw [show c₀ • trivialEdgeRay e₀ + y = p from
        Prod.ext (by simp [trivialEdgeRay_fst, y, hp1])
          (by ext e; simp [trivialEdgeRay_snd, y])]
      exact PointedCone.subset_hull (Set.mem_singleton p))
  obtain ⟨r, hr_pos, hrp⟩ := exists_pos_smul_of_mem_ray (fun h0 ↦ by
    have he := congrFun (congrArg Prod.snd h0) e₀; simp [trivialEdgeRay_snd] at he; linarith)
    hmem
  exact ⟨e₀, r * c₀, mul_pos hr_pos he₀, by rw [hrp, smul_smul]⟩

/-- A generator $p$ is non-trivial if and only if both coordinates $p_1$ and $p_2$ are nonzero
(for extreme ray generators of $P_{N,n}$). -/
theorem not_isTrivialRayGen_iff {n N : ℕ} (h : n < N) {p : SVec n × Weight N}
    (hp : (liftedCone h).IsExtremalRayGen p) :
    ¬ IsTrivialRayGen p ↔ p.1 ≠ 0 ∧ p.2 ≠ 0 :=
  ⟨fun hnt ↦ ⟨fun h1 ↦ hnt (Or.inr (exists_trivialEdgeRay_of_fst_eq_zero h hp h1)),
      fun h2 ↦ hnt (Or.inl (exists_trivialNegSRay_of_snd_eq_zero h hp h2))⟩,
   fun ⟨h1, h2⟩ ht ↦ by rcases ht with ⟨I, c, _, rfl⟩ | ⟨e, c, _, rfl⟩ <;> simp_all⟩

/-! ### 2. Theorem 2 (`thm1`) and Corollary 3 (`cor:V-des`) -/

/-- **Theorem 2(a) (`thm:Sw`, strong form)**: Every extreme ray generator $(S, w)$ of $P_{N, n}$
with $w \ne 0$ is a valid pair in $K_N$. -/
theorem isValidPair_of_isExtremalRayGen_liftedCone_of_snd_ne_zero {n N : ℕ} (h : n < N)
    {S : SVec n} {w : Weight N} (hext : (liftedCone h).IsExtremalRayGen (S, w)) (hw : w ≠ 0) :
    IsValidPair h S w := by
  classical
  have hw_nn : ∀ e : Edge N, 0 ≤ w e := ((mem_liftedCone_iff h _).mp hext.mem).2
  refine ⟨hw_nn, funext fun I₀ ↦ ?_⟩; rw [sVecOfWeight_apply]
  have hle : S I₀ ≤ minCutWeight h w I₀ :=
    (le_minCutWeight_iff h w I₀ _).mpr fun W hW ↦ ((mem_liftedCone_iff h _).mp hext.mem).1 I₀ W hW
  by_contra hne
  let ε : ℝ := minCutWeight h w I₀ - S I₀; have hε : 0 < ε := sub_pos.mpr (lt_of_le_of_ne hle hne)
  let p₁ : SVec n × Weight N := (S + ε • Pi.single I₀ (1 : ℝ), w)
  let p₂ : SVec n × Weight N := (S - ε • Pi.single I₀ (1 : ℝ), w)
  have hp1 : p₁ ∈ liftedCone h := (mem_liftedCone_iff h _).mpr ⟨fun I W hW ↦
    if hI : I = I₀ then by subst hI; simpa [p₁, ε] using minCutWeight_le h w hW
    else by simpa [p₁, Pi.single_eq_of_ne hI] using
      ((mem_liftedCone_iff h _).mp hext.mem).1 I W hW, hw_nn⟩
  have hp2 : p₂ ∈ liftedCone h := (mem_liftedCone_iff h _).mpr ⟨fun I W hW ↦
    if hI : I = I₀ then by
      subst hI; simp [p₂]; linarith [((mem_liftedCone_iff h _).mp hext.mem).1 I W hW]
    else by simpa [p₂, Pi.single_eq_of_ne hI] using
      ((mem_liftedCone_iff h _).mp hext.mem).1 I W hW, hw_nn⟩
  have hmem := (isExtremalRayGen_iff_add_mem_left hext.mem hext.ne_zero).mp hext hp1 hp2
    ((by ext <;> simp [p₁, p₂, two_mul] : p₁ + p₂ = (2 : ℝ) • (S, w)) ▸
      PointedCone.mem_hull_singleton.mpr ⟨2, by norm_num, rfl⟩)
  obtain ⟨c, _, hceq⟩ := PointedCone.mem_hull_singleton.mp hmem
  have hwc : c • w = w := by simpa [Prod.smul_snd] using congrArg Prod.snd hceq
  have hc1 : c = 1 := sub_eq_zero.mp ((smul_eq_zero.mp
    (show (c - 1) • w = 0 by rw [sub_smul, one_smul, hwc, sub_self])).resolve_right hw)
  have hSI := congrFun (congrArg Prod.fst hceq) I₀; simp [p₁, hc1] at hSI; linarith

/-- **Theorem 2(a) (`thm:Sw`)**: If $(S, w)$ is a non-trivial extreme ray generator of
$P_{N, n}$, then $S \in H_{N, n}$. -/
theorem mem_hecBoundCone_of_isExtremalRayGen_liftedCone_nontrivial {n N : ℕ} (h : n < N)
    {S : SVec n} {w : Weight N} (hext : (liftedCone h).IsExtremalRayGen (S, w))
    (hnt : ¬ IsTrivialRayGen (S, w)) : S ∈ hecBoundCone h :=
  mem_hecBoundCone_of_isRealizableIn ((isRealizableIn_iff h S).mpr ⟨w,
    isValidPair_of_isExtremalRayGen_liftedCone_of_snd_ne_zero h hext
      ((not_isTrivialRayGen_iff h hext).mp hnt).2⟩)

/-- Every extreme ray generator of $H_{N, n}$ is realizable in $K_N$. -/
theorem isRealizableIn_of_isExtremalRayGen_hecBoundCone {n N : ℕ} (h : n < N) {S : SVec n}
    (hS : (hecBoundCone h).IsExtremalRayGen S) : IsRealizableIn h S := by
  classical
  obtain ⟨c, hc_supp, hc_nn, hc_sum⟩ :=
    PointedCone.mem_hull_set.mp ((hecBoundCone_def h ▸ hS.mem : S ∈ PointedCone.hull ℝ _))
  obtain ⟨T, hT, t, ht, hSeq⟩ := exists_mem_ray_of_sum_eq_extremalRayGen hS
    (fun U hU ↦ (hecBoundCone h).smul_mem (hc_nn U)
      (mem_hecBoundCone_of_isRealizableIn (hc_supp hU)))
    (by simpa [Finsupp.sum] using hc_sum)
  rw [hSeq, smul_smul]; exact isRealizableIn_smul h (mul_nonneg ht.le (hc_nn T)) (hc_supp hT)

/-- **Theorem 2(b) (`thm:HP`)**: Every extreme ray generator $S$ of $H_{N, n}$ lifts to a
non-trivial extreme ray generator $(S, w)$ of $P_{N, n}$ that forms a valid pair in $K_N$. -/
theorem exists_weight_isExtremalRayGen_liftedCone {n N : ℕ} (h : n < N) {S : SVec n}
    (hS : (hecBoundCone h).IsExtremalRayGen S) :
    ∃ w : Weight N, (liftedCone h).IsExtremalRayGen (S, w) ∧
      ¬ IsTrivialRayGen (S, w) ∧ IsValidPair h S w := by
  classical
  obtain ⟨wbar, hwbar_valid⟩ :=
    (isRealizableIn_iff h S).mp (isRealizableIn_of_isExtremalRayGen_hecBoundCone h hS)
  have hcut (I : TermSet n) : ∃ W : Finset (Fin N), IsCutFor h I W ∧ cutWeight wbar W = S I :=
    let ⟨W, hW, hWeq⟩ := exists_cut_eq_minCutWeight h wbar I
    ⟨W, hW, hWeq.trans (by rw [hwbar_valid.2, sVecOfWeight_apply])⟩
  let W_I : TermSet n → Finset (Fin N) := fun I ↦ (hcut I).choose
  let φ_I (I : TermSet n) : Module.Dual ℝ (SVec n × Weight N) :=
    (cutWeightLM (W_I I)).comp (LinearMap.snd ℝ (SVec n) (Weight N)) - projSCoord I
  let Φ : Module.Dual ℝ (SVec n × Weight N) := ∑ I : TermSet n, φ_I I
  have hφ_nn : ∀ p ∈ liftedCone h, ∀ I, 0 ≤ φ_I I p := fun ⟨S', w'⟩ hp I ↦ by
    simpa [φ_I, projSCoord] using
      ((mem_liftedCone_iff h _).mp hp).1 I (W_I I) (hcut I).choose_spec.1
  let F := liftedCone h ⊓ PointedCone.ofSubmodule (LinearMap.ker Φ)
  have hF_face : F.IsFaceOf (liftedCone h) := PointedCone.isFaceOf_inf_ker fun p hp ↦ by
    simpa [Φ] using Finset.sum_nonneg fun I _ ↦ hφ_nn p hp I
  have hSwbar_mem : (S, wbar) ∈ F := ⟨mem_liftedCone_of_isValidPair hwbar_valid, by
    change Φ (S, wbar) = 0
    simp only [Φ, φ_I, projSCoord, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.snd_apply, cutWeightLM_apply, LinearMap.fst_apply, LinearMap.proj_apply]
    exact Finset.sum_eq_zero fun I _ ↦ sub_eq_zero.mpr (hcut I).choose_spec.2⟩
  have hF_tight : ∀ p ∈ F, ∀ I : TermSet n, p.1 I = cutWeight p.2 (W_I I) :=
    fun p ⟨hpL, hpker⟩ I ↦ by
      rw [eq_comm]; simpa [φ_I, projSCoord, sub_eq_zero] using
        (Finset.sum_eq_zero_iff_of_nonneg fun J _ ↦ hφ_nn p hpL J).mp
          (by simpa [Φ] using hpker) I (Finset.mem_univ I)
  obtain ⟨s, hs_ext, hF_hull⟩ := PointedCone.FG.eq_hull_extremalRayGens
    (hF_face.fg (liftedCone_fg h)) ((liftedCone_salient h).anti hF_face.le)
  obtain ⟨c, hc_supp, hc_nn, hc_sum⟩ := PointedCone.mem_hull_set.mp
    (hF_hull ▸ hSwbar_mem : (S, wbar) ∈ PointedCone.hull ℝ (s : Set _))
  have hp_snd_ne : ∀ p ∈ s, p.2 ≠ 0 := fun p hps hp2 ↦ (hs_ext p hps).ne_zero <| Prod.ext
    (funext fun I ↦ by
      rw [Prod.fst_zero, Pi.zero_apply, hF_tight p (hs_ext p hps).mem I, hp2, cutWeight_zero]) hp2
  have hp_hec : ∀ p ∈ s, p.1 ∈ hecBoundCone h := fun p hps ↦
    mem_hecBoundCone_of_isRealizableIn ((isRealizableIn_iff h p.1).mpr ⟨p.2,
      isValidPair_of_isExtremalRayGen_liftedCone_of_snd_ne_zero h
        ((hs_ext p hps).of_isFaceOf hF_face) (hp_snd_ne p hps)⟩)
  obtain ⟨p₀, hp₀, t, ht_pos, hSeq⟩ := exists_mem_ray_of_sum_eq_extremalRayGen hS
    (fun q hq ↦ (hecBoundCone h).smul_mem (hc_nn q) (hp_hec q (hc_supp hq)))
    (by simpa [Finsupp.sum, Prod.fst_sum] using congrArg Prod.fst hc_sum)
  have hcp₀ : 0 < c p₀ := lt_of_le_of_ne (hc_nn p₀) fun h0 ↦
    hS.ne_zero (by rw [hSeq, ← h0, zero_smul, smul_zero])
  let r : ℝ := t * c p₀; have hr_pos : 0 < r := mul_pos ht_pos hcp₀
  have hSw_ext : (liftedCone h).IsExtremalRayGen (S, r • p₀.2) := by
    rw [show (S, r • p₀.2) = r • p₀ from Prod.ext (by simp [hSeq, r, smul_smul]) rfl]
    exact (PointedCone.isExtremalRayGen_smul_iff hr_pos).mpr
      ((hs_ext p₀ (hc_supp hp₀)).of_isFaceOf hF_face)
  have hw_ne : r • p₀.2 ≠ 0 := smul_ne_zero hr_pos.ne' (hp_snd_ne p₀ (hc_supp hp₀))
  exact ⟨r • p₀.2, hSw_ext, (not_isTrivialRayGen_iff h hSw_ext).mpr ⟨hS.ne_zero, hw_ne⟩,
    isValidPair_of_isExtremalRayGen_liftedCone_of_snd_ne_zero h hSw_ext hw_ne⟩

/-- **Corollary 3 (`cor:V-des`)**: The holographic entropy cone $H_n$ is the conic hull of the
$S$-projections of all non-trivial extreme rays of $P_{m(n), n}$. -/
theorem hecCone_eq_hull_proj_nontrivial_extremalRays (n : ℕ) :
    hecCone n = PointedCone.hull ℝ
      { S : SVec n | ∃ w : Weight (minRealizationNum n),
        (liftedCone (minRealizationNum_gt n)).IsExtremalRayGen (S, w) ∧
          ¬ IsTrivialRayGen (S, w) } := by
  let h := minRealizationNum_gt n; rw [hecCone_eq_hecBoundCone_minRealizationNum n]
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · obtain ⟨s, hs_ext, hs_hull⟩ :=
      PointedCone.FG.eq_hull_extremalRayGens (hecBoundCone_fg h) (hecBoundCone_salient h)
    rw [hs_hull]; exact Submodule.span_mono fun S hS ↦
      let ⟨w, hext, hnt, _⟩ := exists_weight_isExtremalRayGen_liftedCone h (hs_ext S hS)
      ⟨w, hext, hnt⟩
  · rintro S ⟨w, hext, hnt⟩
    exact mem_hecBoundCone_of_isExtremalRayGen_liftedCone_nontrivial h hext hnt

/-! ### 3. Theorem 3 (`direct`): slice polyhedron and extreme points -/

/-- The slice polyhedron $Q = \{ (S, w) \in P_{N, n} \mid S = \bar{S} \}$ (Theorem 3). -/
def slicePolyhedron {n N : ℕ} (h : n < N) (Sbar : SVec n) : Set (SVec n × Weight N) :=
  { p ∈ (liftedCone h : Set (SVec n × Weight N)) | p.1 = Sbar }

/-- Definitional unfolding of `slicePolyhedron`. -/
theorem slicePolyhedron_def {n N : ℕ} (h : n < N) (Sbar : SVec n) :
    slicePolyhedron h Sbar = { p ∈ (liftedCone h : Set (SVec n × Weight N)) | p.1 = Sbar } :=
  by rfl

/-- Membership characterization for `slicePolyhedron`. -/
@[simp] theorem mem_slicePolyhedron_iff {n N : ℕ} (h : n < N) (Sbar : SVec n)
    (p : SVec n × Weight N) :
    p ∈ slicePolyhedron h Sbar ↔ p ∈ liftedCone h ∧ p.1 = Sbar := Iff.rfl

/-- Every slice polyhedron `slicePolyhedron h Sbar` is nonempty. -/
theorem slicePolyhedron_nonempty {n N : ℕ} (h : n < N) (Sbar : SVec n) :
    (slicePolyhedron h Sbar).Nonempty := by
  let C : ℝ := ∑ I : TermSet n, max 0 (Sbar I)
  have hC : 0 ≤ C := Finset.sum_nonneg fun I _ ↦ le_max_left 0 (Sbar I)
  refine ⟨(Sbar, fun _ ↦ C), SetLike.mem_coe.mpr ?_, rfl⟩
  rw [mem_liftedCone_iff]; refine ⟨fun I W hW ↦ ?_, fun _ ↦ hC⟩
  obtain ⟨i, hi⟩ := I.2
  have hcard : 1 ≤ (cutEdges W).card := Finset.card_pos.mpr ⟨mkEdge (termVert_ne_sinkVert h i),
    by rw [mem_cutEdges, crossesCut_mkEdge]; simp [(hW.2 i).mpr hi, hW.1]⟩
  have hcw : cutWeight (fun _ : Edge N ↦ C) W = ((cutEdges W).card : ℝ) * C := by
    simp [cutWeight_def]
  have hCI : Sbar I ≤ C := (le_max_right 0 (Sbar I)).trans
    (Finset.single_le_sum (fun J _ ↦ le_max_left 0 (Sbar J)) (Finset.mem_univ I))
  have h1 : (1 : ℝ) ≤ (cutEdges W).card := by exact_mod_cast hcard
  nlinarith

/-- Representation of `slicePolyhedron h Sbar` as an `Optimization.polyhedron`. -/
theorem exists_polyhedron_eq_slicePolyhedron {n N : ℕ} (h : n < N) (Sbar : SVec n) :
    ∃ (m : ℕ) (f : Fin m → (SVec n × Weight N) →ₗ[ℝ] ℝ) (b : Fin m → ℝ),
      slicePolyhedron h Sbar = Optimization.polyhedron f b := by
  classical
  let ι := Edge N ⊕ { q : TermSet n × Finset (Fin N) // IsCutFor h q.1 q.2 } ⊕
    TermSet n ⊕ TermSet n
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let g : ι → ((SVec n × Weight N) →ₗ[ℝ] ℝ) × ℝ := Sum.elim (fun e ↦ (-projWCoord e, 0))
    (Sum.elim (fun q ↦ (projSCoord q.1.1 -
      (cutWeightLM q.1.2).comp (LinearMap.snd ℝ (SVec n) (Weight N)), 0))
      (Sum.elim (fun I ↦ (projSCoord I, Sbar I)) (fun I ↦ (-projSCoord I, -Sbar I))))
  refine ⟨Fintype.card ι, fun k ↦ (g (eι.symm k)).1, fun k ↦ (g (eι.symm k)).2, ?_⟩
  ext ⟨S, w⟩; rw [mem_slicePolyhedron_iff, mem_liftedCone_iff, Optimization.mem_polyhedron_iff,
    (eι.symm.surjective.forall (p := fun x ↦ (g x).1 (S, w) ≤ (g x).2)).symm]
  refine ⟨fun ⟨⟨hcut, hw⟩, hS⟩ x ↦ ?_, fun hx ↦ ⟨⟨fun I W hW ↦ by
      simpa [g, projSCoord] using hx (Sum.inr (Sum.inl ⟨(I, W), hW⟩)),
    fun e ↦ by simpa [g, projWCoord] using hx (Sum.inl e)⟩, funext fun I ↦ le_antisymm
      (by simpa [g, projSCoord] using hx (Sum.inr (Sum.inr (Sum.inl I))))
      (by simpa [g, projSCoord, neg_le_neg_iff] using hx (Sum.inr (Sum.inr (Sum.inr I))))⟩⟩
  subst hS; rcases x with e | ⟨⟨I, W⟩, hW⟩ | I | I
  · simpa [g, projWCoord] using hw e
  · simpa [g, projSCoord] using hcut I W hW
  · simp [g, projSCoord]
  · simp [g, projSCoord]

/-- **Minkowski–Weyl decomposition of the slice polyhedron**: `slicePolyhedron h Sbar` equals the
Minkowski sum of a polytope and a finitely generated pointed cone. -/
theorem minkowskiWeyl_slicePolyhedron {n N : ℕ} (h : n < N) (Sbar : SVec n) :
    ∃ (p q : ℕ) (y : Fin p → SVec n × Weight N) (z : Fin q → SVec n × Weight N),
      slicePolyhedron h Sbar =
        convexHull ℝ (Set.range y) +
          (PointedCone.hull ℝ (Set.range z) : Set (SVec n × Weight N)) := by
  obtain ⟨m, f, b, heq⟩ := exists_polyhedron_eq_slicePolyhedron h Sbar
  rw [heq]; exact Optimization.minkowskiWeyl_polyhedron f b

private lemma isExtreme_setOf_eq_of_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (f : E →ₗ[ℝ] ℝ) (c : ℝ) (hc : ∀ p ∈ S, c ≤ f p) :
    IsExtreme ℝ S { p ∈ S | f p = c } := by
  refine ⟨fun _ hx ↦ hx.1, ?_⟩
  rintro x hx y hy z ⟨_, hz⟩ ⟨a, b, ha, hb, hab, hxyz⟩
  have hlin : f z = a * f x + b * f y := by rw [← hxyz, map_add, map_smul, map_smul]; rfl
  have hdiff : a * (f x - c) + b * (f y - c) = 0 := by
    have h1 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith [hz]
  have h0 := (add_eq_zero_iff_of_nonneg (mul_nonneg ha.le (sub_nonneg.mpr (hc x hx)))
    (mul_nonneg hb.le (sub_nonneg.mpr (hc y hy)))).mp hdiff |>.1
  exact ⟨hx, sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ha.ne')⟩

private lemma continuous_cutWeight {n N : ℕ} (W : Finset (Fin N)) :
    Continuous (fun p : SVec n × Weight N ↦ cutWeight p.2 W) := by
  simp_rw [cutWeight_def]
  exact continuous_finsetSum _ fun e _ ↦ (continuous_apply e).comp continuous_snd

private lemma exists_extremePoint_of_isClosed_isExtreme {n N : ℕ} (h : n < N) (Sbar : SVec n)
    {F : Set (SVec n × Weight N)} (hF_ne : F.Nonempty) (hF_closed : IsClosed F)
    (hF_ext : IsExtreme ℝ (slicePolyhedron h Sbar) F) :
    ∃ w : Weight N, (Sbar, w) ∈ F ∧ (Sbar, w) ∈ (slicePolyhedron h Sbar).extremePoints ℝ := by
  obtain ⟨⟨S₀, w₀⟩, h₀F⟩ := hF_ne
  have hS₀ : S₀ = Sbar := ((mem_slicePolyhedron_iff h Sbar _).mp (hF_ext.subset h₀F)).2
  rw [hS₀] at h₀F
  let sumW : (SVec n × Weight N) →ₗ[ℝ] ℝ := ∑ e : Edge N, projWCoord e
  have hsum_eq (p : SVec n × Weight N) : sumW p = ∑ e : Edge N, p.2 e := by
    simp [sumW, projWCoord]
  have hsum_cont : Continuous sumW := by
    change Continuous fun p ↦ sumW p; simp_rw [hsum_eq]
    exact continuous_finsetSum _ fun e _ ↦ (continuous_apply e).comp continuous_snd
  let M : ℝ := sumW (Sbar, w₀); let K : Set (SVec n × Weight N) := { p ∈ F | sumW p ≤ M }
  have hK_compact : IsCompact K :=
    (isCompact_singleton.prod (isCompact_univ_pi fun _ : Edge N ↦ isCompact_Icc (a := (0 : ℝ))
      (b := M))).of_isClosed_subset
      (hF_closed.inter (isClosed_le hsum_cont continuous_const)) fun ⟨S, w⟩ ⟨hpF, hpM⟩ ↦ by
        have hs := (mem_slicePolyhedron_iff h Sbar _).mp (hF_ext.subset hpF)
        have hw := ((mem_liftedCone_iff h _).mp hs.1).2; rw [hsum_eq] at hpM
        exact ⟨hs.2, fun e _ ↦ ⟨hw e, (Finset.single_le_sum (fun e' _ ↦ hw e')
          (Finset.mem_univ e)).trans hpM⟩⟩
  obtain ⟨p_min, hp_min_K, hp_min⟩ :=
    hK_compact.exists_isMinOn ⟨(Sbar, w₀), h₀F, le_refl M⟩ hsum_cont.continuousOn
  let m₀ : ℝ := sumW p_min; let F₀ : Set (SVec n × Weight N) := { p ∈ F | sumW p = m₀ }
  have hF₀_ext : IsExtreme ℝ F F₀ := isExtreme_setOf_eq_of_le sumW m₀ fun p hpF ↦
    if hpM : sumW p ≤ M then hp_min ⟨hpF, hpM⟩ else hp_min_K.2.trans (le_of_not_ge hpM)
  obtain ⟨p_ext, hp_ext⟩ := (hK_compact.of_isClosed_subset
    (hF_closed.inter (isClosed_eq hsum_cont continuous_const)) fun p ⟨hpF, heq⟩ ↦
      ⟨hpF, heq.le.trans hp_min_K.2⟩).extremePoints_nonempty ⟨p_min, hp_min_K.1, rfl⟩
  have hp_eq : (Sbar, p_ext.2) = p_ext := Prod.ext
    ((mem_slicePolyhedron_iff h Sbar _).mp (hF_ext.subset (hF₀_ext.subset hp_ext.1))).2.symm rfl
  exact ⟨p_ext.2, by rw [hp_eq]; exact hF₀_ext.subset hp_ext.1,
    by rw [hp_eq]; exact (hF_ext.trans hF₀_ext).extremePoints_subset_extremePoints hp_ext⟩

private lemma isClosed_slicePolyhedron {n N : ℕ} (h : n < N) (Sbar : SVec n) :
    IsClosed (slicePolyhedron h Sbar) := by
  have heq : slicePolyhedron h Sbar =
      ((⋂ q : { q : TermSet n × Finset (Fin N) // IsCutFor h q.1 q.2 },
          { p : SVec n × Weight N | p.1 q.1.1 ≤ cutWeight p.2 q.1.2 }) ∩
        (⋂ e : Edge N, { p : SVec n × Weight N | 0 ≤ p.2 e })) ∩
      { p : SVec n × Weight N | p.1 = Sbar } := by
    ext p; simp only [mem_slicePolyhedron_iff, mem_liftedCone_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨h1, h2⟩, hp1⟩ ↦ ⟨⟨fun q ↦ h1 q.1.1 q.1.2 q.2, h2⟩, hp1⟩,
      fun ⟨⟨h1, h2⟩, hp1⟩ ↦ ⟨⟨fun I W hW ↦ h1 ⟨(I, W), hW⟩, h2⟩, hp1⟩⟩
  rw [heq]
  exact ((isClosed_iInter fun q : { q : TermSet n × Finset (Fin N) // IsCutFor h q.1 q.2 } ↦
      isClosed_le
        ((continuous_apply q.1.1 : Continuous fun S : SVec n ↦ S q.1.1).comp continuous_fst)
        (continuous_cutWeight q.1.2)).inter
    (isClosed_iInter fun e : Edge N ↦ isClosed_le continuous_const
      ((continuous_apply e : Continuous fun w : Weight N ↦ w e).comp continuous_snd))).inter
    (isClosed_eq continuous_fst continuous_const)

/-- **Theorem 3 (`direct`, intended form)**: If $\bar{S}$ is realizable in $K_N$, then there
exists a weight vector $w$ realizing $\bar{S}$ in $K_N$ such that $(\bar{S}, w)$ is a vertex
(extreme point) of the slice polyhedron `slicePolyhedron h Sbar`. -/
theorem exists_vertex_slicePolyhedron_realizing {n N : ℕ} (h : n < N) {Sbar : SVec n}
    (hS : IsRealizableIn h Sbar) :
    ∃ w : Weight N,
      (Sbar, w) ∈ (slicePolyhedron h Sbar).extremePoints ℝ ∧ IsValidPair h Sbar w := by
  classical
  obtain ⟨wbar, hwbar_valid⟩ := (isRealizableIn_iff h Sbar).mp hS
  have hcut (I : TermSet n) : ∃ W : Finset (Fin N),
      IsCutFor h I W ∧ cutWeight wbar W = Sbar I :=
    let ⟨W, hW, hWeq⟩ := exists_cut_eq_minCutWeight h wbar I
    ⟨W, hW, hWeq.trans (by rw [hwbar_valid.2, sVecOfWeight_apply])⟩
  let W_I : TermSet n → Finset (Fin N) := fun I ↦ (hcut I).choose
  let sumCuts : (SVec n × Weight N) →ₗ[ℝ] ℝ :=
    ∑ I : TermSet n, (cutWeightLM (W_I I)).comp (LinearMap.snd ℝ (SVec n) (Weight N))
  have hsum_eq (p : SVec n × Weight N) : sumCuts p = ∑ I : TermSet n, cutWeight p.2 (W_I I) := by
    simp [sumCuts, cutWeightLM_apply]
  let c₀ : ℝ := ∑ I : TermSet n, Sbar I
  have hle : ∀ p ∈ slicePolyhedron h Sbar, ∀ I : TermSet n, Sbar I ≤ cutWeight p.2 (W_I I) :=
    fun p hp I ↦ hp.2 ▸ ((mem_liftedCone_iff h p).mp hp.1).1 I (W_I I) (hcut I).choose_spec.1
  let F : Set (SVec n × Weight N) := { p ∈ slicePolyhedron h Sbar | sumCuts p = c₀ }
  have hF_ne : F.Nonempty := ⟨(Sbar, wbar), ⟨mem_liftedCone_of_isValidPair hwbar_valid, rfl⟩,
    (hsum_eq _).trans (Finset.sum_congr rfl fun I _ ↦ (hcut I).choose_spec.2)⟩
  have hsum_cont : Continuous sumCuts := by
    change Continuous fun p ↦ sumCuts p; simp_rw [hsum_eq]
    exact continuous_finsetSum _ fun I _ ↦ continuous_cutWeight (W_I I)
  obtain ⟨w, hwF, hw_ext⟩ := exists_extremePoint_of_isClosed_isExtreme h Sbar hF_ne
    ((isClosed_slicePolyhedron h Sbar).inter (isClosed_eq hsum_cont continuous_const))
    (isExtreme_setOf_eq_of_le sumCuts c₀ fun p hp ↦
      (hsum_eq p).symm ▸ Finset.sum_le_sum fun I _ ↦ hle p hp I)
  have htight (I : TermSet n) : cutWeight w (W_I I) = Sbar I := sub_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun J _ ↦ sub_nonneg.mpr (hle _ hwF.1 J)).mp
      (by rw [Finset.sum_sub_distrib]; exact sub_eq_zero.mpr (hsum_eq _ ▸ hwF.2))
      I (Finset.mem_univ I)
  refine ⟨w, hw_ext, ((mem_liftedCone_iff h _).mp hwF.1.1).2, funext fun I ↦ ?_⟩
  rw [sVecOfWeight_apply]
  exact le_antisymm
    ((le_minCutWeight_iff h w I _).mpr fun W hW ↦ ((mem_liftedCone_iff h _).mp hwF.1.1).1 I W hW)
    ((minCutWeight_le h w (hcut I).choose_spec.1).trans_eq (htight I))

/-- **Theorem 3 (`direct`, literal statement)**: For every $\bar{S} \in \mathbb{R}^{2^n-1}$ (and
in particular for $\bar{S} \in H_{N, n}$), `slicePolyhedron h Sbar` has at least one vertex
$(\bar{S}, w)$. -/
theorem exists_vertex_slicePolyhedron {n N : ℕ} (h : n < N) (Sbar : SVec n) :
    ∃ w : Weight N, (Sbar, w) ∈ (slicePolyhedron h Sbar).extremePoints ℝ :=
  let ⟨w, _, hw⟩ := exists_extremePoint_of_isClosed_isExtreme h Sbar
    (slicePolyhedron_nonempty h Sbar) (isClosed_slicePolyhedron h Sbar) IsExtreme.rfl
  ⟨w, hw⟩

/-! ### 4. Shared pushforward/pullback weight helpers and Proposition 3 (`zero`) -/

private def pushWeight {N M : ℕ} (g : Fin N → Fin M) : Weight N →ₗ[ℝ] Weight M where
  toFun w e := ∑ e₀ : Edge N, if Sym2.map g e₀.1 = e.1 then w e₀ else 0
  map_add' w₁ w₂ := funext fun e ↦ by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e₀ _ ↦ by split_ifs <;> simp
  map_smul' c w := funext fun e ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e₀ _ ↦ by split_ifs <;> simp

private lemma pushWeight_apply {N M : ℕ} (g : Fin N → Fin M) (w : Weight N) (e : Edge M) :
    pushWeight g w e = ∑ e₀ : Edge N, if Sym2.map g e₀.1 = e.1 then w e₀ else 0 := by rfl

private lemma pushWeight_nonneg {N M : ℕ} (g : Fin N → Fin M) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (e : Edge M) : 0 ≤ pushWeight g w e := by
  rw [pushWeight_apply]
  exact Finset.sum_nonneg fun e₀ _ ↦ by split_ifs <;> first | exact hw e₀ | exact le_refl 0

private lemma cutWeight_pushWeight {N M : ℕ} (g : Fin N → Fin M) (w : Weight N)
    (W : Finset (Fin M)) :
    cutWeight (pushWeight g w) W =
      cutWeight w (Finset.univ.filter fun v : Fin N ↦ g v ∈ W) := by
  classical
  rw [cutWeight_eq_sum_indicator, cutWeight_eq_sum_indicator]
  trans ∑ e : Edge M, ∑ e₀ : Edge N,
      if crossesCut W e ∧ Sym2.map g e₀.1 = e.1 then w e₀ else 0
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [pushWeight_apply]; by_cases hc : crossesCut W e <;> simp [hc]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
  by_cases hd : (Sym2.map g e₀.1).IsDiag
  · have hnc : ¬ crossesCut (Finset.univ.filter fun v : Fin N ↦ g v ∈ W) e₀ := by
      rcases e₀ with ⟨e₀, _⟩; induction e₀ using Sym2.ind with | _ a b =>
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd; rw [crossesCut_mk]; simp [hd]
    have hsum0 : (∑ e : Edge M, if crossesCut W e ∧ Sym2.map g e₀.1 = e.1 then w e₀ else 0) =
        0 := Finset.sum_eq_zero fun e _ ↦ ite_eq_right_iff.mpr fun h0 ↦
      False.elim (e.2 (h0.2 ▸ hd))
    simp [hsum0, hnc]
  · let e' : Edge M := ⟨Sym2.map g e₀.1, hd⟩
    rw [Finset.sum_eq_single e' (fun e _ hne ↦ ite_eq_right_iff.mpr fun h0 ↦
        False.elim (hne (Subtype.ext h0.2.symm))) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    have hcross : crossesCut W e' ↔ crossesCut (Finset.univ.filter fun v ↦ g v ∈ W) e₀ := by
      rcases e₀ with ⟨e₀, _⟩; induction e₀ using Sym2.ind with | _ a b =>
        rw [show e' = ⟨s(g a, g b), by simpa [Sym2.map_mk] using hd⟩ from
          Subtype.ext (Sym2.map_mk g a b), crossesCut_mk, crossesCut_mk]; simp
    simp [e', hcross]

private lemma pushWeight_eq_zero_of_notMem_range {N M : ℕ} (g : Fin N → Fin M) (w : Weight N)
    {e' : Edge M} (hne : ¬ ∃ e : Edge N, Sym2.map g e.1 = e'.1) : pushWeight g w e' = 0 := by
  rw [pushWeight_apply]
  exact Finset.sum_eq_zero fun e _ ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim (hne ⟨e, heq⟩)

private lemma sym2_map_isDiag_of_injective {N M : ℕ} {g : Fin N → Fin M}
    (hg : Function.Injective g) (e : Edge N) : ¬ (Sym2.map g e.1).IsDiag := by
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with
  | _ a b => simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at he ⊢; exact fun h ↦ he (hg h)

private def pullEdgeWeight {N M : ℕ} (g : Fin N → Fin M) (hg : Function.Injective g) :
    Weight M →ₗ[ℝ] Weight N where
  toFun w' e := w' ⟨Sym2.map g e.1, sym2_map_isDiag_of_injective hg e⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma pullEdgeWeight_pushWeight {N M : ℕ} {g : Fin N → Fin M}
    (hg : Function.Injective g) (w : Weight N) :
    pullEdgeWeight g hg (pushWeight g w) = w := by
  classical
  ext e
  change ∑ e₀ : Edge N, (if Sym2.map g e₀.1 = Sym2.map g e.1 then w e₀ else 0) = w e
  rw [Finset.sum_eq_single e (fun e₀ _ hne ↦ ite_eq_right_iff.mpr fun h1 ↦
    False.elim (hne (Subtype.ext (Sym2.map.injective hg h1))))
    (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]; simp

private lemma pushWeight_pullEdgeWeight_of_vanish {N M : ℕ} {g : Fin N → Fin M}
    (hg : Function.Injective g) {w' : Weight M}
    (hvan : ∀ e' : Edge M, (¬ ∃ e : Edge N, Sym2.map g e.1 = e'.1) → w' e' = 0) :
    pushWeight g (pullEdgeWeight g hg w') = w' := by
  classical
  ext e'; by_cases hex : ∃ e : Edge N, Sym2.map g e.1 = e'.1
  · obtain ⟨e, he⟩ := hex; rw [pushWeight_apply, Finset.sum_eq_single e]
    · rw [ite_eq_left_iff.mpr fun hne ↦ False.elim (hne he),
        show e' = ⟨Sym2.map g e.1, sym2_map_isDiag_of_injective hg e⟩ from Subtype.ext he.symm]
      rfl
    · exact fun e₀ _ hne ↦ ite_eq_right_iff.mpr fun h1 ↦
        False.elim (hne (Subtype.ext (Sym2.map.injective hg (h1.trans he.symm))))
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
  · rw [pushWeight_eq_zero_of_notMem_range g _ hex, hvan e' hex]

private lemma pushWeight_eq_pullEdgeWeight_of_vanish {N M : ℕ} {ι : Fin N → Fin M}
    {ρ : Fin M → Fin N} (hι : Function.Injective ι) (hinv : ∀ v, ρ (ι v) = v) {w' : Weight M}
    (hvan : ∀ e' : Edge M, (¬ ∃ e : Edge N, Sym2.map ι e.1 = e'.1) → w' e' = 0) :
    pushWeight ρ w' = pullEdgeWeight ι hι w' := by
  classical
  ext e; let e₀' : Edge M := ⟨Sym2.map ι e.1, sym2_map_isDiag_of_injective hι e⟩
  have hcomp : Sym2.map ρ e₀'.1 = e.1 := by
    dsimp only [e₀']; rw [Sym2.map_map, show ρ ∘ ι = id from funext hinv, Sym2.map_id, id]
  rw [pushWeight_apply, Finset.sum_eq_single e₀']
  · rw [ite_eq_left_iff.mpr fun hne ↦ False.elim (hne hcomp)]; rfl
  · intro e' _ hne; refine ite_eq_right_iff.mpr fun hρ ↦ ?_; by_contra hw0
    obtain ⟨a, ha⟩ : ∃ a : Edge N, Sym2.map ι a.1 = e'.1 :=
      by by_contra hn; exact hw0 (hvan e' hn)
    have hae : a.1 = e.1 := by
      rw [← hρ, ← ha, Sym2.map_map, show ρ ∘ ι = id from funext hinv, Sym2.map_id, id]
    exact hne (Subtype.ext (ha.symm.trans (by simp [e₀', hae])))
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))

private lemma vanish_of_add_eq_smul_pushWeight {N M : ℕ} {g : Fin N → Fin M}
    {w : Weight N} {wa wb : Weight M} {c : ℝ} (hab : wa + wb = c • pushWeight g w)
    (ha : ∀ e', 0 ≤ wa e') (hb : ∀ e', 0 ≤ wb e') :
    ∀ e' : Edge M, (¬ ∃ e : Edge N, Sym2.map g e.1 = e'.1) → wa e' = 0 := fun e' hex ↦ by
  have h0 := congrFun hab e'
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    pushWeight_eq_zero_of_notMem_range g w hex, mul_zero] at h0
  linarith [ha e', hb e']

/-- Vertex embedding extending $K_N$ to $K_{N'}$ ($n < N \le N'$) by fixing vertices $< N - 1$
and sending the sink $N - 1$ to $N' - 1$. -/
def zeroExtendVert {n N N' : ℕ} (_h : n < N) (_hNN' : N ≤ N') (v : Fin N) : Fin N' :=
  if v.1 = N - 1 then ⟨N' - 1, by omega⟩ else ⟨v.1, by omega⟩

/-- Value of `zeroExtendVert`. -/
@[simp] theorem zeroExtendVert_val {n N N' : ℕ} (h : n < N) (hNN' : N ≤ N') (v : Fin N) :
    (zeroExtendVert h hNN' v).1 = if v.1 = N - 1 then N' - 1 else v.1 := by
  dsimp only [zeroExtendVert]; split_ifs <;> rfl

/-- Vertex contraction map sending additional bulk vertices $N - 1 \le v < N' - 1$ of $K_{N'}$
to the sink $N - 1$ of $K_N$ ($n < N \le N'$). -/
def contractBulkVert {n N N' : ℕ} (h : n < N) (_hNN' : N ≤ N') (v : Fin N') : Fin N :=
  if _hv : v.1 < N - 1 then ⟨v.1, by omega⟩ else sinkVert (by omega)

/-- Value of `contractBulkVert`. -/
@[simp] theorem contractBulkVert_val {n N N' : ℕ} (h : n < N) (hNN' : N ≤ N') (v : Fin N') :
    (contractBulkVert h hNN' v).1 = if v.1 < N - 1 then v.1 else N - 1 := by
  dsimp only [contractBulkVert]; split_ifs <;> simp

private lemma contractBulkVert_zeroExtendVert {n N N' : ℕ} (h : n < N) (hNN' : N ≤ N')
    (v : Fin N) : contractBulkVert h hNN' (zeroExtendVert h hNN' v) = v := by
  apply Fin.ext; simp only [contractBulkVert_val, zeroExtendVert_val]; split_ifs <;> omega

private lemma zeroExtendVert_injective {n N N' : ℕ} (h : n < N) (hNN' : N ≤ N') :
    Function.Injective (zeroExtendVert h hNN') := fun u v huv ↦ by
  simpa [contractBulkVert_zeroExtendVert] using congrArg (contractBulkVert h hNN') huv

/-- Linear map extending an edge weight vector on $K_N$ to $K_{N'}$ ($n < N \le N'$) by mapping
vertices $< N - 1$ to themselves, the sink $N - 1$ to $N' - 1$, and assigning weight $0$ to all
edges incident to new bulk vertices $N - 1 \le v < N' - 1$. -/
def zeroExtendWeight {n N N' : ℕ} (h : n < N) (hNN' : N ≤ N') : Weight N →ₗ[ℝ] Weight N' :=
  pushWeight (zeroExtendVert h hNN')

/-- Evaluation formula for `zeroExtendWeight`. -/
theorem zeroExtendWeight_apply {n N N' : ℕ} (h : n < N) (hNN' : N ≤ N') (w : Weight N)
    (e' : Edge N') :
    zeroExtendWeight h hNN' w e' =
      ∑ e : Edge N, if Sym2.map (zeroExtendVert h hNN') e.1 = e'.1 then w e else 0 := by rfl

/-- `zeroExtendWeight` preserves edge-weight nonnegativity. -/
theorem zeroExtendWeight_nonneg {n N N' : ℕ} (h : n < N) (hNN' : N ≤ N') {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (e' : Edge N') : 0 ≤ zeroExtendWeight h hNN' w e' :=
  pushWeight_nonneg (zeroExtendVert h hNN') hw e'

/-- Linear map contracting the additional bulk vertices $N - 1 \le v < N' - 1$ of $K_{N'}$ into
the sink $N - 1$ of $K_N$ ($n < N \le N'$). -/
def contractBulkWeight {n N N' : ℕ} (h : n < N) (hNN' : N ≤ N') : Weight N' →ₗ[ℝ] Weight N :=
  pushWeight (contractBulkVert h hNN')

/-- Evaluation formula for `contractBulkWeight`. -/
theorem contractBulkWeight_apply {n N N' : ℕ} (h : n < N) (hNN' : N ≤ N') (w' : Weight N')
    (e : Edge N) :
    contractBulkWeight h hNN' w' e =
      ∑ e' : Edge N', if Sym2.map (contractBulkVert h hNN') e'.1 = e.1 then w' e' else 0 :=
  by rfl

/-- `contractBulkWeight` preserves edge-weight nonnegativity. -/
theorem contractBulkWeight_nonneg {n N N' : ℕ} (h : n < N) (hNN' : N ≤ N') {w' : Weight N'}
    (hw' : ∀ e', 0 ≤ w' e') (e : Edge N) : 0 ≤ contractBulkWeight h hNN' w' e :=
  pushWeight_nonneg (contractBulkVert h hNN') hw' e

/-- `contractBulkWeight` is a left inverse to `zeroExtendWeight`. -/
@[simp] theorem contractBulkWeight_zeroExtendWeight {n N N' : ℕ} (h : n < N) (hNN' : N ≤ N')
    (w : Weight N) : contractBulkWeight h hNN' (zeroExtendWeight h hNN' w) = w := by
  change pushWeight (contractBulkVert h hNN') (pushWeight (zeroExtendVert h hNN') w) = w
  rw [pushWeight_eq_pullEdgeWeight_of_vanish (zeroExtendVert_injective h hNN')
    (contractBulkVert_zeroExtendVert h hNN')
    (fun e' hne ↦ pushWeight_eq_zero_of_notMem_range _ w hne), pullEdgeWeight_pushWeight]

private lemma zeroExtend_mem_liftedCone {n N N' : ℕ} (h : n < N) (hNN' : N ≤ N')
    {S : SVec n} {w : Weight N} (hp : (S, w) ∈ liftedCone h) :
    (S, zeroExtendWeight h hNN' w) ∈ liftedCone (by omega : n < N') := by
  rw [mem_liftedCone_iff] at hp ⊢
  have hs : zeroExtendVert h hNN' (sinkVert (by omega)) = sinkVert (by omega) := Fin.ext (by simp)
  have ht (i : Fin n) : zeroExtendVert h hNN' (termVert h i) = termVert (by omega : n < N') i :=
    Fin.ext (by simp [show i.1 ≠ N - 1 by omega])
  refine ⟨fun I W' hW' ↦ ?_, zeroExtendWeight_nonneg h hNN' hp.2⟩
  change S I ≤ cutWeight (pushWeight (zeroExtendVert h hNN') w) W'
  rw [cutWeight_pushWeight]
  exact hp.1 I _ ⟨by simpa [hs] using hW'.1, fun i ↦ by simpa [ht i] using hW'.2 i⟩

private lemma contractBulk_mem_liftedCone {n N N' : ℕ} (h : n < N) (hNN' : N ≤ N')
    {S : SVec n} {w' : Weight N'} (hp : (S, w') ∈ liftedCone (by omega : n < N')) :
    (S, contractBulkWeight h hNN' w') ∈ liftedCone h := by
  rw [mem_liftedCone_iff] at hp ⊢
  have hs : contractBulkVert h hNN' (sinkVert (by omega)) = sinkVert (by omega) :=
    Fin.ext (by simp [show ¬ (N' - 1 < N - 1) by omega])
  have ht (i : Fin n) :
      contractBulkVert h hNN' (termVert (by omega : n < N') i) = termVert h i :=
    Fin.ext (by simp [show i.1 < N - 1 by omega])
  refine ⟨fun I W hW ↦ ?_, contractBulkWeight_nonneg h hNN' hp.2⟩
  change S I ≤ cutWeight (pushWeight (contractBulkVert h hNN') w') W
  rw [cutWeight_pushWeight]
  exact hp.1 I _ ⟨by simpa [hs] using hW.1, fun i ↦ by simpa [ht i] using hW.2 i⟩

/-- **Proposition 3 (`zero`, part 1)**: If $(S, w)$ is an extreme ray generator of $P_{N, n}$
and $N \le N'$, then $(S, \mathrm{zeroExtendWeight}(w))$ is an extreme ray generator of
$P_{N', n}$. -/
theorem isExtremalRayGen_zeroExtend {n N N' : ℕ} (h : n < N) (hNN' : N ≤ N')
    {S : SVec n} {w : Weight N} (hext : (liftedCone h).IsExtremalRayGen (S, w)) :
    (liftedCone (by omega : n < N')).IsExtremalRayGen (S, zeroExtendWeight h hNN' w) := by
  let h' : n < N' := by omega
  have hne : (S, zeroExtendWeight h hNN' w) ≠ 0 := fun h0 ↦ hext.ne_zero <| Prod.ext
    (congrArg Prod.fst h0 : S = 0) (by
      simpa [contractBulkWeight_zeroExtendWeight] using
        congrArg (fun p : SVec n × Weight N' ↦ contractBulkWeight h hNN' p.2) h0)
  rw [isExtremalRayGen_iff_add_mem_left (zeroExtend_mem_liftedCone h hNN' hext.mem) hne]
  rintro ⟨S₁, w₁⟩ ⟨S₂, w₂⟩ h1 h2 hsum
  obtain ⟨c, hc0, hceq⟩ := PointedCone.mem_hull_singleton.mp hsum
  have hw_sum : w₁ + w₂ = c • zeroExtendWeight h hNN' w := by
    simpa using (congrArg Prod.snd hceq).symm
  have hvan1 := vanish_of_add_eq_smul_pushWeight hw_sum
    ((mem_liftedCone_iff h' _).mp h1).2 ((mem_liftedCone_iff h' _).mp h2).2
  have hrec : zeroExtendWeight h hNN' (contractBulkWeight h hNN' w₁) = w₁ := by
    change pushWeight (zeroExtendVert h hNN') (pushWeight (contractBulkVert h hNN') w₁) = w₁
    rw [pushWeight_eq_pullEdgeWeight_of_vanish (zeroExtendVert_injective h hNN')
      (contractBulkVert_zeroExtendVert h hNN') hvan1,
      pushWeight_pullEdgeWeight_of_vanish (zeroExtendVert_injective h hNN') hvan1]
  have hsumc : (S₁, contractBulkWeight h hNN' w₁) + (S₂, contractBulkWeight h hNN' w₂) =
      c • (S, w) := Prod.ext (by simpa [Prod.smul_fst] using (congrArg Prod.fst hceq).symm)
    (by simpa [map_add, map_smul, Prod.smul_snd] using
      congrArg (contractBulkWeight h hNN') hw_sum)
  obtain ⟨r, hr0, hreq⟩ := PointedCone.mem_hull_singleton.mp <|
    (isExtremalRayGen_iff_add_mem_left hext.mem hext.ne_zero).mp hext
      (contractBulk_mem_liftedCone h hNN' h1) (contractBulk_mem_liftedCone h hNN' h2)
      (hsumc ▸ PointedCone.mem_hull_singleton.mpr ⟨c, hc0, rfl⟩)
  refine PointedCone.mem_hull_singleton.mpr ⟨r, hr0, Prod.ext
    (by simpa [Prod.smul_fst] using congrArg Prod.fst hreq) ?_⟩
  simpa [Prod.smul_snd, map_smul, hrec] using
    congrArg (zeroExtendWeight h hNN') (congrArg Prod.snd hreq)

/-- **Proposition 3 (`zero`, part 2)**: For $n < N \le N'$, $P_{N, n}$ is the image of $P_{N', n}$
under the projection contracting bulk vertices $N - 1 \le v < N' - 1$ into the sink. -/
theorem liftedCone_eq_map_contractBulk {n N N' : ℕ} (h : n < N) (hNN' : N ≤ N') :
    liftedCone h = (liftedCone (by omega : n < N')).map
      (LinearMap.prodMap LinearMap.id (contractBulkWeight h hNN')) := by
  ext ⟨S, w⟩; constructor
  · exact fun hp ↦ ⟨(S, zeroExtendWeight h hNN' w), zeroExtend_mem_liftedCone h hNN' hp,
      Prod.ext rfl (contractBulkWeight_zeroExtendWeight h hNN' w)⟩
  · rintro ⟨⟨S', w'⟩, hp', heq⟩
    obtain rfl : S' = S := congrArg Prod.fst heq
    obtain rfl : contractBulkWeight h hNN' w' = w := congrArg Prod.snd heq
    exact contractBulk_mem_liftedCone h hNN' hp'

/-! ### 5. Proposition 4 (`raylift`): zero-lifting in $P_{N, n}$, Erratum & Sharp Repair -/

/-- Vertex embedding inserting the new terminal $n$ into $K_{N+1}$ and shifting vertices $\ge n$
up by $1$. -/
def zeroLiftVert (n N : ℕ) (v : Fin N) : Fin (N + 1) :=
  if v.1 < n then ⟨v.1, by omega⟩ else ⟨v.1 + 1, by omega⟩

/-- Value of `zeroLiftVert`. -/
@[simp] theorem zeroLiftVert_val (n N : ℕ) (v : Fin N) :
    (zeroLiftVert n N v).1 = if v.1 < n then v.1 else v.1 + 1 := by
  dsimp only [zeroLiftVert]; split_ifs <;> rfl

private lemma zeroLiftVert_injective (n N : ℕ) : Function.Injective (zeroLiftVert n N) := by
  intro u v huv; have hv := congrArg Fin.val huv; simp only [zeroLiftVert_val] at hv
  split_ifs at hv <;> exact Fin.ext (by omega)

private lemma zeroLiftVert_termVert {n N : ℕ} (h : n < N) (i : Fin n) :
    zeroLiftVert n N (termVert h i) = termVert (by omega : n + 1 < N + 1) i.castSucc :=
  Fin.ext (by simp [i.2])

private lemma zeroLiftVert_sinkVert {n N : ℕ} (h : n < N) :
    zeroLiftVert n N (sinkVert (by omega)) = sinkVert (by omega : 0 < N + 1) :=
  Fin.ext (by simp [show ¬ (N - 1 < n) by omega]; omega)

private lemma zeroLiftVert_ne_lastTerm {n N : ℕ} (h : n < N) (v : Fin N) :
    zeroLiftVert n N v ≠ termVert (by omega : n + 1 < N + 1) (Fin.last n) := by
  intro heq; have hv := congrArg Fin.val heq
  simp only [zeroLiftVert_val, termVert_val, Fin.val_last] at hv; split_ifs at hv <;> omega

/-- Linear map lifting an edge weight vector on $K_N$ to $K_{N+1}$ ($n < N$) by inserting the
new terminal $n$ with all incident edge weights equal to $0$ and shifting vertices $\ge n$ up by
$1$. -/
def zeroLiftWeight {n N : ℕ} (_h : n < N) : Weight N →ₗ[ℝ] Weight (N + 1) :=
  pushWeight (zeroLiftVert n N)

/-- Evaluation formula for `zeroLiftWeight`. -/
theorem zeroLiftWeight_apply {n N : ℕ} (h : n < N) (w : Weight N) (e' : Edge (N + 1)) :
    zeroLiftWeight h w e' =
      ∑ e : Edge N, if Sym2.map (zeroLiftVert n N) e.1 = e'.1 then w e else 0 := by rfl

/-- `zeroLiftWeight` preserves edge-weight nonnegativity. -/
theorem zeroLiftWeight_nonneg {n N : ℕ} (h : n < N) {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (e' : Edge (N + 1)) : 0 ≤ zeroLiftWeight h w e' :=
  pushWeight_nonneg (zeroLiftVert n N) hw e'

/-- Zero-lifting linear map $(S, w) \mapsto (S', w')$ from $\mathbb{R}^{2^n-1} \times
\mathbb{R}^{E_N}$ to $\mathbb{R}^{2^{n+1}-1} \times \mathbb{R}^{E_{N+1}}$ (equation (3.6)). -/
def zeroLiftPair {n N : ℕ} (h : n < N) :
    (SVec n × Weight N) →ₗ[ℝ] (SVec (n + 1) × Weight (N + 1)) :=
  LinearMap.prodMap zeroLiftSVec (zeroLiftWeight h)

/-- Definitional unfolding of `zeroLiftPair`. -/
theorem zeroLiftPair_def {n N : ℕ} (h : n < N) :
    zeroLiftPair h = LinearMap.prodMap zeroLiftSVec (zeroLiftWeight h) := by rfl

/-- Evaluation formula for `zeroLiftPair`. -/
theorem zeroLiftPair_apply {n N : ℕ} (h : n < N) (p : SVec n × Weight N) :
    zeroLiftPair h p = (zeroLiftSVec p.1, zeroLiftWeight h p.2) := by rfl

/-- First coordinate of `zeroLiftPair`. -/
@[simp] theorem zeroLiftPair_fst {n N : ℕ} (h : n < N) (p : SVec n × Weight N) :
    (zeroLiftPair h p).1 = zeroLiftSVec p.1 := by rfl

/-- Second coordinate of `zeroLiftPair`. -/
@[simp] theorem zeroLiftPair_snd {n N : ℕ} (h : n < N) (p : SVec n × Weight N) :
    (zeroLiftPair h p).2 = zeroLiftWeight h p.2 := by rfl

private lemma mem_liftTermSet {n : ℕ} (I : TermSet n) (x : Fin (n + 1)) :
    x ∈ (liftTermSet I).1 ↔ ∃ i ∈ I.1, i.castSucc = x := by simp [liftTermSet_val]

private lemma last_notMem_liftTermSet {n : ℕ} (I : TermSet n) :
    Fin.last n ∉ (liftTermSet I).1 := by
  rw [mem_liftTermSet]; rintro ⟨i, _, hi⟩; exact Fin.castSucc_ne_last i hi

private lemma dropLastFinset_eq_iff {n : ℕ} (J : TermSet (n + 1)) (I : TermSet n) :
    dropLastFinset J.1 = I.1 ↔
      J = liftTermSet I ∨
        J = ⟨insert (Fin.last n) (liftTermSet I).1, Finset.insert_nonempty _ _⟩ := by
  constructor
  · intro hJI
    have hmem {x : Fin (n + 1)} (hx : x ≠ Fin.last n) :
        x ∈ J.1 ↔ ∃ k ∈ I.1, k.castSucc = x := by
      have hlt : x.1 < n := by have := x.2; have : x.1 ≠ n := fun h0 ↦ hx (Fin.ext h0); omega
      rw [show x = (⟨x.1, hlt⟩ : Fin n).castSucc from Fin.ext rfl, ← mem_dropLastFinset J.1,
        hJI]
      exact ⟨fun hi ↦ ⟨⟨x.1, hlt⟩, hi, rfl⟩,
        fun ⟨k, hk, heq⟩ ↦ Fin.castSucc_injective n heq ▸ hk⟩
    by_cases hlast : Fin.last n ∈ J.1
    · refine Or.inr (Subtype.ext (Finset.ext fun x ↦ ?_))
      rw [Finset.mem_insert, mem_liftTermSet]
      exact if hx : x = Fin.last n then by subst hx; simp [hlast] else by simp [hx, hmem hx]
    · refine Or.inl (Subtype.ext (Finset.ext fun x ↦ ?_))
      rw [mem_liftTermSet]
      exact if hx : x = Fin.last n then
        by subst hx; exact iff_of_false hlast fun ⟨k, _, hk⟩ ↦ Fin.castSucc_ne_last k hk
      else hmem hx
  · rintro (rfl | rfl) <;> ext i <;> simp [Finset.mem_map, Fin.castSucc_ne_last]

private lemma termSet_succ_cases {n : ℕ} (J : TermSet (n + 1)) :
    J = ⟨{Fin.last n}, Finset.singleton_nonempty _⟩ ∨
      (∃ I : TermSet n, J = liftTermSet I) ∨
      (∃ I : TermSet n,
        J = ⟨insert (Fin.last n) (liftTermSet I).1, Finset.insert_nonempty _ _⟩) := by
  by_cases hJ : (dropLastFinset J.1).Nonempty
  · rcases (dropLastFinset_eq_iff J ⟨dropLastFinset J.1, hJ⟩).mp rfl with h1 | h2
    · exact Or.inr (Or.inl ⟨_, h1⟩)
    · exact Or.inr (Or.inr ⟨_, h2⟩)
  · have hlast (y : Fin (n + 1)) (hy : y ∈ J.1) : y = Fin.last n := by
      by_contra hyn
      have hlt : y.1 < n := by have := y.2; have : y.1 ≠ n := fun h0 ↦ hyn (Fin.ext h0); omega
      exact hJ ⟨⟨y.1, hlt⟩, (mem_dropLastFinset J.1 ⟨y.1, hlt⟩).mpr hy⟩
    obtain ⟨y, hy⟩ := J.2
    exact Or.inl (Subtype.ext (Finset.ext fun x ↦
      ⟨fun hx ↦ Finset.mem_singleton.mpr (hlast x hx),
       fun hx ↦ Finset.mem_singleton.mp hx ▸ (hlast y hy ▸ hy)⟩))

private lemma eq_smul_zeroLiftSVec {n : ℕ} {S : SVec n} {Sa : SVec (n + 1)} {r : ℝ}
    (hJ0 : Sa ⟨{Fin.last n}, Finset.singleton_nonempty _⟩ = 0)
    (hlift : ∀ I : TermSet n, Sa (liftTermSet I) = r * S I)
    (hins : ∀ I : TermSet n,
      Sa ⟨insert (Fin.last n) (liftTermSet I).1, Finset.insert_nonempty _ _⟩ = r * S I) :
    r • zeroLiftSVec S = Sa := by
  ext J; simp only [Pi.smul_apply, smul_eq_mul]
  rcases termSet_succ_cases J with rfl | ⟨I, rfl⟩ | ⟨I, rfl⟩
  · rw [zeroLiftSVec_singleton_last, mul_zero, hJ0]
  · rw [zeroLiftSVec_liftTermSet, hlift I]
  · rw [zeroLiftSVec_insert_last, hins I]

private lemma cutWeight_image_zeroLiftVert {n N : ℕ} {w' : Weight (N + 1)}
    (hvan : ∀ e' : Edge (N + 1),
      (¬ ∃ e : Edge N, Sym2.map (zeroLiftVert n N) e.1 = e'.1) → w' e' = 0)
    (W : Finset (Fin N)) :
    cutWeight w' (W.image (zeroLiftVert n N)) =
      cutWeight (pullEdgeWeight (zeroLiftVert n N) (zeroLiftVert_injective n N) w') W := by
  conv_lhs => rw [← pushWeight_pullEdgeWeight_of_vanish (zeroLiftVert_injective n N) hvan,
    cutWeight_pushWeight]
  congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ zeroLiftVert_injective n N heq ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩

private lemma cutWeight_insert_lastTerm {n N : ℕ} (h : n < N) {w' : Weight (N + 1)}
    (hvan : ∀ e' : Edge (N + 1),
      (¬ ∃ e : Edge N, Sym2.map (zeroLiftVert n N) e.1 = e'.1) → w' e' = 0)
    (W' : Finset (Fin (N + 1))) :
    cutWeight w' (insert (termVert (by omega : n + 1 < N + 1) (Fin.last n)) W') =
      cutWeight w' W' := by
  rw [cutWeight_eq_sum_indicator, cutWeight_eq_sum_indicator]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  by_cases hex : ∃ e : Edge N, Sym2.map (zeroLiftVert n N) e.1 = e'.1
  · obtain ⟨⟨e₀, _⟩, he⟩ := hex; rcases e' with ⟨e'₀, _⟩
    induction e₀ using Sym2.ind with | _ u v =>
      induction e'₀ using Sym2.ind with | _ a b =>
        rcases Sym2.eq_iff.mp (he : s(zeroLiftVert n N u, zeroLiftVert n N v) = s(a, b)) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [crossesCut_mk, Finset.mem_insert,
            zeroLiftVert_ne_lastTerm h u, zeroLiftVert_ne_lastTerm h v]
  · simp [hvan e' hex]

private lemma zeroLift_mem_liftedCone_of_isValidPair {n N : ℕ} (h : n < N)
    {S : SVec n} {w : Weight N} (hp : IsValidPair h S w) :
    zeroLiftPair h (S, w) ∈ liftedCone (by omega : n + 1 < N + 1) := by
  classical
  simp only [zeroLiftPair_apply]; rw [mem_liftedCone_iff]
  refine ⟨fun J W' hW' ↦ ?_, zeroLiftWeight_nonneg h hp.1⟩
  change zeroLiftSVec S J ≤ cutWeight (pushWeight (zeroLiftVert n N) w) W'
  rw [zeroLiftSVec_apply, cutWeight_pushWeight]
  by_cases hJ : (dropLastFinset J.1).Nonempty
  · simp only [hJ, ↓reduceDIte]
    exact (by rw [hp.2, sVecOfWeight_apply] :
      S ⟨dropLastFinset J.1, hJ⟩ = minCutWeight h w ⟨dropLastFinset J.1, hJ⟩) ▸
      minCutWeight_le h w ⟨by simp [zeroLiftVert_sinkVert h, hW'.1],
        fun i ↦ by simp [zeroLiftVert_termVert h i, hW'.2 i.castSucc]⟩
  · simp only [hJ, ↓reduceDIte]; exact cutWeight_nonneg hp.1 _

private lemma isCutFor_image_zeroLiftVert {n N : ℕ} (h : n < N) {I : TermSet n}
    {W : Finset (Fin N)} (hW : IsCutFor h I W) :
    IsCutFor (by omega : n + 1 < N + 1) (liftTermSet I) (W.image (zeroLiftVert n N)) := by
  refine ⟨fun hm ↦ let ⟨u, hu, heq⟩ := Finset.mem_image.mp hm
      hW.1 (zeroLiftVert_injective n N (heq.trans (zeroLiftVert_sinkVert h).symm) ▸ hu), ?_⟩
  intro i; by_cases hi : i.1 < n
  · let i₀ : Fin n := ⟨i.1, hi⟩
    rw [show i = i₀.castSucc from Fin.ext rfl, ← zeroLiftVert_termVert h i₀,
      Finset.mem_image, mem_liftTermSet]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ ⟨i₀, (hW.2 i₀).mp (zeroLiftVert_injective n N heq ▸ hu), rfl⟩,
      fun ⟨k, hk, heq⟩ ↦ ⟨termVert h i₀, (hW.2 i₀).mpr (Fin.castSucc_injective n heq ▸ hk), rfl⟩⟩
  · rw [show i = Fin.last n from Fin.ext (by simp; omega), Finset.mem_image, mem_liftTermSet]
    exact ⟨fun ⟨u, _, heq⟩ ↦ False.elim (zeroLiftVert_ne_lastTerm h u heq),
      fun ⟨k, _, heq⟩ ↦ False.elim (Fin.castSucc_ne_last k heq)⟩

private lemma isCutFor_insert_lastTerm {n N : ℕ} (h : n < N) {I : TermSet n}
    {W : Finset (Fin N)} (hW : IsCutFor h I W) :
    IsCutFor (by omega : n + 1 < N + 1)
      ⟨insert (Fin.last n) (liftTermSet I).1, Finset.insert_nonempty _ _⟩
      (insert (termVert (by omega : n + 1 < N + 1) (Fin.last n))
        (W.image (zeroLiftVert n N))) := by
  let h' : n + 1 < N + 1 := by omega
  have hc := isCutFor_image_zeroLiftVert h hW
  refine ⟨by simp [(termVert_ne_sinkVert h' (Fin.last n)).symm, hc.1], fun i ↦ ?_⟩
  by_cases hi : i.1 < n
  · have hne_i : i ≠ Fin.last n := fun h0 ↦ by simp [h0] at hi
    have hne : termVert h' i ≠ termVert h' (Fin.last n) :=
      fun h0 ↦ hne_i (termVert_injective h' h0)
    simp only [Finset.mem_insert, hne, hne_i, false_or, hc.2 i]
  · rw [show i = Fin.last n from Fin.ext (by simp; omega)]; simp

/-- **Case-1 Erratum Counterexample for Proposition 4 (`raylift`)**:
For every $n < N$ and every $I \in \mathrm{TermSet}\, n$, `trivialNegSRay I` is an extreme ray
generator of $P_{N, n}$, yet its zero-lift `zeroLiftPair h (trivialNegSRay I)` is NOT an extreme
ray generator of $P_{N+1, n+1}$ (it splits into `trivialNegSRay (liftTermSet I)` plus
`trivialNegSRay ⟨insert (Fin.last n) (liftTermSet I).1, _⟩`). -/
theorem prop_raylift_counterexample_trivialNegSRay {n N : ℕ} (h : n < N) (I : TermSet n) :
    (liftedCone h).IsExtremalRayGen (trivialNegSRay I) ∧
      ¬ (liftedCone (by omega : n + 1 < N + 1)).IsExtremalRayGen
          (zeroLiftPair h (trivialNegSRay I)) := by
  refine ⟨isExtremalRayGen_trivialNegSRay h I, fun hext ↦ ?_⟩
  let h' : n + 1 < N + 1 := by omega
  let J₁ : TermSet (n + 1) := liftTermSet I
  let J₂ : TermSet (n + 1) := ⟨insert (Fin.last n) (liftTermSet I).1, Finset.insert_nonempty _ _⟩
  have hJ12 : J₁ ≠ J₂ := fun heq ↦
    last_notMem_liftTermSet I (congrArg Subtype.val heq ▸ Finset.mem_insert_self _ _)
  have hsplit : (trivialNegSRay J₁ : SVec (n + 1) × Weight (N + 1)) +
      (trivialNegSRay J₂ : SVec (n + 1) × Weight (N + 1)) =
      zeroLiftPair h (trivialNegSRay I) := by
    ext J
    · simp only [Prod.fst_add, trivialNegSRay_fst, zeroLiftPair_fst, Pi.add_apply, Pi.neg_apply]
      by_cases hJI : dropLastFinset J.1 = I.1
      · rcases (dropLastFinset_eq_iff J I).mp hJI with rfl | rfl
        · rw [zeroLiftSVec_liftTermSet]; simp [J₁, Pi.single_eq_of_ne hJ12]
        · rw [zeroLiftSVec_insert_last, show (⟨insert (Fin.last n) (liftTermSet I).1,
            Finset.insert_nonempty _ _⟩ : TermSet (n + 1)) = J₂ from rfl]
          simp [Pi.single_eq_of_ne hJ12.symm]
      · have hne1 : J ≠ J₁ := fun h1 ↦ hJI (h1 ▸ (dropLastFinset_eq_iff J₁ I).mpr (Or.inl rfl))
        have hne2 : J ≠ J₂ := fun h2 ↦ hJI (h2 ▸ (dropLastFinset_eq_iff J₂ I).mpr (Or.inr rfl))
        rw [zeroLiftSVec_apply]; by_cases hJ : (dropLastFinset J.1).Nonempty
        · have hneI : (⟨dropLastFinset J.1, hJ⟩ : TermSet n) ≠ I :=
            fun h0 ↦ hJI (congrArg Subtype.val h0)
          simp [hJ, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, Pi.single_eq_of_ne hneI]
        · simp [hJ, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
    · simp
  have hmem := (isExtremalRayGen_iff_add_mem_left hext.mem hext.ne_zero).mp hext
    (trivialNegSRay_mem_liftedCone h' J₁) (trivialNegSRay_mem_liftedCone h' J₂)
    (hsplit ▸ PointedCone.subset_hull (Set.mem_singleton _))
  obtain ⟨r, _, hreq⟩ := PointedCone.mem_hull_singleton.mp hmem
  have hJ2 := congrFun (congrArg Prod.fst hreq) J₂
  simp only [Prod.smul_fst, Pi.smul_apply, zeroLiftPair_fst, trivialNegSRay_fst, Pi.neg_apply,
    Pi.single_eq_of_ne (Ne.symm hJ12), smul_eq_mul, neg_zero] at hJ2
  dsimp only [J₂] at hJ2; rw [zeroLiftSVec_insert_last, Pi.neg_apply, Pi.single_eq_same] at hJ2
  have hJ1 := congrFun (congrArg Prod.fst hreq) J₁
  rw [show r = 0 by linarith, zero_smul] at hJ1; simp [trivialNegSRay_fst] at hJ1

/-- **Proposition 4 (`raylift`, sharp repair)**: If $(S, w)$ is an extreme ray generator of
$P_{N, n}$ with $w \ne 0$, then its zero-lift `zeroLiftPair h (S, w)` is an extreme ray
generator of $P_{N+1, n+1}$. -/
theorem isExtremalRayGen_zeroLiftPair {n N : ℕ} (h : n < N) {S : SVec n} {w : Weight N}
    (hext : (liftedCone h).IsExtremalRayGen (S, w)) (hw : w ≠ 0) :
    (liftedCone (by omega : n + 1 < N + 1)).IsExtremalRayGen (zeroLiftPair h (S, w)) := by
  classical
  let h' : n + 1 < N + 1 := by omega
  have hp_valid : IsValidPair h S w :=
    isValidPair_of_isExtremalRayGen_liftedCone_of_snd_ne_zero h hext hw
  let dropW := pullEdgeWeight (zeroLiftVert n N) (zeroLiftVert_injective n N)
  have hdrop_zero : ∀ w₀ : Weight N, dropW (zeroLiftWeight h w₀) = w₀ :=
    pullEdgeWeight_pushWeight (zeroLiftVert_injective n N)
  have hp'_ne : zeroLiftPair h (S, w) ≠ 0 := fun h0 ↦ hw <| by
    simpa [hdrop_zero] using congrArg (fun p : SVec (n + 1) × Weight (N + 1) ↦ dropW p.2) h0
  rw [isExtremalRayGen_iff_add_mem_left
    (zeroLift_mem_liftedCone_of_isValidPair h hp_valid) hp'_ne]
  rintro ⟨S₁, w₁⟩ ⟨S₂, w₂⟩ h1 h2 hsum
  obtain ⟨c, hc0, hceq⟩ := PointedCone.mem_hull_singleton.mp hsum
  have hw_sum : w₁ + w₂ = c • zeroLiftWeight h w := by simpa using (congrArg Prod.snd hceq).symm
  have hvan1 := vanish_of_add_eq_smul_pushWeight hw_sum
    ((mem_liftedCone_iff h' _).mp h1).2 ((mem_liftedCone_iff h' _).mp h2).2
  have hvan2 := vanish_of_add_eq_smul_pushWeight (add_comm w₁ w₂ ▸ hw_sum)
    ((mem_liftedCone_iff h' _).mp h2).2 ((mem_liftedCone_iff h' _).mp h1).2
  have hproj_mem {Sa : SVec (n + 1)} {wa : Weight (N + 1)} (ha : (Sa, wa) ∈ liftedCone h')
      (hva : ∀ e', (¬ ∃ e : Edge N, Sym2.map (zeroLiftVert n N) e.1 = e'.1) → wa e' = 0) :
      (projSVec Sa, dropW wa) ∈ liftedCone h := (mem_liftedCone_iff h _).mpr
    ⟨fun I W hW ↦ by
      have hc := ((mem_liftedCone_iff h' _).mp ha).1 (liftTermSet I)
        (W.image (zeroLiftVert n N)) (isCutFor_image_zeroLiftVert h hW)
      dsimp only at hc; rwa [← projSVec_apply Sa I, cutWeight_image_zeroLiftVert hva W] at hc,
      fun e ↦ ((mem_liftedCone_iff h' _).mp ha).2 _⟩
  have hsump : (projSVec S₁, dropW w₁) + (projSVec S₂, dropW w₂) = c • (S, w) := Prod.ext
    (funext fun x ↦ by simpa [zeroLiftPair_fst] using
      (congrArg (fun p : SVec (n + 1) × Weight (N + 1) ↦ projSVec p.1 x) hceq).symm)
    (by simpa [Prod.smul_snd, map_add, map_smul, hdrop_zero] using congrArg dropW hw_sum)
  have hmem := (PointedCone.isExtremalRayGen_iff_forall_add_mem hext.mem hext.ne_zero).mp hext
    (hproj_mem h1 hvan1) (hproj_mem h2 hvan2)
    (hsump ▸ PointedCone.mem_hull_singleton.mpr ⟨c, hc0, rfl⟩)
  obtain ⟨r₁, hr₁0, hr₁eq⟩ := PointedCone.mem_hull_singleton.mp hmem.1
  obtain ⟨r₂, _, hr₂eq⟩ := PointedCone.mem_hull_singleton.mp hmem.2
  have hw₁_eq : dropW w₁ = r₁ • w := by simpa [Prod.smul_snd] using (congrArg Prod.snd hr₁eq).symm
  have hw₂_eq : dropW w₂ = r₂ • w := by simpa [Prod.smul_snd] using (congrArg Prod.snd hr₂eq).symm
  have hrc : r₁ + r₂ = c := by
    have hwd := congrArg dropW hw_sum
    rw [map_add, map_smul, hdrop_zero, hw₁_eq, hw₂_eq, ← add_smul] at hwd
    exact sub_eq_zero.mp ((smul_eq_zero.mp
      (show (r₁ + r₂ - c) • w = 0 by rw [sub_smul, hwd, sub_self])).resolve_right hw)
  let J₀ : TermSet (n + 1) := ⟨{Fin.last n}, Finset.singleton_nonempty _⟩
  have hJ0_cut : IsCutFor h' J₀ {termVert h' (Fin.last n)} :=
    ⟨by simp [(termVert_ne_sinkVert h' (Fin.last n)).symm], fun i ↦ by
      simp only [J₀, Finset.mem_singleton]; exact ⟨fun h0 ↦ termVert_injective h' h0, congrArg _⟩⟩
  have hJ0_le {Sa : SVec (n + 1)} {wa : Weight (N + 1)} (ha : (Sa, wa) ∈ liftedCone h')
      (hva : ∀ e', (¬ ∃ e : Edge N, Sym2.map (zeroLiftVert n N) e.1 = e'.1) → wa e' = 0) :
      Sa J₀ ≤ 0 := (((mem_liftedCone_iff h' _).mp ha).1 J₀ _ hJ0_cut).trans_eq <| by
    simpa using cutWeight_insert_lastTerm h hva (∅ : Finset (Fin (N + 1)))
  have hJ0_sum : S₁ J₀ + S₂ J₀ = 0 := by
    simpa [J₀] using (congrFun (congrArg Prod.fst hceq) J₀).symm
  have hS_ins_le {Sa : SVec (n + 1)} {wa : Weight (N + 1)} {ra : ℝ}
      (ha : (Sa, wa) ∈ liftedCone h')
      (hva : ∀ e', (¬ ∃ e : Edge N, Sym2.map (zeroLiftVert n N) e.1 = e'.1) → wa e' = 0)
      (hwa : dropW wa = ra • w) (I : TermSet n) :
      Sa ⟨insert (Fin.last n) (liftTermSet I).1, Finset.insert_nonempty _ _⟩ ≤ ra * S I := by
    obtain ⟨W₀, hW₀, hWeq⟩ := exists_cut_eq_minCutWeight h w I
    exact (((mem_liftedCone_iff h' _).mp ha).1 _ _ (isCutFor_insert_lastTerm h hW₀)).trans_eq <|
      by rw [cutWeight_insert_lastTerm h hva, cutWeight_image_zeroLiftVert hva, hwa,
        cutWeight_smul, hWeq, hp_valid.2, sVecOfWeight_apply]
  have hS_ins_eq (I : TermSet n) :
      S₁ ⟨insert (Fin.last n) (liftTermSet I).1, Finset.insert_nonempty _ _⟩ = r₁ * S I := by
    let Jins : TermSet (n + 1) :=
      ⟨insert (Fin.last n) (liftTermSet I).1, Finset.insert_nonempty _ _⟩
    have hsum_J : S₁ Jins + S₂ Jins = c * S I := by
      have hs := (congrFun (congrArg Prod.fst hceq) Jins).symm
      change S₁ Jins + S₂ Jins = c * zeroLiftSVec S
        ⟨insert (Fin.last n) (liftTermSet I).1, Finset.insert_nonempty _ _⟩ at hs
      rwa [zeroLiftSVec_insert_last] at hs
    have hsum_r : r₁ * S I + r₂ * S I = c * S I := by rw [← add_mul, hrc]
    linarith [hS_ins_le h1 hvan1 hw₁_eq I, hS_ins_le h2 hvan2 hw₂_eq I]
  refine PointedCone.mem_hull_singleton.mpr ⟨r₁, hr₁0, Prod.ext ?_ ?_⟩
  · rw [Prod.smul_fst, zeroLiftPair_fst]
    exact eq_smul_zeroLiftSVec (by linarith [hJ0_le h1 hvan1, hJ0_le h2 hvan2]) (fun I ↦ by
        simpa [projSVec_apply] using (congrFun (congrArg Prod.fst hr₁eq) I).symm) hS_ins_eq
  · rw [Prod.smul_snd, zeroLiftPair_snd]; change r₁ • pushWeight (zeroLiftVert n N) w = w₁
    rw [← map_smul, ← hw₁_eq]
    exact pushWeight_pullEdgeWeight_of_vanish (zeroLiftVert_injective n N) hvan1

/-! ### 6. Proposition 5 (`hlift`): zero-lifting of extreme rays of $H_n$ -/

/-- **Proposition 5 (`hlift`)**: If $S$ is an extreme ray generator of $H_n$, then its zero-lift
`zeroLiftSVec S` is an extreme ray generator of $H_{n+1}$ (complementing
`hecCone_eq_map_projSVec`). -/
theorem isExtremalRayGen_zeroLiftSVec {n : ℕ} {S : SVec n}
    (hS : (hecCone n).IsExtremalRayGen S) :
    (hecCone (n + 1)).IsExtremalRayGen (zeroLiftSVec S) := by
  have hne : zeroLiftSVec S ≠ 0 := fun h0 ↦ hS.ne_zero <| by
    rw [← projSVec_zeroLiftSVec S, h0, map_zero]
  rw [isExtremalRayGen_iff_add_mem_left (zeroLiftSVec_mem_hecCone hS.mem) hne]
  intro S₁ S₂ h1 h2 hsum
  obtain ⟨c, hc0, hceq⟩ := PointedCone.mem_hull_singleton.mp hsum
  let J₀ : TermSet (n + 1) := ⟨{Fin.last n}, Finset.singleton_nonempty _⟩
  have hJ0_sum : S₁ J₀ + S₂ J₀ = 0 := by simpa [J₀] using (congrFun hceq J₀).symm
  have hJ0_1 : S₁ J₀ = 0 := by linarith [hecCone_nonneg h1 J₀, hecCone_nonneg h2 J₀]
  have hp_sum : projSVec S₁ + projSVec S₂ = c • S := by
    simpa [map_add, map_smul, projSVec_zeroLiftSVec] using (congrArg projSVec hceq).symm
  have hpmem := (isExtremalRayGen_iff_add_mem_left hS.mem hS.ne_zero).mp hS
    (projSVec_mem_hecCone h1) (projSVec_mem_hecCone h2)
    (by rw [hp_sum]; exact PointedCone.mem_hull_singleton.mpr ⟨c, hc0, rfl⟩)
  obtain ⟨r, hr0, hreq⟩ := PointedCone.mem_hull_singleton.mp hpmem
  refine PointedCone.mem_hull_singleton.mpr ⟨r, hr0, eq_smul_zeroLiftSVec hJ0_1
    (fun I ↦ by simpa [projSVec_apply] using (congrFun hreq I).symm) fun I ↦ ?_⟩
  have hsa := subadditivity_hecCone h1 (liftTermSet I) J₀
  have hal := arakiLieb_hecCone h1 (I := liftTermSet I) (J := J₀)
    (Finset.disjoint_singleton_right.mpr (last_notMem_liftTermSet I))
  have hSaU : S₁ ⟨(liftTermSet I).1 ∪ J₀.1, (liftTermSet I).2.mono Finset.subset_union_left⟩ =
      S₁ ⟨insert (Fin.last n) (liftTermSet I).1, Finset.insert_nonempty _ _⟩ :=
    congrArg S₁ (Subtype.ext (by dsimp only [J₀]; rw [Finset.union_singleton]))
  rw [hSaU, hJ0_1, add_zero] at hsa hal
  exact (le_antisymm hsa hal).trans (by simpa [projSVec_apply] using (congrFun hreq I).symm)

/-! ### 7. Carathéodory bound (equation (5.6)) -/

/-- Existence of a uniform graph size $N > n$ realizing every extreme ray generator of $H_n$. -/
theorem exists_ext_uniform_realization (n : ℕ) :
    ∃ N : ℕ, ∃ h : n < N, ∀ S : SVec n, (hecCone n).IsExtremalRayGen S → IsRealizableIn h S :=
  ⟨minRealizationNum n, minRealizationNum_gt n,
    fun _ hS ↦ isRealizableIn_minRealizationNum hS.mem⟩

/-- The smallest integer $m_{\mathrm{ext}}(n) > n$ such that every extreme ray generator of $H_n$
is realizable in $K_{m_{\mathrm{ext}}(n)}$. -/
noncomputable def minExtRealizationNum (n : ℕ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_ext_uniform_realization n)

/-- $n < m_{\mathrm{ext}}(n)$ for all $n$. -/
theorem minExtRealizationNum_gt (n : ℕ) : n < minExtRealizationNum n :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_ext_uniform_realization n)).1

/-- Every extreme ray generator of $H_n$ is realizable in $K_{m_{\mathrm{ext}}(n)}$. -/
theorem isRealizableIn_minExtRealizationNum {n : ℕ} {S : SVec n}
    (hS : (hecCone n).IsExtremalRayGen S) :
    IsRealizableIn (minExtRealizationNum_gt n) S :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_ext_uniform_realization n)).2 S hS

/-- Minimality of $m_{\mathrm{ext}}(n)$: if every extreme ray generator of $H_n$ is realizable
in $K_N$ ($N > n$), then $m_{\mathrm{ext}}(n) \le N$. -/
theorem minExtRealizationNum_le {n N : ℕ} (h : n < N)
    (hR : ∀ S : SVec n, (hecCone n).IsExtremalRayGen S → IsRealizableIn h S) :
    minExtRealizationNum n ≤ N :=
  @Nat.find_min' _ (Classical.decPred _) (exists_ext_uniform_realization n) N ⟨h, hR⟩

/-- $m_{\mathrm{ext}}(n) \le m(n)$ for all $n$. -/
theorem minExtRealizationNum_le_minRealizationNum (n : ℕ) :
    minExtRealizationNum n ≤ minRealizationNum n :=
  minExtRealizationNum_le (minRealizationNum_gt n)
    fun _ hS ↦ isRealizableIn_minRealizationNum hS.mem

/-- **Conic Carathéodory decomposition in $H_n$**: every $S \in H_n$ is a sum of at most
$2^n - 1$ extreme ray generators of $H_n$. -/
theorem caratheodory_hecCone {n : ℕ} {S : SVec n} (hS : S ∈ hecCone n) :
    ∃ (k : ℕ) (f : Fin k → SVec n),
      k ≤ 2 ^ n - 1 ∧ (∀ i, (hecCone n).IsExtremalRayGen (f i)) ∧ S = ∑ i, f i := by
  classical
  obtain ⟨s₀, hs₀_ext, hs₀_hull⟩ :=
    PointedCone.FG.eq_hull_extremalRayGens (hecCone_fg n) (hecCone_salient n)
  obtain ⟨c₀, hc₀_supp, hc₀_nn, hc₀_sum⟩ :=
    PointedCone.mem_hull_set.mp (hs₀_hull ▸ hS : S ∈ PointedCone.hull ℝ (s₀ : Set (SVec n)))
  have hstrong : ∀ m : ℕ, ∀ c : s₀ → ℝ, (Function.support c).ncard = m → 0 ≤ c →
      S = ∑ v : s₀, c v • v.1 → ∃ c' : s₀ → ℝ, 0 ≤ c' ∧
        LinearIndependent ℝ (fun v : Finset.univ.filter (fun x : s₀ ↦ c' x ≠ 0) ↦
          (v.1 : SVec n)) ∧ S = ∑ v : s₀, c' v • v.1 := fun m ↦ by
    induction m using Nat.strong_induction_on with | ind m ih =>
      intro c hcard hc_nn hSsum
      let t : Finset s₀ := Finset.univ.filter fun v : s₀ ↦ c v ≠ 0
      by_cases hli : LinearIndependent ℝ (fun v : t ↦ (v.1 : SVec n))
      · exact ⟨c, hc_nn, hli, hSsum⟩
      · rw [Fintype.linearIndependent_iff] at hli; push Not at hli
        obtain ⟨a, ha_sum, v₁, hv₁0⟩ := hli
        let sgn : ℝ := if 0 < a v₁ then 1 else -1
        let k : s₀ → ℝ := fun v ↦ if hv : v ∈ t then sgn * a ⟨v, hv⟩ else 0
        have hk_supp (v : s₀) (hv : c v = 0) : k v = 0 := by simp [k, t, hv]
        have hk_pos : ∃ v : s₀, 0 < k v := ⟨v₁.1, by
          simp only [k, v₁.2, ↓reduceDIte, sgn]; split_ifs with h
          · linarith
          · have : a v₁ < 0 := lt_of_le_of_ne (not_lt.mp h) hv₁0; linarith⟩
        obtain ⟨s, _, hc₁_nn, hss⟩ := TauCeti.exists_pos_sub_smul_nonneg_support_ssubset
          hc_nn (Set.toFinite _) hk_supp hk_pos
        have hk_sum : ∑ v : s₀, k v • v.1 = 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ t) (fun v _ hv ↦ by simp [k, hv]),
            ← Finset.sum_coe_sort t fun v ↦ k v • v.1]
          calc ∑ x : t, k x.1 • x.1.1 = sgn • ∑ x : t, a x • x.1.1 := by
                rw [Finset.smul_sum]
                exact Finset.sum_congr rfl fun x _ ↦ by simp [k, x.2, smul_smul]
            _ = 0 := by rw [ha_sum, smul_zero]
        have hS₁ : S = ∑ v : s₀, (c - s • k) v • v.1 := by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul,
            Finset.sum_sub_distrib, ← Finset.smul_sum, hk_sum, smul_zero, sub_zero, ← hSsum]
        exact ih _ (hcard ▸ Set.ncard_lt_ncard hss (Set.toFinite _)) (c - s • k) rfl hc₁_nn hS₁
  have hc₀_eq : S = ∑ v : s₀, c₀ v.1 • v.1 := by
    rw [← hc₀_sum, Finsupp.sum, Finset.sum_subset (Finset.coe_subset.mp hc₀_supp)
      fun v _ hv ↦ by simp [Finsupp.notMem_support_iff.mp hv],
      ← Finset.sum_coe_sort s₀ (fun v ↦ c₀ v • v)]
  obtain ⟨c', hc'_nn, hc'_li, hS_eq⟩ := hstrong _ (fun v : s₀ ↦ c₀ v.1) rfl
    (fun v ↦ hc₀_nn v.1) hc₀_eq
  let t' : Finset s₀ := Finset.univ.filter fun x : s₀ ↦ c' x ≠ 0
  have hle_dim : t'.card ≤ 2 ^ n - 1 := by
    have h1 := (Fintype.card_coe t').symm.trans_le hc'_li.fintype_card_le_finrank
    rwa [Module.finrank_pi, card_termSet] at h1
  let e' : Fin t'.card ≃ t' := (Finset.equivFin t').symm
  refine ⟨t'.card, fun i ↦ c' (e' i).1 • (e' i).1.1, hle_dim, fun i ↦ ?_, ?_⟩
  · have hcpos : 0 < c' (e' i).1 :=
      lt_of_le_of_ne (hc'_nn _) (Finset.mem_filter.mp (e' i).2).2.symm
    exact (PointedCone.isExtremalRayGen_smul_iff hcpos).mpr (hs₀_ext _ (e' i).1.2)
  · rw [hS_eq, ← Finset.sum_subset (Finset.subset_univ t') (fun v _ hv ↦ by
        simp only [t', Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv; simp [hv]),
      ← Finset.sum_coe_sort t' (fun v ↦ c' v • v.1)]
    exact (Fintype.sum_equiv e' (fun i ↦ c' (e' i).1 • (e' i).1.1) (fun v ↦ c' v.1 • v.1.1)
      fun _ ↦ rfl).symm

/-- **Equation (5.6)**: Conic Carathéodory upper bound on the minimal realization graph size,
$m(n) \le (m_{\mathrm{ext}}(n) - n - 1)(2^n - 1) + n + 1$. -/
theorem minRealizationNum_le_caratheodory (n : ℕ) :
    minRealizationNum n ≤ (minExtRealizationNum n - n - 1) * (2 ^ n - 1) + n + 1 := by
  let N₀ := minExtRealizationNum n; have hN₀ : n < N₀ := minExtRealizationNum_gt n
  let b : ℕ := N₀ - n - 1; have hN₀_eq : N₀ = b + n + 1 := by omega
  refine minRealizationNum_le (by omega : n < b * (2 ^ n - 1) + n + 1) fun S hS ↦ ?_
  obtain ⟨k, f, hk_le, hf_ext, rfl⟩ := caratheodory_hecCone hS
  have hsum_real : ∀ m : ℕ, ∀ g : Fin m → SVec n,
      (∀ i, (hecCone n).IsExtremalRayGen (g i)) →
      IsRealizableIn (by omega : n < b * m + n + 1) (∑ i, g i) := fun m ↦ by
    induction m with
    | zero => intro g _; simpa using isRealizableIn_zero _
    | succ m ih =>
      intro g hg; rw [Fin.sum_univ_castSucc]
      exact isRealizableIn_mono (by omega) (by rw [hN₀_eq]; ring_nf; omega)
        (isRealizableIn_add_amalg (by omega : n < b * m + n + 1) hN₀
          (ih (fun i ↦ g i.castSucc) fun i ↦ hg i.castSucc)
          (isRealizableIn_minExtRealizationNum (hg (Fin.last m))))
  exact isRealizableIn_mono (by omega : n < b * k + n + 1)
    (by gcongr) (hsum_real k f hf_ext)

end Papers.arxiv_2102_07535
