module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Limitations on Realistic
   Hyperbolic Graph Drawing", arXiv:2108.07441, https://arxiv.org/abs/2108.07441. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.arxiv_2108_07441.Defs
public import TauCeti.Analysis.Complex.UpperHalfPlane.HalfPlane

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import PaperLib.Combinatorics.StructuralDecomposition.ConvexPolygonGeometry
import Papers.arxiv_2108_07441.CanonicalOrder
import Papers.arxiv_2108_07441.HyperbolicDisks
import Papers.arxiv_2108_07441.HyperbolicIncircle
import Papers.arxiv_2108_07441.HyperbolicTrig
import Papers.arxiv_2108_07441.ParabolicBridge
import Papers.arxiv_2108_07441.PlanarVVRes
import Papers.arxiv_2108_07441.VertexEdgeRes
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Orientation
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation

/-!
# Joint Non-Vacuity Witnesses

This module supplies unconditional, non-degenerate joint-hypothesis witnesses for all custom
geometric structures (`IsRightTriangleH`, `IsIncircle`, `IsHyperbolicPlanarDrawing`,
`BoldHyperbolicDrawing`, `HasCanonicalUpperChain`) and headline theorems formalized for David
Eppstein's *"Limitations on Realistic Hyperbolic Graph Drawing"* (`arXiv:2108.07441`):

* `Papers.arxiv_2108_07441.witness_right_triangle_and_incircle`: concrete non-collinear
  hyperbolic right triangle with leg lengths `1/4 ≤ 1/2 ≤ 1` and inscribed circle of positive
  inradius (Lemmas 1, 3, 4, 5, 6, 7).
* `Papers.arxiv_2108_07441.witness_maximal_planar_k4_vv`: concrete straight-line planar
  hyperbolic drawing of the maximal planar graph `K₄` with positive vertex-vertex resolution
  (Lemma 2, Theorem 1, Theorem 3, Observation 1).
* `Papers.arxiv_2108_07441.witness_nestedTrianglesGraph_drawing`: straight-line planar hyperbolic
  drawing of `nestedTrianglesGraph 2` with arbitrary vertex-vertex resolution `≥ d` (Theorem 2).
* `Papers.arxiv_2108_07441.witness_boundedBandwidthSPGraph_drawing`: straight-line planar
  hyperbolic drawing of `boundedBandwidthSPGraph 5` with arbitrary vertex-vertex resolution `≥ d`
  (Theorem 4).
* `Papers.arxiv_2108_07441.witness_gridGraph_drawing`: straight-line planar hyperbolic drawing
  of `gridGraph 3` with arbitrary vertex-vertex resolution `≥ d` (Theorem 5).
* `Papers.arxiv_2108_07441.witness_perpendicular_quadrants`: concrete perpendicular hyperbolic
  lines and points in opposite quadrants (Lemma 9).
* `Papers.arxiv_2108_07441.witness_complete_injective_vv`: injective drawing of `K_n` with
  arbitrary vertex-vertex resolution `≥ c` (Theorem 6).
* `Papers.arxiv_2108_07441.witness_boldHyperbolicDrawing_complete`: bold hyperbolic drawing of
  `K_n` with `edgeWidth ≤ 1` for every `n : ℕ` (Theorem 7).
-/

open Matrix.ProjectiveSpecialLinearGroup UpperHalfPlane TauCeti.UpperHalfPlane Real
open scoped MatrixGroups Pointwise Real

namespace Papers.arxiv_2108_07441

public section

/-! ### 1. Hyperbolic Right Triangle and Incircle (Lemmas 1, 3, 4, 5, 6, 7) -/

private lemma eq_of_cosh_eq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : Real.cosh x = Real.cosh y) : x = y := by
  have hexp : Real.exp x + (Real.exp x)⁻¹ = Real.exp y + (Real.exp y)⁻¹ := by
    rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg] at h
    linarith
  have hprod : (Real.exp x - Real.exp y) * (Real.exp x * Real.exp y - 1) = 0 := by
    have hx0 : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    have hy0 : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
    field_simp [hx0, hy0] at hexp
    nlinarith
  rcases mul_eq_zero.mp hprod with h1 | h2
  · exact Real.exp_injective (sub_eq_zero.mp h1)
  · have hxy : Real.exp (x + y) = Real.exp 0 := by
      rw [Real.exp_add, Real.exp_zero]; linarith
    have hsum : x + y = 0 := Real.exp_injective hxy
    linarith

/-- Helper point at signed perpendicular distance `s` off `geodesicLine 1 t₀`. -/
private noncomputable def perpOffOne (t₀ s : ℝ) : ℍ :=
  UpperHalfPlane.mk ⟨Real.exp t₀ * Real.tanh s, Real.exp t₀ / Real.cosh s⟩
    (div_pos (Real.exp_pos t₀) (Real.cosh_pos s))

private lemma norm_perpOffOne (t₀ s : ℝ) :
    ‖((perpOffOne t₀ s : ℍ) : ℂ)‖ = Real.exp t₀ := by
  have hsq : ‖((perpOffOne t₀ s : ℍ) : ℂ)‖ ^ 2 = (Real.exp t₀) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [perpOffOne, Real.tanh_eq_sinh_div_cosh]
    have hch : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
    have hid := Real.cosh_sq_sub_sinh_sq s
    field_simp [hch]
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos t₀).le).mp hsq

private lemma dist_perpOffOne_foot (t₀ s : ℝ) (hs : 0 ≤ s) :
    dist (perpOffOne t₀ s) (geodesicLine 1 t₀) = s := by
  have hfoot : geodesicLine 1 t₀ =
      UpperHalfPlane.mk ⟨0, ‖((perpOffOne t₀ s : ℍ) : ℂ)‖⟩
        (norm_pos_iff.mpr (ne_zero (perpOffOne t₀ s))) := by
    apply UpperHalfPlane.ext_re_im
    · simp [geodesicLine_one_apply]
    · simp [geodesicLine_one_apply, norm_perpOffOne]
  have hcosh : Real.cosh (dist (perpOffOne t₀ s) (geodesicLine 1 t₀)) = Real.cosh s := by
    rw [hfoot, cosh_dist_foot_one, norm_perpOffOne]
    simp only [perpOffOne, UpperHalfPlane.mk_im]
    field_simp [(Real.exp_pos t₀).ne', (Real.cosh_pos s).ne']
  exact eq_of_cosh_eq_of_nonneg dist_nonneg hs hcosh

private lemma infDist_perpOffOne_geodesicLine_one (t₀ s : ℝ) (hs : 0 ≤ s) :
    Metric.infDist (perpOffOne t₀ s) (Set.range (geodesicLine 1)) = s := by
  rw [infDist_range_geodesicLine_one]
  have hfoot : geodesicLine 1 t₀ =
      UpperHalfPlane.mk ⟨0, ‖((perpOffOne t₀ s : ℍ) : ℂ)‖⟩
        (norm_pos_iff.mpr (ne_zero (perpOffOne t₀ s))) := by
    apply UpperHalfPlane.ext_re_im
    · simp [geodesicLine_one_apply]
    · simp [geodesicLine_one_apply, norm_perpOffOne]
  rw [← hfoot, dist_perpOffOne_foot t₀ s hs]

/-- Concrete non-collinear hyperbolic right triangle with legs `1/4 ≤ 1/2 ≤ 1` and an inscribed
circle of positive radius `≤ log √3`. -/
theorem witness_right_triangle_and_incircle :
    ∃ A B C : ℍ,
      IsRightTriangleH A B C ∧
      dist C A ≤ dist C B ∧ dist C B ≤ 1 ∧
      ∃ I : ℍ, ∃ r : ℝ, IsIncircle A B C I r ∧ 0 < r := by
  let C : ℍ := UpperHalfPlane.I
  let B : ℍ := geodesicLine 1 (1 / 2)
  let A : ℍ := perpOffOne 0 (1 / 4)
  have hC_eq : C = geodesicLine 1 0 := by
    apply UpperHalfPlane.ext_re_im <;> simp [C, geodesicLine_one_apply]
  have hA_off : A ∉ Set.range (geodesicLine 1) := by
    rintro ⟨t, ht⟩
    have hre := congrArg UpperHalfPlane.re ht
    simp only [A, perpOffOne, geodesicLine_one_apply, UpperHalfPlane.mk_re, Real.exp_zero,
      one_mul] at hre
    have hpos : 0 < Real.tanh (1 / 4) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos _)
    linarith
  have hCB : dist C B = 1 / 2 := by
    rw [hC_eq, dist_geodesicLine]; norm_num
  have hCA : dist C A = 1 / 4 := by
    rw [_root_.dist_comm, hC_eq]; exact dist_perpOffOne_foot 0 (1 / 4) (by norm_num)
  have hC_ne_B : C ≠ B := fun h ↦ by rw [h, dist_self] at hCB; norm_num at hCB
  obtain ⟨t₀, hinf, _, hperp⟩ := exists_foot_geodesicLine 1 A
  have ht₀ : t₀ = 0 := by
    rw [infDist_perpOffOne_geodesicLine_one 0 (1 / 4) (by norm_num)] at hinf
    have hcosh : Real.cosh (dist A (geodesicLine 1 t₀)) =
        Real.cosh t₀ * Real.cosh (1 / 4) := by
      rw [UpperHalfPlane.cosh_dist']
      simp only [A, perpOffOne, geodesicLine_one_apply, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im,
        Real.exp_zero, one_mul, sub_zero]
      rw [Real.cosh_eq t₀, Real.exp_neg t₀]
      have hch : Real.cosh (1 / 4) ≠ 0 := (Real.cosh_pos _).ne'
      have he : Real.exp t₀ ≠ 0 := (Real.exp_pos t₀).ne'
      field_simp [hch, he]
      have hmul : (Real.tanh (1 / 4) ^ 2 * Real.cosh (1 / 4) ^ 2 + 1) =
          Real.cosh (1 / 4) ^ 2 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        have hid := Real.cosh_sq_sub_sinh_sq (1 / 4)
        field_simp [hch]; linarith
      nlinarith
    rw [← hinf] at hcosh
    have h1 : Real.cosh t₀ = 1 := by
      have hpos : 0 < Real.cosh (1 / 4) := Real.cosh_pos _
      nlinarith
    exact abs_eq_zero.mp (eq_of_cosh_eq_of_nonneg (abs_nonneg t₀) le_rfl
      (by rw [Real.cosh_abs, h1, Real.cosh_zero]))
  have hang : UpperHalfPlane.interiorAngle C A B = π / 2 := by
    rw [hC_eq, ← ht₀]
    exact hperp hA_off (1 / 2) (by rw [ht₀]; norm_num)
  have hnc : NonCollinearH A B C := by
    have hnc_BC : NonCollinearH C B A := by
      refine nonCollinearH_mk hC_ne_B ?_
      have hgb : geodesicBetween C B = 1 := by
        rw [hC_eq, geodesicBetween_geodesicLine_of_lt 1 (by norm_num : (0 : ℝ) < 1 / 2),
          Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one, mul_one]
      rwa [hgb]
    exact hnc_BC.swap_left.rotate.rotate
  have hrt : IsRightTriangleH A B C := isRightTriangleH_mk hnc hang
  obtain ⟨I, r, hinc, _⟩ := lemma_inradius hnc
  exact ⟨A, B, C, hrt, by linarith, by linarith, I, r, hinc, hinc.radius_pos⟩

/-! ### 2. Planar Graph Drawing Witnesses (Lemma 2, Theorems 1–5, Observation 1) -/

/-- Positive vertex-vertex resolution for an injective drawing on a finite nontrivial type. -/
private lemma vertexVertexResolution_pos_of_injective {V : Type*} [Finite V] [Nontrivial V]
    {p : V → ℍ} (hp : Function.Injective p) : 0 < vertexVertexResolution p := by
  classical
  let _ := Fintype.ofFinite V
  let S : Finset (V × V) := Finset.univ.filter fun q : V × V ↦ q.1 ≠ q.2
  have hS_ne : S.Nonempty := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  let m : ℝ := (S.image fun q ↦ dist (p q.1) (p q.2)).min' (hS_ne.image _)
  have hm_pos : 0 < m := by
    obtain ⟨q, hqS, hqm⟩ :=
      Finset.mem_image.mp (Finset.min'_mem (S.image fun q ↦ dist (p q.1) (p q.2)) (hS_ne.image _))
    dsimp only [m]
    rw [← hqm]
    exact dist_pos.mpr (hp.ne (Finset.mem_filter.mp hqS).2)
  have hm_le : m ≤ vertexVertexResolution p := by
    rw [le_vertexVertexResolution_iff]
    intro u v huv
    exact Finset.min'_le _ _ (Finset.mem_image.mpr
      ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩)
  exact lt_of_lt_of_le hm_pos hm_le

/-- Concrete maximal planar hyperbolic drawing of `K₄` with positive vertex-vertex resolution
(witnessing Lemma 2, Theorem 1, Theorem 3, and Observation 1). -/
theorem witness_maximal_planar_k4_vv :
    ∃ p : Fin 4 → ℍ,
      (SimpleGraph.completeGraph (Fin 4)).IsMaximalPlanarGraph ∧
      IsHyperbolicPlanarDrawing (SimpleGraph.completeGraph (Fin 4)) p ∧
      0 < vertexVertexResolution p := by
  obtain ⟨p, hmax, hD, _⟩ := counterexample_small_area_triangle_k4
  exact ⟨p, hmax, hD, vertexVertexResolution_pos_of_injective hD.injective⟩

/-- Transport `HasCanonicalUpperChain` across a graph isomorphism `e : G₁ ≃g G₂`. -/
private lemma hasCanonicalUpperChain_map.{u} {V₁ V₂ : Type u} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) {B : List V₁} (h : HasCanonicalUpperChain G₁ B) :
    HasCanonicalUpperChain G₂ (B.map e) := by
  suffices ∀ {V₁ : Type u} {G₁ : SimpleGraph V₁} {B : List V₁}, HasCanonicalUpperChain G₁ B →
      ∀ {V₂ : Type u} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂),
      HasCanonicalUpperChain G₂ (B.map e) from this h e
  intro V₁ G₁ B hcan
  induction hcan with
  | @base W H u v huv hcov =>
    intro V₂ G₂ e
    exact HasCanonicalUpperChain.base (e.injective.ne huv) fun y ↦ by
      rcases hcov (e.symm y) with h | h
      · exact Or.inl (by rw [← h, e.apply_symm_apply])
      · exact Or.inr (by rw [← h, e.apply_symm_apply])
  | @step W H B v_top B' l r hlr hr hB'_nd _ hnbr hB_eq ih =>
    intro V₂ G₂ e
    let e' : (H.induce ({v_top}ᶜ : Set W)) ≃g (G₂.induce ({e v_top}ᶜ : Set V₂)) :=
      { toFun := fun x ↦ ⟨e x.1, fun h ↦ x.2 (e.injective h)⟩
        invFun := fun y ↦ ⟨e.symm y.1, fun h ↦ by
          apply y.2
          change y.1 = e v_top
          rw [← e.apply_symm_apply y.1, h]⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
        map_rel_iff' := fun {a b} ↦ e.map_rel_iff' }
    have hIH := ih e'
    refine HasCanonicalUpperChain.step (e v_top) (B' := B'.map e') l r hlr
      (by simpa using hr) (hB'_nd.map e'.injective) hIH ?_ ?_
    · intro w hadj
      have hadj' : H.Adj v_top (e.symm w) := by
        rw [← e.map_rel_iff]; simpa using hadj
      obtain ⟨j, hlj, hjr, hj, hBj⟩ := hnbr (e.symm w) hadj'
      refine ⟨j, hlj, hjr, by simpa using hj, ?_⟩
      simp only [List.getElem_map]
      exact (congrArg e hBj).trans (e.apply_symm_apply w)
    · rw [hB_eq]
      simp only [List.map_append, List.map_take, List.map_drop, List.map_cons, List.map_nil,
        List.map_map]
      have hcomp : ((Subtype.val : ({e v_top}ᶜ : Set V₂) → V₂) ∘ e') = e ∘ Subtype.val := rfl
      rw [hcomp]

/-- Inductive step helper for `HasCanonicalUpperChain` on `Fin (k + 1)` peeling `Fin.last k`. -/
private lemma hasCanonicalUpperChain_step_fin {k : ℕ} {G : SimpleGraph (Fin (k + 1))}
    {B' : List (Fin k)} (l r : ℕ) (hlr : l < r) (hr : r < B'.length) (hB'_nd : B'.Nodup)
    (hstep : HasCanonicalUpperChain (G.comap Fin.castSucc) B')
    (hnbr : ∀ w : Fin k, G.Adj (Fin.last k) w.castSucc →
      ∃ j : Fin B'.length, l ≤ j.val ∧ j.val ≤ r ∧ B'[j.val]'j.isLt = w) :
    HasCanonicalUpperChain G
      ((B'.map Fin.castSucc).take (l + 1) ++ [Fin.last k] ++ (B'.map Fin.castSucc).drop r) := by
  let e : (G.comap Fin.castSucc) ≃g (G.induce ({Fin.last k}ᶜ : Set (Fin (k + 1)))) :=
    { toFun := fun x ↦ ⟨x.castSucc, Fin.castSucc_lt_last x |>.ne⟩
      invFun := fun y ↦ ⟨y.1.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp y.1.isLt)
        (fun h ↦ y.2 (Fin.ext h))⟩
      left_inv := fun x ↦ Fin.ext rfl
      right_inv := fun y ↦ Subtype.ext (Fin.ext rfl)
      map_rel_iff' := Iff.rfl }
  have hIH := hasCanonicalUpperChain_map e hstep
  refine HasCanonicalUpperChain.step (Fin.last k) (B' := B'.map e) l r hlr
    (by simpa using hr) (hB'_nd.map e.injective) hIH ?_ ?_
  · intro w hadj
    have hw_ne : w ≠ Fin.last k := hadj.ne'
    let w' : Fin k := ⟨w.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp w.isLt)
      (fun h ↦ hw_ne (Fin.ext h))⟩
    have hw_eq : w'.castSucc = w := Fin.ext rfl
    obtain ⟨j, hlj, hjr, hBj⟩ := hnbr w' (hw_eq.symm ▸ hadj)
    refine ⟨j.val, hlj, hjr, by simp, ?_⟩
    simp only [List.getElem_map]
    exact (congrArg Fin.castSucc hBj).trans hw_eq
  · have hcomp : ((Subtype.val : ({Fin.last k}ᶜ : Set (Fin (k + 1))) → Fin (k + 1)) ∘ e) =
        Fin.castSucc := rfl
    simp only [List.map_map, hcomp]

private lemma hasCanonicalUpperChain_base_fin2 (G : SimpleGraph (Fin 2)) :
    HasCanonicalUpperChain G [0, 1] :=
  HasCanonicalUpperChain.base (by decide) fun x ↦ by fin_cases x <;> simp

/-- Unconditional straight-line planar hyperbolic drawing of `nestedTrianglesGraph 2` with
arbitrary vertex-vertex resolution `≥ d` (witnessing Theorem 2). -/
theorem witness_nestedTrianglesGraph_drawing (d : ℝ) :
    ∃ p : Fin 2 × Fin 3 → ℍ,
      IsHyperbolicPlanarDrawing (nestedTrianglesGraph 2) p ∧
      d ≤ vertexVertexResolution p := by
  let f : Fin 6 → Fin 2 × Fin 3
    | ⟨0, _⟩ => (0, 0)
    | ⟨1, _⟩ => (0, 2)
    | ⟨2, _⟩ => (0, 1)
    | ⟨3, _⟩ => (1, 1)
    | ⟨4, _⟩ => (1, 2)
    | ⟨5, _⟩ => (1, 0)
  let g : Fin 2 × Fin 3 → Fin 6
    | (⟨0, _⟩, ⟨0, _⟩) => 0
    | (⟨0, _⟩, ⟨2, _⟩) => 1
    | (⟨0, _⟩, ⟨1, _⟩) => 2
    | (⟨1, _⟩, ⟨1, _⟩) => 3
    | (⟨1, _⟩, ⟨2, _⟩) => 4
    | (⟨1, _⟩, ⟨0, _⟩) => 5
  let eqv : Fin 6 ≃ Fin 2 × Fin 3 :=
    { toFun := f, invFun := g
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl }
  let H : SimpleGraph (Fin 6) := (nestedTrianglesGraph 2).comap eqv
  have h2 : HasCanonicalUpperChain
      ((((H.comap Fin.castSucc).comap Fin.castSucc).comap Fin.castSucc).comap Fin.castSucc)
      [0, 1] := hasCanonicalUpperChain_base_fin2 _
  have h3 := hasCanonicalUpperChain_step_fin 0 1 (by decide) (by decide) (by decide) h2
    (fun w _ ↦ by fin_cases w <;> decide)
  have h4 := hasCanonicalUpperChain_step_fin 0 1 (by decide) (by decide) (by decide) h3
    (fun w hw ↦ by
      fin_cases w <;> simp [H, eqv, f, nestedTrianglesGraph_adj] at hw
      all_goals decide)
  have h5 := hasCanonicalUpperChain_step_fin 1 3 (by decide) (by decide) (by decide) h4
    (fun w hw ↦ by
      fin_cases w <;> simp [H, eqv, f, nestedTrianglesGraph_adj] at hw
      all_goals decide)
  have h6 := hasCanonicalUpperChain_step_fin 0 3 (by decide) (by decide) (by decide) h5
    (fun w hw ↦ by
      fin_cases w <;> simp [H, eqv, f, nestedTrianglesGraph_adj] at hw
      all_goals decide)
  obtain ⟨p, hDp, hsep⟩ := exists_hyperbolic_drawing_of_hasCanonicalUpperChain h6 d
  let iso : nestedTrianglesGraph 2 ≃g H :=
    { toEquiv := eqv.symm
      map_rel_iff' := fun {a b} ↦ by simp [H] }
  refine ⟨p ∘ iso, hDp.comp_iso iso, ?_⟩
  rw [le_vertexVertexResolution_iff]
  intro u v huv
  exact hsep (iso u) (iso v) (iso.injective.ne huv)

/-- Unconditional straight-line planar hyperbolic drawing of `boundedBandwidthSPGraph 5` with
arbitrary vertex-vertex resolution `≥ d` (witnessing Theorem 4). -/
theorem witness_boundedBandwidthSPGraph_drawing (d : ℝ) :
    ∃ p : Fin 5 → ℍ,
      IsHyperbolicPlanarDrawing (boundedBandwidthSPGraph 5) p ∧
      d ≤ vertexVertexResolution p := by
  let H : SimpleGraph (Fin 5) := boundedBandwidthSPGraph 5
  have h2 : HasCanonicalUpperChain
      (((H.comap Fin.castSucc).comap Fin.castSucc).comap Fin.castSucc) [0, 1] :=
    hasCanonicalUpperChain_base_fin2 _
  have h3 := hasCanonicalUpperChain_step_fin 0 1 (by decide) (by decide) (by decide) h2
    (fun w _ ↦ by fin_cases w <;> decide)
  have h4 := hasCanonicalUpperChain_step_fin 0 2 (by decide) (by decide) (by decide) h3
    (fun w hw ↦ by
      fin_cases w <;>
        simp [H, boundedBandwidthSPGraph_of_lt_eight, completeTripartiteOneOne_adj] at hw
      all_goals decide)
  have h5 := hasCanonicalUpperChain_step_fin 0 2 (by decide) (by decide) (by decide) h4
    (fun w hw ↦ by
      fin_cases w <;>
        simp [H, boundedBandwidthSPGraph_of_lt_eight, completeTripartiteOneOne_adj] at hw
      all_goals decide)
  obtain ⟨p, hDp, hsep⟩ := exists_hyperbolic_drawing_of_hasCanonicalUpperChain h5 d
  exact ⟨p, hDp, le_vertexVertexResolution_iff.mpr hsep⟩

/-- Unconditional straight-line planar hyperbolic drawing of `gridGraph 3` with arbitrary
vertex-vertex resolution `≥ d` (witnessing Theorem 5). -/
theorem witness_gridGraph_drawing (d : ℝ) :
    ∃ p : Fin 3 × Fin 3 → ℍ,
      IsHyperbolicPlanarDrawing (gridGraph 3) p ∧
      d ≤ vertexVertexResolution p := by
  let f : Fin 9 → Fin 3 × Fin 3
    | ⟨0, _⟩ => (0, 0)
    | ⟨1, _⟩ => (2, 0)
    | ⟨2, _⟩ => (1, 0)
    | ⟨3, _⟩ => (0, 1)
    | ⟨4, _⟩ => (1, 1)
    | ⟨5, _⟩ => (2, 1)
    | ⟨6, _⟩ => (0, 2)
    | ⟨7, _⟩ => (1, 2)
    | ⟨8, _⟩ => (2, 2)
  let g : Fin 3 × Fin 3 → Fin 9
    | (⟨0, _⟩, ⟨0, _⟩) => 0
    | (⟨2, _⟩, ⟨0, _⟩) => 1
    | (⟨1, _⟩, ⟨0, _⟩) => 2
    | (⟨0, _⟩, ⟨1, _⟩) => 3
    | (⟨1, _⟩, ⟨1, _⟩) => 4
    | (⟨2, _⟩, ⟨1, _⟩) => 5
    | (⟨0, _⟩, ⟨2, _⟩) => 6
    | (⟨1, _⟩, ⟨2, _⟩) => 7
    | (⟨2, _⟩, ⟨2, _⟩) => 8
  let eqv : Fin 9 ≃ Fin 3 × Fin 3 :=
    { toFun := f, invFun := g
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl }
  let H : SimpleGraph (Fin 9) := (gridGraph 3).comap eqv
  have h2 := hasCanonicalUpperChain_base_fin2
    (((((((H.comap Fin.castSucc).comap Fin.castSucc).comap Fin.castSucc).comap
      Fin.castSucc).comap Fin.castSucc).comap Fin.castSucc).comap Fin.castSucc)
  have h3 := hasCanonicalUpperChain_step_fin 0 1 (by decide) (by decide) (by decide) h2
    (fun w _ ↦ by fin_cases w <;> decide)
  have h4 := hasCanonicalUpperChain_step_fin 0 1 (by decide) (by decide) (by decide) h3
    (fun w hw ↦ by
      fin_cases w <;> simp [H, eqv, f, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj] at hw
      decide)
  have h5 := hasCanonicalUpperChain_step_fin 1 3 (by decide) (by decide) (by decide) h4
    (fun w hw ↦ by
      fin_cases w <;> simp [H, eqv, f, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj] at hw
      all_goals decide)
  have h6 := hasCanonicalUpperChain_step_fin 2 3 (by decide) (by decide) (by decide) h5
    (fun w hw ↦ by
      fin_cases w <;> simp [H, eqv, f, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj] at hw
      all_goals decide)
  have h7 := hasCanonicalUpperChain_step_fin 1 2 (by decide) (by decide) (by decide) h6
    (fun w hw ↦ by
      fin_cases w <;> simp [H, eqv, f, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj] at hw
      decide)
  have h8 := hasCanonicalUpperChain_step_fin 2 4 (by decide) (by decide) (by decide) h7
    (fun w hw ↦ by
      fin_cases w <;> simp [H, eqv, f, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj] at hw
      all_goals decide)
  have h9 := hasCanonicalUpperChain_step_fin 3 4 (by decide) (by decide) (by decide) h8
    (fun w hw ↦ by
      fin_cases w <;> simp [H, eqv, f, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj] at hw
      all_goals decide)
  obtain ⟨p, hDp, hsep⟩ := exists_hyperbolic_drawing_of_hasCanonicalUpperChain h9 d
  let iso : gridGraph 3 ≃g H :=
    { toEquiv := eqv.symm
      map_rel_iff' := fun {a b} ↦ by simp [H] }
  refine ⟨p ∘ iso, hDp.comp_iso iso, ?_⟩
  rw [le_vertexVertexResolution_iff]
  intro u v huv
  exact hsep (iso u) (iso v) (iso.injective.ne huv)

/-! ### 3. Perpendicular Quadrants and Complete-Graph Witnesses (Lemma 9, Theorems 6–7) -/

/-- Concrete perpendicular hyperbolic geodesics crossing at `I` with points `z` and `w` in
opposite quadrants (witnessing Lemma 9). -/
theorem witness_perpendicular_quadrants :
    ∃ (g₁ g₂ : PSL(2, ℝ)) (t₁ t₂ : ℝ) (x z w : ℍ),
      geodesicLine g₁ t₁ = x ∧ geodesicLine g₂ t₂ = x ∧
      geodesicAngle (g₁ * ↑(Matrix.SpecialLinearGroup.dilation t₁))
        (g₂ * ↑(Matrix.SpecialLinearGroup.dilation t₂)) = π / 2 ∧
      (z ∈ closure (leftHalfPlane g₁) ∧ z ∈ closure (leftHalfPlane g₂) ∧
       w ∈ closure (rightHalfPlane g₁) ∧ w ∈ closure (rightHalfPlane g₂)) := by
  let g₁ : PSL(2, ℝ) := 1
  let g₂ : PSL(2, ℝ) := ↑(Matrix.SpecialLinearGroup.rotation (π / 4))
  let z : ℍ := UpperHalfPlane.mk ⟨-(1 / 2), 1 / 2⟩ (by norm_num)
  let w : ℍ := UpperHalfPlane.mk ⟨1, 2⟩ (by norm_num)
  refine ⟨g₁, g₂, 0, 0, UpperHalfPlane.I, z, w, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply UpperHalfPlane.ext_re_im <;> simp [g₁, geodesicLine_one_apply]
  · have hI : geodesicLine 1 0 = UpperHalfPlane.I := by
      apply UpperHalfPlane.ext_re_im <;> simp [geodesicLine_one_apply]
    rw [← mul_one g₂, ← smul_geodesicLine, hI]
    exact TauCeti.UpperHalfPlane.rotation_smul_I (π / 4)
  · simp only [g₁, g₂, Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one, mul_one]
    rw [geodesicAngle_one_rotation (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos])]
    rw [abs_of_pos (by positivity)]; ring
  · rw [mem_closure_leftHalfPlane_iff, inv_one, one_smul]; simp [z]
  · rw [mem_closure_leftHalfPlane_iff_sideForm_nonpos]
    dsimp only [g₂]
    rw [sideForm_mk]
    simp only [Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.normSq_apply, z]
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  · rw [mem_closure_rightHalfPlane_iff, inv_one, one_smul]
    simp only [w, UpperHalfPlane.mk_re]; norm_num
  · obtain ⟨κ, hκ, hre⟩ := exists_pos_re_inv_smul_eq g₂ w
    rw [mem_closure_rightHalfPlane_iff, hre]
    refine mul_nonneg hκ.le ?_
    dsimp only [g₂]
    rw [sideForm_mk]
    simp only [Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.normSq_apply, w]
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Concrete injective drawing of `K_n` with arbitrary vertex-vertex resolution `≥ c`
(witnessing Theorem 6). -/
theorem witness_complete_injective_vv (n : ℕ) (hn : 3 ≤ n) (c : ℝ) :
    ∃ p : Fin n → ℍ, Function.Injective p ∧ c ≤ vertexVertexResolution p := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let s : ℝ := max c 1
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
  let p : Fin n → ℍ := fun k ↦ geodesicLine 1 ((k.val : ℝ) * s)
  have hsep : ∀ u v : Fin n, u ≠ v → c ≤ dist (p u) (p v) := fun u v huv ↦ by
    dsimp only [p]
    rw [dist_geodesicLine, ← sub_mul, abs_mul, abs_of_pos hs_pos]
    have hdiff : (1 : ℝ) ≤ |(u.val : ℝ) - (v.val : ℝ)| := by
      have hne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (u.val : ℝ) + 1 ≤ (v.val : ℝ) := by
          exact_mod_cast (by omega : u.val + 1 ≤ v.val)
        rw [abs_of_neg (by linarith)]; linarith
      · have : (v.val : ℝ) + 1 ≤ (u.val : ℝ) := by
          exact_mod_cast (by omega : v.val + 1 ≤ u.val)
        rw [abs_of_pos (by linarith)]; linarith
    calc c ≤ s := le_max_left c 1
      _ = 1 * s := (one_mul s).symm
      _ ≤ |(u.val : ℝ) - (v.val : ℝ)| * s := mul_le_mul_of_nonneg_right hdiff hs_pos.le
  refine ⟨p, fun u v huv ↦ ?_, le_vertexVertexResolution_iff.mpr hsep⟩
  by_contra hne
  have h1 := geodesicLine_injective (1 : PSL(2, ℝ)) huv
  have h2 : (u.val : ℝ) = (v.val : ℝ) := mul_right_cancel₀ hs_pos.ne' h1
  exact hne (Fin.ext (Nat.cast_injective h2))

/-- Unconditional **bold hyperbolic drawing** of `K_n` with `edgeWidth ≤ 1` for every `n : ℕ`
(witnessing Theorem 7 for all `n`, including `n ≥ N₀`). -/
theorem witness_boldHyperbolicDrawing_complete (n : ℕ) :
    ∃ D : BoldHyperbolicDrawing (SimpleGraph.completeGraph (Fin n)), D.edgeWidth ≤ 1 := by
  classical
  -- Place vertices along the horocycle `y = 1` at `(k, 1)`.
  let p : Fin n → ℍ := fun k ↦ UpperHalfPlane.mk ⟨(k.val : ℝ), 1⟩ zero_lt_one
  have hp_inj : Function.Injective p := fun i j hij ↦ by
    have hre := congrArg UpperHalfPlane.re hij
    simp only [p, UpperHalfPlane.mk_re] at hre
    exact Fin.ext (Nat.cast_injective hre)
  -- Every point on any geodesic segment `p a -- p b` has imaginary part `≥ 1`.
  have hseg_im : ∀ (a b : Fin n) (y : ℍ), y ∈ geodesicSegment (p a) (p b) → 1 ≤ y.im := by
    intro a b y hy
    have hmem : parabolaMap y ∈ segment ℝ (parabolaMap (p a)) (parabolaMap (p b)) := by
      rw [← parabolaMap_image_geodesicSegment]; exact ⟨y, hy, rfl⟩
    rcases hmem with ⟨r, s, hr, hs, hrs, heq⟩
    have hre : y.re = r * (a.val : ℝ) + s * (b.val : ℝ) := by
      have := congrArg Complex.re heq
      simpa [p, parabolaMap_re, Complex.add_re, Complex.smul_re] using this.symm
    have him : y.re ^ 2 + y.im ^ 2 =
        r * ((a.val : ℝ) ^ 2 + 1) + s * ((b.val : ℝ) ^ 2 + 1) := by
      have := congrArg Complex.im heq
      simpa [p, parabolaMap_im, Complex.normSq_apply, Complex.add_im, Complex.smul_im, sq] using
        this.symm
    have hsq : 1 ≤ y.im ^ 2 := by
      have hr' : r = 1 - s := by linarith
      have hdiff : r * ((a.val : ℝ) ^ 2 + 1) + s * ((b.val : ℝ) ^ 2 + 1) -
          (r * (a.val : ℝ) + s * (b.val : ℝ)) ^ 2 =
          1 + r * s * ((a.val : ℝ) - (b.val : ℝ)) ^ 2 := by rw [hr']; ring
      have hnn : 0 ≤ r * s * ((a.val : ℝ) - (b.val : ℝ)) ^ 2 := by positivity
      rw [hre] at him
      linarith
    nlinarith [y.im_pos]
  -- Distinct chords of the parabola `y = x² + 1` meet in at most one point.
  have hparab_cross : ∀ (i j k : Fin n), i ≠ j → j ≠ k → i ≠ k →
      SimpleGraph.cross2D (parabolaMap (p j) - parabolaMap (p i))
        (parabolaMap (p k) - parabolaMap (p i)) ≠ 0 := by
    intro i j k hij hjk hik
    have hval : SimpleGraph.cross2D (parabolaMap (p j) - parabolaMap (p i))
        (parabolaMap (p k) - parabolaMap (p i)) =
        ((j.val : ℝ) - (i.val : ℝ)) * ((k.val : ℝ) - (i.val : ℝ)) *
          ((k.val : ℝ) - (j.val : ℝ)) := by
      simp only [SimpleGraph.cross2D_def, p, parabolaMap_re, parabolaMap_im, Complex.sub_re,
        Complex.sub_im, Complex.normSq_apply, UpperHalfPlane.mk_re]
      ring
    rw [hval]
    have h1 : (j.val : ℝ) - (i.val : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hij.symm))
    have h2 : (k.val : ℝ) - (i.val : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hik.symm))
    have h3 : (k.val : ℝ) - (j.val : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hjk.symm))
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hinter_sub : ∀ (a b c d : Fin n), a ≠ b → c ≠ d → s(a, b) ≠ s(c, d) →
      (openGeodesicSegment (p a) (p b) ∩ geodesicSegment (p c) (p d)).Subsingleton := by
    intro a b c d hab hcd hne z₁ hz₁ z₂ hz₂
    by_contra hz12
    have hline : ∀ {u v z : ℍ}, z ∈ geodesicSegment u v →
        SimpleGraph.cross2D (parabolaMap v - parabolaMap u)
          (parabolaMap z - parabolaMap u) = 0 := by
      intro u v z hz
      have hm : parabolaMap z ∈ segment ℝ (parabolaMap u) (parabolaMap v) := by
        rw [← parabolaMap_image_geodesicSegment]; exact ⟨z, hz, rfl⟩
      rcases hm with ⟨r, s, _, _, hrs, heq⟩
      have hdiff : parabolaMap z - parabolaMap u = s • (parabolaMap v - parabolaMap u) := by
        have hr' : r = 1 - s := by linarith
        rw [← heq, hr']; module
      rw [hdiff, SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero]
    -- `parabolaMap z₁` and `parabolaMap z₂` are two distinct points on both lines, so both
    -- direction vectors are parallel to `parabolaMap z₂ - parabolaMap z₁`!
    have hmem_ab : ∀ z ∈ openGeodesicSegment (p a) (p b),
        ∃ t : ℝ, parabolaMap z - parabolaMap (p a) =
          t • (parabolaMap (p b) - parabolaMap (p a)) := fun z hz ↦ by
      have hm : parabolaMap z ∈ segment ℝ (parabolaMap (p a)) (parabolaMap (p b)) := by
        rw [← parabolaMap_image_geodesicSegment]
        exact ⟨z, (mem_openGeodesicSegment_iff.mp hz).1, rfl⟩
      rcases hm with ⟨r, s, _, _, hrs, heq⟩
      refine ⟨s, ?_⟩
      have hr' : r = 1 - s := by linarith
      rw [← heq, hr']; module
    obtain ⟨t₁, ht₁⟩ := hmem_ab z₁ hz₁.1
    obtain ⟨t₂, ht₂⟩ := hmem_ab z₂ hz₂.1
    have ht12 : t₂ - t₁ ≠ 0 := fun h ↦ hz12 (parabolaMap_injective (by
      have hsub : parabolaMap z₂ - parabolaMap z₁ =
          (t₂ - t₁) • (parabolaMap (p b) - parabolaMap (p a)) := by
        calc parabolaMap z₂ - parabolaMap z₁
            = (parabolaMap z₂ - parabolaMap (p a)) - (parabolaMap z₁ - parabolaMap (p a)) := by
                abel
          _ = t₂ • (parabolaMap (p b) - parabolaMap (p a)) -
              t₁ • (parabolaMap (p b) - parabolaMap (p a)) := by rw [ht₁, ht₂]
          _ = (t₂ - t₁) • (parabolaMap (p b) - parabolaMap (p a)) := by module
      rw [h, zero_smul] at hsub
      exact (sub_eq_zero.mp hsub).symm))
    have hc1 := hline hz₁.2
    have hc2 := hline hz₂.2
    have hpar : SimpleGraph.cross2D (parabolaMap (p d) - parabolaMap (p c))
        (parabolaMap (p b) - parabolaMap (p a)) = 0 := by
      have hsub : SimpleGraph.cross2D (parabolaMap (p d) - parabolaMap (p c))
          (parabolaMap z₂ - parabolaMap z₁) = 0 := by
        rw [show parabolaMap z₂ - parabolaMap z₁ =
            (parabolaMap z₂ - parabolaMap (p c)) - (parabolaMap z₁ - parabolaMap (p c)) by abel,
          SimpleGraph.cross2D_sub_right, hc2, hc1, sub_zero]
      have hz_diff : parabolaMap z₂ - parabolaMap z₁ =
          (t₂ - t₁) • (parabolaMap (p b) - parabolaMap (p a)) := by
        calc parabolaMap z₂ - parabolaMap z₁
            = (parabolaMap z₂ - parabolaMap (p a)) - (parabolaMap z₁ - parabolaMap (p a)) := by
                abel
          _ = _ := by rw [ht₁, ht₂]; module
      rw [hz_diff, SimpleGraph.cross2D_smul_right] at hsub
      exact (mul_eq_zero.mp hsub).resolve_left ht12
    -- From `hpar` and `hc1`, `parabolaMap (p a)` lies on line `p c -- p d`, so `a, c, d` or
    -- `b, c, d` are 3 distinct collinear points!
    have hca_line : SimpleGraph.cross2D (parabolaMap (p d) - parabolaMap (p c))
        (parabolaMap (p a) - parabolaMap (p c)) = 0 := by
      have h1 : parabolaMap (p a) - parabolaMap (p c) =
          (parabolaMap z₁ - parabolaMap (p c)) - t₁ • (parabolaMap (p b) - parabolaMap (p a)) := by
        rw [← ht₁]; abel
      rw [h1, SimpleGraph.cross2D_sub_right, hc1, SimpleGraph.cross2D_smul_right, hpar, mul_zero,
        sub_zero]
    have hcb_line : SimpleGraph.cross2D (parabolaMap (p d) - parabolaMap (p c))
        (parabolaMap (p b) - parabolaMap (p c)) = 0 := by
      have h1 : parabolaMap (p b) - parabolaMap (p c) =
          (parabolaMap (p a) - parabolaMap (p c)) + (parabolaMap (p b) - parabolaMap (p a)) := by
        abel
      rw [h1, SimpleGraph.cross2D_add_right, hca_line, hpar, add_zero]
    by_cases ha : a ≠ c ∧ a ≠ d
    · exact hparab_cross c d a hcd ha.2.symm ha.1.symm hca_line
    · by_cases hb : b ≠ c ∧ b ≠ d
      · exact hparab_cross c d b hcd hb.2.symm hb.1.symm hcb_line
      · push Not at ha hb
        by_cases hac : a = c
        · subst hac
          have hbd : b = d := hb (by intro h; exact hab h.symm)
          subst hbd; exact hne rfl
        · have had : a = d := ha hac
          subst had
          have hbc : b = c := by
            by_contra hbc'
            exact hab (hb hbc').symm
          subst hbc; exact hne Sym2.eq_swap
  -- Choose for each ordered pair `a < b` an interior point `mid a b` avoiding all vertices and
  -- all other closed edges.
  have hex_mid : ∀ (a b : Fin n), a < b →
      ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < dist (p a) (p b) ∧
        let m := geodesicLine (geodesicBetween (p a) (p b)) t₀
        (∀ x : Fin n, m ≠ p x) ∧
        (∀ c d : Fin n, c ≠ d → s(c, d) ≠ s(a, b) → m ∉ geodesicSegment (p c) (p d)) := by
    intro a b hab
    let g := geodesicBetween (p a) (p b)
    have hdist_pos : 0 < dist (p a) (p b) := dist_pos.mpr (hp_inj.ne hab.ne)
    let badPts : Set ℍ :=
      (Set.range p) ∪
        ⋃ (cd : {q : Fin n × Fin n // q.1 ≠ q.2 ∧ s(q.1, q.2) ≠ s(a, b)}),
          (openGeodesicSegment (p a) (p b) ∩ geodesicSegment (p cd.1.1) (p cd.1.2))
    have hbad_fin : badPts.Finite :=
      (Set.finite_range p).union (Set.finite_iUnion fun cd ↦
        (hinter_sub a b cd.1.1 cd.1.2 hab.ne cd.2.1 cd.2.2.symm).finite)
    let badT : Set ℝ := (geodesicLine g) ⁻¹' badPts
    have hbadT_fin : badT.Finite := hbad_fin.preimage (geodesicLine_injective g).injOn
    have hIoo_inf : (Set.Ioo (0 : ℝ) (dist (p a) (p b))).Infinite := Set.Ioo_infinite hdist_pos
    obtain ⟨t₀, ht₀_mem, ht₀_nmem⟩ := (hIoo_inf.sdiff hbadT_fin).nonempty
    refine ⟨t₀, ht₀_mem.1, ht₀_mem.2, ?_, ?_⟩
    · intro x hx
      exact ht₀_nmem (Or.inl ⟨x, hx.symm⟩)
    · intro c d hcd hne hmem
      have hopen : geodesicLine g t₀ ∈ openGeodesicSegment (p a) (p b) := by
        rw [mem_openGeodesicSegment_iff]
        refine ⟨(mem_geodesicSegment_iff _ _ _).mpr ⟨t₀, ⟨ht₀_mem.1.le, ht₀_mem.2.le⟩, rfl⟩,
          ?_, ?_⟩
        · intro h
          have := geodesicLine_injective g (h.trans (geodesicLine_geodesicBetween_zero _ _).symm)
          linarith [ht₀_mem.1]
        · intro h
          have := geodesicLine_injective g (h.trans (geodesicLine_geodesicBetween_dist _ _).symm)
          linarith [ht₀_mem.2]
      exact ht₀_nmem (Or.inr (Set.mem_iUnion.mpr ⟨⟨(c, d), hcd, hne⟩, hopen, hmem⟩))
  -- Collect a uniform positive clearance `δ ≤ 1` for all pairs of vertices and all chosen `mid`s.
  choose t_mid ht_pos ht_lt hmid_nv hmid_ne using hex_mid
  let mid : ∀ (a b : Fin n), a < b → ℍ :=
    fun a b hab ↦ geodesicLine (geodesicBetween (p a) (p b)) (t_mid a b hab)
  have hcomp_seg : ∀ (c d : Fin n), IsCompact (geodesicSegment (p c) (p d)) := fun c d ↦ by
    have h1 : IsCompact (parabolaMap '' geodesicSegment (p c) (p d)) := by
      rw [parabolaMap_image_geodesicSegment, ← convexHull_pair]
      exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
    exact isOpenEmbedding_parabolaMap.isInducing.isCompact_iff.mpr h1
  let d_vv : Finset ℝ :=
    (Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 ≠ q.2).image fun q ↦ dist (p q.1) (p q.2)
  let d_mv : Finset ℝ :=
    (Finset.univ.filter fun q : (Fin n × Fin n) × Fin n ↦ q.1.1 < q.1.2).image fun q ↦
      if h : q.1.1 < q.1.2 then dist (mid q.1.1 q.1.2 h) (p q.2) else 1
  let d_me : Finset ℝ :=
    (Finset.univ.filter fun q : (Fin n × Fin n) × (Fin n × Fin n) ↦
      q.1.1 < q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ s(q.2.1, q.2.2) ≠ s(q.1.1, q.1.2)).image fun q ↦
      if h : q.1.1 < q.1.2 then
        Metric.infDist (mid q.1.1 q.1.2 h) (geodesicSegment (p q.2.1) (p q.2.2))
      else 1
  let allD : Finset ℝ := insert 1 (d_vv ∪ (d_mv ∪ d_me))
  have hallD_ne : allD.Nonempty := Finset.insert_nonempty _ _
  let δ : ℝ := allD.min' hallD_ne
  have hδ_pos : 0 < δ := by
    have hmem := Finset.min'_mem allD hallD_ne
    simp only [allD, Finset.mem_insert, Finset.mem_union] at hmem
    rcases hmem with h1 | h2 | h3 | h4
    · dsimp only [δ]; linarith
    · rcases Finset.mem_image.mp h2 with ⟨q, hq, hEq⟩
      dsimp only [δ]; rw [← hEq]; exact dist_pos.mpr (hp_inj.ne (Finset.mem_filter.mp hq).2)
    · rcases Finset.mem_image.mp h3 with ⟨q, hq, hEq⟩
      have hlt : q.1.1 < q.1.2 := (Finset.mem_filter.mp hq).2
      dsimp only [δ]; rw [← hEq]; simp only [hlt, ↓reduceDIte]
      exact dist_pos.mpr (hmid_nv q.1.1 q.1.2 hlt q.2)
    · rcases Finset.mem_image.mp h4 with ⟨q, hq, hEq⟩
      obtain ⟨hlt, hcd, hne⟩ := (Finset.mem_filter.mp hq).2
      dsimp only [δ]; rw [← hEq]; simp only [hlt, ↓reduceDIte]
      have hne_seg : (geodesicSegment (p q.2.1) (p q.2.2)).Nonempty :=
        ⟨p q.2.1, left_mem_geodesicSegment _ _⟩
      obtain ⟨y, hy, hdy⟩ := (hcomp_seg q.2.1 q.2.2).exists_infDist_eq_dist hne_seg
        (mid q.1.1 q.1.2 hlt)
      rw [hdy]
      refine dist_pos.mpr fun heq ↦ hmid_ne q.1.1 q.1.2 hlt q.2.1 q.2.2 hcd hne ?_
      change mid q.1.1 q.1.2 hlt ∈ geodesicSegment (p q.2.1) (p q.2.2)
      rw [heq]; exact hy
  have hδ_le1 : δ ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hδ_vv : ∀ u v : Fin n, u ≠ v → δ ≤ dist (p u) (p v) := fun u v huv ↦
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩)))
  have hδ_mv : ∀ (a b : Fin n) (hab : a < b) (x : Fin n),
      δ ≤ dist (mid a b hab) (p x) := fun a b hab x ↦ by
    have hmem : dist (mid a b hab) (p x) ∈ d_mv :=
      Finset.mem_image.mpr ⟨((a, b), x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, by
        simp [hab]⟩
    exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_union_left _ hmem)))
  have hδ_me : ∀ (a b : Fin n) (hab : a < b) (c d : Fin n), c ≠ d → s(c, d) ≠ s(a, b) →
      δ ≤ Metric.infDist (mid a b hab) (geodesicSegment (p c) (p d)) := fun a b hab c d hcd hne ↦ by
    have hmem : Metric.infDist (mid a b hab) (geodesicSegment (p c) (p d)) ∈ d_me :=
      Finset.mem_image.mpr ⟨((a, b), (c, d)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hcd, hne⟩, by simp [hab]⟩
    exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_union_right _ hmem)))
  let r : ℝ := δ / 4
  let w : ℝ := δ / 8
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hw_pos : 0 < w := by dsimp only [w]; linarith
  have hw_lt_r : w < r := by dsimp only [r, w]; linarith
  -- Construct `BoldHyperbolicDrawing` with `vertexRadius = r`, `edgeWidth = w ≤ 1`.
  refine ⟨⟨p, hp_inj, r, w, hw_pos, hw_lt_r, ?_, ?_⟩, by dsimp only [w]; linarith⟩
  · -- `vertex_visible`: bottom point `(v, exp (-r))` of `vertexDisk (p v) r`.
    intro v
    let z_v : ℍ := UpperHalfPlane.mk ⟨(v.val : ℝ), Real.exp (-r)⟩ (Real.exp_pos _)
    have hdist_zv : dist z_v (p v) = r := by
      have hcosh : Real.cosh (dist z_v (p v)) = Real.cosh r := by
        rw [UpperHalfPlane.cosh_dist']
        simp only [z_v, p, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, sub_self, sq, zero_mul,
          zero_add, Real.cosh_eq, Real.exp_neg]
        field_simp [(Real.exp_pos r).ne']; ring
      exact eq_of_cosh_eq_of_nonneg dist_nonneg hr_pos.le hcosh
    refine ⟨z_v, ?_, ?_, ?_⟩
    · -- `z_v ∈ frontier (vertexDisk (p v) r)`
      have hvd_eq : vertexDisk (p v) r = Metric.closedBall (p v) r :=
        Set.ext fun _ ↦ mem_vertexDisk_iff
      rw [hvd_eq, frontier, Set.mem_sdiff, Metric.isClosed_closedBall.closure_eq]
      refine ⟨by rw [Metric.mem_closedBall, hdist_zv], fun hint ↦ ?_⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z_v hint
      let z_out : ℍ := UpperHalfPlane.mk ⟨(v.val : ℝ), Real.exp (-(r + ε / 2))⟩ (Real.exp_pos _)
      have hdz : dist z_out z_v = ε / 2 := by
        have hcosh : Real.cosh (dist z_out z_v) = Real.cosh (ε / 2) := by
          rw [UpperHalfPlane.cosh_dist']
          simp only [z_out, z_v, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, sub_self, sq, zero_mul,
            zero_add, Real.cosh_eq]
          have h1 : Real.exp (-(r + ε / 2)) = Real.exp (-r) * Real.exp (-(ε / 2)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h1, Real.exp_neg (ε / 2)]
          field_simp [(Real.exp_pos (-r)).ne', (Real.exp_pos (ε / 2)).ne']; ring
        exact eq_of_cosh_eq_of_nonneg dist_nonneg (by positivity) hcosh
      have hdv : dist z_out (p v) = r + ε / 2 := by
        have hcosh : Real.cosh (dist z_out (p v)) = Real.cosh (r + ε / 2) := by
          rw [UpperHalfPlane.cosh_dist']
          simp only [z_out, p, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, sub_self, sq, zero_mul,
            zero_add, Real.cosh_eq, Real.exp_neg]
          field_simp [(Real.exp_pos (r + ε / 2)).ne']; ring
        exact eq_of_cosh_eq_of_nonneg dist_nonneg (by positivity) hcosh
      have hmem : z_out ∈ Metric.closedBall (p v) r :=
        interior_subset (hball (by rw [Metric.mem_ball, hdz]; linarith))
      rw [Metric.mem_closedBall, hdv] at hmem; linarith
    · -- Outside all other `vertexDisk (p u) r` (`u ≠ v`).
      intro u huv hmem
      rw [mem_vertexDisk_iff] at hmem
      have h1 := hδ_vv u v huv
      have h2 := dist_triangle (p u) z_v (p v)
      rw [_root_.dist_comm (p u) z_v, hdist_zv] at h2
      dsimp only [r] at hmem h2; linarith
    · -- Outside every `edgeStrip (p a) (p b) w` because `y.im ≥ 1` on every segment.
      intro a b hab hmem
      rw [mem_edgeStrip_iff] at hmem
      have hge_r : r ≤ Metric.infDist z_v (geodesicSegment (p a) (p b)) := by
        rw [Metric.le_infDist ⟨p a, left_mem_geodesicSegment _ _⟩]
        intro y hy
        have him : 1 ≤ y.im := hseg_im a b y hy
        have h1 := UpperHalfPlane.im_div_exp_dist_le y z_v
        rw [div_le_iff₀ (Real.exp_pos _), _root_.dist_comm] at h1
        have h2 : Real.exp (-r) * Real.exp r ≤ Real.exp (-r) * Real.exp (dist z_v y) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          exact him.trans h1
        exact Real.exp_le_exp.mp (le_of_mul_le_mul_left h2 (Real.exp_pos _))
      dsimp only [r, w] at hmem hge_r; linarith
  · -- `edge_visible`: point at perpendicular distance `w / 2` from `mid a b`.
    intro u v huv
    have hordered : ∀ (a b : Fin n) (hab : a < b),
        ∃ z ∈ frontier (edgeStrip (p a) (p b) w),
          (∀ x : Fin n, z ∉ vertexDisk (p x) r) ∧
          (∀ c d : Fin n, c ≠ d → s(c, d) ≠ s(a, b) → z ∉ edgeStrip (p c) (p d) w) := by
      intro a b hab
      let g := geodesicBetween (p a) (p b)
      let t₀ := t_mid a b hab
      have hm_seg : mid a b hab ∈ geodesicSegment (p a) (p b) :=
        (mem_geodesicSegment_iff _ _ _).mpr ⟨t₀, ⟨(ht_pos a b hab).le, (ht_lt a b hab).le⟩, rfl⟩
      let pt : ℝ → ℍ := fun s ↦ g • perpOffOne t₀ s
      have hpt_inf : ∀ s : ℝ, 0 ≤ s →
          Metric.infDist (pt s) (geodesicSegment (p a) (p b)) = s := by
        intro s hs
        have hdist_m : dist (pt s) (mid a b hab) = s := by
          have hm_eq : mid a b hab = g • geodesicLine 1 t₀ := by
            dsimp only [mid, g, t₀]; rw [smul_geodesicLine, mul_one]
          rw [hm_eq]; dsimp only [pt]
          rw [(isometry_smul ℍ g).dist_eq]; exact dist_perpOffOne_foot t₀ s hs
        apply le_antisymm
        · exact (Metric.infDist_le_dist_of_mem hm_seg).trans hdist_m.le
        · have hsub : geodesicSegment (p a) (p b) ⊆ Set.range (geodesicLine g) :=
            geodesicSegment_subset_range_geodesicLine (p a) (p b)
          have h1 : Metric.infDist (pt s) (Set.range (geodesicLine g)) ≤
              Metric.infDist (pt s) (geodesicSegment (p a) (p b)) :=
            Metric.infDist_le_infDist_of_subset hsub ⟨mid a b hab, hm_seg⟩
          have h2 : Metric.infDist (pt s) (Set.range (geodesicLine g)) = s := by
            have hrng : Set.range (geodesicLine g) = g • Set.range (geodesicLine 1) := by
              rw [smul_range_geodesicLine, mul_one]
            rw [hrng]; dsimp only [pt]
            rw [infDist_smul_set, infDist_perpOffOne_geodesicLine_one t₀ s hs]
          linarith
      let z := pt (w / 2)
      have hz_dist_m : dist z (mid a b hab) = w / 2 := by
        have hm_eq : mid a b hab = g • geodesicLine 1 t₀ := by
          dsimp only [mid, g, t₀]; rw [smul_geodesicLine, mul_one]
        rw [hm_eq]; dsimp only [z, pt]
        rw [(isometry_smul ℍ g).dist_eq]; exact dist_perpOffOne_foot t₀ (w / 2) (by positivity)
      refine ⟨z, ?_, ?_, ?_⟩
      · -- `z ∈ frontier (edgeStrip (p a) (p b) w)`
        rw [frontier, Set.mem_sdiff, (isClosed_edgeStrip _ _ _).closure_eq]
        refine ⟨by rw [mem_edgeStrip_iff, hpt_inf (w / 2) (by positivity)], fun hint ↦ ?_⟩
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hint
        have hcont : Continuous pt := by
          have h1 : Continuous (fun s : ℝ ↦ perpOffOne t₀ s) := by
            have hre : Continuous (fun s : ℝ ↦ Real.exp t₀ * Real.tanh s) := by
              have htanh : Continuous (fun s : ℝ ↦ Real.sinh s / Real.cosh s) :=
                Real.continuous_sinh.div Real.continuous_cosh fun s ↦ (Real.cosh_pos s).ne'
              have hfun : (fun s : ℝ ↦ Real.exp t₀ * Real.tanh s) =
                  fun s ↦ Real.exp t₀ * (Real.sinh s / Real.cosh s) :=
                funext fun s ↦ by rw [Real.tanh_eq_sinh_div_cosh]
              rw [hfun]
              exact continuous_const.mul htanh
            have him : Continuous (fun s : ℝ ↦ Real.exp t₀ / Real.cosh s) :=
              continuous_const.div Real.continuous_cosh fun s ↦ (Real.cosh_pos s).ne'
            have hcoe : (fun s : ℝ ↦ ((perpOffOne t₀ s : ℍ) : ℂ)) =
                fun s ↦ ↑(Real.exp t₀ * Real.tanh s) + ↑(Real.exp t₀ / Real.cosh s) * Complex.I :=
              funext fun s ↦ Complex.ext
                (by simp only [perpOffOne, UpperHalfPlane.coe_mk, Complex.add_re,
                  Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
                  Complex.I_im, mul_one, sub_self, add_zero])
                (by simp only [perpOffOne, UpperHalfPlane.coe_mk, Complex.add_im,
                  Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
                  Complex.I_re, mul_zero, add_zero, zero_add])
            rw [continuous_induced_rng]
            change Continuous (fun s : ℝ ↦ ((perpOffOne t₀ s : ℍ) : ℂ))
            rw [hcoe]
            exact (Complex.continuous_ofReal.comp hre).add
              ((Complex.continuous_ofReal.comp him).mul continuous_const)
          exact ((isometry_smul ℍ g).continuous).comp h1
        have hten := hcont.tendsto (w / 2)
        have hmem_nhds := hten (Metric.ball_mem_nhds z hε)
        obtain ⟨η, hη, hsub_η⟩ := Metric.mem_nhds_iff.mp hmem_nhds
        let s' := w / 2 + η / 2
        have hs'_in : pt s' ∈ Metric.ball z ε := hsub_η (by
          rw [Metric.mem_ball, Real.dist_eq]; dsimp only [s']; rw [add_sub_cancel_left,
            abs_of_pos (by positivity)]; linarith)
        have hs'_strip : pt s' ∈ edgeStrip (p a) (p b) w := interior_subset (hball hs'_in)
        rw [mem_edgeStrip_iff, hpt_inf s' (by positivity)] at hs'_strip
        dsimp only [s'] at hs'_strip; linarith
      · -- Outside all `vertexDisk (p x) r`.
        intro x hmem
        rw [mem_vertexDisk_iff] at hmem
        have h1 := hδ_mv a b hab x
        have h2 := dist_triangle (mid a b hab) z (p x)
        rw [_root_.dist_comm (mid a b hab) z, hz_dist_m] at h2
        dsimp only [r, w] at hmem h2; linarith
      · -- Outside all other `edgeStrip (p c) (p d) w`.
        intro c d hcd hne hmem
        rw [mem_edgeStrip_iff] at hmem
        have h1 := hδ_me a b hab c d hcd hne
        have h2 : Metric.infDist (mid a b hab) (geodesicSegment (p c) (p d)) ≤
            Metric.infDist z (geodesicSegment (p c) (p d)) + dist (mid a b hab) z :=
          Metric.infDist_le_infDist_add_dist
        rw [_root_.dist_comm (mid a b hab) z, hz_dist_m] at h2
        dsimp only [w] at hmem h2; linarith
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact hordered u v hlt
    · obtain ⟨z, hz_fr, hz_v, hz_e⟩ := hordered v u hgt
      have hstrip_eq : edgeStrip (p v) (p u) w = edgeStrip (p u) (p v) w :=
        Set.ext fun _ ↦ by simp only [mem_edgeStrip_iff, geodesicSegment_comm]
      refine ⟨z, hstrip_eq ▸ hz_fr, hz_v, fun a b hab hne ↦
        hz_e a b hab (fun h ↦ hne (h.trans Sym2.eq_swap))⟩

end

end Papers.arxiv_2108_07441
