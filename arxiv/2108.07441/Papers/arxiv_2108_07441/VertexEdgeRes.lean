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

public import Papers.arxiv_2108_07441.Defs
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
import Papers.arxiv_2108_07441.ParabolicBridge
import Papers.arxiv_2108_07441.HyperbolicTrig
import Papers.arxiv_2108_07441.HyperbolicIncircle
import Papers.arxiv_2108_07441.HyperbolicShells
import Papers.arxiv_2108_07441.PlanarTriangleGeo
import Papers.arxiv_2108_07441.PlanarOuterTriangle
import Papers.arxiv_2108_07441.PlanarFacesH
import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import TauCeti.Analysis.Complex.UpperHalfPlane.Triangle
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Vertex-Edge Resolution for Maximal Planar Graphs (Lemma 2 and Theorem 1)

This module formalizes Lemma 2 (`lem:small-area-triangle`) and Theorem 1
(`thm:all-max-planar-have-small-ve-res`) from Section 2 of David Eppstein's
*"Limitations on Realistic Hyperbolic Graph Drawing"* (`arXiv:2108.07441`).

## Main results

- `lemma_small_area_triangle`: sharp repaired form of Lemma 2 (`lem:small-area-triangle`): every
  straight-line planar hyperbolic drawing of an `n`-vertex maximal planar graph (`n ≥ 3`) has a
  bounded triangular face of hyperbolic area `≤ π / (2n - 5)`.
- `counterexample_small_area_triangle_k3` and `counterexample_small_area_triangle_k4`: compiling
  counterexamples witnessing that the paper's literal `π / (2n - 3)` bound fails on `K₃` (`n = 3`)
  and `K₄` (`n = 4`), because Euler's formula gives `2n - 5` bounded faces rather than `2n - 3`.
- `theorem_all_max_planar_have_small_ve_res`: Theorem 1 (`thm:all-max-planar-have-small-ve-res`):
  every straight-line planar hyperbolic drawing of an `n`-vertex maximal planar graph (`n ≥ 4`)
  has vertex-edge resolution `O(1 / √n)`.
-/

open scoped UpperHalfPlane Real
open UpperHalfPlane MeasureTheory TauCeti.UpperHalfPlane

namespace Papers.arxiv_2108_07441

public section

/-! ### 1. Lemma 2 (`lem:small-area-triangle`, sharp repaired bound `≤ π / (2n - 5)`) -/

/-- **Lemma 2 (`lem:small-area-triangle`, `main.tex:77-84`, sharp repaired bound)**:
In any straight-line planar hyperbolic drawing of an `n`-vertex maximal planar graph (`n ≥ 3`),
there is a bounded triangular face `(a, b, c)` of hyperbolic area at most `π / (2n - 5)`.

*Note*: The source text states `π / (2n - 3)` by asserting `2n - 3` interior faces inside the outer
triangle; by Euler's formula, a maximal planar graph on `n ≥ 3` vertices has `2n - 4` faces in
total and `2n - 5` bounded faces. See `counterexample_small_area_triangle_k3` and
`counterexample_small_area_triangle_k4` for the sharp disproof of `π / (2n - 3)`. -/
theorem lemma_small_area_triangle {V : Type*} [Fintype V]
    (G : SimpleGraph V) (p : V → ℍ) (hn : 3 ≤ Fintype.card V)
    (hmax : G.IsMaximalPlanarGraph) (hD : IsHyperbolicPlanarDrawing G p) :
    ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ NonCollinearH (p a) (p b) (p c) ∧
      (volume (triangle (p a) (p b) (p c))).toReal ≤
        π / (2 * (Fintype.card V : ℝ) - 5) := by
  let m : ℕ := 2 * Fintype.card V - 5
  obtain ⟨a₀, b₀, c₀, F, _, _, _, hnc₀, _, hF_tri, hF_sub, hF_disj⟩ :=
    exists_disjoint_face_triangles_of_maximal_planar hmax hD
  have hm_pos : 0 < m := by dsimp only [m]; omega
  have hm_cast : (m : ℝ) = 2 * (Fintype.card V : ℝ) - 5 := by
    have hge : 5 ≤ 2 * Fintype.card V := by omega
    dsimp only [m]
    rw [Nat.cast_sub hge]
    push_cast
    ring
  have hsum := sum_volume_triangles_le_of_pairwise_disjoint hnc₀
    (T := fun i : Fin m ↦ (p (F i).1, p (F i).2.1, p (F i).2.2))
    (fun i ↦ (hF_tri i).2.2.2) hF_sub hF_disj
  have hlt : (volume (triangle (p a₀) (p b₀) (p c₀))).toReal < π :=
    lemma_max_triangle_area_lt hnc₀
  by_contra hnone
  push Not at hnone
  have hgt_each : ∀ i : Fin m,
      π / (m : ℝ) < (volume (triangle (p (F i).1) (p (F i).2.1) (p (F i).2.2))).toReal := by
    intro i
    rw [hm_cast]
    obtain ⟨hab, hbc, hca, hnc⟩ := hF_tri i
    exact hnone (F i).1 (F i).2.1 (F i).2.2 hab hbc hca hnc
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  have hsum_gt : ∑ _i : Fin m, (π / (m : ℝ)) <
      ∑ i : Fin m, (volume (triangle (p (F i).1) (p (F i).2.1) (p (F i).2.2))).toReal :=
    Finset.sum_lt_sum_of_nonempty hne_fin (fun i _ ↦ hgt_each i)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hm_ne] at hsum_gt
  linarith

/-! ### 2. Counterexamples to the Literal `π / (2n - 3)` Bound in Lemma 2 -/

/-- Auxiliary angle upper bound from a cosine lower bound: for `0 ≤ θ ≤ π`,
`cos θ ≤ 1 - 2 (θ / π)^2`. -/
private theorem cos_le_one_sub_two_mul_div_pi_sq {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ π) :
    Real.cos θ ≤ 1 - 2 * (θ / π) ^ 2 := by
  have hhalf0 : 0 ≤ θ / 2 := by linarith
  have hhalfpi : θ / 2 ≤ π / 2 := by linarith
  have hsin : θ / π ≤ Real.sin (θ / 2) := by
    have h := Real.mul_le_sin hhalf0 hhalfpi
    have heq : 2 / π * (θ / 2) = θ / π := by field_simp
    rwa [heq] at h
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsq : (θ / π) ^ 2 ≤ Real.sin (θ / 2) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg h0 Real.pi_pos.le) hsin 2
  linarith

/-- If `0 ≤ θ ≤ π` and `1 - 2 * c^2 < cos θ` (`c > 0`), then `θ < c * π`. -/
private theorem lt_mul_pi_of_cos_gt {θ c : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ π) (hc : 0 < c)
    (hcos : 1 - 2 * c ^ 2 < Real.cos θ) : θ < c * π := by
  have h1 := cos_le_one_sub_two_mul_div_pi_sq h0 hpi
  have hsq : (θ / π) ^ 2 < c ^ 2 := by linarith
  have hlt : θ / π < c := by nlinarith [div_nonneg h0 Real.pi_pos.le]
  exact (div_lt_iff₀ Real.pi_pos).mp hlt

/-- Explicit 4-vertex hyperbolic drawing of `K₄` used to refute the `π / (2n - 3)` denominator
in Lemma 2 on `K₃` (`n = 3`) and `K₄` (`n = 4`). -/
private noncomputable def k4CounterexamplePos : Fin 4 → ℍ
  | ⟨0, _⟩ => UpperHalfPlane.mk ⟨0, 100000⟩ (by norm_num)
  | ⟨1, _⟩ => UpperHalfPlane.mk ⟨-100, 1⟩ (by norm_num)
  | ⟨2, _⟩ => UpperHalfPlane.mk ⟨100, 1⟩ (by norm_num)
  | ⟨3, _⟩ => UpperHalfPlane.mk ⟨0, 160⟩ (by norm_num)

private theorem k4CounterexamplePos_parabola :
    parabolaMap (k4CounterexamplePos 0) = ⟨0, 10000000000⟩ ∧
    parabolaMap (k4CounterexamplePos 1) = ⟨-100, 10001⟩ ∧
    parabolaMap (k4CounterexamplePos 2) = ⟨100, 10001⟩ ∧
    parabolaMap (k4CounterexamplePos 3) = ⟨0, 25600⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply Complex.ext
     · simp [parabolaMap_re, k4CounterexamplePos]
     · simp [parabolaMap_im, k4CounterexamplePos]; norm_num)

private theorem k4CounterexamplePos_injective : Function.Injective k4CounterexamplePos := by
  intro i j hij
  have h1 := congrArg (fun z : ℍ ↦ (z.re, z.im)) hij
  fin_cases i <;> fin_cases j <;> simp [k4CounterexamplePos] at h1 ⊢ <;> norm_num at h1

private theorem k4Counterexample_cross2D_ne (a b c : Fin 4) (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) :
    SimpleGraph.cross2D (parabolaMap (k4CounterexamplePos b) - parabolaMap (k4CounterexamplePos a))
      (parabolaMap (k4CounterexamplePos c) - parabolaMap (k4CounterexamplePos a)) ≠ 0 := by
  have hp := k4CounterexamplePos_parabola
  fin_cases a <;> fin_cases b <;> fin_cases c <;> try contradiction
  all_goals
    dsimp only
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, SimpleGraph.cross2D_def, Complex.sub_re,
      Complex.sub_im, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
    norm_num

private theorem k4Counterexample_openSeg_disjoint (u v u' v' : Fin 4)
    (huv : u < v) (huv' : u' < v') (hne : (u, v) ≠ (u', v')) :
    Disjoint (openSegment ℝ (parabolaMap (k4CounterexamplePos u))
        (parabolaMap (k4CounterexamplePos v)))
      (openSegment ℝ (parabolaMap (k4CounterexamplePos u'))
        (parabolaMap (k4CounterexamplePos v'))) := by
  rw [Set.disjoint_left]
  rintro z ⟨a, b, ha, hb, hab, rfl⟩ ⟨c, d, hc, hd, hcd, hEq⟩
  -- If edges share an endpoint, linear independence (`cross2D ≠ 0`) kills it immediately!
  have hshare : ∀ {x y w : Fin 4}, x ≠ y → y ≠ w → w ≠ x →
      ∀ {r₁ s₁ r₂ s₂ : ℝ}, 0 < r₁ → 0 < s₁ → r₁ + s₁ = 1 →
      0 < r₂ → 0 < s₂ → r₂ + s₂ = 1 →
      r₂ • parabolaMap (k4CounterexamplePos x) + s₂ • parabolaMap (k4CounterexamplePos w) =
      r₁ • parabolaMap (k4CounterexamplePos x) + s₁ • parabolaMap (k4CounterexamplePos y) →
      False := by
    intro x y w hxy hyw hwx r₁ s₁ r₂ s₂ _ hs₁ hrs₁ _ hs₂ hrs₂ h
    have hdiff : s₂ • (parabolaMap (k4CounterexamplePos w) - parabolaMap (k4CounterexamplePos x)) =
        s₁ • (parabolaMap (k4CounterexamplePos y) - parabolaMap (k4CounterexamplePos x)) := by
      calc s₂ • (parabolaMap (k4CounterexamplePos w) - parabolaMap (k4CounterexamplePos x))
          = (r₂ • parabolaMap (k4CounterexamplePos x) + s₂ • parabolaMap (k4CounterexamplePos w)) -
              (r₂ + s₂) • parabolaMap (k4CounterexamplePos x) := by module
        _ = (r₁ • parabolaMap (k4CounterexamplePos x) + s₁ • parabolaMap (k4CounterexamplePos y)) -
              (r₁ + s₁) • parabolaMap (k4CounterexamplePos x) := by rw [h, hrs₂, hrs₁]
        _ = s₁ • (parabolaMap (k4CounterexamplePos y) - parabolaMap (k4CounterexamplePos x)) := by
              module
    have hcr := congrArg (SimpleGraph.cross2D
      (parabolaMap (k4CounterexamplePos y) - parabolaMap (k4CounterexamplePos x))) hdiff
    rw [SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_smul_right,
      SimpleGraph.cross2D_self, mul_zero] at hcr
    exact (mul_ne_zero hs₂.ne' (k4Counterexample_cross2D_ne x y w hxy hyw hwx)) hcr
  by_cases h1 : u = u'
  · subst h1
    have hvv' : v ≠ v' := fun h ↦ hne (by rw [h])
    exact hshare huv.ne hvv' huv'.ne.symm ha hb hab hc hd hcd hEq
  · by_cases h2 : u = v'
    · subst h2
      have hvu' : v ≠ u' := fun h ↦ by omega
      exact hshare huv.ne hvu' huv'.ne ha hb hab hd hc (by linarith)
        (by rw [add_comm (d • _)]; exact hEq)
    · by_cases h3 : v = u'
      · subst h3
        have huv'2 : u ≠ v' := fun h ↦ by omega
        exact hshare huv.ne.symm huv'2 huv'.ne.symm hb ha (by linarith) hc hd hcd
          (by rw [add_comm (b • _)]; exact hEq)
      · by_cases h4 : v = v'
        · subst h4
          exact hshare huv.ne.symm h1 huv'.ne hb ha (by linarith) hd hc (by linarith)
            (by rw [add_comm (d • _), add_comm (b • _)]; exact hEq)
        · -- Disjoint endpoints: one of the 6 ordered pairs of opposite edges of `K₄`!
          have hp := k4CounterexamplePos_parabola
          have hre := congrArg Complex.re hEq
          have him := congrArg Complex.im hEq
          simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            add_zero] at hre him
          fin_cases u <;> fin_cases v <;> fin_cases u' <;> fin_cases v' <;>
            try (exfalso; omega)
          all_goals
            dsimp only at hre him
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              hp.1, hp.2.1, hp.2.2.1, hp.2.2.2] at hre him
            nlinarith

private theorem k4Counterexample_isPlanar :
    IsHyperbolicPlanarDrawing (SimpleGraph.completeGraph (Fin 4)) k4CounterexamplePos := by
  rw [isHyperbolicPlanarDrawing_iff_parabola, SimpleGraph.isPlanarDrawing_iff]
  have hp := k4CounterexamplePos_parabola
  have hν_inj : Function.Injective (parabolaMap ∘ k4CounterexamplePos) :=
    parabolaMap_injective.comp k4CounterexamplePos_injective
  refine ⟨hν_inj, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    have hne : parabolaMap (k4CounterexamplePos u) ≠ parabolaMap (k4CounterexamplePos v) :=
      hν_inj.ne huv
    intro s t hst
    have h1 : (1 - (s : ℝ)) • parabolaMap (k4CounterexamplePos u) +
        (s : ℝ) • parabolaMap (k4CounterexamplePos v) =
        (1 - (t : ℝ)) • parabolaMap (k4CounterexamplePos u) +
        (t : ℝ) • parabolaMap (k4CounterexamplePos v) := by
      simpa [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] using hst
    have h2 : ((s : ℝ) - (t : ℝ)) •
        (parabolaMap (k4CounterexamplePos v) - parabolaMap (k4CounterexamplePos u)) = 0 := by
      calc ((s : ℝ) - (t : ℝ)) •
              (parabolaMap (k4CounterexamplePos v) - parabolaMap (k4CounterexamplePos u))
          = ((1 - (s : ℝ)) • parabolaMap (k4CounterexamplePos u) +
              (s : ℝ) • parabolaMap (k4CounterexamplePos v)) -
            ((1 - (t : ℝ)) • parabolaMap (k4CounterexamplePos u) +
              (t : ℝ) • parabolaMap (k4CounterexamplePos v)) := by module
        _ = 0 := sub_eq_zero.mpr h1
    rcases smul_eq_zero.mp h2 with hst' | hdiff
    · exact Subtype.ext (sub_eq_zero.mp hst')
    · exact absurd (sub_eq_zero.mp hdiff).symm hne
  · intro u v _
    rw [_root_.Path.range_segment, _root_.Path.range_segment, segment_symm]
  · intro u v huv w hw
    rcases hw with ⟨t, ⟨ht0, ht1⟩, htw⟩
    have ht0' : (0 : ℝ) < (t : ℝ) := ht0
    have ht1' : (t : ℝ) < 1 := ht1
    have htw' : (1 - (t : ℝ)) • parabolaMap (k4CounterexamplePos u) +
        (t : ℝ) • parabolaMap (k4CounterexamplePos v) = parabolaMap (k4CounterexamplePos w) := by
      simpa [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] using htw
    by_cases hwu : w = u
    · subst hwu
      have hdiff : (t : ℝ) •
          (parabolaMap (k4CounterexamplePos v) - parabolaMap (k4CounterexamplePos w)) = 0 := by
        calc (t : ℝ) •
                (parabolaMap (k4CounterexamplePos v) - parabolaMap (k4CounterexamplePos w))
            = ((1 - (t : ℝ)) • parabolaMap (k4CounterexamplePos w) +
                (t : ℝ) • parabolaMap (k4CounterexamplePos v)) -
              parabolaMap (k4CounterexamplePos w) := by module
          _ = 0 := sub_eq_zero.mpr htw'
      rcases smul_eq_zero.mp hdiff with ht00 | hvu
      · linarith
      · exact hν_inj.ne huv.symm (sub_eq_zero.mp hvu)
    · by_cases hwv : w = v
      · subst hwv
        have hdiff : (1 - (t : ℝ)) •
            (parabolaMap (k4CounterexamplePos u) - parabolaMap (k4CounterexamplePos w)) = 0 := by
          calc (1 - (t : ℝ)) •
                  (parabolaMap (k4CounterexamplePos u) - parabolaMap (k4CounterexamplePos w))
              = ((1 - (t : ℝ)) • parabolaMap (k4CounterexamplePos u) +
                  (t : ℝ) • parabolaMap (k4CounterexamplePos w)) -
                parabolaMap (k4CounterexamplePos w) := by module
            _ = 0 := sub_eq_zero.mpr htw'
        rcases smul_eq_zero.mp hdiff with ht11 | huv0
        · linarith
        · exact hν_inj.ne huv (sub_eq_zero.mp huv0)
      · have hdiff : parabolaMap (k4CounterexamplePos w) - parabolaMap (k4CounterexamplePos u) =
            (t : ℝ) • (parabolaMap (k4CounterexamplePos v) -
              parabolaMap (k4CounterexamplePos u)) := by
          rw [← htw']; module
        have hcr := congrArg (SimpleGraph.cross2D
          (parabolaMap (k4CounterexamplePos v) - parabolaMap (k4CounterexamplePos u))) hdiff
        rw [SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero] at hcr
        exact k4Counterexample_cross2D_ne u v w huv (Ne.symm hwv) hwu hcr
  · intro u v u' v' huv huv' hne
    have hseg : ∀ a b : Fin 4,
        ⇑(_root_.Path.segment (parabolaMap (k4CounterexamplePos a))
            (parabolaMap (k4CounterexamplePos b))) '' Set.Ioo (0 : unitInterval) 1 ⊆
          openSegment ℝ (parabolaMap (k4CounterexamplePos a))
            (parabolaMap (k4CounterexamplePos b)) := by
      rintro a b z ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have ht0' : (0 : ℝ) < (t : ℝ) := ht0
      have ht1' : (t : ℝ) < 1 := ht1
      exact ⟨1 - (t : ℝ), (t : ℝ), by linarith, ht0', by ring, by
        simp [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]⟩
    refine Disjoint.mono (hseg u v) (hseg u' v') ?_
    rcases lt_or_gt_of_ne huv with h1 | h1 <;> rcases lt_or_gt_of_ne huv' with h2 | h2
    · exact k4Counterexample_openSeg_disjoint u v u' v' h1 h2 (fun heq ↦ by
        cases heq; exact hne rfl)
    · rw [openSegment_symm ℝ (parabolaMap (k4CounterexamplePos u'))]
      exact k4Counterexample_openSeg_disjoint u v v' u' h1 h2 (fun heq ↦ by
        cases heq; exact hne Sym2.eq_swap)
    · rw [openSegment_symm ℝ (parabolaMap (k4CounterexamplePos u))]
      exact k4Counterexample_openSeg_disjoint v u u' v' h1 h2 (fun heq ↦ by
        cases heq; exact hne Sym2.eq_swap)
    · rw [openSegment_symm ℝ (parabolaMap (k4CounterexamplePos u)),
        openSegment_symm ℝ (parabolaMap (k4CounterexamplePos u'))]
      exact k4Counterexample_openSeg_disjoint v u v' u' h1 h2 (fun heq ↦ by
        cases heq; exact hne rfl)

/-- Cosine formula from hyperbolic Law of Cosines for any non-collinear triangle:
`cos (interiorAngle A B C) = (cosh dAB * cosh dAC - cosh dBC) / (sinh dAB * sinh dAC)`. -/
private theorem cos_interiorAngle_eq {A B C : ℍ} (hnc : NonCollinearH A B C) :
    Real.cos (interiorAngle A B C) =
      (Real.cosh (dist A B) * Real.cosh (dist A C) - Real.cosh (dist B C)) /
        (Real.sinh (dist A B) * Real.sinh (dist A C)) := by
  have hlaw := cosh_dist_law_of_cosines hnc
  have hsAB : 0 < Real.sinh (dist A B) := Real.sinh_pos_iff.mpr (dist_pos.mpr hnc.ne_ab)
  have hsAC : 0 < Real.sinh (dist A C) := Real.sinh_pos_iff.mpr (dist_pos.mpr hnc.ne_ac)
  have hprod : Real.sinh (dist A B) * Real.sinh (dist A C) ≠ 0 := (mul_pos hsAB hsAC).ne'
  field_simp [hprod]
  linarith

/-- Rational lower bound on `cos (interiorAngle A B C)` for nonnegative cosine bounds. -/
private theorem cos_interiorAngle_gt_of_cosh {A B C : ℍ} (hnc : NonCollinearH A B C)
    {c : ℝ} (hc : c * Real.cosh (dist A B) * Real.cosh (dist A C) <
      Real.cosh (dist A B) * Real.cosh (dist A C) - Real.cosh (dist B C))
    (hc_pos : 0 ≤ c) :
    c < Real.cos (interiorAngle A B C) := by
  rw [cos_interiorAngle_eq hnc]
  have hsAB_pos : 0 < Real.sinh (dist A B) := Real.sinh_pos_iff.mpr (dist_pos.mpr hnc.ne_ab)
  have hsAC_pos : 0 < Real.sinh (dist A C) := Real.sinh_pos_iff.mpr (dist_pos.mpr hnc.ne_ac)
  have hsAB_lt : Real.sinh (dist A B) < Real.cosh (dist A B) := Real.sinh_lt_cosh _
  have hsAC_lt : Real.sinh (dist A C) < Real.cosh (dist A C) := Real.sinh_lt_cosh _
  rw [lt_div_iff₀ (mul_pos hsAB_pos hsAC_pos)]
  have hprod : Real.sinh (dist A B) * Real.sinh (dist A C) ≤
      Real.cosh (dist A B) * Real.cosh (dist A C) :=
    mul_le_mul hsAB_lt.le hsAC_lt.le hsAC_pos.le (Real.cosh_pos _).le
  nlinarith

/-- Rational lower bound on `cos (interiorAngle A B C)` for negative cosine bounds `-r`. -/
private theorem cos_interiorAngle_gt_neg_of_cosh {A B C : ℍ} (hnc : NonCollinearH A B C)
    {r : ℝ} (hr : 0 < r) (hAB2 : 2 ≤ Real.cosh (dist A B)) (hAC2 : 2 ≤ Real.cosh (dist A C))
    (hineq : Real.cosh (dist B C) - Real.cosh (dist A B) * Real.cosh (dist A C) <
      r * (Real.cosh (dist A B) - 1) * (Real.cosh (dist A C) - 1)) :
    -r < Real.cos (interiorAngle A B C) := by
  rw [cos_interiorAngle_eq hnc]
  have hsAB_pos : 0 < Real.sinh (dist A B) := Real.sinh_pos_iff.mpr (dist_pos.mpr hnc.ne_ab)
  have hsAC_pos : 0 < Real.sinh (dist A C) := Real.sinh_pos_iff.mpr (dist_pos.mpr hnc.ne_ac)
  have hsqAB : Real.cosh (dist A B) ^ 2 - Real.sinh (dist A B) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have hsqAC : Real.cosh (dist A C) ^ 2 - Real.sinh (dist A C) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have hgeAB : Real.cosh (dist A B) - 1 ≤ Real.sinh (dist A B) := by nlinarith
  have hgeAC : Real.cosh (dist A C) - 1 ≤ Real.sinh (dist A C) := by nlinarith
  rw [lt_div_iff₀ (mul_pos hsAB_pos hsAC_pos)]
  have hprod : (Real.cosh (dist A B) - 1) * (Real.cosh (dist A C) - 1) ≤
      Real.sinh (dist A B) * Real.sinh (dist A C) :=
    mul_le_mul hgeAB hgeAC (by linarith) hsAB_pos.le
  nlinarith

/-- If `0 ≤ θ ≤ π`, `0 ≤ φ ≤ π`, and `cos φ < cos θ`, then `θ < φ`. -/
private theorem lt_of_cos_lt_cos {θ φ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ π)
    (hφ0 : 0 ≤ φ) (hφpi : φ ≤ π) (hcos : Real.cos φ < Real.cos θ) : θ < φ := by
  by_contra hge
  push Not at hge
  have hle := Real.strictAntiOn_cos.antitoneOn ⟨hφ0, hφpi⟩ ⟨hθ0, hθpi⟩ hge
  linarith

/-- Pairwise `cosh (dist ...)` values for `k4CounterexamplePos`. -/
private theorem k4Counterexample_cosh_dist :
    Real.cosh (dist (k4CounterexamplePos 0) (k4CounterexamplePos 1)) = 1 + 9999810001 / 200000 ∧
    Real.cosh (dist (k4CounterexamplePos 0) (k4CounterexamplePos 2)) = 1 + 9999810001 / 200000 ∧
    Real.cosh (dist (k4CounterexamplePos 0) (k4CounterexamplePos 3)) = 1 + 9968025600 / 32000000 ∧
    Real.cosh (dist (k4CounterexamplePos 1) (k4CounterexamplePos 2)) = 20001 ∧
    Real.cosh (dist (k4CounterexamplePos 1) (k4CounterexamplePos 3)) = 1 + 35281 / 320 ∧
    Real.cosh (dist (k4CounterexamplePos 2) (k4CounterexamplePos 3)) = 1 + 35281 / 320 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [UpperHalfPlane.cosh_dist']; simp [k4CounterexamplePos]; norm_num)

private theorem volume_triangle_toReal_eq_pi_sub {A B C : ℍ} (hnc : NonCollinearH A B C) :
    (volume (triangle A B C)).toReal =
      π - (interiorAngle A B C + interiorAngle B C A + interiorAngle C A B) := by
  rw [TauCeti.UpperHalfPlane.volume_triangle hnc.ne_ab hnc.notMem_range, ENNReal.toReal_ofReal
    (by linarith [interiorAngle_add_add_le_pi hnc.ne_ab hnc.notMem_range])]
  ring

private theorem interiorAngle_lt_pi_div_forty_of_cosh {A B C : ℍ} (h : NonCollinearH A B C)
    (hc : (799 / 800 : ℝ) * Real.cosh (dist A B) * Real.cosh (dist A C) <
      Real.cosh (dist A B) * Real.cosh (dist A C) - Real.cosh (dist B C)) :
    interiorAngle A B C < π / 40 := by
  have hcos := cos_interiorAngle_gt_of_cosh h hc (by norm_num)
  have hlt := lt_mul_pi_of_cos_gt (interiorAngle_nonneg A B C)
    (interiorAngle_le_pi A B C) (by norm_num : (0 : ℝ) < 1 / 40) (by linarith)
  linarith

private theorem k4Counterexample_area_012 :
    π / 3 < (volume (triangle (k4CounterexamplePos 0) (k4CounterexamplePos 1)
      (k4CounterexamplePos 2))).toReal := by
  have hch := k4Counterexample_cosh_dist
  have hnc : NonCollinearH (k4CounterexamplePos 0) (k4CounterexamplePos 1)
      (k4CounterexamplePos 2) :=
    nonCollinearH_iff_cross2D_ne_zero.mpr
      (k4Counterexample_cross2D_ne 0 1 2 (by decide) (by decide) (by decide))
  rw [volume_triangle_toReal_eq_pi_sub hnc]
  have ha0 : interiorAngle (k4CounterexamplePos 0) (k4CounterexamplePos 1)
      (k4CounterexamplePos 2) < π / 40 := by
    apply interiorAngle_lt_pi_div_forty_of_cosh hnc; rw [hch.1, hch.2.1, hch.2.2.2.1]; norm_num
  have ha1 : interiorAngle (k4CounterexamplePos 1) (k4CounterexamplePos 2)
      (k4CounterexamplePos 0) < π / 40 := by
    apply interiorAngle_lt_pi_div_forty_of_cosh hnc.rotate
    rw [dist_comm (k4CounterexamplePos 1) (k4CounterexamplePos 0),
      dist_comm (k4CounterexamplePos 2) (k4CounterexamplePos 0),
      hch.1, hch.2.1, hch.2.2.2.1]; norm_num
  have ha2 : interiorAngle (k4CounterexamplePos 2) (k4CounterexamplePos 0)
      (k4CounterexamplePos 1) < π / 40 := by
    apply interiorAngle_lt_pi_div_forty_of_cosh hnc.rotate.rotate
    rw [dist_comm (k4CounterexamplePos 2) (k4CounterexamplePos 0),
      dist_comm (k4CounterexamplePos 2) (k4CounterexamplePos 1),
      hch.1, hch.2.1, hch.2.2.2.1]; norm_num
  linarith [Real.pi_pos]

private theorem k4Counterexample_area_301 :
    π / 5 < (volume (triangle (k4CounterexamplePos 3) (k4CounterexamplePos 0)
      (k4CounterexamplePos 1))).toReal := by
  have hch := k4Counterexample_cosh_dist
  have hnc : NonCollinearH (k4CounterexamplePos 3) (k4CounterexamplePos 0)
      (k4CounterexamplePos 1) :=
    nonCollinearH_iff_cross2D_ne_zero.mpr
      (k4Counterexample_cross2D_ne 3 0 1 (by decide) (by decide) (by decide))
  rw [volume_triangle_toReal_eq_pi_sub hnc]
  have ha3 : interiorAngle (k4CounterexamplePos 3) (k4CounterexamplePos 0)
      (k4CounterexamplePos 1) < 2 * π / 3 := by
    have hcos : -(1 / 2 : ℝ) < Real.cos (interiorAngle (k4CounterexamplePos 3)
        (k4CounterexamplePos 0) (k4CounterexamplePos 1)) := by
      apply cos_interiorAngle_gt_neg_of_cosh hnc (by norm_num)
      · rw [dist_comm, hch.2.2.1]; norm_num
      · rw [dist_comm, hch.2.2.2.2.1]; norm_num
      · rw [dist_comm (k4CounterexamplePos 3) (k4CounterexamplePos 0),
          dist_comm (k4CounterexamplePos 3) (k4CounterexamplePos 1),
          hch.1, hch.2.2.1, hch.2.2.2.2.1]; norm_num
    have hcos23 : Real.cos (2 * π / 3) = -(1 / 2 : ℝ) := by
      rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    exact lt_of_cos_lt_cos (interiorAngle_nonneg _ _ _) (interiorAngle_le_pi _ _ _)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (hcos23.symm ▸ hcos)
  have ha0 : interiorAngle (k4CounterexamplePos 0) (k4CounterexamplePos 1)
      (k4CounterexamplePos 3) < π / 40 := by
    apply interiorAngle_lt_pi_div_forty_of_cosh hnc.rotate
    rw [hch.1, hch.2.2.1, hch.2.2.2.2.1]; norm_num
  have ha1 : interiorAngle (k4CounterexamplePos 1) (k4CounterexamplePos 3)
      (k4CounterexamplePos 0) < π / 40 := by
    apply interiorAngle_lt_pi_div_forty_of_cosh hnc.rotate.rotate
    rw [dist_comm (k4CounterexamplePos 1) (k4CounterexamplePos 0),
      dist_comm (k4CounterexamplePos 3) (k4CounterexamplePos 0),
      hch.1, hch.2.2.1, hch.2.2.2.2.1]; norm_num
  linarith [Real.pi_pos]

private theorem k4Counterexample_area_302 :
    π / 5 < (volume (triangle (k4CounterexamplePos 3) (k4CounterexamplePos 0)
      (k4CounterexamplePos 2))).toReal := by
  have hch := k4Counterexample_cosh_dist
  have hnc : NonCollinearH (k4CounterexamplePos 3) (k4CounterexamplePos 0)
      (k4CounterexamplePos 2) :=
    nonCollinearH_iff_cross2D_ne_zero.mpr
      (k4Counterexample_cross2D_ne 3 0 2 (by decide) (by decide) (by decide))
  rw [volume_triangle_toReal_eq_pi_sub hnc]
  have ha3 : interiorAngle (k4CounterexamplePos 3) (k4CounterexamplePos 0)
      (k4CounterexamplePos 2) < 2 * π / 3 := by
    have hcos : -(1 / 2 : ℝ) < Real.cos (interiorAngle (k4CounterexamplePos 3)
        (k4CounterexamplePos 0) (k4CounterexamplePos 2)) := by
      apply cos_interiorAngle_gt_neg_of_cosh hnc (by norm_num)
      · rw [dist_comm, hch.2.2.1]; norm_num
      · rw [dist_comm, hch.2.2.2.2.2]; norm_num
      · rw [dist_comm (k4CounterexamplePos 3) (k4CounterexamplePos 0),
          dist_comm (k4CounterexamplePos 3) (k4CounterexamplePos 2),
          hch.2.1, hch.2.2.1, hch.2.2.2.2.2]; norm_num
    have hcos23 : Real.cos (2 * π / 3) = -(1 / 2 : ℝ) := by
      rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    exact lt_of_cos_lt_cos (interiorAngle_nonneg _ _ _) (interiorAngle_le_pi _ _ _)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (hcos23.symm ▸ hcos)
  have ha0 : interiorAngle (k4CounterexamplePos 0) (k4CounterexamplePos 2)
      (k4CounterexamplePos 3) < π / 40 := by
    apply interiorAngle_lt_pi_div_forty_of_cosh hnc.rotate
    rw [hch.2.1, hch.2.2.1, hch.2.2.2.2.2]; norm_num
  have ha2 : interiorAngle (k4CounterexamplePos 2) (k4CounterexamplePos 3)
      (k4CounterexamplePos 0) < π / 40 := by
    apply interiorAngle_lt_pi_div_forty_of_cosh hnc.rotate.rotate
    rw [dist_comm (k4CounterexamplePos 2) (k4CounterexamplePos 0),
      dist_comm (k4CounterexamplePos 3) (k4CounterexamplePos 0),
      hch.2.1, hch.2.2.1, hch.2.2.2.2.2]; norm_num
  linarith [Real.pi_pos]

private theorem k4Counterexample_area_312 :
    π / 5 < (volume (triangle (k4CounterexamplePos 3) (k4CounterexamplePos 1)
      (k4CounterexamplePos 2))).toReal := by
  have hch := k4Counterexample_cosh_dist
  have hnc : NonCollinearH (k4CounterexamplePos 3) (k4CounterexamplePos 1)
      (k4CounterexamplePos 2) :=
    nonCollinearH_iff_cross2D_ne_zero.mpr
      (k4Counterexample_cross2D_ne 3 1 2 (by decide) (by decide) (by decide))
  rw [volume_triangle_toReal_eq_pi_sub hnc]
  have ha3 : interiorAngle (k4CounterexamplePos 3) (k4CounterexamplePos 1)
      (k4CounterexamplePos 2) < 3 * π / 4 := by
    have hcos : -(7 / 10 : ℝ) < Real.cos (interiorAngle (k4CounterexamplePos 3)
        (k4CounterexamplePos 1) (k4CounterexamplePos 2)) := by
      apply cos_interiorAngle_gt_neg_of_cosh hnc (by norm_num)
      · rw [dist_comm, hch.2.2.2.2.1]; norm_num
      · rw [dist_comm, hch.2.2.2.2.2]; norm_num
      · rw [dist_comm (k4CounterexamplePos 3) (k4CounterexamplePos 1),
          dist_comm (k4CounterexamplePos 3) (k4CounterexamplePos 2),
          hch.2.2.2.1, hch.2.2.2.2.1, hch.2.2.2.2.2]; norm_num
    have hcos34 : Real.cos (3 * π / 4) < -(7 / 10 : ℝ) := by
      rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
      have hsq : (7 / 10 : ℝ) ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by
        rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    exact lt_of_cos_lt_cos (interiorAngle_nonneg _ _ _) (interiorAngle_le_pi _ _ _)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (hcos34.trans hcos)
  have ha1 : interiorAngle (k4CounterexamplePos 1) (k4CounterexamplePos 2)
      (k4CounterexamplePos 3) < π / 40 := by
    apply interiorAngle_lt_pi_div_forty_of_cosh hnc.rotate
    rw [hch.2.2.2.1, hch.2.2.2.2.1, hch.2.2.2.2.2]; norm_num
  have ha2 : interiorAngle (k4CounterexamplePos 2) (k4CounterexamplePos 3)
      (k4CounterexamplePos 1) < π / 40 := by
    apply interiorAngle_lt_pi_div_forty_of_cosh hnc.rotate.rotate
    rw [dist_comm (k4CounterexamplePos 2) (k4CounterexamplePos 1),
      dist_comm (k4CounterexamplePos 3) (k4CounterexamplePos 1),
      hch.2.2.2.1, hch.2.2.2.2.1, hch.2.2.2.2.2]; norm_num
  linarith [Real.pi_pos]

/-- Permutation invariance of hyperbolic `triangle`: if `{A, B, C} = {X, Y, Z}` as sets of
three non-collinear points, then `triangle A B C = triangle X Y Z`. -/
private theorem triangle_eq_of_set_eq {A B C X Y Z : ℍ}
    (h1 : NonCollinearH A B C) (h2 : NonCollinearH X Y Z)
    (heq : ({A, B, C} : Set ℍ) = {X, Y, Z}) : triangle A B C = triangle X Y Z := by
  apply Set.image_injective.mpr parabolaMap_injective
  rw [parabolaMap_image_triangle h1, parabolaMap_image_triangle h2]
  have himg : ({parabolaMap A, parabolaMap B, parabolaMap C} : Set ℂ) =
      {parabolaMap X, parabolaMap Y, parabolaMap Z} := by
    simpa [Set.image_insert_eq, Set.image_singleton] using congrArg (parabolaMap '' ·) heq
  rw [himg]

/-- **Counterexample to the literal `π / (2n - 3)` bound in Lemma 2 on `K₃` (`n = 3`)**:
`K₃` is a 3-vertex maximal planar graph with a straight-line planar hyperbolic drawing whose unique
triangular face has hyperbolic area strictly greater than `π / (2 * 3 - 3) = π / 3`. -/
theorem counterexample_small_area_triangle_k3 :
    ∃ p : Fin 3 → ℍ,
      (SimpleGraph.completeGraph (Fin 3)).IsMaximalPlanarGraph ∧
      IsHyperbolicPlanarDrawing (SimpleGraph.completeGraph (Fin 3)) p ∧
      ∀ a b c : Fin 3, a ≠ b → b ≠ c → c ≠ a →
        π / (2 * (Fintype.card (Fin 3) : ℝ) - 3) <
          (volume (triangle (p a) (p b) (p c))).toReal := by
  let emb : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide)
  let p : Fin 3 → ℍ := fun i ↦ k4CounterexamplePos (emb i)
  have hD : IsHyperbolicPlanarDrawing (SimpleGraph.completeGraph (Fin 3)) p := by
    rw [isHyperbolicPlanarDrawing_iff_parabola, SimpleGraph.isPlanarDrawing_iff]
    have h4 := (SimpleGraph.isPlanarDrawing_iff.mp
      (isHyperbolicPlanarDrawing_iff_parabola.mp k4Counterexample_isPlanar))
    refine ⟨h4.1.comp emb.injective, fun u v huv ↦ h4.2.1 (emb.injective.ne huv),
      fun u v huv ↦ h4.2.2.1 (emb.injective.ne huv),
      fun u v huv w ↦ h4.2.2.2.1 (emb.injective.ne huv) (emb w),
      fun u v u' v' huv huv' hne ↦ h4.2.2.2.2 (emb.injective.ne huv) (emb.injective.ne huv') ?_⟩
    intro heq; apply hne
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [emb.injective h1, emb.injective h2]
    · rw [emb.injective h1, emb.injective h2, Sym2.eq_swap]
  have hmax : (SimpleGraph.completeGraph (Fin 3)).IsMaximalPlanarGraph := by
    rw [SimpleGraph.isMaximalPlanarGraph_iff]
    have htop : (SimpleGraph.completeGraph (Fin 3)).IsTopologicallyPlanar :=
      (isHyperbolicPlanarDrawing_iff_parabola.mp hD).isTopologicallyPlanar
    have hedg : (SimpleGraph.completeGraph (Fin 3)).edgeSet.ncard = 3 := by
      have hfin : (SimpleGraph.completeGraph (Fin 3)).edgeFinset.card = 3 := by decide
      rw [← Set.ncard_coe_finset (SimpleGraph.completeGraph (Fin 3)).edgeFinset,
        SimpleGraph.coe_edgeFinset] at hfin
      exact hfin
    refine ⟨by simp, htop.isKuratowskiPlanar, ?_⟩
    rw [hedg]; simp
  refine ⟨p, hmax, hD, fun a b c hab hbc hca ↦ ?_⟩
  have hdenom : π / (2 * (Fintype.card (Fin 3) : ℝ) - 3) = π / 3 := by simp; norm_num
  rw [hdenom]
  have hnc1 : NonCollinearH (p a) (p b) (p c) :=
    nonCollinearH_iff_cross2D_ne_zero.mpr (k4Counterexample_cross2D_ne (emb a) (emb b) (emb c)
      (emb.injective.ne hab) (emb.injective.ne hbc) (emb.injective.ne hca))
  have hnc0 : NonCollinearH (k4CounterexamplePos 0) (k4CounterexamplePos 1)
      (k4CounterexamplePos 2) :=
    nonCollinearH_iff_cross2D_ne_zero.mpr
      (k4Counterexample_cross2D_ne 0 1 2 (by decide) (by decide) (by decide))
  have hset : ({p a, p b, p c} : Set ℍ) =
      {k4CounterexamplePos 0, k4CounterexamplePos 1, k4CounterexamplePos 2} := by
    have hcard : ({a, b, c} : Finset (Fin 3)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc]
      · simp [hab, hca.symm]
    have huniv : ({a, b, c} : Finset (Fin 3)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard)
    have h012 : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
    have hfin : ({a, b, c} : Set (Fin 3)) = {0, 1, 2} := by
      have := congrArg (fun s : Finset (Fin 3) ↦ (s : Set (Fin 3))) (huniv.trans h012.symm)
      simpa using this
    have himg := congrArg (p '' ·) hfin
    simpa [Set.image_insert_eq, Set.image_singleton, p, emb] using himg
  rw [triangle_eq_of_set_eq hnc1 hnc0 hset]
  exact k4Counterexample_area_012

/-- **Counterexample to the literal `π / (2n - 3)` bound in Lemma 2 on `K₄` (`n = 4`)**:
`K₄` is a 4-vertex maximal planar graph with a straight-line planar hyperbolic drawing in which
every triangular face (all three bounded faces as well as the outer triangle) has hyperbolic area
strictly greater than `π / (2 * 4 - 3) = π / 5`. -/
theorem counterexample_small_area_triangle_k4 :
    ∃ p : Fin 4 → ℍ,
      (SimpleGraph.completeGraph (Fin 4)).IsMaximalPlanarGraph ∧
      IsHyperbolicPlanarDrawing (SimpleGraph.completeGraph (Fin 4)) p ∧
      ∀ a b c : Fin 4, a ≠ b → b ≠ c → c ≠ a →
        π / (2 * (Fintype.card (Fin 4) : ℝ) - 3) <
          (volume (triangle (p a) (p b) (p c))).toReal := by
  have hmax : (SimpleGraph.completeGraph (Fin 4)).IsMaximalPlanarGraph := by
    rw [SimpleGraph.isMaximalPlanarGraph_iff]
    have htop : (SimpleGraph.completeGraph (Fin 4)).IsTopologicallyPlanar :=
      (isHyperbolicPlanarDrawing_iff_parabola.mp k4Counterexample_isPlanar).isTopologicallyPlanar
    have hedg : (SimpleGraph.completeGraph (Fin 4)).edgeSet.ncard = 6 := by
      have hfin : (SimpleGraph.completeGraph (Fin 4)).edgeFinset.card = 6 := by decide
      rw [← Set.ncard_coe_finset (SimpleGraph.completeGraph (Fin 4)).edgeFinset,
        SimpleGraph.coe_edgeFinset] at hfin
      exact hfin
    refine ⟨by simp, htop.isKuratowskiPlanar, ?_⟩
    rw [hedg]; simp
  refine ⟨k4CounterexamplePos, hmax, k4Counterexample_isPlanar, fun a b c hab hbc hca ↦ ?_⟩
  have hdenom : π / (2 * (Fintype.card (Fin 4) : ℝ) - 3) = π / 5 := by simp; norm_num
  rw [hdenom]
  have hnc1 : NonCollinearH (k4CounterexamplePos a) (k4CounterexamplePos b)
      (k4CounterexamplePos c) :=
    nonCollinearH_iff_cross2D_ne_zero.mpr (k4Counterexample_cross2D_ne a b c hab hbc hca)
  have hcard : ({a, b, c} : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hca.symm]
  have hcompl_card : (Finset.univ \ ({a, b, c} : Finset (Fin 4))).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcompl_card
  have hEqErase : ({a, b, c} : Finset (Fin 4)) = Finset.univ.erase d := by
    ext x
    have hx : x ∈ Finset.univ \ ({a, b, c} : Finset (Fin 4)) ↔ x = d := by
      rw [hd, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  have hcases : ({a, b, c} : Set (Fin 4)) = {0, 1, 2} ∨
      ({a, b, c} : Set (Fin 4)) = {3, 0, 1} ∨
      ({a, b, c} : Set (Fin 4)) = {3, 0, 2} ∨
      ({a, b, c} : Set (Fin 4)) = {3, 1, 2} := by
    have htoSet : ∀ s : Finset (Fin 4), ({a, b, c} : Finset (Fin 4)) = s →
        ({a, b, c} : Set (Fin 4)) = (s : Set (Fin 4)) := fun s h ↦ by
      simpa using congrArg (fun t : Finset (Fin 4) ↦ (t : Set (Fin 4))) h
    fin_cases d
    · right; right; right
      simpa using htoSet {3, 1, 2} (hEqErase.trans (by decide))
    · right; right; left
      simpa using htoSet {3, 0, 2} (hEqErase.trans (by decide))
    · right; left
      simpa using htoSet {3, 0, 1} (hEqErase.trans (by decide))
    · left
      simpa using htoSet {0, 1, 2} (hEqErase.trans (by decide))
  have hmap : ∀ x y z : Fin 4, ({a, b, c} : Set (Fin 4)) = {x, y, z} →
      ({k4CounterexamplePos a, k4CounterexamplePos b, k4CounterexamplePos c} : Set ℍ) =
      {k4CounterexamplePos x, k4CounterexamplePos y, k4CounterexamplePos z} := by
    intro x y z h
    simpa [Set.image_insert_eq, Set.image_singleton] using congrArg (k4CounterexamplePos '' ·) h
  rcases hcases with h | h | h | h
  · have hnc0 := nonCollinearH_iff_cross2D_ne_zero.mpr
      (k4Counterexample_cross2D_ne 0 1 2 (by decide) (by decide) (by decide))
    rw [triangle_eq_of_set_eq hnc1 hnc0 (hmap 0 1 2 h)]
    linarith [k4Counterexample_area_012, Real.pi_pos]
  · have hnc0 := nonCollinearH_iff_cross2D_ne_zero.mpr
      (k4Counterexample_cross2D_ne 3 0 1 (by decide) (by decide) (by decide))
    rw [triangle_eq_of_set_eq hnc1 hnc0 (hmap 3 0 1 h)]
    exact k4Counterexample_area_301
  · have hnc0 := nonCollinearH_iff_cross2D_ne_zero.mpr
      (k4Counterexample_cross2D_ne 3 0 2 (by decide) (by decide) (by decide))
    rw [triangle_eq_of_set_eq hnc1 hnc0 (hmap 3 0 2 h)]
    exact k4Counterexample_area_302
  · have hnc0 := nonCollinearH_iff_cross2D_ne_zero.mpr
      (k4Counterexample_cross2D_ne 3 1 2 (by decide) (by decide) (by decide))
    rw [triangle_eq_of_set_eq hnc1 hnc0 (hmap 3 1 2 h)]
    exact k4Counterexample_area_312

/-! ### 3. Theorem 1 (`thm:all-max-planar-have-small-ve-res`) -/

/-- **Theorem 1 (`thm:all-max-planar-have-small-ve-res`, `main.tex:114-121`)**:
There exists an absolute constant `C > 0` such that every straight-line planar hyperbolic drawing
of any `n`-vertex maximal planar graph (`n ≥ 4`) has vertex-edge resolution at most `C / √n`. -/
theorem theorem_all_max_planar_have_small_ve_res :
    ∃ C > 0, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (p : V → ℍ),
      4 ≤ Fintype.card V → G.IsMaximalPlanarGraph → IsHyperbolicPlanarDrawing G p →
      vertexEdgeResolution G p ≤ C / Real.sqrt (Fintype.card V) := by
  refine ⟨40, by norm_num, fun {V} _ G p hn4 hmax hD ↦ ?_⟩
  classical
  by_cases hbig : 53 ≤ Fintype.card V
  · -- Large `n ≥ 53`: Lemma 2 gives a triangular face of area `≤ π / (2n - 5) < 1 / 32`,
    -- and Lemma 5 gives `triangleHeight ≤ √(32π / (2n - 5)) ≤ 40 / √n`.
    obtain ⟨a, b, c, hab, hbc, hca, hnc, harea⟩ :=
      lemma_small_area_triangle G p (by omega) hmax hD
    have hL5 := lemma_height_to_area hnc
    have h2n5_ge : (Fintype.card V : ℝ) ≤ 2 * (Fintype.card V : ℝ) - 5 := by
      have : (5 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 5 ≤ Fintype.card V)
      linarith
    have h2n5_pos : 0 < 2 * (Fintype.card V : ℝ) - 5 := by
      have : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
      linarith
    have harea_lt : (volume (triangle (p a) (p b) (p c))).toReal < 1 / 32 := by
      have h101 : (101 : ℝ) ≤ 2 * (Fintype.card V : ℝ) - 5 := by
        have : (53 : ℝ) ≤ Fintype.card V := by exact_mod_cast hbig
        linarith
      have hpi : π < 3.15 := Real.pi_lt_d2
      have hdiv : π / (2 * (Fintype.card V : ℝ) - 5) < 1 / 32 := by
        rw [div_lt_div_iff₀ h2n5_pos (by norm_num)]
        linarith
      exact harea.trans_lt hdiv
    have hmin_eq : min 1 (triangleHeight (p a) (p b) (p c) ^ 2) =
        triangleHeight (p a) (p b) (p c) ^ 2 := by
      apply min_eq_right
      by_contra hgt
      push Not at hgt
      rw [min_eq_left hgt.le] at hL5
      linarith
    rw [hmin_eq] at hL5
    have hh_sq : triangleHeight (p a) (p b) (p c) ^ 2 ≤ 32 * π / (Fintype.card V : ℝ) := by
      have hposV : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
      have h1 : π / (2 * (Fintype.card V : ℝ) - 5) ≤ π / (Fintype.card V : ℝ) :=
        div_le_div_of_nonneg_left Real.pi_pos.le hposV h2n5_ge
      have h2 : triangleHeight (p a) (p b) (p c) ^ 2 ≤ 32 * (π / (Fintype.card V : ℝ)) := by
        linarith
      rwa [← mul_div_assoc] at h2
    have hve_le_h : vertexEdgeResolution G p ≤ triangleHeight (p a) (p b) (p c) := by
      rw [le_triangleHeight_iff]
      exact ⟨vertexEdgeResolution_le hbc hab.ne hca.ne.symm,
        vertexEdgeResolution_le hca hbc.ne hab.ne.symm,
        vertexEdgeResolution_le hab hca.ne hbc.ne.symm⟩
    have hve_sq : triangleHeight (p a) (p b) (p c) ≤ 40 / Real.sqrt (Fintype.card V) := by
      have hposV : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
      have hsqrt_pos : 0 < Real.sqrt (Fintype.card V) := Real.sqrt_pos.mpr hposV
      rw [le_div_iff₀ hsqrt_pos]
      have hsq : (triangleHeight (p a) (p b) (p c) * Real.sqrt (Fintype.card V)) ^ 2 ≤ 40 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hposV.le]
        have hmul := mul_le_mul_of_nonneg_right hh_sq hposV.le
        rw [div_mul_cancel₀ _ hposV.ne'] at hmul
        linarith [Real.pi_lt_d2]
      nlinarith [triangleHeight_nonneg (p a) (p b) (p c)]
    exact hve_le_h.trans hve_sq
  · -- Small `4 ≤ n ≤ 52`: any vertex `v` outside the outer triangle `(a₀, b₀, c₀)` lies inside
    -- `triangle (p a₀) (p b₀) (p c₀)`, hence within distance `5` of an outer edge.
    obtain ⟨a₀, b₀, c₀, hab₀, hbc₀, hca₀, hnc₀, hencl₀⟩ :=
      exists_outer_triangle_of_maximal_planar hmax hD
    have hex_v : ∃ v : V, v ≠ a₀ ∧ v ≠ b₀ ∧ v ≠ c₀ := by
      by_contra hnone
      push Not at hnone
      have hsub : (Finset.univ : Finset V) ⊆ {a₀, b₀, c₀} := by
        intro v _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : v = a₀
        · exact Or.inl h1
        · by_cases h2 : v = b₀
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (hnone v h1 h2))
      have hle : Fintype.card V ≤ ({a₀, b₀, c₀} : Finset V).card := by
        simpa [Finset.card_univ] using Finset.card_le_card hsub
      have h3 : ({a₀, b₀, c₀} : Finset V).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
      omega
    obtain ⟨v, hva, hvb, hvc⟩ := hex_v
    obtain ⟨I, r, hinc, _⟩ := lemma_inradius hnc₀
    have hclose := exists_two_sides_exp_close_of_mem_triangle hnc₀ hinc (hencl₀ v)
    have hd0 : 0 ≤ dist (p v) I := dist_nonneg
    have hexp_le : 5 * Real.exp (-dist (p v) I) ≤ 5 := by
      have : Real.exp (-dist (p v) I) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hve_le5 : vertexEdgeResolution G p ≤ 5 := by
      rcases hclose with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (vertexEdgeResolution_le hab₀ hva hvb).trans (h1.trans hexp_le)
      · exact (vertexEdgeResolution_le hbc₀ hvb hvc).trans (h1.trans hexp_le)
      · exact (vertexEdgeResolution_le hca₀ hvc hva).trans (h1.trans hexp_le)
    have hsqrt_le : Real.sqrt (Fintype.card V) ≤ 8 := by
      have hle64 : (Fintype.card V : ℝ) ≤ 64 := by exact_mod_cast (by omega : Fintype.card V ≤ 64)
      calc Real.sqrt (Fintype.card V) ≤ Real.sqrt 64 := Real.sqrt_le_sqrt hle64
        _ = 8 := by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_pos : 0 < Real.sqrt (Fintype.card V) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < Fintype.card V))
    have h5le : (5 : ℝ) ≤ 40 / Real.sqrt (Fintype.card V) := by
      rw [le_div_iff₀ hsqrt_pos]; linarith
    exact hve_le5.trans h5le

end

end Papers.arxiv_2108_07441
