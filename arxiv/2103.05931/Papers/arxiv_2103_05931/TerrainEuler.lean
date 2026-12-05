module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Inkulu, A. Singh, "Vertex Fault-Tolerant
   Spanners for Weighted Points in Polygonal Domains", arXiv:2103.05931,
   https://arxiv.org/abs/2103.05931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05931.TerrainMesh

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euler's Formula for Face-Glued Terrain Triangulations via Vertex Angle Sums

This module proves Euler's planar formula
`M.spt.verts.card + M.tris.card = M.G.edgeFinset.card + 1`
for any `GluedTriangulation T P` unconditionally under standard Lean axioms by double-counting
triangle interior angles (`triAngle_sum_eq_pi`) around every interior vertex (`2π`) and every
boundary vertex (`α_j + β_j`, summing to `(k - 2)π`), together with the `1`/`2` edge-triangle
incidence relation `3 F = 2 E - k`.
-/

public section

open scoped BigOperators Real

namespace Papers.arxiv_2103_05931

section AngleHelpers

/-- `finNext` as a permutation equivalence of `Fin k`. -/
def finNextEquiv (k : ℕ) : Fin k ≃ Fin k where
  toFun := finNext
  invFun := finPrev
  left_inv := finPrev_next
  right_inv := finNext_prev

/-- For distinct polar angles, `triAngle u v + triAngle v u = 2π`. -/
theorem triAngle_add_symm {u v : ℂ} (h : polarAngle u ≠ polarAngle v) :
    triAngle u v + triAngle v u = 2 * Real.pi := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [triAngle_eq_sub_of_lt hlt, triAngle_eq_add_two_pi_sub_of_le hlt.le]; ring
  · rw [triAngle_eq_add_two_pi_sub_of_le hgt.le, triAngle_eq_sub_of_lt hgt]; ring

/-- If `triAngle u v < 2π` and `π < triAngle u v`, then `orient2D 0 u v < 0`. -/
theorem orient2D_neg_of_pi_lt_triAngle {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h1 : Real.pi < triAngle u v) (h2 : triAngle u v < 2 * Real.pi) :
    orient2D 0 u v < 0 := by
  have hsin : Real.sin (triAngle u v) < 0 := by
    have hsub : Real.sin (triAngle u v - Real.pi) = -Real.sin (triAngle u v) :=
      Real.sin_sub_pi _
    have hpos : 0 < Real.sin (triAngle u v - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith
  rw [sin_triAngle_eq hu hv,
    div_neg_iff] at hsin
  have hden : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  rcases hsin with ⟨_, hbad⟩ | ⟨hneg, _⟩
  · linarith
  · exact hneg

/-- Cyclic telescoping sum of `triAngle` when there is a unique wraparound index `j*`. -/
theorem sum_triAngle_of_unique_wrap {k : ℕ} (u : Fin k → ℂ)
    (hwrap : ∃! j : Fin k, polarAngle (u (finNext j)) ≤ polarAngle (u j)) :
    ∑ j : Fin k, triAngle (u j) (u (finNext j)) = 2 * Real.pi := by
  classical
  obtain ⟨jStar, hjStar, hjStar_uniq⟩ := hwrap
  have hterm : ∀ j : Fin k, triAngle (u j) (u (finNext j)) =
      (polarAngle (u (finNext j)) - polarAngle (u j)) +
        if j = jStar then 2 * Real.pi else 0 := by
    intro j
    by_cases hj : j = jStar
    · subst hj
      simp only [triAngle_eq_add_two_pi_sub_of_le hjStar, ↓reduceIte]; ring
    · have hlt : polarAngle (u j) < polarAngle (u (finNext j)) := by
        by_contra hle; push Not at hle; exact hj (hjStar_uniq j hle)
      simp only [triAngle_eq_sub_of_lt hlt, hj, ↓reduceIte, add_zero]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hshift : ∑ j : Fin k, polarAngle (u (finNext j)) = ∑ j : Fin k, polarAngle (u j) :=
    Equiv.sum_comp (finNextEquiv k) (fun j ↦ polarAngle (u j))
  rw [hshift, sub_self, zero_add]
  simp

/-- Strictly increasing polar angles on `Fin d` (`d ≥ 2`) have a unique wraparound at `d - 1`. -/
theorem sum_triAngle_of_strictMono {d : ℕ} (hd : 2 ≤ d) (u : Fin d → ℂ)
    (hmono : ∀ i j : Fin d, i < j → polarAngle (u i) < polarAngle (u j)) :
    ∑ i : Fin d, triAngle (u i) (u (finNext i)) = 2 * Real.pi := by
  refine sum_triAngle_of_unique_wrap u ⟨⟨d - 1, by omega⟩, ?_, fun j hj ↦ ?_⟩
  · have hfn : finNext (⟨d - 1, by omega⟩ : Fin d) = ⟨0, by omega⟩ := by
      ext; rw [finNext_val]; simp [Nat.sub_add_cancel (by omega : 1 ≤ d)]
    dsimp only; rw [hfn]
    exact (hmono ⟨0, by omega⟩ ⟨d - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))).le
  · by_contra hne
    have hj_lt : j.1 + 1 < d := by
      have := j.2; have : j.1 ≠ d - 1 := fun h ↦ hne (Fin.ext h); omega
    have hfn : finNext j = ⟨j.1 + 1, hj_lt⟩ := by
      ext; rw [finNext_val, Nat.mod_eq_of_lt hj_lt]
    have hlt := hmono j (finNext j) (by rw [hfn]; exact Fin.mk_lt_mk.mpr (by omega))
    dsimp only at hj; linarith

/-- If `triAngle u w < triAngle u y` for nonzero vectors `u, w, y`, then
`triAngle w y = triAngle u y - triAngle u w`. -/
private lemma triAngle_sub_eq_of_lt {u w y : ℂ} (hu : u ≠ 0) (hw : w ≠ 0) (hy : y ≠ 0)
    (hlt : triAngle u w < triAngle u y) :
    triAngle w y = triAngle u y - triAngle u w := by
  have hexp : Complex.exp ((triAngle w y : ℂ) * Complex.I) =
      Complex.exp (((triAngle u y - triAngle u w : ℝ) : ℂ) * Complex.I) := by
    rw [show (((triAngle u y - triAngle u w : ℝ) : ℂ) * Complex.I) =
        (triAngle u y : ℂ) * Complex.I - (triAngle u w : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_sub, cexp_triAngle hw hy, cexp_triAngle hu hy, cexp_triAngle hu hw]
    have hnu : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
    have hny : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)
    have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
    field_simp [hu, hy, hw, hnu, hny, hnw]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk_r : triAngle w y = triAngle u y - triAngle u w + k * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, add_zero, zero_mul, sub_zero] at him
    linarith
  have hr1 := triAngle_mem_Ioc w y
  have hr2 := triAngle_mem_Ioc u y
  have hr3 := triAngle_mem_Ioc u w
  have hk0 : k = 0 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hlt' | hgt'
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt'
      nlinarith [hr1.1, hr2.2, hr3.1, Real.pi_pos]
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt'
      nlinarith [hr1.2, hlt, Real.pi_pos]
  rw [hk_r, hk0]; simp

end AngleHelpers

section VertexAngleSum

variable {T : PolyhedralTerrain} {P : Finset ↥T.surface} (M : GluedTriangulation T P)

/-- Interior angle of triangle `τ` at vertex `v` (defined canonically via the unique CCW triple
`(v, x, y)` representing `τ`). -/
noncomputable def triAngleAt (τ : Finset ↥M.spt.verts) (v : ↥M.spt.verts) : ℝ := by
  classical
  exact if h : ∃ x y : ↥M.spt.verts, τ = {v, x, y} ∧ IsEmptyTri M.G v x y then
    let x := Classical.choose h
    let y := Classical.choose (Classical.choose_spec h)
    triAngle (x.1 - v.1) (y.1 - v.1)
  else 0

/-- Canonical evaluation of `triAngleAt` on any CCW representation `{v, x, y}`. -/
theorem triAngleAt_eq {τ : Finset ↥M.spt.verts} {v x y : ↥M.spt.verts}
    (hτ : τ = {v, x, y}) (he : IsEmptyTri M.G v x y) :
    triAngleAt M τ v = triAngle (x.1 - v.1) (y.1 - v.1) := by
  classical
  have hex : ∃ x' y' : ↥M.spt.verts, τ = {v, x', y'} ∧ IsEmptyTri M.G v x' y' := ⟨x, y, hτ, he⟩
  simp only [triAngleAt, hex, ↓reduceDIte]
  set x' := Classical.choose hex
  set y' := Classical.choose (Classical.choose_spec hex)
  have hspec : τ = {v, x', y'} ∧ IsEmptyTri M.G v x' y' :=
    Classical.choose_spec (Classical.choose_spec hex)
  have hvx' : v ≠ x' := M.G.ne_of_adj hspec.2.adj_ab
  have hyv' : y' ≠ v := M.G.ne_of_adj hspec.2.adj_ca
  have hx'_in : x' ∈ ({v, x, y} : Finset _) := by rw [← hτ, hspec.1]; simp
  have hy'_in : y' ∈ ({v, x, y} : Finset _) := by rw [← hτ, hspec.1]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'_in hy'_in
  have hx'_xy : x' = x ∨ x' = y := hx'_in.resolve_left hvx'.symm
  have hy'_xy : y' = x ∨ y' = y := hy'_in.resolve_left hyv'
  rcases hx'_xy with hx1 | hx1 <;> rcases hy'_xy with hy1 | hy1
  · exact absurd (hx1.trans hy1.symm) (M.G.ne_of_adj hspec.2.adj_bc)
  · change triAngle (x'.1 - v.1) (y'.1 - v.1) = _; rw [hx1, hy1]
  · exfalso
    have h1 := he.orient_pos; have h2 := hspec.2.orient_pos
    rw [hx1, hy1, orient2D_swap] at h2; linarith
  · exact absurd (hx1.trans hy1.symm) (M.G.ne_of_adj hspec.2.adj_bc)

/-- Every triangle `τ ∈ M.tris` has `3` vertices and angle sum `π`. -/
theorem sum_triAngleAt_eq_pi {τ : Finset ↥M.spt.verts} (hτ : τ ∈ M.tris) :
    ∑ v ∈ τ, triAngleAt M τ v = Real.pi := by
  obtain ⟨a, b, c, rfl, he⟩ := M.tri_spec τ hτ
  have hab : a ≠ b := M.G.ne_of_adj he.adj_ab
  have hbc : b ≠ c := M.G.ne_of_adj he.adj_bc
  have hca : c ≠ a := M.G.ne_of_adj he.adj_ca
  have ha_not : a ∉ ({b, c} : Finset _) := by simp [hab, hca.symm]
  have hb_not : b ∉ ({c} : Finset _) := by simp [hbc]
  rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton]
  have h1 := triAngleAt_eq M (τ := {a, b, c}) rfl he
  have h2 := triAngleAt_eq M (τ := {a, b, c}) (by ext w; simp; tauto) he.cyclic
  have h3 := triAngleAt_eq M (τ := {a, b, c}) (by ext w; simp; tauto) he.cyclic.cyclic
  rw [h1, h2, h3, ← add_assoc]
  exact triAngle_sum_eq_pi he.orient_pos

/-- Around any vertex `v`, `u ↦ polarAngle (u - v)` is injective on `M.G.neighborFinset v`. -/
private lemma polarAngle_injOn_neighbors [DecidableRel M.G.Adj] (v : ↥M.spt.verts) :
    Set.InjOn (fun u : ↥M.spt.verts ↦ polarAngle (u.1 - v.1)) (M.G.neighborFinset v : Set _) := by
  classical
  intro u₁ hu₁ u₂ hu₂ hθ
  dsimp only at hθ
  have hadj1 : M.G.Adj v u₁ := (M.G.mem_neighborFinset v u₁).mp hu₁
  have hadj2 : M.G.Adj v u₂ := (M.G.mem_neighborFinset v u₂).mp hu₂
  have h1ne : u₁.1 - v.1 ≠ 0 := sub_ne_zero.mpr fun h ↦ M.G.ne_of_adj hadj1 (Subtype.ext h.symm)
  have h2ne : u₂.1 - v.1 ≠ 0 := sub_ne_zero.mpr fun h ↦ M.G.ne_of_adj hadj2 (Subtype.ext h.symm)
  have hn1 : 0 < ‖u₁.1 - v.1‖ := norm_pos_iff.mpr h1ne
  have hn2 : 0 < ‖u₂.1 - v.1‖ := norm_pos_iff.mpr h2ne
  have hcos : (u₁.1 - v.1).re / ‖u₁.1 - v.1‖ = (u₂.1 - v.1).re / ‖u₂.1 - v.1‖ := by
    rw [← cos_polarAngle h1ne, ← cos_polarAngle h2ne, hθ]
  have hsin : (u₁.1 - v.1).im / ‖u₁.1 - v.1‖ = (u₂.1 - v.1).im / ‖u₂.1 - v.1‖ := by
    rw [← sin_polarAngle _, ← sin_polarAngle _, hθ]
  have hvec : u₁.1 - v.1 = (‖u₁.1 - v.1‖ / ‖u₂.1 - v.1‖) • (u₂.1 - v.1) := by
    apply Complex.ext
    · rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      have := (div_eq_div_iff hn1.ne' hn2.ne').mp hcos
      field_simp [hn2.ne']; linarith
    · rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero]
      have := (div_eq_div_iff hn1.ne' hn2.ne').mp hsin
      field_simp [hn2.ne']; linarith
  rcases lt_trichotomy ‖u₁.1 - v.1‖ ‖u₂.1 - v.1‖ with hlt | heq | hgt
  · exfalso
    set r := ‖u₁.1 - v.1‖ / ‖u₂.1 - v.1‖
    have hu1_in : u₁.1 ∈ openSegment ℝ v.1 u₂.1 := by
      rw [openSegment_eq_image]
      refine ⟨r, ⟨div_pos hn1 hn2, (div_lt_one hn2).mpr hlt⟩, ?_⟩
      dsimp only
      have hadd := congrArg (· + v.1) hvec
      simp only [sub_add_cancel] at hadd
      rw [hadd]; module
    exact M.adm.no_vert_in_openEdge v u₂ u₁ hadj2 hu1_in
  · rw [heq, div_self hn2.ne', one_smul] at hvec
    exact Subtype.ext (sub_left_inj.mp hvec)
  · exfalso
    set r := ‖u₂.1 - v.1‖ / ‖u₁.1 - v.1‖
    have hinv : u₂.1 - v.1 = r • (u₁.1 - v.1) := by
      rw [hvec, smul_smul]; dsimp only [r]
      have : ‖u₂.1 - v.1‖ / ‖u₁.1 - v.1‖ * (‖u₁.1 - v.1‖ / ‖u₂.1 - v.1‖) = 1 := by
        field_simp [hn1.ne', hn2.ne']
      rw [this, one_smul]
    have hu2_in : u₂.1 ∈ openSegment ℝ v.1 u₁.1 := by
      rw [openSegment_eq_image]
      refine ⟨r, ⟨div_pos hn2 hn1, (div_lt_one hn1).mpr hgt⟩, ?_⟩
      dsimp only
      have hadd := congrArg (· + v.1) hinv
      simp only [sub_add_cancel] at hadd
      rw [hadd]; module
    exact M.adm.no_vert_in_openEdge v u₁ u₂ hadj1 hu2_in

/-- Any empty triangle `{v, e i, y}` at vertex `v` must have `y = e (finNext i)` in the
polar-angle-sorted neighbor list `e` of `v`. -/
private lemma left_tri_neighbor_eq_finNext [DecidableRel M.G.Adj] (v : ↥M.spt.verts)
    {d : ℕ} (e : Fin d ≃ ↥(M.G.neighborFinset v))
    (he_mono : ∀ i j : Fin d, i < j →
      polarAngle ((e i).1.1 - v.1) < polarAngle ((e j).1.1 - v.1))
    {i : Fin d} {y : ↥M.spt.verts} (htri : IsEmptyTri M.G v (e i).1 y) :
    y = (e (finNext i)).1 := by
  classical
  have hyN : y ∈ M.G.neighborFinset v := (M.G.mem_neighborFinset v y).mpr htri.adj_ca.symm
  let j : Fin d := e.symm ⟨y, hyN⟩
  have hy_eq : (e j).1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hyN⟩)
  by_contra hne
  have hj_ne_fn : j ≠ finNext i := fun h ↦ hne (by rw [← hy_eq, h])
  have hi_ne_j : i ≠ j := fun h ↦ M.G.ne_of_adj htri.adj_bc (by rw [← hy_eq, h])
  have hlt_iff : ∀ a b : Fin d,
      polarAngle ((e a).1.1 - v.1) < polarAngle ((e b).1.1 - v.1) ↔ a < b := by
    intro a b; constructor
    · intro h; rcases lt_trichotomy a b with h1 | rfl | h3
      · exact h1
      · exact absurd h (lt_irrefl _)
      · exact absurd (he_mono b a h3) (not_lt.mpr h.le)
    · exact he_mono a b
  set u := (e i).1
  set w := (e (finNext i)).1
  have hd2 : 2 ≤ d := by
    have := i.2; have := j.2; have : i.1 ≠ j.1 := fun h ↦ hi_ne_j (Fin.ext h); omega
  have hθ_uy : polarAngle (u.1 - v.1) ≠ polarAngle (y.1 - v.1) := fun h ↦
    hi_ne_j (by
      have := polarAngle_injOn_neighbors M v (e i).2 hyN h
      exact e.injective (Subtype.ext (by rw [← hy_eq] at this; exact this)))
  have hθ_wu : polarAngle (w.1 - v.1) ≠ polarAngle (u.1 - v.1) := fun h ↦
    finNext_ne_self hd2 i (e.injective (Subtype.ext
      (polarAngle_injOn_neighbors M v (e (finNext i)).2 (e i).2 h)))
  have hw_between : triAngle (u.1 - v.1) (w.1 - v.1) < triAngle (u.1 - v.1) (y.1 - v.1) := by
    rw [triAngle_lt_iff_cyclic hθ_uy hθ_wu, ← hy_eq]
    simp only [u, w, hlt_iff, Fin.lt_def]
    have hi_lt := i.2; have hj_lt := j.2
    have hne_ij : i.1 ≠ j.1 := fun h ↦ hi_ne_j (Fin.ext h)
    have hne_fj : (finNext i).1 ≠ j.1 := fun h ↦ hj_ne_fn (Fin.ext h.symm)
    by_cases hlast : i.1 + 1 = d
    · have hf0 : (finNext i).1 = 0 := by rw [finNext_val, hlast, Nat.mod_self]
      right; omega
    · have hf1 : (finNext i).1 = i.1 + 1 := by
        rw [finNext_val]; exact Nat.mod_eq_of_lt (by omega)
      rcases lt_or_gt_of_ne hne_ij with hlt | hgt
      · left; omega
      · right; omega
  have hori_0 : 0 < orient2D 0 (u.1 - v.1) (y.1 - v.1) := by
    simpa [orient2D_def] using htri.orient_pos
  have hlt_pi := (triAngle_mem_Ioo_of_orient_pos hori_0).2
  have hu0 : u.1 - v.1 ≠ 0 := fun h ↦ by rw [h] at hori_0; simp at hori_0
  have hy0 : y.1 - v.1 ≠ 0 := fun h ↦ by rw [h] at hori_0; simp at hori_0
  have hw_adj : M.G.Adj v w := (M.G.mem_neighborFinset v w).mp (e (finNext i)).2
  have hw0 : w.1 - v.1 ≠ 0 := sub_ne_zero.mpr fun h ↦ M.G.ne_of_adj hw_adj (Subtype.ext h.symm)
  have hw_pos := (triAngle_mem_Ioc (u.1 - v.1) (w.1 - v.1)).1
  have hori_uw : 0 < orient2D v.1 u.1 w.1 := by
    have hsin := Real.sin_pos_of_pos_of_lt_pi hw_pos (hw_between.trans hlt_pi)
    rw [sin_triAngle_eq hu0 hw0,
      div_pos_iff_of_pos_right (mul_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hw0))] at hsin
    simpa [orient2D_def] using hsin
  have hori_wy : 0 < orient2D v.1 w.1 y.1 := by
    have htr_wy := triAngle_sub_eq_of_lt hu0 hw0 hy0 hw_between
    have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [sin_triAngle_eq hw0 hy0,
      div_pos_iff_of_pos_right (mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hy0))] at hsin
    simpa [orient2D_def] using hsin
  -- For tiny `t ∈ (0, 1)`, `(1 - t) • v + t • w ∈ openTri v u y ∩ segment ℝ v w`!
  have hcont : Continuous (fun t : ℝ ↦ orient2D u.1 y.1 ((1 - t) • v.1 + t • w.1)) :=
    (continuous_orient2D_third u.1 y.1).comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
  have h0_pos : 0 < orient2D u.1 y.1 ((1 - (0 : ℝ)) • v.1 + (0 : ℝ) • w.1) := by
    simp only [sub_zero, one_smul, zero_smul, add_zero]
    have hpos := htri.orient_pos
    rw [orient2D_cyclic v.1 u.1 y.1] at hpos
    exact hpos
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont) 0 h0_pos
  set t := min (r / 2) (1 / 2)
  have ht0 : 0 < t := lt_min (half_pos hr) (by norm_num)
  have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  set q := (1 - t) • v.1 + t • w.1
  have hq_seg : q ∈ segment ℝ v.1 w.1 := by
    rw [segment_eq_image]; exact ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩
  have hq_open : q ∈ openTri v.1 u.1 y.1 := by
    rw [mem_openTri_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [orient2D_affine_third v.1 u.1 v.1 w.1 (1 - t) t (by ring), orient2D_self_outer, mul_zero,
        zero_add]
      exact mul_pos ht0 hori_uw
    · exact hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
        exact (min_le_left _ _).trans_lt (half_lt_self hr))
    · rw [orient2D_affine_third y.1 v.1 v.1 w.1 (1 - t) t (by ring), orient2D_self_right, mul_zero,
        zero_add]
      have : orient2D y.1 v.1 w.1 = orient2D v.1 w.1 y.1 := by
        rw [orient2D_cyclic y.1 v.1 w.1, orient2D_cyclic v.1 w.1 y.1]
      exact mul_pos ht0 (this ▸ hori_wy)
  exact Set.disjoint_left.mp (htri.no_edge_in v w hw_adj) hq_open hq_seg

/-- Cyclic neighbor fan at an interior vertex `v ∉ ∂D`: every slot `i : Fin N.card` gives an empty
triangle `{v, e i, e (finNext i)} ∈ M.tris`, and every incident triangle has this form. -/
private lemma interior_fan_spec [DecidableRel M.G.Adj] {v : ↥M.spt.verts}
    (hv_int : v.1 ∉ T.base.outer.boundary) :
    let N := M.G.neighborFinset v
    ∃ (e : Fin N.card ≃ ↥N),
      (∀ i₁ i₂ : Fin N.card, i₁ < i₂ →
        polarAngle ((e i₁).1.1 - v.1) < polarAngle ((e i₂).1.1 - v.1)) ∧
      2 ≤ N.card ∧
      (∀ i : Fin N.card,
        ({v, (e i).1, (e (finNext i)).1} : Finset _) ∈ M.tris ∧
        IsEmptyTri M.G v (e i).1 (e (finNext i)).1) ∧
      (∀ τ ∈ M.tris, v ∈ τ →
        ∃ i : Fin N.card, τ = {v, (e i).1, (e (finNext i)).1}) := by
  set N := M.G.neighborFinset v
  obtain ⟨e, he_mono⟩ := exists_sorted_by_key N (fun u ↦ polarAngle (u.1 - v.1))
    (polarAngle_injOn_neighbors M v)
  have hN_ge2 : 2 ≤ N.card := by
    have hv_cov := M.tris_cover ▸ M.spt.verts_sub v.1 v.2
    obtain ⟨τ, hτ, hv_τ⟩ := Set.mem_iUnion₂.mp hv_cov
    obtain ⟨a, b, c, rfl, htri⟩ := M.tri_spec τ hτ
    have hv_cl : v.1 ∈ closedTri a.1 b.1 c.1 := (triClosed_eq_closedTri htri.orient_pos) ▸ hv_τ
    have hv_not_o : v.1 ∉ openTri a.1 b.1 c.1 := htri.no_vert_in v
    have hv_in : v = a ∨ v = b ∨ v = c := by
      have hseg_end : ∀ {x y : ↥M.spt.verts}, M.G.Adj x y → v.1 ∈ segment ℝ x.1 y.1 →
          v = x ∨ v = y := by
        intro x y hxy hseg
        rw [segment_eq_image] at hseg; obtain ⟨t, ⟨ht0, ht1⟩, ht_eq⟩ := hseg; dsimp only at ht_eq
        rcases eq_or_lt_of_le ht0 with rfl | ht0'
        · exact Or.inl (Subtype.ext (by simpa using ht_eq.symm))
        · rcases eq_or_lt_of_le ht1 with rfl | ht1'
          · exact Or.inr (Subtype.ext (by simpa using ht_eq.symm))
          · exact absurd (by rw [openSegment_eq_image]; exact ⟨t, ⟨ht0', ht1'⟩, ht_eq⟩)
              (M.adm.no_vert_in_openEdge x y v hxy)
      rcases mem_sides_of_mem_closedTri_not_openTri htri.orient_pos hv_cl hv_not_o with h | h | h
      · rcases hseg_end htri.adj_ab h with rfl | rfl <;> tauto
      · rcases hseg_end htri.adj_bc h with rfl | rfl <;> tauto
      · rcases hseg_end htri.adj_ca h with rfl | rfl <;> tauto
    have hpair : ∃ x y : ↥M.spt.verts, x ≠ y ∧ x ∈ N ∧ y ∈ N := by
      rcases hv_in with rfl | rfl | rfl
      · exact ⟨b, c, M.G.ne_of_adj htri.adj_bc, (M.G.mem_neighborFinset _ _).mpr htri.adj_ab,
          (M.G.mem_neighborFinset _ _).mpr htri.adj_ca.symm⟩
      · exact ⟨a, c, (M.G.ne_of_adj htri.adj_ca).symm,
          (M.G.mem_neighborFinset _ _).mpr htri.adj_ab.symm,
          (M.G.mem_neighborFinset _ _).mpr htri.adj_bc⟩
      · exact ⟨a, b, M.G.ne_of_adj htri.adj_ab, (M.G.mem_neighborFinset _ _).mpr htri.adj_ca,
          (M.G.mem_neighborFinset _ _).mpr htri.adj_bc.symm⟩
    obtain ⟨x, y, hxy, hxN, hyN⟩ := hpair
    calc 2 = ({x, y} : Finset _).card := (Finset.card_pair hxy).symm
      _ ≤ N.card := Finset.card_le_card (by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption)
  have hleft_all : ∀ i : Fin N.card,
      ({v, (e i).1, (e (finNext i)).1} : Finset _) ∈ M.tris ∧
      IsEmptyTri M.G v (e i).1 (e (finNext i)).1 := by
    intro i
    have hadj : M.G.Adj v (e i).1 := (M.G.mem_neighborFinset v (e i).1).mp (e i).2
    have hnot_bd : ¬ segment ℝ v.1 (e i).1.1 ⊆ T.base.outer.boundary := fun h ↦
      hv_int (h (left_mem_segment ℝ _ _))
    obtain ⟨c, hc_m, hc_e⟩ := (M.left_tri_iff v (e i).1 hadj).mpr (fun ⟨h, _⟩ ↦ hnot_bd h)
    have hc_eq : c = (e (finNext i)).1 := left_tri_neighbor_eq_finNext M v e he_mono hc_e
    subst hc_eq; exact ⟨hc_m, hc_e⟩
  refine ⟨e, he_mono, hN_ge2, hleft_all, fun τ hτ_m hv_τ ↦ ?_⟩
  obtain ⟨a, b, c, rfl, htri⟩ := M.tri_spec τ hτ_m
  have hex_vw : ∃ x y : ↥M.spt.verts, ({a, b, c} : Finset _) = {v, x, y} ∧
      IsEmptyTri M.G v x y := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_τ
    rcases hv_τ with rfl | rfl | rfl
    · exact ⟨b, c, rfl, htri⟩
    · exact ⟨c, a, by ext w; simp; tauto, htri.cyclic⟩
    · exact ⟨a, b, by ext w; simp; tauto, htri.cyclic.cyclic⟩
  obtain ⟨x, y, hτ_eq, hxy⟩ := hex_vw
  have hxN : x ∈ N := (M.G.mem_neighborFinset v x).mpr hxy.adj_ab
  let i := e.symm ⟨x, hxN⟩
  have hxi : (e i).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxN⟩)
  have hy_eq : y = (e (finNext i)).1 :=
    left_tri_neighbor_eq_finNext M v e he_mono (hxi.symm ▸ hxy)
  exact ⟨i, by rw [hτ_eq, hxi, hy_eq]⟩

/-- Sum of incident triangle angles at an interior vertex equals `2π`. -/
private lemma sum_triAngleAt_interior {v : ↥M.spt.verts}
    (hv_int : v.1 ∉ T.base.outer.boundary) :
    ∑ τ ∈ M.tris.filter (fun τ ↦ v ∈ τ), triAngleAt M τ v = 2 * Real.pi := by
  classical
  set N := M.G.neighborFinset v
  obtain ⟨e, he_mono, hN_ge2, hleft_all, hcov⟩ := interior_fan_spec M hv_int
  let φ : Fin N.card → Finset ↥M.spt.verts := fun i ↦ {v, (e i).1, (e (finNext i)).1}
  have hφ_bij : ∑ i : Fin N.card, triAngleAt M (φ i) v =
      ∑ τ ∈ M.tris.filter (fun τ ↦ v ∈ τ), triAngleAt M τ v := by
    refine Finset.sum_nbij φ (fun i _ ↦ Finset.mem_filter.mpr ⟨(hleft_all i).1, by simp [φ]⟩)
      (fun i₁ _ i₂ _ hφ ↦ ?_) (fun τ hτ ↦ ?_) (fun _ _ ↦ rfl)
    · have he1 := (hleft_all i₁).2; have he2 := (hleft_all i₂).2
      have h1in : (e i₁).1 ∈ ({v, (e i₂).1, (e (finNext i₂)).1} : Finset _) := by
        change (e i₁).1 ∈ φ i₂; rw [← hφ]; simp [φ]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1in
      have hne_v : (e i₁).1 ≠ v := (M.G.ne_of_adj he1.adj_ab).symm
      rcases h1in.resolve_left hne_v with h1 | h2
      · exact e.injective (Subtype.ext h1)
      · exfalso
        have hfn1_in : (e (finNext i₁)).1 ∈ ({v, (e i₂).1, (e (finNext i₂)).1} : Finset _) := by
          change (e (finNext i₁)).1 ∈ φ i₂; rw [← hφ]; simp [φ]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hfn1_in
        have hfn1_ne_v : (e (finNext i₁)).1 ≠ v := M.G.ne_of_adj he1.adj_ca
        rcases hfn1_in.resolve_left hfn1_ne_v with h3 | h4
        · have h1' := he1.orient_pos; have h2' := he2.orient_pos
          rw [h2, h3, orient2D_swap] at h1'; linarith
        · exact M.G.ne_of_adj he1.adj_bc (h2.trans h4.symm)
    · obtain ⟨hτ_m, hv_τ⟩ := Finset.mem_filter.mp hτ
      obtain ⟨i, hi_eq⟩ := hcov τ hτ_m hv_τ
      exact ⟨i, Finset.mem_univ _, hi_eq.symm⟩
  rw [← hφ_bij]
  have hterm : ∀ i : Fin N.card,
      triAngleAt M (φ i) v = triAngle ((e i).1.1 - v.1) ((e (finNext i)).1.1 - v.1) :=
    fun i ↦ triAngleAt_eq M rfl (hleft_all i).2
  simp_rw [hterm]
  exact sum_triAngle_of_strictMono hN_ge2 (fun i ↦ (e i).1.1 - v.1) he_mono

/-- Cyclic neighbor fan at a boundary vertex `v = M.bdVert j`: `finNext iPrev = iNext`, every
slot `i ≠ iPrev` gives an empty triangle `{v, e i, e (finNext i)} ∈ M.tris`, and every incident
triangle has this form. -/
private lemma boundary_fan_spec [DecidableRel M.G.Adj] (j : Fin M.bdLen) :
    let v := M.bdVert j
    let uNext := M.bdVert (finNext j)
    let uPrev := M.bdVert (finPrev j)
    let N := M.G.neighborFinset v
    ∃ (e : Fin N.card ≃ ↥N),
      (∀ i₁ i₂ : Fin N.card, i₁ < i₂ →
        polarAngle ((e i₁).1.1 - v.1) < polarAngle ((e i₂).1.1 - v.1)) ∧
      2 ≤ N.card ∧
      ∃ (iPrev iNext : Fin N.card),
        (e iPrev).1 = uPrev ∧ (e iNext).1 = uNext ∧
        finNext iPrev = iNext ∧
        (∀ i : Fin N.card, i ≠ iPrev →
          ({v, (e i).1, (e (finNext i)).1} : Finset _) ∈ M.tris ∧
          IsEmptyTri M.G v (e i).1 (e (finNext i)).1) ∧
        (∀ τ ∈ M.tris, v ∈ τ →
          ∃ i : Fin N.card, i ≠ iPrev ∧ τ = {v, (e i).1, (e (finNext i)).1}) := by
  set v := M.bdVert j
  set uNext := M.bdVert (finNext j)
  set uPrev := M.bdVert (finPrev j)
  set N := M.G.neighborFinset v
  obtain ⟨e, he_mono⟩ := exists_sorted_by_key N (fun u ↦ polarAngle (u.1 - v.1))
    (polarAngle_injOn_neighbors M v)
  have huNext_adj : M.G.Adj v uNext := M.bdEdge_adj j
  have huPrev_adj : M.G.Adj v uPrev := by
    have := M.bdEdge_adj (finPrev j); rw [finNext_prev] at this; exact this.symm
  have huNext_N : uNext ∈ N := (M.G.mem_neighborFinset v uNext).mpr huNext_adj
  have huPrev_N : uPrev ∈ N := (M.G.mem_neighborFinset v uPrev).mpr huPrev_adj
  have hnext_ne_prev : uNext ≠ uPrev := by
    intro h
    have heq := congrArg Fin.val (M.bdVert_inj h)
    rw [finNext_val, finPrev_val] at heq
    have hk := M.bdLen_ge; have hj := j.2
    by_cases h0 : j.1 = 0
    · rw [h0] at heq
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
    · by_cases hl : j.1 + 1 = M.bdLen
      · rw [hl, Nat.mod_self] at heq
        have h1 : (j.1 + M.bdLen - 1) % M.bdLen = j.1 - 1 := by
          have : j.1 + M.bdLen - 1 = (j.1 - 1) + M.bdLen := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1] at heq; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at heq
        have h1 : (j.1 + M.bdLen - 1) % M.bdLen = j.1 - 1 := by
          have : j.1 + M.bdLen - 1 = (j.1 - 1) + M.bdLen := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1] at heq; omega
  have hN_ge2 : 2 ≤ N.card := by
    calc 2 = ({uNext, uPrev} : Finset _).card := (Finset.card_pair hnext_ne_prev).symm
      _ ≤ N.card := Finset.card_le_card (fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption)
  let iPrev : Fin N.card := e.symm ⟨uPrev, huPrev_N⟩
  let iNext : Fin N.card := e.symm ⟨uNext, huNext_N⟩
  have hePrev : (e iPrev).1 = uPrev := congrArg Subtype.val (e.apply_symm_apply ⟨uPrev, huPrev_N⟩)
  have heNext : (e iNext).1 = uNext := congrArg Subtype.val (e.apply_symm_apply ⟨uNext, huNext_N⟩)
  -- Boundary half-plane inequalities for all `z ∈ D.outer.region`.
  have hbd_next : segment ℝ v.1 uNext.1 ⊆ T.base.outer.boundary :=
    (M.bdEdge_iff v uNext huNext_adj).mpr ⟨j, rfl⟩
  have hbd_prev : segment ℝ uPrev.1 v.1 ⊆ T.base.outer.boundary := by
    have hadj : M.G.Adj uPrev v := huPrev_adj.symm
    exact (M.bdEdge_iff uPrev v hadj).mpr ⟨finPrev j, by rw [finNext_prev]⟩
  have hori_next_z0 : 0 < orient2D v.1 uNext.1 M.center := M.bdEdge_orient j
  have hori_prev_z0 : 0 < orient2D uPrev.1 v.1 M.center := by
    have := M.bdEdge_orient (finPrev j); rwa [finNext_prev] at this
  have hcz0 : M.center ∈ T.base.outer.region :=
    (T.base.mem_interior_iff_exists_ball.mp M.center_int).elim fun r ⟨hr, hb⟩ ↦
      hb (Metric.mem_ball_self hr)
  have hall_next : ∀ z ∈ T.base.outer.region, 0 ≤ orient2D v.1 uNext.1 z := fun z hz ↦ by
    by_contra hneg; push Not at hneg
    exact (T.base.boundary_edge_one_side (fun h ↦ M.G.ne_of_adj huNext_adj (Subtype.ext h))
      hbd_next).1 M.center hcz0 z hz ⟨hori_next_z0, hneg⟩
  have hall_prev : ∀ z ∈ T.base.outer.region, 0 ≤ orient2D uPrev.1 v.1 z := fun z hz ↦ by
    by_contra hneg; push Not at hneg
    exact (T.base.boundary_edge_one_side (fun h ↦ M.G.ne_of_adj huPrev_adj.symm (Subtype.ext h))
      hbd_prev).1 M.center hcz0 z hz ⟨hori_prev_z0, hneg⟩
  -- Key geometric fact: `finNext iPrev = iNext`!
  have hnext_eq : finNext iPrev = iNext := by
    by_contra hne
    set w := (e (finNext iPrev)).1
    have hw_ne_next : w ≠ uNext := fun h ↦ hne (e.injective (Subtype.ext (h.trans heNext.symm)))
    have hw_ne_prev : w ≠ uPrev := fun h ↦
      finNext_ne_self hN_ge2 iPrev (e.injective (Subtype.ext (h.trans hePrev.symm)))
    have hw_adj : M.G.Adj v w := (M.G.mem_neighborFinset v w).mp (e (finNext iPrev)).2
    have hlt_iff : ∀ a b : Fin N.card,
        polarAngle ((e a).1.1 - v.1) < polarAngle ((e b).1.1 - v.1) ↔ a < b := by
      intro a b; constructor
      · intro h; rcases lt_trichotomy a b with h1 | rfl | h3
        · exact h1
        · exact absurd h (lt_irrefl _)
        · exact absurd (he_mono b a h3) (not_lt.mpr h.le)
      · exact he_mono a b
    have hθ_pn : polarAngle (uPrev.1 - v.1) ≠ polarAngle (uNext.1 - v.1) := fun h ↦
      hnext_ne_prev (polarAngle_injOn_neighbors M v huPrev_N huNext_N h).symm
    have hθ_wp : polarAngle (w.1 - v.1) ≠ polarAngle (uPrev.1 - v.1) := fun h ↦
      hw_ne_prev (polarAngle_injOn_neighbors M v (e (finNext iPrev)).2 huPrev_N h)
    have hw_between : triAngle (uPrev.1 - v.1) (w.1 - v.1) <
        triAngle (uPrev.1 - v.1) (uNext.1 - v.1) := by
      rw [triAngle_lt_iff_cyclic hθ_pn hθ_wp, ← hePrev, ← heNext]
      simp only [w, hlt_iff, Fin.lt_def]
      have hp_lt := iPrev.2; have hn_lt := iNext.2
      have hne_pn : iPrev.1 ≠ iNext.1 := fun h ↦
        hnext_ne_prev (by rw [← heNext, ← hePrev, Fin.ext h])
      have hne_fn : (finNext iPrev).1 ≠ iNext.1 := fun h ↦ hne (Fin.ext h)
      by_cases hlast : iPrev.1 + 1 = N.card
      · have hf0 : (finNext iPrev).1 = 0 := by rw [finNext_val, hlast, Nat.mod_self]
        right; omega
      · have hf1 : (finNext iPrev).1 = iPrev.1 + 1 := by
          rw [finNext_val]; exact Nat.mod_eq_of_lt (by omega)
        rcases lt_or_gt_of_ne hne_pn with hlt | hgt
        · left; omega
        · right; omega
    have hun0 : uNext.1 - v.1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ M.G.ne_of_adj huNext_adj (Subtype.ext h.symm)
    have hup0 : uPrev.1 - v.1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ M.G.ne_of_adj huPrev_adj (Subtype.ext h.symm)
    have hw0 : w.1 - v.1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ M.G.ne_of_adj hw_adj (Subtype.ext h.symm)
    have hθ_wn : polarAngle (w.1 - v.1) ≠ polarAngle (uNext.1 - v.1) := fun h ↦
      hw_ne_next (polarAngle_injOn_neighbors M v (e (finNext iPrev)).2 huNext_N h)
    have hsum1 : triAngle (uPrev.1 - v.1) (w.1 - v.1) + triAngle (w.1 - v.1) (uNext.1 - v.1) =
        triAngle (uPrev.1 - v.1) (uNext.1 - v.1) := by
      linarith [triAngle_sub_eq_of_lt hup0 hw0 hun0 hw_between]
    have hsym1 := triAngle_add_symm hθ_wn
    have hsym2 := triAngle_add_symm hθ_wp
    have hsym3 := triAngle_add_symm hθ_pn
    have hgt_2pi : 2 * Real.pi <
        triAngle (uNext.1 - v.1) (w.1 - v.1) + triAngle (w.1 - v.1) (uPrev.1 - v.1) := by
      have hpos := (triAngle_mem_Ioc (uNext.1 - v.1) (uPrev.1 - v.1)).1
      linarith
    have hlt_2pi_1 : triAngle (uNext.1 - v.1) (w.1 - v.1) < 2 * Real.pi := by
      have := (triAngle_mem_Ioc (w.1 - v.1) (uNext.1 - v.1)).1; linarith
    have hlt_2pi_2 : triAngle (w.1 - v.1) (uPrev.1 - v.1) < 2 * Real.pi := by
      have := (triAngle_mem_Ioc (uPrev.1 - v.1) (w.1 - v.1)).1; linarith
    by_cases h1 : Real.pi < triAngle (uNext.1 - v.1) (w.1 - v.1)
    · have hneg := orient2D_neg_of_pi_lt_triAngle hun0 hw0 h1 hlt_2pi_1
      have hge := hall_next w.1 (M.spt.verts_sub w.1 w.2)
      have : orient2D 0 (uNext.1 - v.1) (w.1 - v.1) = orient2D v.1 uNext.1 w.1 := by
        simp [orient2D_def]
      linarith
    · have h2 : Real.pi < triAngle (w.1 - v.1) (uPrev.1 - v.1) := by linarith
      have hneg := orient2D_neg_of_pi_lt_triAngle hw0 hup0 h2 hlt_2pi_2
      have hge := hall_prev w.1 (M.spt.verts_sub w.1 w.2)
      have : orient2D 0 (w.1 - v.1) (uPrev.1 - v.1) = orient2D uPrev.1 v.1 w.1 := by
        rw [orient2D_cyclic uPrev.1 v.1 w.1]; simp [orient2D_def]
      linarith
  have hleft_iff_ne : ∀ i : Fin N.card, i ≠ iPrev →
      ({v, (e i).1, (e (finNext i)).1} : Finset _) ∈ M.tris ∧
      IsEmptyTri M.G v (e i).1 (e (finNext i)).1 := by
    intro i hi
    have hadj : M.G.Adj v (e i).1 := (M.G.mem_neighborFinset v (e i).1).mp (e i).2
    have hnot_rev : ¬ (segment ℝ v.1 (e i).1.1 ⊆ T.base.outer.boundary ∧
        orient2D v.1 (e i).1.1 M.center < 0) := by
      rintro ⟨hbd, hneg⟩
      obtain ⟨j', heq⟩ := (M.bdEdge_iff v (e i).1 hadj).mp hbd
      rcases Sym2.eq_iff.mp heq with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
      · have := M.bdEdge_orient j'; rw [← hj1, ← hj2] at this; linarith
      · have hjj : finNext j' = j := M.bdVert_inj hj1.symm
        have hj'_eq : j' = finPrev j := by rw [← hjj, finPrev_next]
        have hei_eq : (e i).1 = uPrev := by rw [hj2, hj'_eq]
        exact hi (e.injective (Subtype.ext (hei_eq.trans hePrev.symm)))
    obtain ⟨c, hc_m, hc_e⟩ := (M.left_tri_iff v (e i).1 hadj).mpr hnot_rev
    have hc_eq : c = (e (finNext i)).1 := left_tri_neighbor_eq_finNext M v e he_mono hc_e
    subst hc_eq; exact ⟨hc_m, hc_e⟩
  refine ⟨e, he_mono, hN_ge2, iPrev, iNext, hePrev, heNext, hnext_eq, hleft_iff_ne,
    fun τ hτ_m hv_τ ↦ ?_⟩
  obtain ⟨a, b, c, rfl, htri⟩ := M.tri_spec τ hτ_m
  have hex_vw : ∃ x y : ↥M.spt.verts, ({a, b, c} : Finset _) = {v, x, y} ∧
      IsEmptyTri M.G v x y := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_τ
    rcases hv_τ with rfl | rfl | rfl
    · exact ⟨b, c, rfl, htri⟩
    · exact ⟨c, a, by ext w; simp; tauto, htri.cyclic⟩
    · exact ⟨a, b, by ext w; simp; tauto, htri.cyclic.cyclic⟩
  obtain ⟨x, y, hτ_eq, hxy⟩ := hex_vw
  have hxN : x ∈ N := (M.G.mem_neighborFinset v x).mpr hxy.adj_ab
  let i := e.symm ⟨x, hxN⟩
  have hxi : (e i).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxN⟩)
  have hi_ne : i ≠ iPrev := by
    intro hEq
    have hx_prev : x = uPrev := by rw [← hxi, hEq, hePrev]
    have hneg_vp : orient2D v.1 uPrev.1 M.center < 0 := by
      rw [orient2D_swap_first]; linarith
    have hbd_vp : segment ℝ v.1 uPrev.1 ⊆ T.base.outer.boundary := by
      rw [segment_symm]; exact hbd_prev
    exact ((M.left_tri_iff v uPrev huPrev_adj).mp ⟨y, hx_prev ▸ (hτ_eq ▸ hτ_m), hx_prev ▸ hxy⟩)
      ⟨hbd_vp, hneg_vp⟩
  have hy_eq : y = (e (finNext i)).1 :=
    left_tri_neighbor_eq_finNext M v e he_mono (hxi.symm ▸ hxy)
  exact ⟨i, hi_ne, by rw [hτ_eq, hxi, hy_eq]⟩

/-- Sum of incident triangle angles at a boundary vertex `M.bdVert j` equals
`triAngle (bdVert (j+1) - bdVert j) (center - bdVert j) +
 triAngle (center - bdVert j) (bdVert (j-1) - bdVert j)`. -/
private lemma sum_triAngleAt_boundary (j : Fin M.bdLen) :
    ∑ τ ∈ M.tris.filter (fun τ ↦ M.bdVert j ∈ τ), triAngleAt M τ (M.bdVert j) =
      triAngle ((M.bdVert (finNext j)).1 - (M.bdVert j).1) (M.center - (M.bdVert j).1) +
        triAngle (M.center - (M.bdVert j).1) ((M.bdVert (finPrev j)).1 - (M.bdVert j).1) := by
  classical
  set v := M.bdVert j
  set uNext := M.bdVert (finNext j)
  set uPrev := M.bdVert (finPrev j)
  set N := M.G.neighborFinset v
  obtain ⟨e, he_mono, hN_ge2, iPrev, iNext, hePrev, heNext, hnext_eq, hleft_iff_ne, hcov⟩ :=
    boundary_fan_spec M j
  have huNext_adj : M.G.Adj v uNext := M.bdEdge_adj j
  have huPrev_adj : M.G.Adj v uPrev := by
    have := M.bdEdge_adj (finPrev j); rw [finNext_prev] at this; exact this.symm
  have huNext_N : uNext ∈ N := (M.G.mem_neighborFinset v uNext).mpr huNext_adj
  have huPrev_N : uPrev ∈ N := (M.G.mem_neighborFinset v uPrev).mpr huPrev_adj
  have hnext_ne_prev : uNext ≠ uPrev := fun h ↦
    finNext_ne_self hN_ge2 iPrev (hnext_eq.trans (e.injective (Subtype.ext
      (heNext.trans (h.trans hePrev.symm)))))
  have hori_next_z0 : 0 < orient2D v.1 uNext.1 M.center := M.bdEdge_orient j
  have hori_prev_z0 : 0 < orient2D uPrev.1 v.1 M.center := by
    have := M.bdEdge_orient (finPrev j); rwa [finNext_prev] at this
  let φ : Fin N.card → Finset ↥M.spt.verts := fun i ↦ {v, (e i).1, (e (finNext i)).1}
  have hφ_bij : ∑ i ∈ Finset.univ.erase iPrev, triAngleAt M (φ i) v =
      ∑ τ ∈ M.tris.filter (fun τ ↦ v ∈ τ), triAngleAt M τ v := by
    refine Finset.sum_nbij φ
      (fun i hi ↦ Finset.mem_filter.mpr ⟨(hleft_iff_ne i (Finset.ne_of_mem_erase hi)).1,
        by simp [φ]⟩)
      (fun i₁ h1 i₂ h2 hφ ↦ ?_) (fun τ hτ ↦ ?_) (fun _ _ ↦ rfl)
    · have he1 := (hleft_iff_ne i₁ (Finset.ne_of_mem_erase h1)).2
      have he2 := (hleft_iff_ne i₂ (Finset.ne_of_mem_erase h2)).2
      have h1in : (e i₁).1 ∈ ({v, (e i₂).1, (e (finNext i₂)).1} : Finset _) := by
        change (e i₁).1 ∈ φ i₂; rw [← hφ]; simp [φ]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1in
      rcases h1in.resolve_left (M.G.ne_of_adj he1.adj_ab).symm with h1' | h2'
      · exact e.injective (Subtype.ext h1')
      · exfalso
        have hfn1_in : (e (finNext i₁)).1 ∈ ({v, (e i₂).1, (e (finNext i₂)).1} : Finset _) := by
          change (e (finNext i₁)).1 ∈ φ i₂; rw [← hφ]; simp [φ]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hfn1_in
        rcases hfn1_in.resolve_left (M.G.ne_of_adj he1.adj_ca) with h3 | h4
        · have h1'' := he1.orient_pos; have h2'' := he2.orient_pos
          rw [h2', h3, orient2D_swap] at h1''; linarith
        · exact M.G.ne_of_adj he1.adj_bc (h2'.trans h4.symm)
    · obtain ⟨hτ_m, hv_τ⟩ := Finset.mem_filter.mp hτ
      obtain ⟨i, hi_ne, hi_eq⟩ := hcov τ hτ_m hv_τ
      exact ⟨i, Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ _⟩, hi_eq.symm⟩
  rw [← hφ_bij]
  have hterm : ∀ i ∈ Finset.univ.erase iPrev,
      triAngleAt M (φ i) v = triAngle ((e i).1.1 - v.1) ((e (finNext i)).1.1 - v.1) :=
    fun i hi ↦ triAngleAt_eq M rfl (hleft_iff_ne i (Finset.ne_of_mem_erase hi)).2
  rw [Finset.sum_congr rfl hterm]
  have hsum_all := sum_triAngle_of_strictMono hN_ge2 (fun i ↦ (e i).1.1 - v.1) he_mono
  have herase := Finset.add_sum_erase Finset.univ
    (fun i : Fin N.card ↦ triAngle ((e i).1.1 - v.1) ((e (finNext i)).1.1 - v.1))
    (Finset.mem_univ iPrev)
  rw [hnext_eq, hePrev, heNext] at herase
  have hθ_pn : polarAngle (uPrev.1 - v.1) ≠ polarAngle (uNext.1 - v.1) := fun h ↦
    hnext_ne_prev (polarAngle_injOn_neighbors M v huPrev_N huNext_N h).symm
  have hsym := triAngle_add_symm hθ_pn
  have hα : triAngle (uNext.1 - v.1) (M.center - v.1) ∈ Set.Ioo 0 Real.pi :=
    triAngle_mem_Ioo_of_orient_pos (by simpa [orient2D_def] using hori_next_z0)
  have hβ : triAngle (M.center - v.1) (uPrev.1 - v.1) ∈ Set.Ioo 0 Real.pi :=
    triAngle_mem_Ioo_of_orient_pos (by
      have : orient2D 0 (M.center - v.1) (uPrev.1 - v.1) = orient2D uPrev.1 v.1 M.center := by
        simp only [orient2D_def, sub_zero, Complex.sub_re, Complex.sub_im]; ring
      linarith)
  have hun0 : uNext.1 - v.1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ M.G.ne_of_adj huNext_adj (Subtype.ext h.symm)
  have hup0 : uPrev.1 - v.1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ M.G.ne_of_adj huPrev_adj (Subtype.ext h.symm)
  have hcz0_ne : M.center - v.1 ≠ 0 := sub_ne_zero.mpr fun h ↦
    Set.disjoint_left.mp T.base.disjoint_interior_boundary (h ▸ M.center_int)
      ((M.bdVert_mem_iff v).mpr ⟨j, rfl⟩)
  have hadd := triAngle_add_of_le hun0 hcz0_ne hup0 (by linarith [hα.2, hβ.2])
  linarith

/-- Sum of boundary-edge central angles around `M.center` equals `2π`. -/
private lemma sum_bdEdge_central_angles :
    ∑ j : Fin M.bdLen,
      triAngle ((M.bdVert j).1 - M.center) ((M.bdVert (finNext j)).1 - M.center) =
      2 * Real.pi := by
  refine sum_triAngle_of_unique_wrap (fun j ↦ (M.bdVert j).1 - M.center) ?_
  have hne : (Finset.univ : Finset (Fin M.bdLen)).Nonempty :=
    ⟨⟨0, by have := M.bdLen_ge; omega⟩, Finset.mem_univ _⟩
  obtain ⟨jMax, _, hjMax⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin M.bdLen ↦ polarAngle ((M.bdVert j).1 - M.center)) hne
  refine ⟨jMax, hjMax (finNext jMax) (Finset.mem_univ _), fun j hj ↦ ?_⟩
  by_contra hne_j
  have hlt_max : polarAngle ((M.bdVert j).1 - M.center) <
      polarAngle ((M.bdVert jMax).1 - M.center) := by
    refine lt_of_le_of_ne (hjMax j (Finset.mem_univ _)) fun hEq ↦ hne_j ?_
    exact M.bdVert_inj (Subtype.ext (T.base.polarAngle_injOn_boundary M.center_int
      ((M.bdVert_mem_iff _).mpr ⟨j, rfl⟩) ((M.bdVert_mem_iff _).mpr ⟨jMax, rfl⟩) hEq))
  have hfn_ne_j : finNext j ≠ j := finNext_ne_self (by have := M.bdLen_ge; omega) j
  have hlt_wrap : polarAngle ((M.bdVert (finNext j)).1 - M.center) <
      polarAngle ((M.bdVert j).1 - M.center) := by
    refine lt_of_le_of_ne hj fun hEq ↦ hfn_ne_j ?_
    exact M.bdVert_inj (Subtype.ext (T.base.polarAngle_injOn_boundary M.center_int
      ((M.bdVert_mem_iff _).mpr ⟨finNext j, rfl⟩) ((M.bdVert_mem_iff _).mpr ⟨j, rfl⟩) hEq))
  -- Then `jMax` lies strictly in the open CCW arc `(bdVert j, bdVert (finNext j))`, so the ray
  -- through `bdVert jMax` crosses `openSegment (bdVert j) (bdVert (finNext j))`, contradiction!
  have hθ_uv : polarAngle ((M.bdVert j).1 - M.center) ≠
      polarAngle ((M.bdVert (finNext j)).1 - M.center) := hlt_wrap.ne'
  have hθ_wu : polarAngle ((M.bdVert jMax).1 - M.center) ≠
      polarAngle ((M.bdVert j).1 - M.center) := hlt_max.ne'
  have hbetween : triAngle ((M.bdVert j).1 - M.center) ((M.bdVert jMax).1 - M.center) <
      triAngle ((M.bdVert j).1 - M.center) ((M.bdVert (finNext j)).1 - M.center) :=
    (triAngle_lt_iff_cyclic hθ_uv hθ_wu).mpr (Or.inr ⟨hlt_wrap, Or.inl hlt_max⟩)
  have hori := M.bdEdge_orient j
  have hori_z0 : 0 < orient2D 0 ((M.bdVert j).1 - M.center)
      ((M.bdVert (finNext j)).1 - M.center) := by
    have : orient2D 0 ((M.bdVert j).1 - M.center) ((M.bdVert (finNext j)).1 - M.center) =
        orient2D (M.bdVert j).1 (M.bdVert (finNext j)).1 M.center := by
      rw [orient2D_cyclic (M.bdVert j).1 (M.bdVert (finNext j)).1 M.center,
        orient2D_cyclic (M.bdVert (finNext j)).1 M.center (M.bdVert j).1]
      simp only [orient2D_def, sub_zero, Complex.sub_re, Complex.sub_im]
    linarith
  have hlt_pi := (triAngle_mem_Ioo_of_orient_pos hori_z0).2
  have hu0 : (M.bdVert j).1 - M.center ≠ 0 := fun h ↦ by rw [h] at hori_z0; simp at hori_z0
  have hv0 : (M.bdVert (finNext j)).1 - M.center ≠ 0 :=
    fun h ↦ by rw [h] at hori_z0; simp at hori_z0
  have hw0 : (M.bdVert jMax).1 - M.center ≠ 0 := sub_ne_zero.mpr fun h ↦
    Set.disjoint_left.mp T.base.disjoint_interior_boundary (h ▸ M.center_int)
      ((M.bdVert_mem_iff _).mpr ⟨jMax, rfl⟩)
  have hw_pos := (triAngle_mem_Ioc ((M.bdVert j).1 - M.center) ((M.bdVert jMax).1 - M.center)).1
  have hori_uw : 0 < orient2D 0 ((M.bdVert j).1 - M.center) ((M.bdVert jMax).1 - M.center) := by
    have hsin := Real.sin_pos_of_pos_of_lt_pi hw_pos (hbetween.trans hlt_pi)
    rw [sin_triAngle_eq hu0 hw0,
      div_pos_iff_of_pos_right (mul_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hw0))] at hsin
    exact hsin
  have hori_wv : 0 < orient2D 0 ((M.bdVert jMax).1 - M.center)
      ((M.bdVert (finNext j)).1 - M.center) := by
    have htr_wv := triAngle_sub_eq_of_lt hu0 hw0 hv0 hbetween
    have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [sin_triAngle_eq hw0 hv0,
      div_pos_iff_of_pos_right (mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hv0))] at hsin
    exact hsin
  set α := orient2D 0 ((M.bdVert jMax).1 - M.center) ((M.bdVert (finNext j)).1 - M.center)
  set β := orient2D 0 ((M.bdVert j).1 - M.center) ((M.bdVert jMax).1 - M.center)
  set t := β / (α + β)
  set q := (1 - t) • (M.bdVert j).1 + t • (M.bdVert (finNext j)).1
  have hq_open : q ∈ openSegment ℝ (M.bdVert j).1 (M.bdVert (finNext j)).1 := by
    rw [openSegment_eq_image]; exact ⟨t, ⟨div_pos hori_uw (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith)⟩, rfl⟩
  have hbd_e : segment ℝ (M.bdVert j).1 (M.bdVert (finNext j)).1 ⊆ T.base.outer.boundary :=
    (M.bdEdge_iff _ _ (M.bdEdge_adj j)).mpr ⟨j, rfl⟩
  have hq_bd : q ∈ T.base.outer.boundary := hbd_e (openSegment_subset_segment ℝ _ _ hq_open)
  have hq_ray : q - M.center =
      (orient2D 0 ((M.bdVert j).1 - M.center) ((M.bdVert (finNext j)).1 - M.center) / (α + β)) •
        ((M.bdVert jMax).1 - M.center) := by
    have hdet : α • ((M.bdVert j).1 - M.center) + β • ((M.bdVert (finNext j)).1 - M.center) =
        orient2D 0 ((M.bdVert j).1 - M.center) ((M.bdVert (finNext j)).1 - M.center) •
          ((M.bdVert jMax).1 - M.center) := by
      apply Complex.ext
      · simp only [α, β, orient2D_def, sub_zero, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]; ring
      · simp only [α, β, orient2D_def, sub_zero, Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]; ring
    have h1mt : 1 - t = α / (α + β) := by
      dsimp [t]; field_simp [(show α + β ≠ 0 by linarith)]; ring
    have hq_sub : q - M.center =
        (1 - t) • ((M.bdVert j).1 - M.center) + t • ((M.bdVert (finNext j)).1 - M.center) := by
      simp only [q]; module
    rw [hq_sub, h1mt]
    have hsc := congrArg (((α + β)⁻¹ : ℝ) • ·) hdet
    simp only [smul_add, smul_smul] at hsc
    simpa only [t, div_eq_inv_mul] using hsc
  have hqw : q = (M.bdVert jMax).1 := T.base.polarAngle_injOn_boundary M.center_int hq_bd
    ((M.bdVert_mem_iff _).mpr ⟨jMax, rfl⟩)
    (by dsimp only; rw [hq_ray]; exact polarAngle_pos_smul (div_pos hori_z0 (by linarith)) hw0)
  exact M.adm.no_vert_in_openEdge (M.bdVert j) (M.bdVert (finNext j)) (M.bdVert jMax)
    (M.bdEdge_adj j) (hqw ▸ hq_open)

/-- **Euler's formula for the face-glued terrain triangulation**:
`|V| + |𝒯| = |E| + 1`. -/
theorem GluedTriangulation.euler_formula (M : GluedTriangulation T P) [DecidableRel M.G.Adj] :
    M.spt.verts.card + M.tris.card = M.G.edgeFinset.card + 1 := by
  -- Step 1: Double-count triangle interior angles to obtain `|𝒯| + k + 2 = 2 |V|`.
  have hsum_tri : ∑ τ ∈ M.tris, ∑ v ∈ τ, triAngleAt M τ v = (M.tris.card : ℝ) * Real.pi := by
    rw [Finset.sum_congr rfl fun τ hτ ↦ sum_triAngleAt_eq_pi M hτ, Finset.sum_const, nsmul_eq_mul]
  have hswap : ∑ τ ∈ M.tris, ∑ v ∈ τ, triAngleAt M τ v =
      ∑ v : ↥M.spt.verts, ∑ τ ∈ M.tris.filter (fun τ ↦ v ∈ τ), triAngleAt M τ v := by
    have h1 : ∀ τ ∈ M.tris, ∑ v ∈ τ, triAngleAt M τ v =
        ∑ v : ↥M.spt.verts, if v ∈ τ then triAngleAt M τ v else 0 := by
      intro τ _; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_filter]
  let bdVerts : Finset ↥M.spt.verts := Finset.univ.image M.bdVert
  have hbdVerts_card : bdVerts.card = M.bdLen := by
    rw [Finset.card_image_of_injective _ M.bdVert_inj, Finset.card_univ, Fintype.card_fin]
  have hbdVerts_mem : ∀ v : ↥M.spt.verts, v ∈ bdVerts ↔ v.1 ∈ T.base.outer.boundary := by
    intro v; simp [bdVerts, M.bdVert_mem_iff]
  have hsplit_V : ∑ v : ↥M.spt.verts, ∑ τ ∈ M.tris.filter (fun τ ↦ v ∈ τ), triAngleAt M τ v =
      (∑ v ∈ bdVerts, ∑ τ ∈ M.tris.filter (fun τ ↦ v ∈ τ), triAngleAt M τ v) +
      (∑ v ∈ Finset.univ \ bdVerts, ∑ τ ∈ M.tris.filter (fun τ ↦ v ∈ τ), triAngleAt M τ v) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hint_sum : ∑ v ∈ Finset.univ \ bdVerts,
      ∑ τ ∈ M.tris.filter (fun τ ↦ v ∈ τ), triAngleAt M τ v =
      ((M.spt.verts.card - M.bdLen : ℕ) : ℝ) * (2 * Real.pi) := by
    have h1 : ∀ v ∈ Finset.univ \ bdVerts,
        ∑ τ ∈ M.tris.filter (fun τ ↦ v ∈ τ), triAngleAt M τ v = 2 * Real.pi := by
      intro v hv
      exact sum_triAngleAt_interior M (fun h ↦ (Finset.mem_sdiff.mp hv).2 ((hbdVerts_mem v).mpr h))
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe, hbdVerts_card]
  have hbd_sum : ∑ v ∈ bdVerts, ∑ τ ∈ M.tris.filter (fun τ ↦ v ∈ τ), triAngleAt M τ v =
      ((M.bdLen : ℝ) - 2) * Real.pi := by
    rw [Finset.sum_image (fun a _ b _ h ↦ M.bdVert_inj h)]
    simp_rw [sum_triAngleAt_boundary M]
    rw [Finset.sum_add_distrib]
    have hshift_β :
        ∑ j : Fin M.bdLen,
          triAngle (M.center - (M.bdVert j).1) ((M.bdVert (finPrev j)).1 - (M.bdVert j).1) =
        ∑ j : Fin M.bdLen,
          triAngle (M.center - (M.bdVert (finNext j)).1)
            ((M.bdVert j).1 - (M.bdVert (finNext j)).1) := by
      have h := Equiv.sum_comp (finNextEquiv M.bdLen)
        (fun j ↦ triAngle (M.center - (M.bdVert j).1)
          ((M.bdVert (finPrev j)).1 - (M.bdVert j).1))
      rw [← h]; refine Finset.sum_congr rfl fun j _ ↦ by simp [finNextEquiv, finPrev_next]
    rw [hshift_β, ← Finset.sum_add_distrib]
    have htri_j : ∀ j : Fin M.bdLen,
        triAngle ((M.bdVert (finNext j)).1 - (M.bdVert j).1) (M.center - (M.bdVert j).1) +
        triAngle (M.center - (M.bdVert (finNext j)).1)
          ((M.bdVert j).1 - (M.bdVert (finNext j)).1) +
        triAngle ((M.bdVert j).1 - M.center) ((M.bdVert (finNext j)).1 - M.center) = Real.pi := by
      intro j
      exact triAngle_sum_eq_pi (M.bdEdge_orient j)
    have hsum_all :
        (∑ j : Fin M.bdLen,
          (triAngle ((M.bdVert (finNext j)).1 - (M.bdVert j).1) (M.center - (M.bdVert j).1) +
           triAngle (M.center - (M.bdVert (finNext j)).1)
             ((M.bdVert j).1 - (M.bdVert (finNext j)).1))) +
        (∑ j : Fin M.bdLen,
          triAngle ((M.bdVert j).1 - M.center) ((M.bdVert (finNext j)).1 - M.center)) =
        (M.bdLen : ℝ) * Real.pi := by
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun j _ ↦ htri_j j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [sum_bdEdge_central_angles M] at hsum_all
    linarith
  have hk_le_V : M.bdLen ≤ M.spt.verts.card := by
    calc M.bdLen = bdVerts.card := hbdVerts_card.symm
      _ ≤ (Finset.univ : Finset ↥M.spt.verts).card := Finset.card_le_univ _
      _ = M.spt.verts.card := by simp
  have hangle_nat : M.tris.card + M.bdLen + 2 = 2 * M.spt.verts.card := by
    have hreal : (M.tris.card : ℝ) * Real.pi =
        ((M.bdLen : ℝ) - 2) * Real.pi +
          (((M.spt.verts.card : ℝ) - M.bdLen) * (2 * Real.pi)) := by
      have hcast : ((M.spt.verts.card - M.bdLen : ℕ) : ℝ) =
          (M.spt.verts.card : ℝ) - (M.bdLen : ℝ) := Nat.cast_sub hk_le_V
      rw [← hsum_tri, hswap, hsplit_V, hbd_sum, hint_sum, hcast]
    have hreal' : (M.tris.card : ℝ) + (M.bdLen : ℝ) + 2 = 2 * (M.spt.verts.card : ℝ) := by
      nlinarith [Real.pi_pos]
    exact_mod_cast hreal'
  -- Step 2: Double-count `(triangle, edge)` incidences: `3 |𝒯| = 2 |E| - k`.
  let bdEdges : Finset (Sym2 ↥M.spt.verts) :=
    Finset.univ.image fun j : Fin M.bdLen ↦ s(M.bdVert j, M.bdVert (finNext j))
  have hbdEdges_sub : bdEdges ⊆ M.G.edgeFinset := by
    intro e he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    exact SimpleGraph.mem_edgeFinset.mpr (M.bdEdge_adj j)
  have hbdEdges_card : bdEdges.card = M.bdLen := by
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact M.bdVert_inj h1
      · exfalso
        have h1' := M.bdVert_inj h1; have h2' := M.bdVert_inj h2
        have hfn2 : finNext (finNext j₂) = j₂ := by rw [← h1', h2']
        have hk := M.bdLen_ge; have hj := j₂.2
        have hv := congrArg Fin.val hfn2
        rw [finNext_val, finNext_val] at hv
        have : ((j₂.1 + 1) % M.bdLen + 1) % M.bdLen = (j₂.1 + 2) % M.bdLen := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [this] at hv
        by_cases hlt : j₂.1 + 2 < M.bdLen
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have : j₂.1 + 2 = (j₂.1 + 2 - M.bdLen) + M.bdLen := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega),
      Finset.card_univ, Fintype.card_fin]
  have hinc_3F : ∑ τ ∈ M.tris, (M.G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ τ).card =
      3 * M.tris.card := by
    have htri3 : ∀ τ ∈ M.tris, (M.G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ τ).card = 3 := by
      intro τ hτ
      obtain ⟨a, b, c, rfl, htri⟩ := M.tri_spec τ hτ
      have hab : a ≠ b := M.G.ne_of_adj htri.adj_ab
      have hbc : b ≠ c := M.G.ne_of_adj htri.adj_bc
      have hca : c ≠ a := M.G.ne_of_adj htri.adj_ca
      have hEq : M.G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ ({a, b, c} : Finset _)) =
          {s(a, b), s(b, c), s(c, a)} := by
        ext e; induction e using Sym2.ind with
        | _ u v =>
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨huv, hall⟩
            have hu : u = a ∨ u = b ∨ u = c := by simpa using hall u (Sym2.mem_mk_left u v)
            have hv : v = a ∨ v = b ∨ v = c := by simpa using hall v (Sym2.mem_mk_right u v)
            have hne := M.G.ne_of_adj huv
            rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
            · exact absurd rfl hne
            · exact Or.inl rfl
            · exact Or.inr (Or.inr Sym2.eq_swap)
            · exact Or.inl Sym2.eq_swap
            · exact absurd rfl hne
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl Sym2.eq_swap)
            · exact absurd rfl hne
          · rintro (h | h | h)
            · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨htri.adj_ab, fun w hw ↦ by
                  rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp⟩
              · exact ⟨htri.adj_ab.symm, fun w hw ↦ by
                  rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp⟩
            · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨htri.adj_bc, fun w hw ↦ by
                  rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp⟩
              · exact ⟨htri.adj_bc.symm, fun w hw ↦ by
                  rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp⟩
            · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨htri.adj_ca, fun w hw ↦ by
                  rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp⟩
              · exact ⟨htri.adj_ca.symm, fun w hw ↦ by
                  rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp⟩
      rw [hEq]
      have h12 : s(a, b) ≠ s(b, c) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hab h1
        · exact hca h1.symm
      have h13 : s(a, b) ≠ s(c, a) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hca h1.symm
        · exact hbc h2
      have h23 : s(b, c) ≠ s(c, a) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hbc h1
        · exact hab h1.symm
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    rw [Finset.sum_congr rfl htri3, Finset.sum_const, smul_eq_mul, mul_comm]
  have hinc_2E : ∑ e ∈ M.G.edgeFinset, (M.tris.filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card =
      2 * M.G.edgeFinset.card - M.bdLen := by
    have hsplit_E : ∑ e ∈ M.G.edgeFinset, (M.tris.filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card =
        (∑ e ∈ bdEdges, (M.tris.filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card) +
        (∑ e ∈ M.G.edgeFinset \ bdEdges, (M.tris.filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hbdEdges_sub]
    have hbd_1 : ∀ e ∈ bdEdges, (M.tris.filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card = 1 := by
      intro e he
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
      have hfilt : M.tris.filter (fun τ ↦ ∀ v ∈ s(M.bdVert j, M.bdVert (finNext j)), v ∈ τ) =
          M.tris.filter (fun τ ↦ M.bdVert j ∈ τ ∧ M.bdVert (finNext j) ∈ τ) := by
        ext τ; simp [Sym2.mem_iff]
      rw [hfilt]
      exact (M.edge_inc_card _ _ (M.bdEdge_adj j)).1
        ((M.bdEdge_iff _ _ (M.bdEdge_adj j)).mpr ⟨j, rfl⟩)
    have hint_2 : ∀ e ∈ M.G.edgeFinset \ bdEdges,
        (M.tris.filter fun τ ↦ ∀ v ∈ e, v ∈ τ).card = 2 := by
      intro e he
      obtain ⟨heE, he_not⟩ := Finset.mem_sdiff.mp he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : M.G.Adj u v := SimpleGraph.mem_edgeFinset.mp heE
        have hfilt : M.tris.filter (fun τ ↦ ∀ w ∈ s(u, v), w ∈ τ) =
            M.tris.filter (fun τ ↦ u ∈ τ ∧ v ∈ τ) := by
          ext τ; simp [Sym2.mem_iff]
        have hnot_bd : ¬ segment ℝ u.1 v.1 ⊆ T.base.outer.boundary := fun hbd ↦ by
          obtain ⟨j, hj⟩ := (M.bdEdge_iff u v huv).mp hbd
          exact he_not (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj.symm⟩)
        rw [hfilt]
        exact (M.edge_inc_card u v huv).2 hnot_bd
    rw [hsplit_E, Finset.sum_congr rfl hbd_1, Finset.sum_congr rfl hint_2, Finset.sum_const,
      Finset.sum_const, smul_eq_mul, smul_eq_mul, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hbdEdges_sub, hbdEdges_card]
    have hk_le_E : M.bdLen ≤ M.G.edgeFinset.card := hbdEdges_card ▸ Finset.card_le_card hbdEdges_sub
    omega
  have hdouble : 3 * M.tris.card = 2 * M.G.edgeFinset.card - M.bdLen := by
    rw [← hinc_3F, ← hinc_2E]
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hk_le_E : M.bdLen ≤ M.G.edgeFinset.card := hbdEdges_card ▸ Finset.card_le_card hbdEdges_sub
  omega

private lemma finNext_iterate_val {k : ℕ} (i : Fin k) (t : ℕ) :
    (finNext^[t] i).1 = (i.1 + t) % k := by
  induction t with
  | zero => exact (Nat.mod_eq_of_lt i.2).symm
  | succ t ih =>
    rw [Function.iterate_succ_apply', finNext_val, ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      add_assoc]

private lemma exists_switch_nat {P : ℕ → Prop} {a b : ℕ} (hab : a < b)
    (ha : P a) (hb : ¬ P b) : ∃ s : ℕ, a ≤ s ∧ s < b ∧ P s ∧ ¬ P (s + 1) := by
  classical
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : P b
    · exact ⟨b, by omega, Nat.lt_succ_self b, h, hb⟩
    · have hab' : a < b := by
        have hne : a ≠ b := fun heq ↦ h (heq ▸ ha)
        omega
      obtain ⟨s, h1, h2, h3, h4⟩ := ih hab' h
      exact ⟨s, h1, Nat.lt_succ_of_lt h2, h3, h4⟩

/-- **Fan-connectivity cut lemma**: if `ℱ ⊆ M.tris` and vertex `v` belongs to both `τ₁ ∈ ℱ` and
`τ₂ ∈ M.tris \ ℱ`, then `v` is incident to an edge `s(v, w)` of `M.G` whose two incident triangles
lie on opposite sides of `ℱ` (one in `ℱ`, one in `M.tris \ ℱ`). -/
theorem GluedTriangulation.exists_cut_edge_at_vertex (M : GluedTriangulation T P)
    {ℱ : Finset (Finset ↥M.spt.verts)} {v : ↥M.spt.verts}
    {τ₁ τ₂ : Finset ↥M.spt.verts} (hτ₁ : τ₁ ∈ ℱ) (hv₁ : v ∈ τ₁)
    (hτ₂ : τ₂ ∈ M.tris \ ℱ) (hv₂ : v ∈ τ₂) (hℱ : ℱ ⊆ M.tris) :
    ∃ w : ↥M.spt.verts, M.G.Adj v w ∧
      ∃ σ₁ ∈ ℱ, ∃ σ₂ ∈ M.tris \ ℱ, v ∈ σ₁ ∧ w ∈ σ₁ ∧ v ∈ σ₂ ∧ w ∈ σ₂ := by
  classical
  set N := M.G.neighborFinset v
  have hτ₁_tri : τ₁ ∈ M.tris := hℱ hτ₁
  obtain ⟨hτ₂_tri, hτ₂_not⟩ := Finset.mem_sdiff.mp hτ₂
  by_cases hv_bd : v.1 ∈ T.base.outer.boundary
  · obtain ⟨j, rfl⟩ := (M.bdVert_mem_iff v).mp hv_bd
    obtain ⟨e, _, hN_ge2, iPrev, iNext, _, _, hnext_eq, hleft_iff_ne, hcov⟩ :=
      boundary_fan_spec M j
    change 2 ≤ N.card at hN_ge2
    let φ : Fin N.card → Finset ↥M.spt.verts := fun i ↦ {M.bdVert j, (e i).1, (e (finNext i)).1}
    obtain ⟨i₁, hi₁_ne, hτ₁_eq⟩ := hcov τ₁ hτ₁_tri hv₁
    obtain ⟨i₂, hi₂_ne, hτ₂_eq⟩ := hcov τ₂ hτ₂_tri hv₂
    let walk : ℕ → Fin N.card := fun t ↦ finNext^[t] iNext
    have hwalk_hit : ∀ i : Fin N.card, i ≠ iPrev →
        ∃ t : ℕ, t < N.card - 1 ∧ walk t = i := by
      intro i hi
      let t := (i.1 + N.card - iNext.1) % N.card
      have ht_lt : t < N.card := Nat.mod_lt _ (by omega)
      have hn_lt : iNext.1 < N.card := iNext.2
      have hwt : walk t = i := by
        apply Fin.ext
        rw [finNext_iterate_val]
        have hi_lt : i.1 < N.card := i.2
        have : (iNext.1 + (i.1 + N.card - iNext.1) % N.card) % N.card = i.1 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hsum : iNext.1 + (i.1 + N.card - iNext.1) = i.1 + N.card := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
        exact this
      have ht_ne : t ≠ N.card - 1 := by
        intro heq
        have hsucc : finNext (walk t) = iNext := by
          apply Fin.ext
          rw [finNext_val, finNext_iterate_val, heq]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hsum : iNext.1 + (N.card - 1) + 1 = iNext.1 + N.card := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hn_lt]
        rw [hwt] at hsucc
        exact hi (finNext_injective (hsucc.trans hnext_eq.symm))
      exact ⟨t, by omega, hwt⟩
    have hwalk_ne_prev : ∀ t : ℕ, t < N.card - 1 → walk t ≠ iPrev := by
      intro t ht heq
      have hfn : walk (t + 1) = iNext := by
        rw [show walk (t + 1) = finNext (walk t) from Function.iterate_succ_apply' _ _ _, heq,
          hnext_eq]
      have hval := congrArg Fin.val hfn
      rw [finNext_iterate_val] at hval
      have hn_lt : iNext.1 < N.card := iNext.2
      by_cases hlt : iNext.1 + (t + 1) < N.card
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have hsum : iNext.1 + (t + 1) = (iNext.1 + (t + 1) - N.card) + N.card := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
    obtain ⟨t₁, ht₁_lt, ht₁_eq⟩ := hwalk_hit i₁ hi₁_ne
    obtain ⟨t₂, ht₂_lt, ht₂_eq⟩ := hwalk_hit i₂ hi₂_ne
    have h1_in : φ (walk t₁) ∈ ℱ := by dsimp only [φ]; rw [ht₁_eq, ← hτ₁_eq]; exact hτ₁
    have h2_out : φ (walk t₂) ∉ ℱ := by dsimp only [φ]; rw [ht₂_eq, ← hτ₂_eq]; exact hτ₂_not
    have ht_ne : t₁ ≠ t₂ := fun h ↦ h2_out (h ▸ h1_in)
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · obtain ⟨s, _, hs_lt, hs_in, hs_out⟩ := exists_switch_nat (P := fun t ↦ φ (walk t) ∈ ℱ)
        hlt h1_in h2_out
      have hs1_ne : walk (s + 1) ≠ iPrev := hwalk_ne_prev (s + 1) (by omega)
      have hws : walk (s + 1) = finNext (walk s) := Function.iterate_succ_apply' _ _ _
      refine ⟨(e (walk (s + 1))).1, (M.G.mem_neighborFinset _ _).mp (e (walk (s + 1))).2,
        φ (walk s), hs_in, φ (walk (s + 1)),
        Finset.mem_sdiff.mpr ⟨(hleft_iff_ne _ hs1_ne).1, hs_out⟩,
        Finset.mem_insert_self _ _,
        (by
          dsimp only [φ]; rw [hws]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
        Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    · obtain ⟨s, _, hs_lt, hs_out, hs_in_not⟩ := exists_switch_nat (P := fun t ↦ φ (walk t) ∉ ℱ)
        hgt h2_out (not_not.mpr h1_in)
      have hs_in : φ (walk (s + 1)) ∈ ℱ := not_not.mp hs_in_not
      have hs_ne : walk s ≠ iPrev := hwalk_ne_prev s (by omega)
      have hws : walk (s + 1) = finNext (walk s) := Function.iterate_succ_apply' _ _ _
      refine ⟨(e (walk (s + 1))).1, (M.G.mem_neighborFinset _ _).mp (e (walk (s + 1))).2,
        φ (walk (s + 1)), hs_in, φ (walk s),
        Finset.mem_sdiff.mpr ⟨(hleft_iff_ne _ hs_ne).1, hs_out⟩,
        Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        Finset.mem_insert_self _ _,
        (by
          dsimp only [φ]; rw [hws]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
  · obtain ⟨e, _, hN_ge2, hleft_all, hcov⟩ := interior_fan_spec M hv_bd
    change 2 ≤ N.card at hN_ge2
    let φ : Fin N.card → Finset ↥M.spt.verts := fun i ↦ {v, (e i).1, (e (finNext i)).1}
    obtain ⟨i₁, hτ₁_eq⟩ := hcov τ₁ hτ₁_tri hv₁
    obtain ⟨i₂, hτ₂_eq⟩ := hcov τ₂ hτ₂_tri hv₂
    let d := (i₂.1 + N.card - i₁.1) % N.card
    have hd_pos : 0 < d := by
      have hi1_lt : i₁.1 < N.card := i₁.2
      have hi2_lt : i₂.1 < N.card := i₂.2
      have hne : i₁ ≠ i₂ := fun h ↦ hτ₂_not (by rw [hτ₂_eq, ← h, ← hτ₁_eq]; exact hτ₁)
      have hne' : i₁.1 ≠ i₂.1 := fun h ↦ hne (Fin.ext h)
      by_cases hlt : i₁.1 < i₂.1
      · have hsum : i₂.1 + N.card - i₁.1 = (i₂.1 - i₁.1) + N.card := by omega
        dsimp [d]; rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · dsimp [d]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hhit : finNext^[d] i₁ = i₂ := by
      apply Fin.ext; rw [finNext_iterate_val]
      have hi1_lt : i₁.1 < N.card := i₁.2
      have hi2_lt : i₂.1 < N.card := i₂.2
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : i₁.1 + (i₂.1 + N.card - i₁.1) = i₂.1 + N.card := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi2_lt]
    obtain ⟨s, _, _, hs_in, hs_out⟩ :=
      exists_switch_nat (P := fun t ↦ φ (finNext^[t] i₁) ∈ ℱ) hd_pos
        (by dsimp only [φ]; rw [Function.iterate_zero_apply, ← hτ₁_eq]; exact hτ₁)
        (by dsimp only [φ]; rw [hhit, ← hτ₂_eq]; exact hτ₂_not)
    have hws : finNext^[s + 1] i₁ = finNext (finNext^[s] i₁) :=
      Function.iterate_succ_apply' _ _ _
    refine ⟨(e (finNext^[s + 1] i₁)).1, (M.G.mem_neighborFinset _ _).mp (e (finNext^[s + 1] i₁)).2,
      φ (finNext^[s] i₁), hs_in, φ (finNext^[s + 1] i₁),
      Finset.mem_sdiff.mpr ⟨(hleft_all _).1, hs_out⟩,
      Finset.mem_insert_self _ _,
      (by
        dsimp only [φ]; rw [hws]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
      Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩

/-- No triangle `τ ∈ M.tris` can have two distinct boundary non-tree edges: if `τ` contains two
distinct boundary edges of `M.G`, at least one of them belongs to `M.spt.tree`. -/
theorem GluedTriangulation.exists_tree_edge_of_two_bd_edges_in_tri (M : GluedTriangulation T P)
    {τ : Finset ↥M.spt.verts} (hτ : τ ∈ M.tris) {j₁ j₂ : Fin M.bdLen} (hne : j₁ ≠ j₂)
    (h1 : M.bdVert j₁ ∈ τ ∧ M.bdVert (finNext j₁) ∈ τ)
    (h2 : M.bdVert j₂ ∈ τ ∧ M.bdVert (finNext j₂) ∈ τ) :
    M.spt.tree.Adj (M.bdVert j₁) (M.bdVert (finNext j₁)) ∨
      M.spt.tree.Adj (M.bdVert j₂) (M.bdVert (finNext j₂)) := by
  classical
  have hτ_card : τ.card = 3 := by
    obtain ⟨a, b, c, rfl, htri⟩ := M.tri_spec τ hτ
    have hab := M.G.ne_of_adj htri.adj_ab
    have hbc := M.G.ne_of_adj htri.adj_bc
    have hca := M.G.ne_of_adj htri.adj_ca
    rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hk := M.bdLen_ge
  have hconsec : j₂ = finNext j₁ ∨ j₁ = finNext j₂ := by
    let S₁ : Finset ↥M.spt.verts := {M.bdVert j₁, M.bdVert (finNext j₁)}
    let S₂ : Finset ↥M.spt.verts := {M.bdVert j₂, M.bdVert (finNext j₂)}
    have hS1_card : S₁.card = 2 :=
      Finset.card_pair fun h ↦ finNext_ne_self (by omega) j₁ (M.bdVert_inj h).symm
    have hS2_card : S₂.card = 2 :=
      Finset.card_pair fun h ↦ finNext_ne_self (by omega) j₂ (M.bdVert_inj h).symm
    have hsub : S₁ ∪ S₂ ⊆ τ := by
      intro w hw; simp only [S₁, S₂, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hw
      rcases hw with (rfl | rfl) | (rfl | rfl)
      · exact h1.1
      · exact h1.2
      · exact h2.1
      · exact h2.2
    have hnot_disj : ¬ Disjoint S₁ S₂ := by
      intro hd
      have h4 : 4 ≤ τ.card := by
        calc 4 = S₁.card + S₂.card := by omega
          _ = (S₁ ∪ S₂).card := (Finset.card_union_of_disjoint hd).symm
          _ ≤ τ.card := Finset.card_le_card hsub
      omega
    rw [Finset.not_disjoint_iff] at hnot_disj
    obtain ⟨w, hw1, hw2⟩ := hnot_disj
    simp only [S₁, S₂, Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
    rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
    · exact absurd (M.bdVert_inj h) hne
    · exact Or.inr (M.bdVert_inj h)
    · exact Or.inl (M.bdVert_inj h).symm
    · exact absurd (finNext_injective (M.bdVert_inj h)) hne
  have hcore : ∀ j : Fin M.bdLen,
      M.bdVert (finPrev j) ∈ τ → M.bdVert j ∈ τ → M.bdVert (finNext j) ∈ τ →
      M.spt.tree.Adj (M.bdVert (finPrev j)) (M.bdVert j) ∨
        M.spt.tree.Adj (M.bdVert j) (M.bdVert (finNext j)) := by
    intro j hp hv hn
    set v := M.bdVert j
    set uPrev := M.bdVert (finPrev j)
    set uNext := M.bdVert (finNext j)
    set N := M.G.neighborFinset v
    obtain ⟨e, _, hN_ge2, iPrev, iNext, hePrev, heNext, hnext_eq, _, hcov⟩ :=
      boundary_fan_spec M j
    change 2 ≤ N.card at hN_ge2
    have huNext_N : uNext ∈ N := (M.G.mem_neighborFinset v uNext).mpr (M.bdEdge_adj j)
    have huPrev_N : uPrev ∈ N := (M.G.mem_neighborFinset v uPrev).mpr
      (by have := M.bdEdge_adj (finPrev j); rw [finNext_prev] at this; exact this.symm)
    have hnext_ne_prev : uNext ≠ uPrev := fun h ↦
      finNext_ne_self hN_ge2 iPrev (hnext_eq.trans (e.injective (Subtype.ext
        (heNext.trans (h.trans hePrev.symm)))))
    have hv_ne_next : v ≠ uNext := M.G.ne_of_adj (M.bdEdge_adj j)
    have hv_ne_prev : v ≠ uPrev := fun h ↦
      finNext_ne_self (by omega) (finPrev j) (by rw [finNext_prev]; exact M.bdVert_inj h)
    have hτ_eq : τ = {v, uNext, uPrev} := (Finset.eq_of_subset_of_card_le (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption) (by
      rw [hτ_card, Finset.card_insert_of_notMem (by simp [hv_ne_next, hv_ne_prev]),
        Finset.card_insert_of_notMem (by simp [hnext_ne_prev]), Finset.card_singleton])).symm
    obtain ⟨i, hi_ne, hi_eq⟩ := hcov τ hτ hv
    have he_in1 : (e i).1 ∈ ({v, uNext, uPrev} : Finset _) := by
      rw [← hτ_eq, hi_eq]; simp
    have he_in2 : (e (finNext i)).1 ∈ ({v, uNext, uPrev} : Finset _) := by
      rw [← hτ_eq, hi_eq]; simp
    have hne1_v : (e i).1 ≠ v := (M.G.ne_of_adj ((M.G.mem_neighborFinset _ _).mp (e i).2)).symm
    have hne2_v : (e (finNext i)).1 ≠ v :=
      (M.G.ne_of_adj ((M.G.mem_neighborFinset _ _).mp (e (finNext i)).2)).symm
    have hne1_prev : (e i).1 ≠ uPrev := fun h ↦
      hi_ne (e.injective (Subtype.ext (h.trans hePrev.symm)))
    simp only [Finset.mem_insert, Finset.mem_singleton] at he_in1 he_in2
    have he1_next : (e i).1 = uNext :=
      (he_in1.resolve_left hne1_v).resolve_right hne1_prev
    have hi_eq_next : i = iNext := e.injective (Subtype.ext (he1_next.trans heNext.symm))
    have hne2_next : (e (finNext i)).1 ≠ uNext := fun h ↦
      finNext_ne_self hN_ge2 i (e.injective (Subtype.ext (h.trans he1_next.symm)))
    have he2_prev : (e (finNext i)).1 = uPrev :=
      (he_in2.resolve_left hne2_v).resolve_left hne2_next
    have hfn_next : finNext iNext = iPrev := by
      rw [← hi_eq_next]; exact e.injective (Subtype.ext (he2_prev.trans hePrev.symm))
    have hfn2 : finNext (finNext iPrev) = iPrev := by rw [hnext_eq, hfn_next]
    have hN_eq2 : N.card = 2 := by
      have hv2 := congrArg Fin.val hfn2
      rw [finNext_val, finNext_val] at hv2
      have hmod : ((iPrev.1 + 1) % N.card + 1) % N.card = (iPrev.1 + 2) % N.card := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod] at hv2
      have hip : iPrev.1 < N.card := iPrev.2
      by_cases hlt : iPrev.1 + 2 < N.card
      · rw [Nat.mod_eq_of_lt hlt] at hv2; omega
      · have : iPrev.1 + 2 = (iPrev.1 + 2 - N.card) + N.card := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv2; omega
    have hN_eq : N = {uNext, uPrev} := (Finset.eq_of_subset_of_card_le (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption) (by
      rw [hN_eq2, Finset.card_pair hnext_ne_prev])).symm
    have hex_adj : ∀ x : ↥M.spt.verts, v ≠ x → M.spt.tree.Reachable v x →
        ∃ w : ↥M.spt.verts, M.spt.tree.Adj v w := fun x hne ⟨q⟩ ↦ by
      cases q with
      | nil => exact absurd rfl hne
      | cons h _ => exact ⟨_, h⟩
    obtain ⟨w, hadj⟩ := hex_adj uNext hv_ne_next (M.spt.isTree.connected v uNext)
    have hwN : w ∈ N := (M.G.mem_neighborFinset v w).mpr (M.tree_le hadj)
    rw [hN_eq] at hwN
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwN
    rcases hwN with rfl | rfl
    · exact Or.inr hadj
    · exact Or.inl hadj.symm
  rcases hconsec with rfl | rfl
  · have hprev : finPrev (finNext j₁) = j₁ := finPrev_next j₁
    have hres := hcore (finNext j₁) (hprev.symm ▸ h1.1) h1.2 h2.2
    rwa [hprev] at hres
  · have hprev : finPrev (finNext j₂) = j₂ := finPrev_next j₂
    have hres := hcore (finNext j₂) (hprev.symm ▸ h2.1) h2.2 h1.2
    rw [hprev] at hres
    exact hres.symm

end VertexAngleSum

end Papers.arxiv_2103_05931
