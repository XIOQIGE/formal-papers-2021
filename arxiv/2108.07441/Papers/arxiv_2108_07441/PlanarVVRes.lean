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
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.arxiv_2108_07441.CanonicalOrder
public import Papers.arxiv_2108_07441.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2108_07441.ParabolicBridge

/-!
# High Vertex-Vertex Resolution Hyperbolic Planar Drawings (Observation 1)

This module formalizes **Observation 1** (`main.tex:153-161`) of David Eppstein's
*"Limitations on Realistic Hyperbolic Graph Drawing"* (`arXiv:2108.07441`): every finite planar
graph admits a straight-line planar hyperbolic drawing of arbitrarily large vertex-vertex
resolution.

Following Eppstein's proof (using the de Fraysseix–Pach–Pollack canonical upper-chain ordering
from `CanonicalOrder.lean` and the parabolic coordinate bridge `UpperHalfPlane.parabolaMap` from
`ParabolicBridge.lean`), vertices are placed one by one in parabolic coordinates `(x, x² + y²)` so
that each new vertex lies above the `x`-monotone piecewise-linear upper boundary chain, sees its
entire contiguous neighbor slice along straight segments, and achieves arbitrarily large hyperbolic
imaginary part `y` (hence hyperbolic distance `≥ d` from every previously placed vertex).

## Main results

* `Papers.arxiv_2108_07441.observation_planar_high_vv_res_forall`: for every finite planar graph
  `G` and every `d : ℝ`, there exists a straight-line planar hyperbolic drawing `p` of `G` in which
  all distinct vertices have hyperbolic distance at least `d`.
* `Papers.arxiv_2108_07441.observation_planar_high_vv_res`: for every finite planar graph `G` on
  at least two vertices (`[Nontrivial V]`) and every `d : ℝ`, there exists a straight-line planar
  hyperbolic drawing `p` of `G` with `d ≤ vertexVertexResolution p`.
-/

open UpperHalfPlane

namespace Papers.arxiv_2108_07441

public section

universe u

/-! ### 1. Parabolic Inverse and Hyperbolic Separation by Imaginary Part -/

/-- Inverse of `UpperHalfPlane.parabolaMap` on the open supergraph `{z : ℂ | z.re ^ 2 < z.im}` of
the parabola `y = x²`. -/
private noncomputable def parabolaMapInv (z : ℂ) (hz : z.re ^ 2 < z.im) : ℍ :=
  ⟨⟨z.re, Real.sqrt (z.im - z.re ^ 2)⟩, Real.sqrt_pos.mpr (sub_pos.mpr hz)⟩

private lemma parabolaMap_parabolaMapInv (z : ℂ) (hz : z.re ^ 2 < z.im) :
    parabolaMap (parabolaMapInv z hz) = z := by
  apply Complex.ext
  · simp [parabolaMap_re, parabolaMapInv]
  · simp only [parabolaMap_im, parabolaMapInv, Complex.normSq_apply]
    have hsq : Real.sqrt (z.im - z.re ^ 2) * Real.sqrt (z.im - z.re ^ 2) = z.im - z.re ^ 2 :=
      Real.mul_self_sqrt (sub_pos.mpr hz).le
    rw [hsq]; ring

private lemma parabolaMapInv_im (z : ℂ) (hz : z.re ^ 2 < z.im) :
    (parabolaMapInv z hz).im = Real.sqrt (z.im - z.re ^ 2) := rfl

/-- If `z.im * exp d ≤ w.im` in the upper half-plane, then `d ≤ dist z w`. -/
private lemma dist_ge_of_im_mul_exp_le {z w : ℍ} {d : ℝ} (h : z.im * Real.exp d ≤ w.im) :
    d ≤ dist z w := by
  have h1 := UpperHalfPlane.im_div_exp_dist_le w z
  rw [div_le_iff₀ (Real.exp_pos _), _root_.dist_comm] at h1
  have h2 : z.im * Real.exp d ≤ z.im * Real.exp (dist z w) := h.trans h1
  exact Real.exp_le_exp.mp (le_of_mul_le_mul_left h2 z.im_pos)

/-! ### 2. Affine Line Interpolation and Piecewise-Linear Upper Chains -/

/-- The `y`-coordinate at abscissa `x` of the Euclidean line through `a` and `b` (`a.re ≠ b.re`). -/
private noncomputable def lineY (a b : ℂ) (x : ℝ) : ℝ :=
  a.im + (b.im - a.im) / (b.re - a.re) * (x - a.re)

private lemma lineY_left (a b : ℂ) : lineY a b a.re = a.im := by
  simp [lineY]

private lemma lineY_right {a b : ℂ} (h : a.re ≠ b.re) : lineY a b b.re = b.im := by
  unfold lineY
  have hne : b.re - a.re ≠ 0 := sub_ne_zero.mpr h.symm
  field_simp [hne]; ring

private lemma lineY_symm {a b : ℂ} (h : a.re ≠ b.re) (x : ℝ) : lineY b a x = lineY a b x := by
  unfold lineY
  have h1 : b.re - a.re ≠ 0 := sub_ne_zero.mpr h.symm
  have h2 : a.re - b.re ≠ 0 := sub_ne_zero.mpr h
  field_simp [h1, h2]; ring

private lemma lineY_diff_interp (a b c d : ℂ) (x₀ x₁ x : ℝ) :
    (x₁ - x₀) * (lineY c d x - lineY a b x) =
      (x₁ - x) * (lineY c d x₀ - lineY a b x₀) +
        (x - x₀) * (lineY c d x₁ - lineY a b x₁) := by
  unfold lineY; ring

private lemma lineY_lt_of_endpoints_left {a b c d : ℂ} {x₀ x₁ x : ℝ}
    (hx_l : x₀ ≤ x) (hx_r : x < x₁)
    (h0 : lineY a b x₀ < lineY c d x₀) (h1 : lineY a b x₁ ≤ lineY c d x₁) :
    lineY a b x < lineY c d x := by
  have hid := lineY_diff_interp a b c d x₀ x₁ x
  have hpos : 0 < (x₁ - x) * (lineY c d x₀ - lineY a b x₀) :=
    mul_pos (by linarith) (by linarith)
  have hnn : 0 ≤ (x - x₀) * (lineY c d x₁ - lineY a b x₁) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

private lemma lineY_lt_of_endpoints_right {a b c d : ℂ} {x₀ x₁ x : ℝ}
    (hx_l : x₀ < x) (hx_r : x ≤ x₁)
    (h0 : lineY a b x₀ ≤ lineY c d x₀) (h1 : lineY a b x₁ < lineY c d x₁) :
    lineY a b x < lineY c d x := by
  have hid := lineY_diff_interp a b c d x₀ x₁ x
  have hnn : 0 ≤ (x₁ - x) * (lineY c d x₀ - lineY a b x₀) :=
    mul_nonneg (by linarith) (by linarith)
  have hpos : 0 < (x - x₀) * (lineY c d x₁ - lineY a b x₁) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

private lemma lineY_le_of_endpoints {a b c d : ℂ} {x₀ x₁ x : ℝ}
    (hx01 : x₀ < x₁) (hx_l : x₀ ≤ x) (hx_r : x ≤ x₁)
    (h0 : lineY a b x₀ ≤ lineY c d x₀) (h1 : lineY a b x₁ ≤ lineY c d x₁) :
    lineY a b x ≤ lineY c d x := by
  have hid := lineY_diff_interp a b c d x₀ x₁ x
  have hnn1 : 0 ≤ (x₁ - x) * (lineY c d x₀ - lineY a b x₀) :=
    mul_nonneg (by linarith) (by linarith)
  have hnn2 : 0 ≤ (x - x₀) * (lineY c d x₁ - lineY a b x₁) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

private lemma mem_segment_re_and_lineY {a b z : ℂ} (hab : a.re < b.re) (hz : z ∈ segment ℝ a b) :
    a.re ≤ z.re ∧ z.re ≤ b.re ∧ z.im = lineY a b z.re := by
  rcases hz with ⟨r, s, hr, hs, hrs, rfl⟩
  have hr_eq : r = 1 - s := by linarith
  have hre : (r • a + s • b).re = a.re + s * (b.re - a.re) := by
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, hr_eq]; ring
  have him : (r • a + s • b).im = a.im + s * (b.im - a.im) := by
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, hr_eq]; ring
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rw [him, lineY, hre, add_sub_cancel_left]
  have hne : b.re - a.re ≠ 0 := (sub_pos.mpr hab).ne'
  field_simp [hne]

private lemma mem_openSegment_re_and_lineY {a b z : ℂ} (hab : a.re < b.re)
    (hz : z ∈ openSegment ℝ a b) :
    a.re < z.re ∧ z.re < b.re ∧ z.im = lineY a b z.re := by
  rcases hz with ⟨r, s, hr, hs, hrs, rfl⟩
  have hr_eq : r = 1 - s := by linarith
  have hre : (r • a + s • b).re = a.re + s * (b.re - a.re) := by
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, hr_eq]; ring
  have him : (r • a + s • b).im = a.im + s * (b.im - a.im) := by
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, hr_eq]; ring
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rw [him, lineY, hre, add_sub_cancel_left]
  have hne : b.re - a.re ≠ 0 := (sub_pos.mpr hab).ne'
  field_simp [hne]

private lemma mem_openSegment_of_mem_segment_ne {a b z : ℂ} (hz : z ∈ segment ℝ a b)
    (hza : z ≠ a) (hzb : z ≠ b) : z ∈ openSegment ℝ a b := by
  rcases hz with ⟨r, s, hr, hs, hrs, rfl⟩
  have hr_pos : 0 < r := lt_of_le_of_ne hr fun h0 ↦ hzb (by
    have hs1 : s = 1 := by linarith
    rw [← h0, hs1]; simp)
  have hs_pos : 0 < s := lt_of_le_of_ne hs fun h0 ↦ hza (by
    have hr1 : r = 1 := by linarith
    rw [← h0, hr1]; simp)
  exact ⟨r, s, hr_pos, hs_pos, hrs, rfl⟩

/-- Point `(x, y)` lies weakly below the `x`-monotone piecewise-linear polygonal chain formed by
consecutive vertices of `B` under `ν`. -/
private def BelowUpperChain {V : Type*} (B : List V) (ν : V → ℂ) (x y : ℝ) : Prop :=
  ∃ i : ℕ, ∃ hi : i + 1 < B.length,
    (ν (B[i]'(by omega))).re ≤ x ∧ x ≤ (ν (B[i + 1]'hi)).re ∧
    y ≤ lineY (ν (B[i]'(by omega))) (ν (B[i + 1]'hi)) x

private lemma not_belowUpperChain_of_gt {V : Type*} {B : List V} {ν : V → ℂ}
    (hmono : ∀ (i j : ℕ) (hi : i < B.length) (hj : j < B.length),
      i < j → (ν (B[i]'hi)).re < (ν (B[j]'hj)).re)
    {i : ℕ} (hi : i + 1 < B.length) {x y : ℝ}
    (hx1 : (ν (B[i]'(by omega))).re ≤ x) (hx2 : x ≤ (ν (B[i + 1]'hi)).re)
    (hgt : lineY (ν (B[i]'(by omega))) (ν (B[i + 1]'hi)) x < y) :
    ¬ BelowUpperChain B ν x y := by
  rintro ⟨j, hj, hxj1, hxj2, hyj⟩
  by_cases hij : j = i
  · subst hij; linarith
  · by_cases hij1 : j = i + 1
    · subst hij1
      have hxeq : x = (ν (B[i + 1]'hi)).re := le_antisymm hx2 hxj1
      rw [hxeq, lineY_left] at hyj
      have hne : (ν (B[i]'(by omega))).re ≠ (ν (B[i + 1]'hi)).re :=
        (hmono i (i + 1) (by omega) hi (by omega)).ne
      rw [hxeq, lineY_right hne] at hgt
      linarith
    · by_cases hji1 : i = j + 1
      · subst hji1
        have hxeq : x = (ν (B[j + 1]'hj)).re := le_antisymm hxj2 hx1
        have hne : (ν (B[j]'(by omega))).re ≠ (ν (B[j + 1]'hj)).re :=
          (hmono j (j + 1) (by omega) hj (by omega)).ne
        rw [hxeq, lineY_right hne] at hyj
        rw [hxeq, lineY_left] at hgt
        linarith
      · rcases lt_or_gt_of_ne hij with hlt | hgt'
        · have : j + 1 < i := by omega
          have := hmono (j + 1) i hj (by omega) this
          linarith
        · have : i + 1 < j := by omega
          have := hmono (i + 1) j hi (by omega) this
          linarith

private lemma exists_interval_in_range {V : Type*} {B : List V} {ν : V → ℂ}
    {a b : ℕ} (hab : a < b) (hb : b < B.length) {x : ℝ}
    (hx1 : (ν (B[a]'(by omega))).re ≤ x) (hx2 : x ≤ (ν (B[b]'hb)).re) :
    ∃ j : ℕ, a ≤ j ∧ ∃ hj : j + 1 ≤ b,
      (ν (B[j]'(by omega))).re ≤ x ∧ x ≤ (ν (B[j + 1]'(by omega))).re := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hax : (ν (B[b]'(by omega))).re ≤ x
    · exact ⟨b, by omega, le_rfl, hax, hx2⟩
    · push Not at hax
      by_cases hab' : a = b
      · subst hab'; linarith
      · obtain ⟨j, hj1, hj2, h1, h2⟩ := ih (by omega) (by omega) hx1 hax.le
        exact ⟨j, hj1, by omega, h1, h2⟩

/-! ### 3. Inductive Upper-Chain Drawing Construction in Parabolic Coordinates -/

/-- Parabolic-coordinate straight-line planar drawing invariant maintained along a canonical
upper-chain ordering `HasCanonicalUpperChain H B`. -/
private structure StraightUpperDrawing {V : Type*} (H : SimpleGraph V) (B : List V)
    (d : ℝ) (ν : V → ℂ) : Prop where
  above_parabola : ∀ v : V, (ν v).re ^ 2 < (ν v).im
  dist_ge : ∀ u v : V, u ≠ v →
    d ≤ dist (parabolaMapInv (ν u) (above_parabola u)) (parabolaMapInv (ν v) (above_parabola v))
  inj : Function.Injective ν
  vertex_notMem : ∀ {u v : V}, H.Adj u v → ∀ w : V, w ≠ u → w ≠ v → ν w ∉ segment ℝ (ν u) (ν v)
  disjoint_open : ∀ {u v u' v' : V}, H.Adj u v → H.Adj u' v' → s(u, v) ≠ s(u', v') →
    Disjoint (openSegment ℝ (ν u) (ν v)) (openSegment ℝ (ν u') (ν v'))
  len_ge2 : 2 ≤ B.length
  re_strictMono : ∀ (i j : ℕ) (hi : i < B.length) (hj : j < B.length),
    i < j → (ν (B[i]'hi)).re < (ν (B[j]'hj)).re
  vert_below : ∀ v : V, BelowUpperChain B ν (ν v).re (ν v).im
  edge_below : ∀ {u v : V}, H.Adj u v → ∀ z ∈ segment ℝ (ν u) (ν v),
    BelowUpperChain B ν z.re z.im

private lemma StraightUpperDrawing.toHyperbolic {V : Type*} {H : SimpleGraph V} {B : List V}
    {d : ℝ} {ν : V → ℂ} (hD : StraightUpperDrawing H B d ν) :
    ∃ p : V → ℍ, IsHyperbolicPlanarDrawing H p ∧ ∀ u v : V, u ≠ v → d ≤ dist (p u) (p v) := by
  let p : V → ℍ := fun v ↦ parabolaMapInv (ν v) (hD.above_parabola v)
  have hp_eq : ∀ v : V, parabolaMap (p v) = ν v := fun v ↦
    parabolaMap_parabolaMapInv (ν v) (hD.above_parabola v)
  refine ⟨p, ⟨?_, ?_, ?_⟩, hD.dist_ge⟩
  · intro u v huv
    exact hD.inj (by rw [← hp_eq u, ← hp_eq v, huv])
  · intro u v huv w hwu hwv hmem
    have hseg : ν w ∈ segment ℝ (ν u) (ν v) := by
      rw [← hp_eq u, ← hp_eq v, ← hp_eq w, ← parabolaMap_image_geodesicSegment]
      exact ⟨p w, hmem, rfl⟩
    exact hD.vertex_notMem huv w hwu hwv hseg
  · intro u v u' v' huv huv' hne
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have h1 : parabolaMap z ∈ openSegment ℝ (ν u) (ν v) := by
      rw [← hp_eq u, ← hp_eq v, ← parabolaMap_image_openGeodesicSegment
        (fun h ↦ huv.ne (hD.inj (by rw [← hp_eq, ← hp_eq, h])))]
      exact ⟨z, hz1, rfl⟩
    have h2 : parabolaMap z ∈ openSegment ℝ (ν u') (ν v') := by
      rw [← hp_eq u', ← hp_eq v',
        ← parabolaMap_image_openGeodesicSegment
          (fun h ↦ huv'.ne (hD.inj (by rw [← hp_eq, ← hp_eq, h])))]
      exact ⟨z, hz2, rfl⟩
    exact Set.disjoint_left.mp (hD.disjoint_open huv huv' hne) h1 h2

/-- Every graph admitting a canonical upper-chain construction (`HasCanonicalUpperChain H B`)
admits a parabolic-coordinate straight-line planar upper drawing with pairwise hyperbolic
separation at least `d`. -/
private theorem exists_straightUpperDrawing_of_hasCanonicalUpperChain {V : Type u} [Finite V]
    {H : SimpleGraph V} {B : List V} (hcan : HasCanonicalUpperChain H B) (d : ℝ) :
    ∃ ν : V → ℂ, StraightUpperDrawing H B d ν := by
  suffices ∀ {V : Type u} {H : SimpleGraph V} {B : List V},
      HasCanonicalUpperChain H B → [Finite V] → ∃ ν : V → ℂ, StraightUpperDrawing H B d ν from
    this hcan
  intro V H B hcan
  induction hcan with
  | @base W H u v huv hcov =>
    intro _
    classical
    let R : ℝ := Real.exp (max d 0)
    have hR_pos : 0 < R := Real.exp_pos _
    let ν : W → ℂ := fun x ↦ if x = u then ⟨0, 1⟩ else ⟨1, 1 + R ^ 2⟩
    have hνu : ν u = ⟨0, 1⟩ := by simp [ν]
    have hνv : ν v = ⟨1, 1 + R ^ 2⟩ := by simp [ν, huv.symm]
    have habove : ∀ x : W, (ν x).re ^ 2 < (ν x).im := fun x ↦ by
      rcases hcov x with rfl | rfl
      · simp [hνu]
      · simp only [hνv]; nlinarith [sq_pos_of_pos hR_pos]
    have hdist : ∀ x y : W, x ≠ y →
        d ≤ dist (parabolaMapInv (ν x) (habove x)) (parabolaMapInv (ν y) (habove y)) := by
      have hpair : d ≤
          dist (parabolaMapInv (ν u) (habove u)) (parabolaMapInv (ν v) (habove v)) := by
        apply dist_ge_of_im_mul_exp_le
        rw [parabolaMapInv_im, parabolaMapInv_im]
        simp only [hνu, hνv, sq, zero_mul, sub_zero, Real.sqrt_one, one_mul, one_mul,
          add_sub_cancel_left]
        rw [show R * R = R ^ 2 by ring, Real.sqrt_sq hR_pos.le]
        exact Real.exp_le_exp.mpr (le_max_left d 0)
      intro x y hxy
      rcases hcov x with rfl | rfl <;> rcases hcov y with rfl | rfl
      · exact (hxy rfl).elim
      · exact hpair
      · rw [_root_.dist_comm]; exact hpair
      · exact (hxy rfl).elim
    have hinj : Function.Injective ν := by
      intro x y hxy
      rcases hcov x with rfl | rfl <;> rcases hcov y with rfl | rfl
      · rfl
      · rw [hνu, hνv] at hxy; have := congrArg Complex.re hxy; norm_num at this
      · rw [hνu, hνv] at hxy; have := congrArg Complex.re hxy; norm_num at this
      · rfl
    refine ⟨ν, ⟨habove, hdist, hinj, ?_, ?_, by simp, ?_, ?_, ?_⟩⟩
    · intro x y hxy w hwx hwy
      rcases hcov w with rfl | rfl <;> rcases hcov x with rfl | rfl <;> rcases hcov y with rfl | rfl
      all_goals
        first
        | exact (hwx rfl).elim
        | exact (hwy rfl).elim
        | exact (hxy.ne rfl).elim
    · intro x y x' y' hxy hx'y' hne
      rcases hcov x with rfl | rfl <;> rcases hcov y with rfl | rfl
      · exact (hxy.ne rfl).elim
      · rcases hcov x' with rfl | rfl <;> rcases hcov y' with rfl | rfl
        · exact (hx'y'.ne rfl).elim
        · exact (hne rfl).elim
        · exact (hne (Sym2.eq_swap)).elim
        · exact (hx'y'.ne rfl).elim
      · rcases hcov x' with rfl | rfl <;> rcases hcov y' with rfl | rfl
        · exact (hx'y'.ne rfl).elim
        · exact (hne (Sym2.eq_swap)).elim
        · exact (hne rfl).elim
        · exact (hx'y'.ne rfl).elim
      · exact (hxy.ne rfl).elim
    · intro i j hi hj hij
      simp only [List.length_cons, List.length_nil] at hi hj
      have hi0 : i = 0 := by omega
      have hj1 : j = 1 := by omega
      subst hi0; subst hj1
      simp [hνu, hνv]
    · intro x
      refine ⟨0, by simp, ?_, ?_, ?_⟩
      · rcases hcov x with rfl | rfl <;> simp [hνu, hνv]
      · rcases hcov x with rfl | rfl <;> simp [hνu, hνv]
      · rcases hcov x with rfl | rfl
        · simp [lineY_left]
        · rw [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_cons_zero,
            lineY_right (by simp [hνu, hνv])]
    · intro x y hxy z hz
      have hseg_uv : z ∈ segment ℝ (ν u) (ν v) := by
        rcases hcov x with rfl | rfl <;> rcases hcov y with rfl | rfl
        · exact (hxy.ne rfl).elim
        · exact hz
        · rwa [segment_symm] at hz
        · exact (hxy.ne rfl).elim
      obtain ⟨h1, h2, h3⟩ := mem_segment_re_and_lineY (by simp [hνu, hνv]) hseg_uv
      exact ⟨0, by simp, h1, h2, h3.le⟩
  | @step W H B v_top B' l r hlr hr _ _ hnbr hB_eq ih =>
    intro _
    classical
    let _ := Fintype.ofFinite W
    let _ := Fintype.ofFinite ({v_top}ᶜ : Set W)
    obtain ⟨ν', hD'⟩ := @ih Subtype.finite
    -- Shorthands for the chain vertices `B'[k]` and their coordinates.
    let X' : ∀ k : ℕ, k < B'.length → ℝ := fun k hk ↦ (ν' (B'[k]'hk)).re
    let Y' : ∀ k : ℕ, k < B'.length → ℝ := fun k hk ↦ (ν' (B'[k]'hk)).im
    have hX'_mono : ∀ {i j : ℕ} (hi : i < B'.length) (hj : j < B'.length),
        i < j → X' i hi < X' j hj := fun {i j} hi hj hij ↦ hD'.re_strictMono i j hi hj hij
    -- Place `v_top` at abscissa `X_top` strictly between `X'(l)` and `X'(l + 1)`.
    let X_top : ℝ := (X' l (by omega) + X' (l + 1) (by omega)) / 2
    have hXl_lt : X' l (by omega) < X_top := by
      have := hX'_mono (by omega : l < B'.length) (by omega : l + 1 < B'.length) (by omega)
      dsimp only [X_top]; linarith
    have hXtop_lt : ∀ (s : ℕ) (hs : s < B'.length), l < s → X_top < X' s hs := by
      intro s hs hls
      have h1 := hX'_mono (by omega : l < B'.length) (by omega : l + 1 < B'.length) (by omega)
      have h2 : X' (l + 1) (by omega) ≤ X' s hs := by
        by_cases heq : l + 1 = s
        · subst heq; exact le_rfl
        · exact (hX'_mono (by omega) hs (by omega)).le
      dsimp only [X_top]; linarith
    -- Build finite nonnegative upper bounds for `Y_top` via sums over `Finset.univ`.
    let M_im : ℝ := (Finset.univ : Finset ({v_top}ᶜ : Set W)).sum
      (fun w ↦ (parabolaMapInv (ν' w) (hD'.above_parabola w)).im)
    have hM_im : ∀ w : ({v_top}ᶜ : Set W),
        (parabolaMapInv (ν' w) (hD'.above_parabola w)).im ≤ M_im := fun w ↦
      Finset.single_le_sum (fun u _ ↦ (parabolaMapInv (ν' u) (hD'.above_parabola u)).im_pos.le)
        (Finset.mem_univ w)
    have hM_im_nn : 0 ≤ M_im :=
      Finset.sum_nonneg fun u _ ↦ (parabolaMapInv (ν' u) (hD'.above_parabola u)).im_pos.le
    let M_y : ℝ := (Finset.univ : Finset ({v_top}ᶜ : Set W)).sum (fun w ↦ |(ν' w).im|)
    have hM_y : ∀ w : ({v_top}ᶜ : Set W), (ν' w).im ≤ M_y := fun w ↦
      (le_abs_self _).trans
        (Finset.single_le_sum (f := fun u : ({v_top}ᶜ : Set W) ↦ |(ν' u).im|)
          (fun u _ ↦ abs_nonneg _) (Finset.mem_univ w))
    have hM_y_nn : 0 ≤ M_y := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    let Y_l : ℝ := |lineY (ν' (B'[l]'(by omega))) (ν' (B'[l + 1]'(by omega))) X_top|
    let visTerm : Fin B'.length → Fin B'.length → ℝ := fun s t ↦
      if h : l < t.1 ∧ t.1 < s.1 ∧ s.1 ≤ r then
        |Y' s.1 s.2| + (X' s.1 s.2 - X_top) / (X' s.1 s.2 - X' t.1 t.2) * |Y' t.1 t.2 - Y' s.1 s.2|
      else 0
    have hvisTerm_nn : ∀ s t : Fin B'.length, 0 ≤ visTerm s t := fun s t ↦ by
      dsimp only [visTerm]
      split_ifs with h
      · have h1 : 0 < X' s.1 s.2 - X_top := sub_pos.mpr (hXtop_lt s.1 s.2 (by omega))
        have h2 : 0 < X' s.1 s.2 - X' t.1 t.2 := sub_pos.mpr (hX'_mono t.2 s.2 h.2.1)
        positivity
      · exact le_rfl
    let M_vis : ℝ := ∑ s : Fin B'.length, ∑ t : Fin B'.length, visTerm s t
    have hM_vis_nn : 0 ≤ M_vis :=
      Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ hvisTerm_nn s t
    have hM_vis_ge : ∀ (s t : ℕ) (hs : s < B'.length) (ht : t < B'.length),
        l < t → t < s → s ≤ r →
        Y' s hs + (X' s hs - X_top) / (X' s hs - X' t ht) * (Y' t ht - Y' s hs) ≤ M_vis := by
      intro s t hs ht hlt hts hsr
      have hle_sum : visTerm ⟨s, hs⟩ ⟨t, ht⟩ ≤ M_vis :=
        (Finset.single_le_sum (fun t' _ ↦ hvisTerm_nn ⟨s, hs⟩ t')
          (Finset.mem_univ (⟨t, ht⟩ : Fin B'.length))).trans
          (Finset.single_le_sum (fun s' _ ↦ Finset.sum_nonneg fun t' _ ↦ hvisTerm_nn s' t')
            (Finset.mem_univ (⟨s, hs⟩ : Fin B'.length)))
      have hterm : visTerm ⟨s, hs⟩ ⟨t, ht⟩ =
          |Y' s hs| + (X' s hs - X_top) / (X' s hs - X' t ht) * |Y' t ht - Y' s hs| := by
        dsimp only [visTerm]; simp [hlt, hts, hsr]
      have hfrac_nn : 0 ≤ (X' s hs - X_top) / (X' s hs - X' t ht) :=
        div_nonneg (sub_pos.mpr (hXtop_lt s hs (by omega))).le
          (sub_pos.mpr (hX'_mono ht hs hts)).le
      have h1 : Y' s hs ≤ |Y' s hs| := le_abs_self _
      have h2 : (X' s hs - X_top) / (X' s hs - X' t ht) * (Y' t ht - Y' s hs) ≤
          (X' s hs - X_top) / (X' s hs - X' t ht) * |Y' t ht - Y' s hs| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hfrac_nn
      linarith
    obtain ⟨Y_top, hY_im_lb, hYtop_gt_old, hYtop_gt_Yl, hYtop_gt_vis_raw⟩ :
        ∃ Y_top : ℝ,
          X_top ^ 2 + (M_im * Real.exp (max d 0) + 1) ^ 2 < Y_top ∧
          (∀ w : ({v_top}ᶜ : Set W), (ν' w).im < Y_top) ∧
          lineY (ν' (B'[l]'(by omega))) (ν' (B'[l + 1]'(by omega))) X_top < Y_top ∧
          (∀ (s t : ℕ) (hs : s < B'.length) (ht : t < B'.length),
            l < t → t < s → s ≤ r →
            Y' s hs + (X' s hs - X_top) / (X' s hs - X' t ht) * (Y' t ht - Y' s hs) < Y_top) := by
      refine ⟨X_top ^ 2 + (M_im * Real.exp (max d 0) + 1) ^ 2 + M_y + Y_l + M_vis + 1,
        ?_, ?_, ?_, ?_⟩
      · have hYl : 0 ≤ Y_l := abs_nonneg _; linarith
      · intro w
        have h1 := hM_y w
        have hsq : 0 ≤ (M_im * Real.exp (max d 0) + 1) ^ 2 := sq_nonneg _
        have hX2 : 0 ≤ X_top ^ 2 := sq_nonneg _
        have hYl : 0 ≤ Y_l := abs_nonneg _
        linarith
      · have h1 : lineY (ν' (B'[l]'(by omega))) (ν' (B'[l + 1]'(by omega))) X_top ≤ Y_l :=
          le_abs_self _
        have hsq : 0 ≤ (M_im * Real.exp (max d 0) + 1) ^ 2 := sq_nonneg _
        have hX2 : 0 ≤ X_top ^ 2 := sq_nonneg _
        linarith
      · intro s t hs ht hlt hts hsr
        have hM := hM_vis_ge s t hs ht hlt hts hsr
        have hsq : 0 ≤ (M_im * Real.exp (max d 0) + 1) ^ 2 := sq_nonneg _
        have hX2 : 0 ≤ X_top ^ 2 := sq_nonneg _
        have hYl : 0 ≤ Y_l := abs_nonneg _
        linarith
    let z_top : ℂ := ⟨X_top, Y_top⟩
    obtain ⟨ν, hν_top, hν_ne⟩ :
        ∃ ν : W → ℂ, ν v_top = z_top ∧ ∀ {x : W} (hx : x ≠ v_top), ν x = ν' ⟨x, hx⟩ :=
      ⟨fun x ↦ if hx : x = v_top then z_top else ν' ⟨x, hx⟩, by simp, fun hx ↦ by simp [hx]⟩
    have hν_old : ∀ w : ({v_top}ᶜ : Set W), ν w.1 = ν' w := fun w ↦ hν_ne w.2
    -- Basic properties of `z_top`: above parabola, above all old vertices, separation `≥ d`.
    have hz_top_above : z_top.re ^ 2 < z_top.im := by
      have hsq : 0 ≤ (M_im * Real.exp (max d 0) + 1) ^ 2 := sq_nonneg _
      change X_top ^ 2 < Y_top; linarith
    have habove : ∀ x : W, (ν x).re ^ 2 < (ν x).im := fun x ↦ by
      by_cases hx : x = v_top
      · subst x; simpa [hν_top] using hz_top_above
      · rw [hν_ne hx]; exact hD'.above_parabola ⟨x, hx⟩
    have hYtop_gt_vis : ∀ (s t : ℕ) (hs : s < B'.length) (ht : t < B'.length),
        l < t → t < s → s ≤ r →
        Y' t ht < lineY z_top (ν' (B'[s]'hs)) (X' t ht) := by
      intro s t hs ht hlt hts hsr
      have hYgt := hYtop_gt_vis_raw s t hs ht hlt hts hsr
      have hden1 : 0 < X' s hs - X_top := sub_pos.mpr (hXtop_lt s hs (by omega))
      have hden2 : 0 < X' s hs - X' t ht := sub_pos.mpr (hX'_mono ht hs hts)
      have hmul : Y' s hs * (X' s hs - X' t ht) + (X' s hs - X_top) * (Y' t ht - Y' s hs) <
          Y_top * (X' s hs - X' t ht) := by
        have h1 := mul_lt_mul_of_pos_right hYgt hden2
        rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hden2.ne'] at h1
        exact h1
      have hline : lineY z_top (ν' (B'[s]'hs)) (X' t ht) - Y' t ht =
          (Y_top * (X' s hs - X' t ht) -
            (Y' s hs * (X' s hs - X' t ht) + (X' s hs - X_top) * (Y' t ht - Y' s hs))) /
            (X' s hs - X_top) := by
        have hden1' : (ν' (B'[s]'hs)).re - X_top ≠ 0 := hden1.ne'
        unfold lineY; dsimp only [z_top, X', Y']
        field_simp [hden1']; ring
      have hpos : 0 < lineY z_top (ν' (B'[s]'hs)) (X' t ht) - Y' t ht := by
        rw [hline]; exact div_pos (by linarith) hden1
      linarith
    -- Hyperbolic distance `≥ d` between all pairs of distinct vertices.
    have hdist : ∀ x y : W, x ≠ y →
        d ≤ dist (parabolaMapInv (ν x) (habove x)) (parabolaMapInv (ν y) (habove y)) := by
      have htop_w : ∀ w : ({v_top}ᶜ : Set W),
          d ≤ dist (parabolaMapInv (ν w.1) (habove w.1))
            (parabolaMapInv (ν v_top) (habove v_top)) := fun w ↦ by
        apply dist_ge_of_im_mul_exp_le
        have him_w : (parabolaMapInv (ν w.1) (habove w.1)).im =
            (parabolaMapInv (ν' w) (hD'.above_parabola w)).im := by
          simp only [parabolaMapInv_im, hν_old w]
        rw [him_w]
        rw [parabolaMapInv_im (ν v_top)]
        have hsub : (M_im * Real.exp (max d 0) + 1) ^ 2 ≤ (ν v_top).im - (ν v_top).re ^ 2 := by
          rw [hν_top]; change (M_im * Real.exp (max d 0) + 1) ^ 2 ≤ Y_top - X_top ^ 2; linarith
        have hpos_rhs : 0 ≤ M_im * Real.exp (max d 0) + 1 := by positivity
        have hsqrt : M_im * Real.exp (max d 0) + 1 ≤
            Real.sqrt ((ν v_top).im - (ν v_top).re ^ 2) := by
          calc M_im * Real.exp (max d 0) + 1
              = Real.sqrt ((M_im * Real.exp (max d 0) + 1) ^ 2) := (Real.sqrt_sq hpos_rhs).symm
            _ ≤ Real.sqrt ((ν v_top).im - (ν v_top).re ^ 2) := Real.sqrt_le_sqrt hsub
        have h1 : (parabolaMapInv (ν' w) (hD'.above_parabola w)).im * Real.exp d ≤
            M_im * Real.exp (max d 0) :=
          mul_le_mul (hM_im w) (Real.exp_le_exp.mpr (le_max_left d 0))
            (Real.exp_pos _).le hM_im_nn
        linarith
      intro x y hxy
      by_cases hx : x = v_top
      · subst x
        rw [_root_.dist_comm]; exact htop_w ⟨y, hxy.symm⟩
      · by_cases hy : y = v_top
        · subst y; exact htop_w ⟨x, hx⟩
        · have hne' : (⟨x, hx⟩ : ({v_top}ᶜ : Set W)) ≠ ⟨y, hy⟩ := fun h ↦
            hxy (congrArg Subtype.val h)
          have h1 := hD'.dist_ge ⟨x, hx⟩ ⟨y, hy⟩ hne'
          have hpx : parabolaMapInv (ν x) (habove x) =
              parabolaMapInv (ν' ⟨x, hx⟩) (hD'.above_parabola ⟨x, hx⟩) :=
            parabolaMap_injective (by
              rw [parabolaMap_parabolaMapInv, parabolaMap_parabolaMapInv, hν_ne hx])
          have hpy : parabolaMapInv (ν y) (habove y) =
              parabolaMapInv (ν' ⟨y, hy⟩) (hD'.above_parabola ⟨y, hy⟩) :=
            parabolaMap_injective (by
              rw [parabolaMap_parabolaMapInv, parabolaMap_parabolaMapInv, hν_ne hy])
          rwa [hpx, hpy]
    -- Injectivity of `ν`.
    have hinj : Function.Injective ν := by
      intro x y hxy
      by_cases hx : x = v_top <;> by_cases hy : y = v_top
      · rw [hx, hy]
      · subst x; rw [hν_top, hν_ne hy] at hxy
        have := congrArg Complex.im hxy
        exact absurd this.symm (ne_of_lt (hYtop_gt_old ⟨y, hy⟩))
      · subst y; rw [hν_top, hν_ne hx] at hxy
        have := congrArg Complex.im hxy
        exact absurd this (ne_of_lt (hYtop_gt_old ⟨x, hx⟩))
      · rw [hν_ne hx, hν_ne hy] at hxy
        exact congrArg Subtype.val (hD'.inj hxy)
    -- Every point of any new open segment `(z_top, ν' (B'[s]))` (`l ≤ s ≤ r`) lies STRICTLY above
    -- `BelowUpperChain B' ν'`.
    have hnew_above_B' : ∀ (s : ℕ) (hs : s < B'.length), l ≤ s → s ≤ r →
        ∀ z ∈ openSegment ℝ z_top (ν' (B'[s]'hs)), ¬ BelowUpperChain B' ν' z.re z.im := by
      intro s hs hls hsr z hz
      by_cases hsl : s = l
      · subst s
        rw [openSegment_symm] at hz
        obtain ⟨hz1, hz2, hzim⟩ := mem_openSegment_re_and_lineY hXl_lt hz
        have hlt_y : lineY (ν' (B'[l]'hs)) (ν' (B'[l + 1]'(by omega))) z.re < z.im := by
          rw [hzim]
          apply lineY_lt_of_endpoints_right hz1 hz2.le
          · rw [lineY_left, lineY_left]
          · rw [lineY_right hXl_lt.ne]
            exact hYtop_gt_Yl
        have hxl1 : X_top < X' (l + 1) (by omega) := hXtop_lt (l + 1) (by omega) (by omega)
        exact not_belowUpperChain_of_gt hD'.re_strictMono (i := l) (by omega) hz1.le
          (hz2.trans hxl1).le hlt_y
      · have hls' : l < s := by omega
        obtain ⟨hz1, hz2, hzim⟩ := mem_openSegment_re_and_lineY (hXtop_lt s hs hls') hz
        have hxl_le : X' l (by omega) ≤ z.re := (hXl_lt.trans hz1).le
        obtain ⟨j, hlj, hj1s, hxj1, hxj2⟩ :=
          exists_interval_in_range hls' hs hxl_le hz2.le
        have hlt_y : lineY (ν' (B'[j]'(by omega))) (ν' (B'[j + 1]'(by omega))) z.re < z.im := by
          rw [hzim]
          have hright_ge : Y' (j + 1) (by omega) ≤
              lineY z_top (ν' (B'[s]'hs)) (X' (j + 1) (by omega)) := by
            by_cases heq : j + 1 = s
            · subst s; rw [lineY_right (hXtop_lt (j + 1) hs hls').ne]
            · exact (hYtop_gt_vis s (j + 1) hs (by omega) (by omega) (by omega) hsr).le
          have hright_line : lineY (ν' (B'[j]'(by omega))) (ν' (B'[j + 1]'(by omega)))
              (X' (j + 1) (by omega)) ≤ lineY z_top (ν' (B'[s]'hs)) (X' (j + 1) (by omega)) := by
            rw [lineY_right (hX'_mono (by omega) (by omega) (by omega)).ne]
            exact hright_ge
          by_cases hjl : j = l
          · subst j
            have hz_r : z.re < X' (l + 1) (by omega) ∨ z.re = X' (l + 1) (by omega) :=
              lt_or_eq_of_le hxj2
            rcases hz_r with hlt_r | heq_r
            · exact lineY_lt_of_endpoints_left hz1.le hlt_r
                (by rw [lineY_left]; exact hYtop_gt_Yl)
                hright_line
            · have hl1_lt_s : l + 1 < s := by
                by_contra hge
                have heq' : l + 1 = s := by omega
                subst s; linarith
              rw [heq_r, lineY_right (hX'_mono (by omega) (by omega) (by omega)).ne]
              exact hYtop_gt_vis s (l + 1) hs (by omega) (by omega) hl1_lt_s hsr
          · have hlj' : l < j := by omega
            have hleft_lt : lineY (ν' (B'[j]'(by omega))) (ν' (B'[j + 1]'(by omega)))
                (X' j (by omega)) < lineY z_top (ν' (B'[s]'hs)) (X' j (by omega)) := by
              rw [lineY_left]
              exact hYtop_gt_vis s j hs (by omega) hlj' (by omega) hsr
            rcases lt_or_eq_of_le hxj2 with hlt_r | heq_r
            · exact lineY_lt_of_endpoints_left hxj1 hlt_r hleft_lt hright_line
            · have hj1_lt_s : j + 1 < s := by
                by_contra hge
                have heq' : j + 1 = s := by omega
                subst s; linarith
              rw [heq_r, lineY_right (hX'_mono (by omega) (by omega) (by omega)).ne]
              exact hYtop_gt_vis s (j + 1) hs (by omega) (by omega) hj1_lt_s hsr
        exact not_belowUpperChain_of_gt hD'.re_strictMono (i := j) (by omega) hxj1 hxj2 hlt_y
    -- `z_top` itself is strictly above `BelowUpperChain B' ν'`.
    have hztop_not_below : ¬ BelowUpperChain B' ν' z_top.re z_top.im :=
      not_belowUpperChain_of_gt hD'.re_strictMono (i := l) (by omega)
        hXl_lt.le (hXtop_lt (l + 1) (by omega) (by omega)).le hYtop_gt_Yl
    -- Slope ordering between two right-going new edges `l < s₁ < s₂ ≤ r`.
    have hline_new_lt : ∀ (s₁ s₂ : ℕ) (hs₁ : s₁ < B'.length) (hs₂ : s₂ < B'.length),
        l < s₁ → s₁ < s₂ → s₂ ≤ r →
        ∀ x : ℝ, X_top < x → lineY z_top (ν' (B'[s₁]'hs₁)) x < lineY z_top (ν' (B'[s₂]'hs₂)) x := by
      intro s₁ s₂ hs₁ hs₂ hls₁ hs12 hs2r x hx
      have hpt := hYtop_gt_vis s₂ s₁ hs₂ hs₁ hls₁ hs12 hs2r
      have h1 : X' s₁ hs₁ - X_top > 0 := sub_pos.mpr (hXtop_lt s₁ hs₁ hls₁)
      have h2 : X' s₂ hs₂ - X_top > 0 := sub_pos.mpr (hXtop_lt s₂ hs₂ (by omega))
      unfold lineY at hpt ⊢
      dsimp only [z_top, X', Y'] at hpt ⊢
      have hslope : (Y' s₁ hs₁ - Y_top) / (X' s₁ hs₁ - X_top) <
          (Y' s₂ hs₂ - Y_top) / (X' s₂ hs₂ - X_top) := by
        rw [div_lt_div_iff₀ h1 h2]
        have h3 := (lt_div_iff₀ h2).mp (by
          have : (Y' s₁ hs₁ - Y_top) / (X' s₁ hs₁ - X_top) <
              (Y' s₂ hs₂ - Y_top) / (X' s₂ hs₂ - X_top) := by
            have h4 : Y' s₁ hs₁ - Y_top <
                (Y' s₂ hs₂ - Y_top) / (X' s₂ hs₂ - X_top) * (X' s₁ hs₁ - X_top) := by
              dsimp only [X', Y'] at hpt ⊢; linarith
            exact (div_lt_iff₀ h1).mpr h4
          exact (lt_div_iff₀ h2).mpr (by
            rwa [div_lt_div_iff₀ h1 h2] at this))
        exact h3
      have hx' : 0 < x - X_top := sub_pos.mpr hx
      dsimp only [X', Y'] at hslope
      nlinarith [mul_lt_mul_of_pos_right hslope hx']
    -- Index mapping for `B = (B'.map val).take (l + 1) ++ [v_top] ++ (B'.map val).drop r`.
    have htake_len : ((B'.map Subtype.val).take (l + 1)).length = l + 1 := by
      simp [List.length_take]; omega
    have hleft_len : ((B'.map Subtype.val).take (l + 1) ++ [v_top]).length = l + 2 := by
      rw [List.length_append, htake_len, List.length_singleton]
    have hB_len : B.length = l + 2 + (B'.length - r) := by
      rw [hB_eq, List.length_append, hleft_len, List.length_drop, List.length_map]
    have hB_left : ∀ (i : ℕ) (hi : i ≤ l),
        B[i]'(by omega) = (B'[i]'(by omega)).1 := fun i hi ↦ by
      simp only [hB_eq]
      rw [List.getElem_append_left (by rw [hleft_len]; omega),
        List.getElem_append_left (by rw [htake_len]; omega),
        List.getElem_take, List.getElem_map]
    have hB_mid : B[l + 1]'(by omega) = v_top := by
      simp only [hB_eq]
      rw [List.getElem_append_left (by rw [hleft_len]; omega),
        List.getElem_append_right (by rw [htake_len])]
      simp
    have hB_right : ∀ (k : ℕ) (hk : r + k < B'.length),
        B[l + 2 + k]'(by omega) = (B'[r + k]'hk).1 := fun k hk ↦ by
      simp only [hB_eq]
      rw [List.getElem_append_right (by rw [hleft_len]; omega), List.getElem_drop, List.getElem_map]
      simp only [hleft_len, add_tsub_cancel_left]
    -- Strictly increasing `x`-coordinates along `B`.
    have hre_mono : ∀ (i j : ℕ) (hi : i < B.length) (hj : j < B.length),
        i < j → (ν (B[i]'hi)).re < (ν (B[j]'hj)).re := by
      have hcoord : ∀ (k : ℕ) (hk : k < B.length),
          (∀ _ : k ≤ l, (ν (B[k]'hk)).re = X' k (by omega)) ∧
          (k = l + 1 → (ν (B[k]'hk)).re = X_top) ∧
          (∀ _ : l + 2 ≤ k, (ν (B[k]'hk)).re = X' (r + (k - (l + 2))) (by omega)) := fun k hk ↦
        ⟨fun h1 ↦ by rw [hB_left k h1, hν_old],
         fun h2 ↦ by subst k; rw [hB_mid, hν_top],
         fun h3 ↦ by
           have hk' : k = l + 2 + (k - (l + 2)) := by omega
           have hget := hB_right (k - (l + 2)) (by omega)
           have : B[k]'hk = (B'[r + (k - (l + 2))]'(by omega)).1 := by
             convert hget using 2
           rw [this, hν_old]⟩
      intro i j hi hj hij
      by_cases hi1 : i ≤ l
      · rw [(hcoord i hi).1 hi1]
        by_cases hj1 : j ≤ l
        · rw [(hcoord j hj).1 hj1]; exact hX'_mono (by omega) (by omega) hij
        · by_cases hj2 : j = l + 1
          · rw [(hcoord j hj).2.1 hj2]
            rcases eq_or_lt_of_le hi1 with rfl | hlt
            · exact hXl_lt
            · exact (hX'_mono (by omega) (by omega) hlt).trans hXl_lt
          · rw [(hcoord j hj).2.2 (by omega)]; exact hX'_mono (by omega) (by omega) (by omega)
      · by_cases hi2 : i = l + 1
        · rw [(hcoord i hi).2.1 hi2, (hcoord j hj).2.2 (by omega)]
          exact hXtop_lt _ (by omega) (by omega)
        · rw [(hcoord i hi).2.2 (by omega), (hcoord j hj).2.2 (by omega)]
          exact hX'_mono (by omega) (by omega) (by omega)
    -- Monotonicity of the under-chain region: `BelowUpperChain B' ν' → BelowUpperChain B ν`.
    have hbelow_mono : ∀ {x y : ℝ}, BelowUpperChain B' ν' x y → BelowUpperChain B ν x y := by
      rintro x y ⟨j, hj, hx1, hx2, hyj⟩
      by_cases hjl : j < l
      · refine ⟨j, by omega, ?_, ?_, ?_⟩
        · rwa [hB_left j (by omega), hν_old]
        · rwa [hB_left (j + 1) (by omega), hν_old]
        · rwa [hB_left j (by omega), hB_left (j + 1) (by omega), hν_old, hν_old]
      · by_cases hjr : r ≤ j
        · refine ⟨l + 2 + (j - r), by omega, ?_, ?_, ?_⟩
          · have h1 := hB_right (j - r) (by omega)
            have h2 : r + (j - r) = j := by omega
            rw [h1, hν_old]; simpa [h2] using hx1
          · have h1 := hB_right (j - r + 1) (by omega)
            have h2 : r + (j - r + 1) = j + 1 := by omega
            have h3 : l + 2 + (j - r) + 1 = l + 2 + (j - r + 1) := by omega
            rw [show B[l + 2 + (j - r) + 1]'(by omega) = B[l + 2 + (j - r + 1)]'(by omega) by
              congr 1, h1, hν_old]
            simpa [h2] using hx2
          · have h1 := hB_right (j - r) (by omega)
            have h1' := hB_right (j - r + 1) (by omega)
            have h2 : r + (j - r) = j := by omega
            have h2' : r + (j - r + 1) = j + 1 := by omega
            rw [h1, show B[l + 2 + (j - r) + 1]'(by omega) = B[l + 2 + (j - r + 1)]'(by omega) by
              congr 1, h1', hν_old, hν_old]
            simpa [h2, h2'] using hyj
        · -- `l ≤ j < r`: split at `X_top`!
          by_cases hxt : x ≤ X_top
          · -- Must have `j = l` since `X'(l + 1) > X_top ≥ x ≥ X'(j)`.
            have hjeq : j = l := by
              by_contra hne
              have h1 := hXtop_lt j (by omega) (by omega)
              linarith
            subst j
            refine ⟨l, by omega, ?_, ?_, ?_⟩
            · rwa [hB_left l le_rfl, hν_old]
            · rwa [hB_mid, hν_top]
            · rw [hB_left l le_rfl, hB_mid, hν_old, hν_top]
              have hle : lineY (ν' (B'[l]'(by omega))) (ν' (B'[l + 1]'(by omega))) x ≤
                  lineY (ν' (B'[l]'(by omega))) z_top x :=
                lineY_le_of_endpoints hXl_lt hx1 hxt
                  (by rw [lineY_left, lineY_left])
                  (by rw [lineY_right hXl_lt.ne]
                      exact hYtop_gt_Yl.le)
              exact hyj.trans hle
          · push Not at hxt
            refine ⟨l + 1, by omega, ?_, ?_, ?_⟩
            · rw [hB_mid, hν_top]; exact hxt.le
            · have h1 := hB_right 0 (by omega)
              rw [show B[l + 1 + 1]'(by omega) = B[l + 2 + 0]'(by omega) by congr 1, h1, hν_old]
              simp only [add_zero]
              have hjr' : X' (j + 1) hj ≤ X' r hr := by
                by_cases heq : j + 1 = r
                · subst r; exact le_rfl
                · exact (hX'_mono hj hr (by omega)).le
              exact hx2.trans hjr'
            · have h1 := hB_right 0 (by omega)
              rw [hB_mid, show B[l + 1 + 1]'(by omega) = B[l + 2 + 0]'(by omega) by congr 1,
                h1, hν_top, hν_old]
              simp only [add_zero]
              have hright_le : lineY (ν' (B'[j]'(by omega))) (ν' (B'[j + 1]'hj))
                  (X' (j + 1) hj) ≤ lineY z_top (ν' (B'[r]'hr)) (X' (j + 1) hj) := by
                rw [lineY_right (hX'_mono (by omega) hj (by omega)).ne]
                by_cases heq : j + 1 = r
                · subst r; rw [lineY_right (hXtop_lt (j + 1) hr (by omega)).ne]
                · exact (hYtop_gt_vis r (j + 1) hr hj (by omega) (by omega) le_rfl).le
              by_cases hjeq : j = l
              · subst j
                have hle := lineY_le_of_endpoints (hXtop_lt (l + 1) hj (by omega)) hxt.le hx2
                  (by rw [lineY_left]; exact hYtop_gt_Yl.le)
                  hright_le
                exact hyj.trans hle
              · have hleft_le : lineY (ν' (B'[j]'(by omega))) (ν' (B'[j + 1]'hj))
                    (X' j (by omega)) ≤ lineY z_top (ν' (B'[r]'hr)) (X' j (by omega)) := by
                  rw [lineY_left]
                  exact (hYtop_gt_vis r j hr (by omega) (by omega) (by omega) le_rfl).le
                have hle := lineY_le_of_endpoints (hX'_mono (by omega) hj (by omega)) hx1 hx2
                  hleft_le hright_le
                exact hyj.trans hle
    -- Assemble all remaining fields of `StraightUpperDrawing H B d ν`!
    refine ⟨ν, ⟨habove, hdist, hinj, ?_, ?_, by omega, hre_mono, ?_, ?_⟩⟩
    · -- `vertex_notMem`
      intro x y hxy w hwx hwy hmem
      by_cases hxv : x = v_top
      · subst x
        obtain ⟨s, hls, hsr, hs, hys⟩ := hnbr y hxy
        have hopen : ν w ∈ openSegment ℝ z_top (ν' (B'[s]'hs)) :=
          mem_openSegment_of_mem_segment_ne
            (by simpa [hν_top, ← hν_old (B'[s]'hs), hys] using hmem)
            (fun h ↦ hwx (hinj (by rwa [hν_top])))
            (fun h ↦ hwy (hinj (by rwa [← hν_old (B'[s]'hs), hys] at h)))
        exact hnew_above_B' s hs hls hsr (ν w) hopen
          (by rw [hν_old ⟨w, hwx⟩]; exact hD'.vert_below ⟨w, hwx⟩)
      · by_cases hyv : y = v_top
        · subst y
          obtain ⟨s, hls, hsr, hs, hxs⟩ := hnbr x hxy.symm
          rw [segment_symm] at hmem
          have hopen : ν w ∈ openSegment ℝ z_top (ν' (B'[s]'hs)) :=
            mem_openSegment_of_mem_segment_ne
              (by simpa [hν_top, ← hν_old (B'[s]'hs), hxs] using hmem)
              (fun h ↦ hwy (hinj (by rwa [hν_top])))
              (fun h ↦ hwx (hinj (by rwa [← hν_old (B'[s]'hs), hxs] at h)))
          exact hnew_above_B' s hs hls hsr (ν w) hopen
            (by rw [hν_old ⟨w, hwy⟩]; exact hD'.vert_below ⟨w, hwy⟩)
        · -- Both `x` and `y` are old vertices.
          by_cases hwv : w = v_top
          · subst w
            rw [hν_top, hν_ne hxv, hν_ne hyv] at hmem
            exact hztop_not_below (hD'.edge_below (show (H.induce ({v_top}ᶜ : Set W)).Adj
              ⟨x, hxv⟩ ⟨y, hyv⟩ from hxy) z_top hmem)
          · rw [hν_ne hwv, hν_ne hxv, hν_ne hyv] at hmem
            exact hD'.vertex_notMem (show (H.induce ({v_top}ᶜ : Set W)).Adj
                ⟨x, hxv⟩ ⟨y, hyv⟩ from hxy)
              ⟨w, hwv⟩ (fun h ↦ hwx (congrArg Subtype.val h))
              (fun h ↦ hwy (congrArg Subtype.val h)) hmem
    · -- `disjoint_open`
      have hdisj_new_old : ∀ {u a b : W}, H.Adj v_top u → H.Adj a b → a ≠ v_top → b ≠ v_top →
          Disjoint (openSegment ℝ (ν v_top) (ν u)) (openSegment ℝ (ν a) (ν b)) := by
        intro u a b hvu hab ha hb
        obtain ⟨s, hls, hsr, hs, hus⟩ := hnbr u hvu
        rw [Set.disjoint_left]
        intro z hz1 hz2
        rw [hν_top, ← hus, hν_old] at hz1
        rw [hν_ne ha, hν_ne hb] at hz2
        exact hnew_above_B' s hs hls hsr z hz1
          (hD'.edge_below (show (H.induce ({v_top}ᶜ : Set W)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
            z (openSegment_subset_segment ℝ _ _ hz2))
      have hdisj_new_new : ∀ {u₁ u₂ : W}, H.Adj v_top u₁ → H.Adj v_top u₂ → u₁ ≠ u₂ →
          Disjoint (openSegment ℝ (ν v_top) (ν u₁)) (openSegment ℝ (ν v_top) (ν u₂)) := by
        intro u₁ u₂ hu₁ hu₂ hne
        obtain ⟨s₁, hls₁, hs1r, hs₁, hu1s⟩ := hnbr u₁ hu₁
        obtain ⟨s₂, hls₂, hs2r, hs₂, hu2s⟩ := hnbr u₂ hu₂
        have hsne : s₁ ≠ s₂ := fun h ↦ hne (hu1s.symm.trans (by subst h; exact hu2s))
        rw [Set.disjoint_left]
        intro z hz1 hz2
        rw [hν_top, ← hu1s, hν_old] at hz1
        rw [hν_top, ← hu2s, hν_old] at hz2
        rcases lt_or_gt_of_ne hsne with h12 | h21
        · by_cases hs1l : s₁ = l
          · subst s₁
            rw [openSegment_symm] at hz1
            have h1 := (mem_openSegment_re_and_lineY hXl_lt hz1).2.1
            have h2 := (mem_openSegment_re_and_lineY (hXtop_lt s₂ hs₂ (by omega)) hz2).1
            dsimp only [z_top] at h1 h2; linarith
          · obtain ⟨hx1, _, hy1⟩ := mem_openSegment_re_and_lineY (hXtop_lt s₁ hs₁ (by omega)) hz1
            obtain ⟨_, _, hy2⟩ := mem_openSegment_re_and_lineY (hXtop_lt s₂ hs₂ (by omega)) hz2
            have hlt := hline_new_lt s₁ s₂ hs₁ hs₂ (by omega) h12 hs2r z.re hx1
            linarith
        · by_cases hs2l : s₂ = l
          · subst s₂
            rw [openSegment_symm] at hz2
            have h1 := (mem_openSegment_re_and_lineY hXl_lt hz2).2.1
            have h2 := (mem_openSegment_re_and_lineY (hXtop_lt s₁ hs₁ (by omega)) hz1).1
            dsimp only [z_top] at h1 h2; linarith
          · obtain ⟨hx1, _, hy1⟩ := mem_openSegment_re_and_lineY (hXtop_lt s₁ hs₁ (by omega)) hz1
            obtain ⟨_, _, hy2⟩ := mem_openSegment_re_and_lineY (hXtop_lt s₂ hs₂ (by omega)) hz2
            have hlt := hline_new_lt s₂ s₁ hs₂ hs₁ (by omega) h21 hs1r z.re hx1
            linarith
      intro x y x' y' hxy hx'y' hne
      by_cases hxv : x = v_top
      · subst x
        by_cases hx'v : x' = v_top
        · subst x'
          exact hdisj_new_new hxy hx'y' fun h ↦ hne (by subst h; rfl)
        · by_cases hy'v : y' = v_top
          · subst y'
            rw [openSegment_symm ℝ (ν x') (ν v_top)]
            exact hdisj_new_new hxy hx'y'.symm fun h ↦ hne (by subst h; exact Sym2.eq_swap)
          · exact hdisj_new_old hxy hx'y' hx'v hy'v
      · by_cases hyv : y = v_top
        · subst y
          rw [openSegment_symm ℝ (ν x) (ν v_top)]
          by_cases hx'v : x' = v_top
          · subst x'
            exact hdisj_new_new hxy.symm hx'y' fun h ↦ hne (by subst h; exact Sym2.eq_swap)
          · by_cases hy'v : y' = v_top
            · subst y'
              rw [openSegment_symm ℝ (ν x') (ν v_top)]
              exact hdisj_new_new hxy.symm hx'y'.symm fun h ↦ hne (by subst h; rfl)
            · exact hdisj_new_old hxy.symm hx'y' hx'v hy'v
        · by_cases hx'v : x' = v_top
          · subst x'; exact (hdisj_new_old hx'y' hxy hxv hyv).symm
          · by_cases hy'v : y' = v_top
            · subst y'; rw [openSegment_symm ℝ (ν x') (ν v_top)]
              exact (hdisj_new_old hx'y'.symm hxy hxv hyv).symm
            · rw [hν_ne hxv, hν_ne hyv, hν_ne hx'v, hν_ne hy'v]
              refine hD'.disjoint_open
                (show (H.induce ({v_top}ᶜ : Set W)).Adj ⟨x, hxv⟩ ⟨y, hyv⟩ from hxy)
                (show (H.induce ({v_top}ᶜ : Set W)).Adj ⟨x', hx'v⟩ ⟨y', hy'v⟩ from hx'y') ?_
              intro heq
              apply hne
              rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [show x = x' from congrArg Subtype.val h1,
                  show y = y' from congrArg Subtype.val h2]
              · rw [show x = y' from congrArg Subtype.val h1,
                  show y = x' from congrArg Subtype.val h2]
                exact Sym2.eq_swap
    · -- `vert_below`
      intro x
      by_cases hx : x = v_top
      · subst x
        refine ⟨l, by omega, ?_, ?_, ?_⟩
        · rw [hB_left l le_rfl, hν_old, hν_top]; exact hXl_lt.le
        · rw [hB_mid]
        · rw [hB_left l le_rfl, hB_mid, hν_old, hν_top, lineY_right hXl_lt.ne]
      · rw [hν_ne hx]; exact hbelow_mono (hD'.vert_below ⟨x, hx⟩)
    · -- `edge_below`
      have hnew_edge_below : ∀ {u : W}, H.Adj v_top u → ∀ z ∈ segment ℝ (ν v_top) (ν u),
          BelowUpperChain B ν z.re z.im := by
        intro u hvu z hz
        obtain ⟨s, hls, hsr, hs, hus⟩ := hnbr u hvu
        rw [hν_top, ← hus, hν_old] at hz
        by_cases hsl : s = l
        · subst s
          rw [segment_symm] at hz
          obtain ⟨h1, h2, h3⟩ := mem_segment_re_and_lineY hXl_lt hz
          refine ⟨l, by omega, ?_, ?_, ?_⟩
          · rwa [hB_left l le_rfl, hν_old]
          · rwa [hB_mid, hν_top]
          · rw [hB_left l le_rfl, hB_mid, hν_old, hν_top]; exact h3.le
        · obtain ⟨h1, h2, h3⟩ := mem_segment_re_and_lineY (hXtop_lt s hs (by omega)) hz
          have h1r := hB_right 0 (by omega)
          refine ⟨l + 1, by omega, ?_, ?_, ?_⟩
          · rwa [hB_mid, hν_top]
          · rw [show B[l + 1 + 1]'(by omega) = B[l + 2 + 0]'(by omega) by congr 1, h1r, hν_old]
            simp only [add_zero]
            by_cases heq : s = r
            · subst s; exact h2
            · exact h2.trans (hX'_mono hs hr (by omega)).le
          · rw [hB_mid, show B[l + 1 + 1]'(by omega) = B[l + 2 + 0]'(by omega) by congr 1,
              h1r, hν_top, hν_old, h3]
            simp only [add_zero]
            by_cases heq : s = r
            · subst s; exact le_rfl
            · rcases eq_or_lt_of_le h1 with heq' | hlt'
              · rw [← heq', lineY_left, lineY_left]
              · exact (hline_new_lt s r hs hr (by omega) (by omega) le_rfl z.re hlt').le
      intro x y hxy z hz
      by_cases hxv : x = v_top
      · subst x; exact hnew_edge_below hxy z hz
      · by_cases hyv : y = v_top
        · subst y; rw [segment_symm] at hz; exact hnew_edge_below hxy.symm z hz
        · rw [hν_ne hxv, hν_ne hyv] at hz
          exact hbelow_mono (hD'.edge_below
            (show (H.induce ({v_top}ᶜ : Set W)).Adj ⟨x, hxv⟩ ⟨y, hyv⟩ from hxy) z hz)

/-- Every finite graph admitting a canonical upper-chain construction (`HasCanonicalUpperChain H B`)
admits a straight-line planar hyperbolic drawing with pairwise hyperbolic distance at least `d`. -/
theorem exists_hyperbolic_drawing_of_hasCanonicalUpperChain {V : Type u} [Finite V]
    {H : SimpleGraph V} {B : List V} (hcan : HasCanonicalUpperChain H B) (d : ℝ) :
    ∃ p : V → ℍ, IsHyperbolicPlanarDrawing H p ∧ ∀ u v : V, u ≠ v → d ≤ dist (p u) (p v) := by
  obtain ⟨ν, hD⟩ := exists_straightUpperDrawing_of_hasCanonicalUpperChain hcan d
  exact hD.toHyperbolic

/-! ### 4. Observation 1: Arbitrarily High Vertex-Vertex Resolution for Planar Graphs -/

/-- **Observation 1 (`main.tex:153-161`), pairwise distance form**:
For every finite planar graph `G` and every real distance `d`, there exists a straight-line planar
hyperbolic drawing `p : V → ℍ` of `G` in which every pair of distinct vertices has hyperbolic
distance at least `d`. -/
theorem observation_planar_high_vv_res_forall {V : Type u} [Finite V] {G : SimpleGraph V}
    (hplan : G.IsTopologicallyPlanar) (d : ℝ) :
    ∃ p : V → ℍ, IsHyperbolicPlanarDrawing G p ∧ ∀ u v : V, u ≠ v → d ≤ dist (p u) (p v) := by
  classical
  let _ := Fintype.ofFinite V
  by_cases hcard3 : 3 ≤ Fintype.card V
  · have hncard : 3 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card]
    obtain ⟨H, B, hGH, _, _, hcan⟩ := exists_canonicalUpperChain_supergraph hplan hncard
    obtain ⟨ν, hD⟩ := exists_straightUpperDrawing_of_hasCanonicalUpperChain hcan d
    obtain ⟨p, hDp, hsep⟩ := hD.toHyperbolic
    exact ⟨p, hDp.mono hGH, hsep⟩
  · by_cases hcard2 : Fintype.card V = 2
    · obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hcard2
      let u : V := e.symm 0
      let v : V := e.symm 1
      have huv : u ≠ v := e.symm.injective.ne (by decide)
      have hcov : ∀ x : V, x = u ∨ x = v := fun x ↦ by
        have hx := e.symm_apply_apply x
        generalize hk : e x = k
        rw [hk] at hx
        fin_cases k
        · exact Or.inl hx.symm
        · exact Or.inr hx.symm
      have hcan : HasCanonicalUpperChain G [u, v] := HasCanonicalUpperChain.base huv hcov
      obtain ⟨ν, hD⟩ := exists_straightUpperDrawing_of_hasCanonicalUpperChain hcan d
      exact hD.toHyperbolic
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨fun _ ↦ UpperHalfPlane.I, ⟨?_, ?_, ?_⟩,
        fun u v huv ↦ (huv (Subsingleton.elim u v)).elim⟩
      · intro u v _; exact Subsingleton.elim u v
      · intro u v huv; exact (huv.ne (Subsingleton.elim u v)).elim
      · intro u v _ _ huv; exact (huv.ne (Subsingleton.elim u v)).elim

/-- **Observation 1 (`main.tex:153-161`)**:
For every finite planar graph `G` (on at least two vertices) and every real distance `d`, there
exists a straight-line planar hyperbolic drawing `p : V → ℍ` of `G` with vertex-vertex resolution
at least `d`. -/
theorem observation_planar_high_vv_res {V : Type u} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hplan : G.IsTopologicallyPlanar) (d : ℝ) :
    ∃ p : V → ℍ, IsHyperbolicPlanarDrawing G p ∧ d ≤ vertexVertexResolution p := by
  obtain ⟨p, hD, hsep⟩ := observation_planar_high_vv_res_forall hplan d
  exact ⟨p, hD, le_vertexVertexResolution_iff.mpr hsep⟩

end

end Papers.arxiv_2108_07441
