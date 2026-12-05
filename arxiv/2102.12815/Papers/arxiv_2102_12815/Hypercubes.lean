module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remie Janssen, Leonie van Steijn,
   "Connectedness of Unit Distance Subgraphs Induced by Closed Convex Sets", arXiv:2102.12815,
   https://arxiv.org/abs/2102.12815. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12815.ConvexSets
public import Papers.arxiv_2102_12815.RectangleWiggle

/-!
# Hypercubes and Planar Rectangles

This module formalizes Proposition 5.1 and Lemma 5.2 of Remie Janssen and Leonie van Steijn,
"Connectedness of Unit Distance Subgraphs Induced by Closed Convex Sets" (`arXiv:2102.12815`):

1. **Minimal enclosing balls and non-collinearity of hyperrectangles**:
   `isMinimalEnclosingBall_hyperrectangle`, `enclosingERadius_hyperrectangle`,
   `not_collinear_hyperrectangle`.
2. **Proposition 5.1 (`\label{prop:HypercubeDiamBound}`)**:
   `hypercube_connected_iff` (for `d ≥ 2` and `0 < l`, `G[C^d(l)]` is connected iff
   `2 / √d ≤ l`) and `hypercube_critical_diam_le_eight` (for `l = 2 / √d`, the graph diameter
   is at most `8`).
3. **Lemma 5.2 (`\label{lem:RectancleBound}`)**:
   `planarRectangle_connected_iff` (for `0 < l₂ ≤ l₁`, `G[R^2(l₁, l₂)]` is connected iff
   `2 ≤ √(l₁² + l₂²)`) and `planarRectangle_critical_diam_bound` (when `√(l₁² + l₂²) = 2`, the
   graph diameter is at most `8` if `1 ≤ l₂` and at most
   `4 + 8 * ⌈(l₁ - 1) / (2 * (1 - √(1 - l₂²)))⌉₊` if `l₂ < 1`).

## Main declarations

- `Papers.«arxiv-2102.12815».isMinimalEnclosingBall_hyperrectangle`
- `Papers.«arxiv-2102.12815».enclosingERadius_hyperrectangle`
- `Papers.«arxiv-2102.12815».not_collinear_hyperrectangle`
- `Papers.«arxiv-2102.12815».hypercube_connected_iff`
- `Papers.«arxiv-2102.12815».hypercube_critical_diam_le_eight`
- `Papers.«arxiv-2102.12815».planarRectangle_connected_iff`
- `Papers.«arxiv-2102.12815».planarRectangle_critical_diam_bound`

## Source correspondence

- Proposition 5.1 (`\label{prop:HypercubeDiamBound}`): `hypercube_connected_iff`,
  `hypercube_critical_diam_le_eight`.
- Lemma 5.2 (`\label{lem:RectancleBound}`): `planarRectangle_connected_iff`,
  `planarRectangle_critical_diam_bound`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_12815

open Metric Set SimpleGraph
open scoped ENNReal Pointwise RealInnerProductSpace

private lemma finset_sum_euclidean_apply {d : ℕ} (s : Finset (Fin d))
    (g : Fin d → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∑ x ∈ s, g x) i = ∑ x ∈ s, g x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma continuous_finset_sum_euclidean {d : ℕ} (s : Finset (Fin d))
    (g : Fin d → ℝ → EuclideanSpace ℝ (Fin d)) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun t ↦ ∑ i ∈ s, g i t) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma diam_le_of_ediam_le {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (h : G.ediam ≤ k) : G.diam ≤ k := by
  rw [SimpleGraph.diam]
  rcases he : G.ediam with _ | n
  · rw [he] at h; cases h
  · rw [he] at h; exact WithTop.coe_le_coe.1 h

/-! ### Minimal enclosing balls and non-collinearity of hyperrectangles -/

/-- The minimal enclosing ball of `hyperrectangle l` (`0 ≤ l i`) has center `(1 / 2) • l` and
radius `‖l‖ / 2`. -/
theorem isMinimalEnclosingBall_hyperrectangle {d : ℕ} {l : EuclideanSpace ℝ (Fin d)}
    (hl : ∀ i, 0 ≤ l i) :
    IsMinimalEnclosingBall (hyperrectangle l) ((1 / 2 : ℝ) • l) (‖l‖ / 2) := by
  refine ⟨⟨div_nonneg (norm_nonneg l) zero_le_two, fun x hx ↦ mem_closedBall'.2 ?_⟩,
    fun w s hws ↦ ?_⟩
  · rw [dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, le_div_iff₀ zero_lt_two]
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq zero_le_two]
    conv_lhs => rw [h2]
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hxi := hx i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, ← h2]
    have h1 : 0 ≤ x i := hxi.1
    have h2' : x i ≤ l i := hxi.2
    nlinarith
  · have hd0 := hws.dist_le (zero_mem_hyperrectangle hl)
    have hdl := hws.dist_le (self_mem_hyperrectangle hl)
    have htri : dist (0 : EuclideanSpace ℝ (Fin d)) l ≤ dist w 0 + dist w l := by
      rw [_root_.dist_comm w 0]
      exact dist_triangle 0 w l
    rw [dist_zero_left] at htri
    linarith

/-- The extended enclosing radius of `hyperrectangle l` (`0 ≤ l i`) is
`ENNReal.ofReal (‖l‖ / 2)`. -/
theorem enclosingERadius_hyperrectangle {d : ℕ} {l : EuclideanSpace ℝ (Fin d)}
    (hl : ∀ i, 0 ≤ l i) :
    enclosingERadius (hyperrectangle l) = ENNReal.ofReal (‖l‖ / 2) :=
  enclosingERadius_eq_ofReal_of_isMinimalEnclosingBall (isMinimalEnclosingBall_hyperrectangle hl)

/-- Every hyperrectangle in dimension `d ≥ 2` with positive side lengths is not collinear. -/
theorem not_collinear_hyperrectangle {d : ℕ} (hd : 2 ≤ d)
    {l : EuclideanSpace ℝ (Fin d)} (hl : ∀ i, 0 < l i) :
    ¬Collinear ℝ (hyperrectangle l) := by
  intro hcol
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let p₀ : EuclideanSpace ℝ (Fin d) := 0
  let p₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (l i₀)
  let p₂ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ (l i₁)
  have hp₀ : p₀ ∈ hyperrectangle l := zero_mem_hyperrectangle fun i ↦ (hl i).le
  have hp₁ : p₁ ∈ hyperrectangle l := fun i ↦ by
    change Pi.single (M := fun _ : Fin d ↦ ℝ) i₀ (l i₀) i ∈ Icc 0 (l i)
    rw [Pi.single_apply]
    split_ifs with h
    · subst h; exact ⟨(hl _).le, le_rfl⟩
    · exact ⟨le_rfl, (hl i).le⟩
  have hp₂ : p₂ ∈ hyperrectangle l := fun i ↦ by
    change Pi.single (M := fun _ : Fin d ↦ ℝ) i₁ (l i₁) i ∈ Icc 0 (l i)
    rw [Pi.single_apply]
    split_ifs with h
    · subst h; exact ⟨(hl _).le, le_rfl⟩
    · exact ⟨le_rfl, (hl i).le⟩
  have hp₀₁ : p₀ ≠ p₁ := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i₀) h
    change (0 : ℝ) = Pi.single (M := fun _ : Fin d ↦ ℝ) i₀ (l i₀) i₀ at h0
    rw [Pi.single_eq_same] at h0
    linarith [hl i₀]
  have hp₂_mem := hcol.mem_affineSpan_of_mem_of_ne hp₀ hp₁ hp₂ hp₀₁
  have hdir : p₂ -ᵥ p₀ ∈ (affineSpan ℝ ({p₀, p₁} : Set (EuclideanSpace ℝ (Fin d)))).direction :=
    AffineSubspace.vsub_mem_direction hp₂_mem (subset_affineSpan ℝ _ (mem_insert p₀ _))
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hdir
  obtain ⟨t, ht⟩ := hdir
  have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i₁) ht
  change t * (0 - Pi.single (M := fun _ : Fin d ↦ ℝ) i₀ (l i₀) i₁) =
    Pi.single (M := fun _ : Fin d ↦ ℝ) i₁ (l i₁) i₁ - 0 at hcoord
  rw [Pi.single_eq_of_ne hi₀₁.symm, Pi.single_eq_same] at hcoord
  linarith [hl i₁]

/-! ### Proposition 5.1: Hypercubes (`prop:HypercubeDiamBound`) -/

/-- **Proposition 5.1 (`\label{prop:HypercubeDiamBound}`, connectedness)**: for `d ≥ 2` and `l > 0`,
the induced unit-distance subgraph of the `d`-dimensional hypercube `hypercube d l` is connected
if and only if `2 / Real.sqrt d ≤ l`. -/
theorem hypercube_connected_iff {d : ℕ} (hd : 2 ≤ d) {l : ℝ} (hl : 0 < l) :
    ((unitDistGraph (EuclideanSpace ℝ (Fin d))).induce (hypercube d l)).Connected ↔
      2 / Real.sqrt d ≤ l := by
  let vecL : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ l
  have hcube_eq : hypercube d l = hyperrectangle vecL := by
    ext x; simp [vecL]
  have hvecL_pos : ∀ i, 0 < vecL i := fun _ ↦ hl
  have hnorm_vecL : ‖vecL‖ = l * Real.sqrt d := by
    rw [EuclideanSpace.norm_eq]
    simp only [vecL, Real.norm_of_nonneg hl.le, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_comm (d : ℝ), Real.sqrt_mul (sq_nonneg l),
      Real.sqrt_sq hl.le]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 hd_pos
  rw [hcube_eq, isClosed_convex_connected_iff (hyperrectangle_nonempty fun i ↦ (hvecL_pos i).le)
    (isClosed_hyperrectangle vecL) (convex_hyperrectangle vecL),
    enclosingERadius_hyperrectangle fun i ↦ (hvecL_pos i).le, hnorm_vecL]
  have hne0 : ENNReal.ofReal (l * Real.sqrt d / 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  simp only [hne0, false_or, not_collinear_hyperrectangle hd hvecL_pos,
    ENNReal.one_le_ofReal, div_le_iff₀ hsqrt_pos, not_false_eq_true, and_true]
  constructor <;> intro h <;> linarith

/-- **Proposition 5.1 (`\label{prop:HypercubeDiamBound}`, critical diameter bound)**: for `d ≥ 2`
and `l = 2 / Real.sqrt d`, the unit-distance subgraph induced by `hypercube d l` has extended
diameter at most `8` and graph diameter at most `8`. -/
theorem hypercube_critical_diam_le_eight {d : ℕ} (hd : 2 ≤ d) :
    ((unitDistGraph (EuclideanSpace ℝ (Fin d))).induce
        (hypercube d (2 / Real.sqrt d))).ediam ≤ 8 ∧
      ((unitDistGraph (EuclideanSpace ℝ (Fin d))).induce
        (hypercube d (2 / Real.sqrt d))).diam ≤ 8 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 hd_pos
  have hsqrt_sq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_pos.le
  set l : ℝ := 2 / Real.sqrt d
  have hl_pos : 0 < l := div_pos zero_lt_two hsqrt_pos
  let G := (unitDistGraph (EuclideanSpace ℝ (Fin d))).induce (hypercube d l)
  let M : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ 1 / Real.sqrt d
  have hM_mem : M ∈ hypercube d l := fun _ ↦
    ⟨div_nonneg zero_le_one hsqrt_pos.le,
      div_le_div_of_nonneg_right one_le_two hsqrt_pos.le⟩
  have hvert_adj_M : ∀ V : EuclideanSpace ℝ (Fin d),
      (∀ i, V i = 0 ∨ V i = l) →
        ∃ hV : V ∈ hypercube d l, G.Adj ⟨M, hM_mem⟩ ⟨V, hV⟩ := by
    intro V hV_bool
    have hV_mem : V ∈ hypercube d l := fun i ↦ by
      rcases hV_bool i with h0 | hl_eq
      · rw [h0]; exact ⟨le_rfl, hl_pos.le⟩
      · rw [hl_eq]; exact ⟨hl_pos.le, le_rfl⟩
    refine ⟨hV_mem, ?_⟩
    change dist M V = 1
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    have hterm : ∀ i : Fin d, ‖(M - V) i‖ ^ 2 = 1 / (d : ℝ) := by
      intro i
      rw [Real.norm_eq_abs, sq_abs]
      simp only [PiLp.sub_apply, M]
      rcases hV_bool i with h0 | hl_eq
      · rw [h0]; field_simp; rw [hsqrt_sq]; ring
      · rw [hl_eq]; dsimp [l]; field_simp; rw [hsqrt_sq]; ring
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hd_pos.ne']
  have hface_reach : ∀ (j₀ : Fin d) (P : EuclideanSpace ℝ (Fin d)) (hP : P ∈ hypercube d l),
      (∀ i, i ≠ j₀ → P i = 0 ∨ P i = l) →
        G.Reachable ⟨M, hM_mem⟩ ⟨P, hP⟩ ∧ G.dist ⟨M, hM_mem⟩ ⟨P, hP⟩ ≤ 3 := by
    intro j₀ P hP hP_face
    let V₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ if i = j₀ then 0 else P i
    have hV₀_bool : ∀ i, V₀ i = 0 ∨ V₀ i = l := by
      intro i
      change (if i = j₀ then 0 else P i) = 0 ∨ (if i = j₀ then 0 else P i) = l
      split_ifs with h
      · exact Or.inl rfl
      · exact hP_face i h
    obtain ⟨hV₀_mem, hadj_MV₀⟩ := hvert_adj_M V₀ hV₀_bool
    let L_P : ℝ → EuclideanSpace ℝ (Fin d) := fun h ↦ WithLp.toLp 2 fun i ↦
      if i = j₀ then P j₀ / 2 else if V₀ i = 0 then h else l - h
    have hLP_mem : ∀ h ∈ Icc 0 l, L_P h ∈ hypercube d l := by
      intro h hh i
      change (if i = j₀ then P j₀ / 2 else if V₀ i = 0 then h else l - h) ∈ Icc 0 l
      split_ifs with h1 h2
      · exact ⟨div_nonneg (hP j₀).1 zero_le_two, by linarith [(hP j₀).2, hl_pos]⟩
      · exact hh
      · exact ⟨sub_nonneg.2 hh.2, sub_le_self l hh.1⟩
    have hLP_cont : Continuous L_P := by
      have heq : L_P = fun h : ℝ ↦
          ∑ i : Fin d, (if i = j₀ then P j₀ / 2 else if V₀ i = 0 then h else l - h) •
            EuclideanSpace.single i 1 := by
        ext h i
        rw [finset_sum_euclidean_apply]
        simp only [L_P, PiLp.smul_apply, smul_eq_mul]
        change (if i = j₀ then P j₀ / 2 else if V₀ i = 0 then h else l - h) =
          ∑ x : Fin d, (if x = j₀ then P j₀ / 2 else if V₀ x = 0 then h else l - h) *
            Pi.single (M := fun _ : Fin d ↦ ℝ) x 1 i
        simp [Pi.single_apply]
      rw [heq]
      refine continuous_finset_sum_euclidean _ _ fun i _ ↦ ?_
      split_ifs <;> fun_prop
    have hLP_eq_dist : ∀ h : ℝ, dist V₀ (L_P h) = dist P (L_P h) := by
      intro h
      rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      simp only [PiLp.sub_apply]
      change ((if i = j₀ then 0 else P i) -
          (if i = j₀ then P j₀ / 2 else if V₀ i = 0 then h else l - h)) ^ 2 =
        (P i - (if i = j₀ then P j₀ / 2 else if V₀ i = 0 then h else l - h)) ^ 2
      split_ifs with h1
      · rw [h1]; ring
      · ring
      · ring
    have hd_0 : dist V₀ (L_P 0) ≤ 1 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_le_left zero_le_one, one_pow]
      have hterm : ∀ i : Fin d, ‖(V₀ - L_P 0) i‖ ^ 2 = if i = j₀ then (P j₀ / 2) ^ 2 else 0 := by
        intro i
        rw [Real.norm_eq_abs, sq_abs]
        simp only [PiLp.sub_apply]
        change ((if i = j₀ then 0 else P i) -
            (if i = j₀ then P j₀ / 2 else if V₀ i = 0 then 0 else l - 0)) ^ 2 =
          if i = j₀ then (P j₀ / 2) ^ 2 else 0
        split_ifs with h1 h2
        · ring
        · change (if i = j₀ then 0 else P i) = 0 at h2
          simp only [h1, ↓reduceIte] at h2
          rw [h2]; ring
        · rcases hP_face i h1 with hp0 | hpl
          · exfalso; apply h2; change (if i = j₀ then 0 else P i) = 0; simp [h1, hp0]
          · rw [hpl]; ring
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hp0 := (hP j₀).1
      have hpl := (hP j₀).2
      have hhalf_le : P j₀ / 2 ≤ 1 / Real.sqrt d := by
        have h1 : P j₀ / 2 ≤ l / 2 := div_le_div_of_nonneg_right hpl zero_le_two
        have h2 : l / 2 = 1 / Real.sqrt d := by dsimp [l]; ring
        linarith
      have hsqrt_gt1 : 1 < Real.sqrt d := by
        rw [Real.lt_sqrt zero_le_one]
        exact_mod_cast (by omega : 1 < d)
      have hhalf_lt1 : P j₀ / 2 ≤ 1 := by
        have : 1 / Real.sqrt d ≤ 1 := (div_le_one hsqrt_pos).2 hsqrt_gt1.le
        linarith
      nlinarith
    have hd_l : 1 ≤ dist V₀ (L_P l) := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq,
        Real.le_sqrt zero_le_one (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), one_pow]
      have hterm : ∀ i : Fin d,
          ‖(V₀ - L_P l) i‖ ^ 2 = if i = j₀ then (P j₀ / 2) ^ 2 else l ^ 2 := by
        intro i
        rw [Real.norm_eq_abs, sq_abs]
        simp only [PiLp.sub_apply]
        change ((if i = j₀ then 0 else P i) -
            (if i = j₀ then P j₀ / 2 else if V₀ i = 0 then l else l - l)) ^ 2 =
          if i = j₀ then (P j₀ / 2) ^ 2 else l ^ 2
        split_ifs with h1 h2
        · ring
        · change (if i = j₀ then 0 else P i) = 0 at h2
          simp only [h1, ↓reduceIte] at h2
          rw [h2]; ring
        · rcases hP_face i h1 with hp0 | hpl
          · exfalso; apply h2; change (if i = j₀ then 0 else P i) = 0; simp [h1, hp0]
          · rw [hpl]; ring
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
      have hcard_eq : (Finset.univ.filter fun i : Fin d ↦ i = j₀).card = 1 := by
        simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton]
      have hfilter_erase :
          (Finset.univ.filter fun i : Fin d ↦ ¬i = j₀) = Finset.univ.erase j₀ := by
        ext x; simp [ne_comm]
      have hcard_ne : (Finset.univ.filter fun i : Fin d ↦ ¬i = j₀).card = d - 1 := by
        rw [hfilter_erase, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
          Fintype.card_fin]
      rw [hcard_eq, hcard_ne, one_nsmul, nsmul_eq_mul]
      have hl_sq : l ^ 2 = 4 / (d : ℝ) := by
        dsimp [l]; rw [div_pow, hsqrt_sq]; norm_num
      rw [hl_sq, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have hd_ge2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.2 hd
      have hfrac : 1 ≤ ((d : ℝ) - 1) * (4 / (d : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hd_pos]
        linarith
      nlinarith [sq_nonneg (P j₀ / 2)]
    obtain ⟨h_star, hh_mem, hh_dist⟩ :=
      intermediate_value_Icc hl_pos.le (continuous_const.dist hLP_cont).continuousOn ⟨hd_0, hd_l⟩
    have hadj_V₀L : G.Adj ⟨V₀, hV₀_mem⟩ ⟨L_P h_star, hLP_mem h_star hh_mem⟩ := hh_dist
    have hadj_LP : G.Adj ⟨L_P h_star, hLP_mem h_star hh_mem⟩ ⟨P, hP⟩ := by
      change dist (L_P h_star) P = 1
      rw [_root_.dist_comm, ← hLP_eq_dist]
      exact hh_dist
    have hreach : G.Reachable ⟨M, hM_mem⟩ ⟨P, hP⟩ :=
      ((Adj.reachable hadj_MV₀).trans (Adj.reachable hadj_V₀L)).trans (Adj.reachable hadj_LP)
    have htri1 := (Adj.reachable hadj_MV₀).dist_triangle_left ⟨P, hP⟩
    have htri2 := (Adj.reachable hadj_V₀L).dist_triangle_left ⟨P, hP⟩
    rw [G.dist_eq_one_iff_adj.2 hadj_MV₀] at htri1
    rw [G.dist_eq_one_iff_adj.2 hadj_V₀L, G.dist_eq_one_iff_adj.2 hadj_LP] at htri2
    exact ⟨hreach, by omega⟩
  have hall_reach : ∀ u : hypercube d l, G.Reachable ⟨M, hM_mem⟩ u ∧ G.dist ⟨M, hM_mem⟩ u ≤ 4 := by
    intro u
    let V : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ if u.1 i ≤ l / 2 then 0 else l
    let V' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ l - V i
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ WithLp.toLp 2 fun i ↦
      let s := max 0 (min 1 (t - (i.1 : ℝ)))
      (1 - s) * V i + s * V' i
    have hγ_cont : Continuous γ := by
      have heq : γ = fun t : ℝ ↦
          ∑ i : Fin d,
            ((1 - max 0 (min 1 (t - (i.1 : ℝ)))) * V i +
              max 0 (min 1 (t - (i.1 : ℝ))) * V' i) •
            EuclideanSpace.single i 1 := by
        ext t i
        rw [finset_sum_euclidean_apply]
        simp only [γ, PiLp.smul_apply, smul_eq_mul]
        change (1 - max 0 (min 1 (t - (i.1 : ℝ)))) * V i +
            max 0 (min 1 (t - (i.1 : ℝ))) * V' i =
          ∑ x : Fin d, ((1 - max 0 (min 1 (t - (x.1 : ℝ)))) * V x +
            max 0 (min 1 (t - (x.1 : ℝ))) * V' x) *
            Pi.single (M := fun _ : Fin d ↦ ℝ) x 1 i
        simp [Pi.single_apply]
      rw [heq]
      refine continuous_finset_sum_euclidean _ _ fun i _ ↦ ?_
      fun_prop
    have hγ_face : ∀ t ∈ Icc (0 : ℝ) d,
        ∃ (hγ : γ t ∈ hypercube d l) (j₀ : Fin d), ∀ i, i ≠ j₀ → γ t i = 0 ∨ γ t i = l := by
      intro t ht
      have hγ_mem : γ t ∈ hypercube d l := fun i ↦ by
        change (1 - max 0 (min 1 (t - (i.1 : ℝ)))) * V i +
          max 0 (min 1 (t - (i.1 : ℝ))) * V' i ∈ Icc 0 l
        set s := max 0 (min 1 (t - (i.1 : ℝ)))
        have hs0 : 0 ≤ s := le_max_left _ _
        have hs1 : s ≤ 1 := max_le zero_le_one (min_le_left _ _)
        have hVi : V i ∈ Icc 0 l := by
          change (if u.1 i ≤ l / 2 then 0 else l) ∈ Icc 0 l
          split_ifs
          · exact ⟨le_rfl, hl_pos.le⟩
          · exact ⟨hl_pos.le, le_rfl⟩
        have hV'i : V' i ∈ Icc 0 l := by
          change l - V i ∈ Icc 0 l
          exact ⟨sub_nonneg.2 hVi.2, sub_le_self l hVi.1⟩
        exact ⟨by nlinarith [hVi.1, hV'i.1], by nlinarith [hVi.2, hV'i.2]⟩
      refine ⟨hγ_mem, ?_⟩
      by_cases hex : ∃ j₀ : Fin d, (j₀.1 : ℝ) < t ∧ t < (j₀.1 : ℝ) + 1
      · obtain ⟨j₀, hj₀_lt, hj₀_gt⟩ := hex
        refine ⟨j₀, fun i hij ↦ ?_⟩
        have hne_nat : i.1 ≠ j₀.1 := Fin.val_ne_of_ne hij
        change (1 - max 0 (min 1 (t - (i.1 : ℝ)))) * V i +
            max 0 (min 1 (t - (i.1 : ℝ))) * V' i = 0 ∨
          (1 - max 0 (min 1 (t - (i.1 : ℝ)))) * V i +
            max 0 (min 1 (t - (i.1 : ℝ))) * V' i = l
        rcases Nat.lt_or_gt_of_ne hne_nat with hlt | hgt
        · have hi_le : (i.1 : ℝ) + 1 ≤ t := by
            have : (i.1 + 1 : ℕ) ≤ j₀.1 := hlt
            have : ((i.1 + 1 : ℕ) : ℝ) ≤ (j₀.1 : ℝ) := Nat.cast_le.2 this
            push_cast at this; linarith
          have hs_eq : max 0 (min 1 (t - (i.1 : ℝ))) = 1 := by
            rw [min_eq_left (by linarith), max_eq_right zero_le_one]
          rw [hs_eq]
          change (1 - 1) * V i + 1 * (l - V i) = 0 ∨ (1 - 1) * V i + 1 * (l - V i) = l
          dsimp [V]
          split_ifs <;> simp
        · have hi_ge : t ≤ (i.1 : ℝ) := by
            have : (j₀.1 + 1 : ℕ) ≤ i.1 := hgt
            have : ((j₀.1 + 1 : ℕ) : ℝ) ≤ (i.1 : ℝ) := Nat.cast_le.2 this
            push_cast at this; linarith
          have hs_eq : max 0 (min 1 (t - (i.1 : ℝ))) = 0 := by
            rw [min_eq_right (by linarith), max_eq_left (by linarith)]
          rw [hs_eq]
          change (1 - 0) * V i + 0 * (l - V i) = 0 ∨ (1 - 0) * V i + 0 * (l - V i) = l
          dsimp [V]
          split_ifs <;> simp
      · push Not at hex
        refine ⟨⟨0, by omega⟩, fun i _ ↦ ?_⟩
        change (1 - max 0 (min 1 (t - (i.1 : ℝ)))) * V i +
            max 0 (min 1 (t - (i.1 : ℝ))) * (l - V i) = 0 ∨
          (1 - max 0 (min 1 (t - (i.1 : ℝ)))) * V i +
            max 0 (min 1 (t - (i.1 : ℝ))) * (l - V i) = l
        rcases le_or_gt t (i.1 : ℝ) with hle | hgt
        · have hs_eq : max 0 (min 1 (t - (i.1 : ℝ))) = 0 := by
            rw [min_eq_right (by linarith), max_eq_left (by linarith)]
          rw [hs_eq]; dsimp [V]; split_ifs <;> simp
        · have hi_le : (i.1 : ℝ) + 1 ≤ t := hex i hgt
          have hs_eq : max 0 (min 1 (t - (i.1 : ℝ))) = 1 := by
            rw [min_eq_left (by linarith), max_eq_right zero_le_one]
          rw [hs_eq]; dsimp [V]; split_ifs <;> simp
    have hd_γ0 : dist u.1 (γ 0) ≤ 1 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_le_left zero_le_one, one_pow]
      have hterm : ∀ i : Fin d, ‖(u.1 - γ 0) i‖ ^ 2 ≤ 1 / (d : ℝ) := by
        intro i
        rw [Real.norm_eq_abs, sq_abs]
        have hi0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg i.1
        have hs0 : max 0 (min 1 ((0 : ℝ) - (i.1 : ℝ))) = 0 := by
          rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        simp only [PiLp.sub_apply]
        change (u.1 i - ((1 - max 0 (min 1 ((0 : ℝ) - (i.1 : ℝ)))) * V i +
          max 0 (min 1 ((0 : ℝ) - (i.1 : ℝ))) * V' i)) ^ 2 ≤ 1 / (d : ℝ)
        rw [hs0]
        dsimp [V]
        have hu0 := (u.2 i).1
        have hul := (u.2 i).2
        have hhalf_sq : (l / 2) ^ 2 = 1 / (d : ℝ) := by
          dsimp [l]; rw [div_pow, div_pow, hsqrt_sq]; field_simp
        split_ifs with hle
        · nlinarith
        · nlinarith
      calc ∑ i : Fin d, ‖(u.1 - γ 0) i‖ ^ 2
          ≤ ∑ _i : Fin d, (1 / (d : ℝ)) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one_div_cancel hd_pos.ne']
    have hd_γd : 1 ≤ dist u.1 (γ d) := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq,
        Real.le_sqrt zero_le_one (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), one_pow]
      have hterm : ∀ i : Fin d, 1 / (d : ℝ) ≤ ‖(u.1 - γ d) i‖ ^ 2 := by
        intro i
        rw [Real.norm_eq_abs, sq_abs]
        have hid : (i.1 : ℝ) + 1 ≤ (d : ℝ) := by
          have : i.1 + 1 ≤ d := i.2
          exact_mod_cast this
        have hsd : max 0 (min 1 ((d : ℝ) - (i.1 : ℝ))) = 1 := by
          rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        simp only [PiLp.sub_apply]
        change 1 / (d : ℝ) ≤ (u.1 i - ((1 - max 0 (min 1 ((d : ℝ) - (i.1 : ℝ)))) * V i +
          max 0 (min 1 ((d : ℝ) - (i.1 : ℝ))) * (l - V i))) ^ 2
        rw [hsd]
        dsimp [V]
        have hu0 := (u.2 i).1
        have hul := (u.2 i).2
        have hhalf_sq : (l / 2) ^ 2 = 1 / (d : ℝ) := by
          dsimp [l]; rw [div_pow, div_pow, hsqrt_sq]; field_simp
        split_ifs with hle
        · nlinarith
        · nlinarith
      calc (1 : ℝ)
          = ∑ _i : Fin d, (1 / (d : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_one_div_cancel hd_pos.ne']
        _ ≤ ∑ i : Fin d, ‖(u.1 - γ d) i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
    obtain ⟨t_star, ht_mem, ht_dist⟩ :=
      intermediate_value_Icc hd_pos.le (continuous_const.dist hγ_cont).continuousOn ⟨hd_γ0, hd_γd⟩
    obtain ⟨hγ_mem, j₀, hγ_is_face⟩ := hγ_face t_star ht_mem
    obtain ⟨hr, hd_face⟩ := hface_reach j₀ (γ t_star) hγ_mem hγ_is_face
    have hadj : G.Adj ⟨γ t_star, hγ_mem⟩ u := by
      change dist (γ t_star) u.1 = 1
      rwa [_root_.dist_comm]
    have htri := hr.dist_triangle_left u
    rw [G.dist_eq_one_iff_adj.2 hadj] at htri
    exact ⟨hr.trans (Adj.reachable hadj), by omega⟩
  have hediam_le : G.ediam ≤ 8 := by
    refine ediam_le_of_edist_le fun u v ↦ ?_
    have hu : G.dist u ⟨M, hM_mem⟩ ≤ 4 := by
      rw [SimpleGraph.dist_comm]; exact (hall_reach u).2
    have hv := (hall_reach v).2
    have htri := (hall_reach u).1.symm.dist_triangle_left v
    rw [← ((hall_reach u).1.symm.trans (hall_reach v).1).coe_dist_eq_edist]
    exact_mod_cast (by omega : G.dist u v ≤ 8)
  exact ⟨hediam_le, diam_le_of_ediam_le G 8 hediam_le⟩

/-! ### Lemma 5.2: Planar rectangles (`lem:RectancleBound`) -/

/-- **Lemma 5.2 (`\label{lem:RectancleBound}`, connectedness)**: for a planar rectangle
`planarRectangle l₁ l₂` with `0 < l₂ ≤ l₁`, the induced unit-distance subgraph is connected
if and only if `2 ≤ Real.sqrt (l₁ ^ 2 + l₂ ^ 2)`. -/
theorem planarRectangle_connected_iff {l₁ l₂ : ℝ} (hl₂ : 0 < l₂) (hl : l₂ ≤ l₁) :
    ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle l₁ l₂)).Connected ↔
      2 ≤ Real.sqrt (l₁ ^ 2 + l₂ ^ 2) := by
  have hl₁ : 0 < l₁ := hl₂.trans_le hl
  have hpos : ∀ i : Fin 2, 0 < planarPoint l₁ l₂ i := fun i ↦ by fin_cases i <;> assumption
  have hnorm : ‖planarPoint l₁ l₂‖ = Real.sqrt (l₁ ^ 2 + l₂ ^ 2) := norm_planarPoint l₁ l₂
  rw [planarRectangle_def, isClosed_convex_connected_iff
    (hyperrectangle_nonempty fun i ↦ (hpos i).le)
    (isClosed_hyperrectangle _) (convex_hyperrectangle _),
    enclosingERadius_hyperrectangle fun i ↦ (hpos i).le, hnorm]
  have hne0 : ENNReal.ofReal (Real.sqrt (l₁ ^ 2 + l₂ ^ 2) / 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  simp only [hne0, false_or, not_collinear_hyperrectangle le_rfl hpos, ENNReal.one_le_ofReal,
    not_false_eq_true, and_true]
  constructor <;> intro h <;> linarith

private lemma planarRectangle_narrow_wiggle_from_center {l₁ l₂ : ℝ} (hl₂ : 0 < l₂)
    (hl₂_lt1 : l₂ < 1) (hl : l₂ ≤ l₁) (hsum_sq : l₁ ^ 2 + l₂ ^ 2 = 4)
    (hM_mem : planarPoint (l₁ / 2) (l₂ / 2) ∈ planarRectangle l₁ l₂) :
    ∀ t ∈ Icc (0 : ℝ) (l₁ - 1),
      ∃ ht : planarPoint t 0 ∈ planarRectangle l₁ l₂,
        ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle l₁ l₂)).Reachable
          ⟨planarPoint (l₁ / 2) (l₂ / 2), hM_mem⟩ ⟨planarPoint t 0, ht⟩ ∧
        ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle l₁ l₂)).dist
          ⟨planarPoint (l₁ / 2) (l₂ / 2), hM_mem⟩ ⟨planarPoint t 0, ht⟩ ≤
          4 * Nat.ceil ((l₁ - 1) / (2 * (1 - Real.sqrt (1 - l₂ ^ 2)))) + 1 := by
  have hl₁ : 0 < l₁ := hl₂.trans_le hl
  let G := (unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle l₁ l₂)
  set δ : ℝ := 2 * (1 - Real.sqrt (1 - l₂ ^ 2))
  have hδ_pos : 0 < δ := by
    have hsq_lt : 1 - l₂ ^ 2 < 1 := by nlinarith
    have hsqrt_lt : Real.sqrt (1 - l₂ ^ 2) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; linarith
    dsimp [δ]; linarith
  set y : ℝ := (l₁ - 1) / δ
  have hl₁_gt1 : 1 < l₁ := by nlinarith
  have hy_pos : 0 < y := div_pos (by linarith) hδ_pos
  set K : ℕ := Nat.ceil y
  have hK_ge1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hy_pos).ne'
  set W : ℕ := 4 * K
  let O₀ := planarPoint 0 0
  have hO₀_mem : O₀ ∈ planarRectangle l₁ l₂ := by
    rw [mem_planarRectangle]
    simp only [O₀, planarPoint_zero, planarPoint_one]
    exact ⟨⟨le_rfl, hl₁.le⟩, ⟨le_rfl, hl₂.le⟩⟩
  let M₀ := planarPoint (l₁ - 1) 0
  have hM₀_mem : M₀ ∈ planarRectangle l₁ l₂ := by
    rw [mem_planarRectangle]
    simp only [M₀, planarPoint_zero, planarPoint_one]
    exact ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, hl₂.le⟩⟩
  let C₀ := planarPoint l₁ 0
  have hC₀_mem : C₀ ∈ planarRectangle l₁ l₂ := by
    rw [mem_planarRectangle]
    simp only [C₀, planarPoint_zero, planarPoint_one]
    exact ⟨⟨hl₁.le, le_rfl⟩, ⟨le_rfl, hl₂.le⟩⟩
  have hadj_M₀C₀ : G.Adj ⟨M₀, hM₀_mem⟩ ⟨C₀, hC₀_mem⟩ := by
    change dist M₀ C₀ = 1
    rw [dist_planarPoint, Real.sqrt_eq_one]
    ring
  let M := planarPoint (l₁ / 2) (l₂ / 2)
  have hadj_MO₀ : G.Adj ⟨M, hM_mem⟩ ⟨O₀, hO₀_mem⟩ := by
    change dist M O₀ = 1
    rw [dist_planarPoint, Real.sqrt_eq_one]
    linarith
  have hM_to_O₀ : G.Reachable ⟨M, hM_mem⟩ ⟨O₀, hO₀_mem⟩ ∧
      G.dist ⟨M, hM_mem⟩ ⟨O₀, hO₀_mem⟩ ≤ 1 :=
    ⟨Adj.reachable hadj_MO₀, (G.dist_eq_one_iff_adj.2 hadj_MO₀).le⟩
  have hadj_C₀M : G.Adj ⟨C₀, hC₀_mem⟩ ⟨M, hM_mem⟩ := by
    change dist C₀ M = 1
    rw [dist_planarPoint, Real.sqrt_eq_one]
    linarith
  have hM_to_M₀ : G.Reachable ⟨M, hM_mem⟩ ⟨M₀, hM₀_mem⟩ ∧
      G.dist ⟨M, hM_mem⟩ ⟨M₀, hM₀_mem⟩ ≤ 2 := by
    have htri := (Adj.reachable hadj_C₀M.symm).dist_triangle_left ⟨M₀, hM₀_mem⟩
    rw [G.dist_eq_one_iff_adj.2 hadj_C₀M.symm, G.dist_eq_one_iff_adj.2 hadj_M₀C₀.symm] at htri
    exact ⟨(Adj.reachable hadj_C₀M.symm).trans (Adj.reachable hadj_M₀C₀.symm), by omega⟩
  intro t ht
  have ht_mem : planarPoint t 0 ∈ planarRectangle l₁ l₂ := by
    rw [mem_planarRectangle]
    simp only [planarPoint_zero, planarPoint_one]
    exact ⟨⟨ht.1, by linarith [ht.2]⟩, ⟨le_rfl, hl₂.le⟩⟩
  refine ⟨ht_mem, ?_⟩
  rcases eq_or_lt_of_le hK_ge1 with hK1 | hK_gt1
  · have hrect_eq : planarRectangle l₁ l₂ = planarRectangle (1 + (l₁ - 1)) l₂ := by
      congr 1; ring
    let u' : planarRectangle (1 + (l₁ - 1)) l₂ := ⟨O₀, hrect_eq ▸ hO₀_mem⟩
    let v' : planarRectangle (1 + (l₁ - 1)) l₂ := ⟨planarPoint t 0, hrect_eq ▸ ht_mem⟩
    obtain ⟨hr', hd'⟩ := rectangleWiggle_dist_le_four_mul_ceil hl₂ hl₂_lt1
      (u := u') (by change (planarPoint 0 0) 0 ∈ Icc 0 (l₁ - 1); simp [hl₁_gt1.le])
      (by change (planarPoint 0 0) 1 = 0; simp)
      (v := v')
      (by change (planarPoint t 0) 0 ∈ Icc 0 (l₁ - 1); simp only [planarPoint_zero]; exact ht)
      (by change (planarPoint t 0) 1 = 0; simp)
    have hpush := unitDistInduce_reachable_of_isometry isometry_id
      (fun w hw ↦ hrect_eq.symm ▸ hw) hr'
    have hpush_d := unitDistInduce_dist_le_of_isometry isometry_id
      (fun w hw ↦ hrect_eq.symm ▸ hw) hr'
    have hd_O₀ : G.dist ⟨O₀, hO₀_mem⟩ ⟨planarPoint t 0, ht_mem⟩ ≤ W :=
      hpush_d.trans hd'
    have htri := hM_to_O₀.1.dist_triangle_left ⟨planarPoint t 0, ht_mem⟩
    refine ⟨hM_to_O₀.1.trans hpush, ?_⟩
    change G.dist ⟨M, hM_mem⟩ ⟨planarPoint t 0, ht_mem⟩ ≤ W + 1
    have hK1_eq : K = 1 := hK1.symm
    dsimp [W] at hd_O₀ ⊢
    rw [hK1_eq] at hd_O₀ ⊢
    omega
  · set x₂ : ℝ := (l₁ - 1) / 2
    have hx₂_pos : 0 < x₂ := by dsimp [x₂]; linarith
    set K' : ℕ := Nat.ceil (x₂ / δ)
    have hK'_bound : 4 * K' + 4 ≤ W := by
      have hy_le : y ≤ (K : ℝ) := Nat.le_ceil y
      have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 2 ≤ K)
      have hx₂_le : x₂ / δ ≤ ((K - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
        have hdiv : x₂ / δ = y / 2 := by dsimp [x₂, y]; ring
        linarith
      have hK'_le : K' ≤ K - 1 := Nat.ceil_le.2 hx₂_le
      dsimp [W]
      omega
    have hsub_rect : planarRectangle (1 + x₂) l₂ ⊆ planarRectangle l₁ l₂ := by
      intro p hp
      rw [mem_planarRectangle] at hp ⊢
      have hp0 := hp.1
      dsimp [x₂] at hp0
      exact ⟨⟨hp0.1, by linarith [hp0.2]⟩, hp.2⟩
    rcases le_or_gt t x₂ with ht_left | ht_right
    · have hu'_mem : O₀ ∈ planarRectangle (1 + x₂) l₂ := by
        rw [mem_planarRectangle]
        simp only [O₀, planarPoint_zero, planarPoint_one]
        exact ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, hl₂.le⟩⟩
      have hv'_mem : planarPoint t 0 ∈ planarRectangle (1 + x₂) l₂ := by
        rw [mem_planarRectangle]
        simp only [planarPoint_zero, planarPoint_one]
        exact ⟨⟨ht.1, by linarith⟩, ⟨le_rfl, hl₂.le⟩⟩
      obtain ⟨hr', hd'⟩ := rectangleWiggle_dist_le_four_mul_ceil hl₂ hl₂_lt1
        (u := ⟨O₀, hu'_mem⟩) (by change (planarPoint 0 0) 0 ∈ Icc 0 x₂; simp [hx₂_pos.le])
        (by change (planarPoint 0 0) 1 = 0; simp)
        (v := ⟨planarPoint t 0, hv'_mem⟩)
        (by
          change (planarPoint t 0) 0 ∈ Icc 0 x₂
          simp only [planarPoint_zero]
          exact ⟨ht.1, ht_left⟩)
        (by change (planarPoint t 0) 1 = 0; simp)
      have hpush := unitDistInduce_reachable_of_isometry isometry_id hsub_rect hr'
      have hpush_d := unitDistInduce_dist_le_of_isometry isometry_id hsub_rect hr'
      have hd_O₀ : G.dist ⟨O₀, hO₀_mem⟩ ⟨planarPoint t 0, ht_mem⟩ ≤ 4 * K' :=
        hpush_d.trans hd'
      have htri := hM_to_O₀.1.dist_triangle_left ⟨planarPoint t 0, ht_mem⟩
      refine ⟨hM_to_O₀.1.trans hpush, ?_⟩
      change G.dist ⟨M, hM_mem⟩ ⟨planarPoint t 0, ht_mem⟩ ≤ W + 1
      omega
    · have hu'_mem : planarPoint x₂ 0 ∈ planarRectangle (1 + x₂) l₂ := by
        rw [mem_planarRectangle]
        simp only [planarPoint_zero, planarPoint_one]
        exact ⟨⟨hx₂_pos.le, by linarith⟩, ⟨le_rfl, hl₂.le⟩⟩
      have hv'_mem : planarPoint (t - x₂) 0 ∈ planarRectangle (1 + x₂) l₂ := by
        rw [mem_planarRectangle]
        simp only [planarPoint_zero, planarPoint_one]
        exact ⟨⟨by linarith, by dsimp [x₂] at ht ⊢; linarith [ht.2]⟩, ⟨le_rfl, hl₂.le⟩⟩
      obtain ⟨hr', hd'⟩ := rectangleWiggle_dist_le_four_mul_ceil hl₂ hl₂_lt1
        (u := ⟨planarPoint x₂ 0, hu'_mem⟩)
        (by change (planarPoint x₂ 0) 0 ∈ Icc 0 x₂; simp [hx₂_pos.le])
        (by change (planarPoint x₂ 0) 1 = 0; simp)
        (v := ⟨planarPoint (t - x₂) 0, hv'_mem⟩)
        (by
          change (planarPoint (t - x₂) 0) 0 ∈ Icc 0 x₂
          simp only [planarPoint_zero]
          exact ⟨by linarith, by dsimp [x₂] at ht ⊢; linarith [ht.2]⟩)
        (by change (planarPoint (t - x₂) 0) 1 = 0; simp)
      let τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun p ↦ p + planarPoint x₂ 0
      have hτ_iso : Isometry τ := isometry_add_right (planarPoint x₂ 0)
      have hτ_maps : MapsTo τ (planarRectangle (1 + x₂) l₂) (planarRectangle l₁ l₂) := by
        intro p hp
        rw [mem_planarRectangle] at hp ⊢
        dsimp [τ]
        simp only [add_zero]
        have hp0 := hp.1
        have hp1 := hp.2
        dsimp [x₂] at hp0 ⊢
        exact ⟨⟨by linarith [hp0.1], by linarith [hp0.2]⟩, hp1⟩
      have hpush := unitDistInduce_reachable_of_isometry hτ_iso hτ_maps hr'
      have hpush_d := unitDistInduce_dist_le_of_isometry hτ_iso hτ_maps hr'
      have hτ_u : (⟨τ (planarPoint x₂ 0), hτ_maps hu'_mem⟩ : planarRectangle l₁ l₂) =
          ⟨M₀, hM₀_mem⟩ := by
        ext i; fin_cases i <;> simp [τ, M₀, x₂]
      have hτ_v : (⟨τ (planarPoint (t - x₂) 0), hτ_maps hv'_mem⟩ : planarRectangle l₁ l₂) =
          ⟨planarPoint t 0, ht_mem⟩ := by
        ext i; fin_cases i <;> simp [τ]
      rw [hτ_u, hτ_v] at hpush hpush_d
      have hd_M₀ : G.dist ⟨M₀, hM₀_mem⟩ ⟨planarPoint t 0, ht_mem⟩ ≤ 4 * K' :=
        hpush_d.trans hd'
      have htri := hM_to_M₀.1.dist_triangle_left ⟨planarPoint t 0, ht_mem⟩
      refine ⟨hM_to_M₀.1.trans hpush, ?_⟩
      change G.dist ⟨M, hM_mem⟩ ⟨planarPoint t 0, ht_mem⟩ ≤ W + 1
      omega

/-- **Lemma 5.2 (`\label{lem:RectancleBound}`, critical diameter bound)**: when `0 < l₂ ≤ l₁` and
`Real.sqrt (l₁ ^ 2 + l₂ ^ 2) = 2`, the graph diameter of
`(unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle l₁ l₂)` is at most `8` if
`1 ≤ l₂`, and at most `4 + 8 * Nat.ceil ((l₁ - 1) / (2 * (1 - Real.sqrt (1 - l₂ ^ 2))))` if
`l₂ < 1`. -/
theorem planarRectangle_critical_diam_bound {l₁ l₂ : ℝ} (hl₂ : 0 < l₂) (hl : l₂ ≤ l₁)
    (hdiag : Real.sqrt (l₁ ^ 2 + l₂ ^ 2) = 2) :
    ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle l₁ l₂)).diam ≤
      if 1 ≤ l₂ then 8 else
        4 + 8 * Nat.ceil ((l₁ - 1) / (2 * (1 - Real.sqrt (1 - l₂ ^ 2)))) := by
  have hl₁ : 0 < l₁ := hl₂.trans_le hl
  have hsum_sq : l₁ ^ 2 + l₂ ^ 2 = 4 := by
    have h1 := congrArg (· ^ 2) hdiag
    rw [Real.sq_sqrt (by positivity)] at h1
    linarith
  let G := (unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle l₁ l₂)
  split_ifs with hl₂_ge1
  · have hl₁_lt2 : l₁ < 2 := by nlinarith
    have hl₂_lt2 : l₂ < 2 := by nlinarith
    let M := planarPoint (l₁ / 2) (l₂ / 2)
    have hM_mem : M ∈ planarRectangle l₁ l₂ := by
      rw [mem_planarRectangle]
      simp only [M, planarPoint_zero, planarPoint_one]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hvert_adj : ∀ x y : ℝ, (x = 0 ∨ x = l₁) → (y = 0 ∨ y = l₂) →
        ∃ hV : planarPoint x y ∈ planarRectangle l₁ l₂,
          G.Adj ⟨M, hM_mem⟩ ⟨planarPoint x y, hV⟩ := by
      intro x y hx hy
      have hV : planarPoint x y ∈ planarRectangle l₁ l₂ := by
        rw [mem_planarRectangle]
        simp only [planarPoint_zero, planarPoint_one]
        refine ⟨?_, ?_⟩
        · rcases hx with rfl | rfl
          · exact ⟨le_rfl, hl₁.le⟩
          · exact ⟨hl₁.le, le_rfl⟩
        · rcases hy with rfl | rfl
          · exact ⟨le_rfl, hl₂.le⟩
          · exact ⟨hl₂.le, le_rfl⟩
      refine ⟨hV, ?_⟩
      change dist M (planarPoint x y) = 1
      rw [dist_planarPoint, Real.sqrt_eq_one]
      have hx_sq : (l₁ / 2 - x) ^ 2 = (l₁ / 2) ^ 2 := by rcases hx with rfl | rfl <;> ring
      have hy_sq : (l₂ / 2 - y) ^ 2 = (l₂ / 2) ^ 2 := by rcases hy with rfl | rfl <;> ring
      linarith
    have hside0 : ∀ (x₀ y₀ : ℝ) (hx₀ : x₀ = 0 ∨ x₀ = l₁) (hy₀ : y₀ = 0 ∨ y₀ = l₂)
        (P : EuclideanSpace ℝ (Fin 2)) (hP : P ∈ planarRectangle l₁ l₂),
        (P 0 = x₀ ∧ P 1 ∈ Icc 0 l₂) ∨ (P 1 = y₀ ∧ P 0 ∈ Icc 0 l₁) →
          G.Reachable ⟨M, hM_mem⟩ ⟨P, hP⟩ ∧ G.dist ⟨M, hM_mem⟩ ⟨P, hP⟩ ≤ 3 := by
      intro x₀ y₀ hx₀ hy₀ P hP hside
      obtain ⟨hV₀, hadj_MV₀⟩ := hvert_adj x₀ y₀ hx₀ hy₀
      have hP_pt : P = planarPoint (P 0) (P 1) := by ext i; fin_cases i <;> simp
      rcases hside with ⟨hPx, hPy⟩ | ⟨hPy, hPx⟩
      · let L : ℝ → EuclideanSpace ℝ (Fin 2) := fun h ↦
          planarPoint (if x₀ = 0 then h else l₁ - h) ((y₀ + P 1) / 2)
        have hy₀_mem : y₀ ∈ Icc 0 l₂ := by
          rcases hy₀ with rfl | rfl
          · exact ⟨le_rfl, hl₂.le⟩
          · exact ⟨hl₂.le, le_rfl⟩
        have hL_mem : ∀ h ∈ Icc 0 l₁, L h ∈ planarRectangle l₁ l₂ := by
          intro h hh
          rw [mem_planarRectangle]
          simp only [L, planarPoint_zero, planarPoint_one]
          refine ⟨?_, ⟨by linarith [hy₀_mem.1, hPy.1], by linarith [hy₀_mem.2, hPy.2]⟩⟩
          split_ifs
          · exact hh
          · exact ⟨by linarith [hh.2], by linarith [hh.1]⟩
        have hL_cont : Continuous L := by
          have heq : L = fun h : ℝ ↦
              (if x₀ = 0 then h else l₁ - h) • planarPoint 1 0 +
                ((y₀ + P 1) / 2) • planarPoint 0 1 := by
            ext h i; dsimp [L]; split_ifs <;> fin_cases i <;> simp
          rw [heq]; split_ifs <;> fun_prop
        have hL_eq : ∀ h : ℝ, dist (planarPoint x₀ y₀) (L h) = dist P (L h) := by
          intro h
          conv_rhs => rw [hP_pt]
          dsimp [L]
          rw [dist_planarPoint, dist_planarPoint]
          congr 1; rw [hPx]; ring
        have hd0 : dist (planarPoint x₀ y₀) (L 0) ≤ 1 := by
          dsimp [L]
          rw [dist_planarPoint, Real.sqrt_le_left zero_le_one]
          have hx_sq : (x₀ - (if x₀ = 0 then 0 else l₁ - 0)) ^ 2 = 0 := by
            rcases hx₀ with rfl | rfl <;> simp [hl₁.ne']
          have hy_sq : (y₀ - (y₀ + P 1) / 2) ^ 2 ≤ 1 := by
            nlinarith [hy₀_mem.1, hy₀_mem.2, hPy.1, hPy.2, hl₂_lt2]
          linarith
        have hdl : 1 ≤ dist (planarPoint x₀ y₀) (L l₁) := by
          dsimp [L]
          rw [dist_planarPoint, Real.le_sqrt zero_le_one (by positivity)]
          have hx_sq : (x₀ - (if x₀ = 0 then l₁ else l₁ - l₁)) ^ 2 = l₁ ^ 2 := by
            rcases hx₀ with rfl | rfl <;> simp [hl₁.ne']
          nlinarith [sq_nonneg (y₀ - (y₀ + P 1) / 2)]
        obtain ⟨h_star, hh_mem, hh_dist⟩ :=
          intermediate_value_Icc hl₁.le (continuous_const.dist hL_cont).continuousOn ⟨hd0, hdl⟩
        have hadj1 : G.Adj ⟨planarPoint x₀ y₀, hV₀⟩ ⟨L h_star, hL_mem h_star hh_mem⟩ := hh_dist
        have hadj2 : G.Adj ⟨L h_star, hL_mem h_star hh_mem⟩ ⟨P, hP⟩ := by
          change dist (L h_star) P = 1; rw [_root_.dist_comm, ← hL_eq]; exact hh_dist
        have hreach :=
          ((Adj.reachable hadj_MV₀).trans (Adj.reachable hadj1)).trans (Adj.reachable hadj2)
        have htri1 := (Adj.reachable hadj_MV₀).dist_triangle_left ⟨P, hP⟩
        have htri2 := (Adj.reachable hadj1).dist_triangle_left ⟨P, hP⟩
        rw [G.dist_eq_one_iff_adj.2 hadj_MV₀] at htri1
        rw [G.dist_eq_one_iff_adj.2 hadj1, G.dist_eq_one_iff_adj.2 hadj2] at htri2
        exact ⟨hreach, by omega⟩
      · let L : ℝ → EuclideanSpace ℝ (Fin 2) := fun h ↦
          planarPoint ((x₀ + P 0) / 2) (if y₀ = 0 then h else l₂ - h)
        have hx₀_mem : x₀ ∈ Icc 0 l₁ := by
          rcases hx₀ with rfl | rfl
          · exact ⟨le_rfl, hl₁.le⟩
          · exact ⟨hl₁.le, le_rfl⟩
        have hL_mem : ∀ h ∈ Icc 0 l₂, L h ∈ planarRectangle l₁ l₂ := by
          intro h hh
          rw [mem_planarRectangle]
          simp only [L, planarPoint_zero, planarPoint_one]
          refine ⟨⟨by linarith [hx₀_mem.1, hPx.1], by linarith [hx₀_mem.2, hPx.2]⟩, ?_⟩
          split_ifs
          · exact hh
          · exact ⟨by linarith [hh.2], by linarith [hh.1]⟩
        have hL_cont : Continuous L := by
          have heq : L = fun h : ℝ ↦
              ((x₀ + P 0) / 2) • planarPoint 1 0 +
                (if y₀ = 0 then h else l₂ - h) • planarPoint 0 1 := by
            ext h i; dsimp [L]; split_ifs <;> fin_cases i <;> simp
          rw [heq]; split_ifs <;> fun_prop
        have hL_eq : ∀ h : ℝ, dist (planarPoint x₀ y₀) (L h) = dist P (L h) := by
          intro h
          conv_rhs => rw [hP_pt]
          dsimp [L]
          rw [dist_planarPoint, dist_planarPoint]
          congr 1; rw [hPy]; ring
        have hd0 : dist (planarPoint x₀ y₀) (L 0) ≤ 1 := by
          dsimp [L]
          rw [dist_planarPoint, Real.sqrt_le_left zero_le_one]
          have hy_sq : (y₀ - (if y₀ = 0 then 0 else l₂ - 0)) ^ 2 = 0 := by
            rcases hy₀ with rfl | rfl <;> simp [hl₂.ne']
          have hx_sq : (x₀ - (x₀ + P 0) / 2) ^ 2 ≤ 1 := by
            nlinarith [hx₀_mem.1, hx₀_mem.2, hPx.1, hPx.2, hl₁_lt2]
          linarith
        have hdl : 1 ≤ dist (planarPoint x₀ y₀) (L l₂) := by
          dsimp [L]
          rw [dist_planarPoint, Real.le_sqrt zero_le_one (by positivity)]
          have hy_sq : (y₀ - (if y₀ = 0 then l₂ else l₂ - l₂)) ^ 2 = l₂ ^ 2 := by
            rcases hy₀ with rfl | rfl <;> simp [hl₂.ne']
          nlinarith [sq_nonneg (x₀ - (x₀ + P 0) / 2)]
        obtain ⟨h_star, hh_mem, hh_dist⟩ :=
          intermediate_value_Icc hl₂.le (continuous_const.dist hL_cont).continuousOn ⟨hd0, hdl⟩
        have hadj1 : G.Adj ⟨planarPoint x₀ y₀, hV₀⟩ ⟨L h_star, hL_mem h_star hh_mem⟩ := hh_dist
        have hadj2 : G.Adj ⟨L h_star, hL_mem h_star hh_mem⟩ ⟨P, hP⟩ := by
          change dist (L h_star) P = 1; rw [_root_.dist_comm, ← hL_eq]; exact hh_dist
        have hreach :=
          ((Adj.reachable hadj_MV₀).trans (Adj.reachable hadj1)).trans (Adj.reachable hadj2)
        have htri1 := (Adj.reachable hadj_MV₀).dist_triangle_left ⟨P, hP⟩
        have htri2 := (Adj.reachable hadj1).dist_triangle_left ⟨P, hP⟩
        rw [G.dist_eq_one_iff_adj.2 hadj_MV₀] at htri1
        rw [G.dist_eq_one_iff_adj.2 hadj1, G.dist_eq_one_iff_adj.2 hadj2] at htri2
        exact ⟨hreach, by omega⟩
    have hall : ∀ u : planarRectangle l₁ l₂,
        G.Reachable ⟨M, hM_mem⟩ u ∧ G.dist ⟨M, hM_mem⟩ u ≤ 4 := by
      intro u
      have hu_pt : u.1 = planarPoint (u.1 0) (u.1 1) := by ext i; fin_cases i <;> simp
      let vx : ℝ := if u.1 0 ≤ l₁ / 2 then 0 else l₁
      let vy : ℝ := if u.1 1 ≤ l₂ / 2 then 0 else l₂
      let vx' : ℝ := l₁ - vx
      let vy' : ℝ := l₂ - vy
      let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
        if t ≤ 1 then planarPoint ((1 - t) * vx + t * vx') vy
        else planarPoint vx' ((2 - t) * vy + (t - 1) * vy')
      have hγ_cont : Continuous γ := by
        refine Continuous.if_le ?_ ?_ continuous_id continuous_const fun t ht ↦ ?_
        · have heq : (fun t : ℝ ↦ planarPoint ((1 - t) * vx + t * vx') vy) = fun t : ℝ ↦
              ((1 - t) * vx + t * vx') • planarPoint 1 0 + vy • planarPoint 0 1 := by
            ext t i; fin_cases i <;> simp
          rw [heq]; fun_prop
        · have heq :
              (fun t : ℝ ↦ planarPoint vx' ((2 - t) * vy + (t - 1) * vy')) = fun t : ℝ ↦
              vx' • planarPoint 1 0 + ((2 - t) * vy + (t - 1) * vy') • planarPoint 0 1 := by
            ext t i; fin_cases i <;> simp
          rw [heq]; fun_prop
        · simp [ht]; ring
      have hγ_side : ∀ t ∈ Icc (0 : ℝ) 2, ∃ hγ : γ t ∈ planarRectangle l₁ l₂,
          G.Reachable ⟨M, hM_mem⟩ ⟨γ t, hγ⟩ ∧ G.dist ⟨M, hM_mem⟩ ⟨γ t, hγ⟩ ≤ 3 := by
        intro t ht
        rcases le_or_gt t 1 with ht1 | ht1
        · have hγ_eq : γ t = planarPoint ((1 - t) * vx + t * vx') vy := by simp [γ, ht1]
          have hγ_mem : γ t ∈ planarRectangle l₁ l₂ := by
            rw [hγ_eq, mem_planarRectangle]
            simp only [planarPoint_zero, planarPoint_one]
            have hvx : vx ∈ Icc 0 l₁ := by
              dsimp [vx]; split_ifs
              · exact ⟨le_rfl, hl₁.le⟩
              · exact ⟨hl₁.le, le_rfl⟩
            have hvx' : vx' ∈ Icc 0 l₁ := ⟨sub_nonneg.2 hvx.2, sub_le_self l₁ hvx.1⟩
            have hvy : vy ∈ Icc 0 l₂ := by
              dsimp [vy]; split_ifs
              · exact ⟨le_rfl, hl₂.le⟩
              · exact ⟨hl₂.le, le_rfl⟩
            exact ⟨⟨by nlinarith [ht.1, ht1, hvx.1, hvx'.1],
              by nlinarith [ht.1, ht1, hvx.2, hvx'.2]⟩, hvy⟩
          refine ⟨hγ_mem, hside0 vx vy (by dsimp [vx]; split_ifs <;> simp)
            (by dsimp [vy]; split_ifs <;> simp) (γ t) hγ_mem
            (Or.inr ⟨?_, (mem_planarRectangle.1 hγ_mem).1⟩)⟩
          rw [hγ_eq, planarPoint_one]
        · have hγ_eq : γ t = planarPoint vx' ((2 - t) * vy + (t - 1) * vy') := by
            simp [γ, not_le.2 ht1]
          have hγ_mem : γ t ∈ planarRectangle l₁ l₂ := by
            rw [hγ_eq, mem_planarRectangle]
            simp only [planarPoint_zero, planarPoint_one]
            have hvx : vx ∈ Icc 0 l₁ := by
              dsimp [vx]; split_ifs
              · exact ⟨le_rfl, hl₁.le⟩
              · exact ⟨hl₁.le, le_rfl⟩
            have hvx' : vx' ∈ Icc 0 l₁ := ⟨sub_nonneg.2 hvx.2, sub_le_self l₁ hvx.1⟩
            have hvy : vy ∈ Icc 0 l₂ := by
              dsimp [vy]; split_ifs
              · exact ⟨le_rfl, hl₂.le⟩
              · exact ⟨hl₂.le, le_rfl⟩
            have hvy' : vy' ∈ Icc 0 l₂ := ⟨sub_nonneg.2 hvy.2, sub_le_self l₂ hvy.1⟩
            exact ⟨hvx', ⟨by nlinarith [ht1, ht.2, hvy.1, hvy'.1],
              by nlinarith [ht1, ht.2, hvy.2, hvy'.2]⟩⟩
          refine ⟨hγ_mem, hside0 vx' vy (by dsimp [vx', vx]; split_ifs <;> simp)
            (by dsimp [vy]; split_ifs <;> simp) (γ t) hγ_mem
            (Or.inl ⟨?_, (mem_planarRectangle.1 hγ_mem).2⟩)⟩
          rw [hγ_eq, planarPoint_zero]
      have hd0 : dist u.1 (γ 0) ≤ 1 := by
        have hγ0 : γ 0 = planarPoint vx vy := by simp [γ]
        conv_lhs => rw [hu_pt, hγ0]
        rw [dist_planarPoint, Real.sqrt_le_left zero_le_one]
        have hu0 := (mem_planarRectangle.1 u.2).1
        have hu1 := (mem_planarRectangle.1 u.2).2
        have hx_sq : (u.1 0 - vx) ^ 2 ≤ (l₁ / 2) ^ 2 := by
          dsimp [vx]; split_ifs <;> nlinarith [hu0.1, hu0.2]
        have hy_sq : (u.1 1 - vy) ^ 2 ≤ (l₂ / 2) ^ 2 := by
          dsimp [vy]; split_ifs <;> nlinarith [hu1.1, hu1.2]
        linarith
      have hd2 : 1 ≤ dist u.1 (γ 2) := by
        have hγ2 : γ 2 = planarPoint vx' vy' := by simp [γ]; ring
        conv_rhs => rw [hu_pt, hγ2]
        rw [dist_planarPoint, Real.le_sqrt zero_le_one (by positivity)]
        have hu0 := (mem_planarRectangle.1 u.2).1
        have hu1 := (mem_planarRectangle.1 u.2).2
        have hx_sq : (l₁ / 2) ^ 2 ≤ (u.1 0 - vx') ^ 2 := by
          dsimp [vx', vx]; split_ifs <;> nlinarith [hu0.1, hu0.2]
        have hy_sq : (l₂ / 2) ^ 2 ≤ (u.1 1 - vy') ^ 2 := by
          dsimp [vy', vy]; split_ifs <;> nlinarith [hu1.1, hu1.2]
        linarith
      obtain ⟨t_star, ht_mem, ht_dist⟩ :=
        intermediate_value_Icc zero_le_two (continuous_const.dist hγ_cont).continuousOn ⟨hd0, hd2⟩
      obtain ⟨hγ_mem, hr, hd_side⟩ := hγ_side t_star ht_mem
      have hadj : G.Adj ⟨γ t_star, hγ_mem⟩ u := by
        change dist (γ t_star) u.1 = 1; rwa [_root_.dist_comm]
      have htri := hr.dist_triangle_left u
      rw [G.dist_eq_one_iff_adj.2 hadj] at htri
      exact ⟨hr.trans (Adj.reachable hadj), by omega⟩
    have hediam_le : G.ediam ≤ 8 := by
      refine ediam_le_of_edist_le fun u v ↦ ?_
      have hu : G.dist u ⟨M, hM_mem⟩ ≤ 4 := by
        rw [SimpleGraph.dist_comm]; exact (hall u).2
      have hv := (hall v).2
      have htri := (hall u).1.symm.dist_triangle_left v
      rw [← ((hall u).1.symm.trans (hall v).1).coe_dist_eq_edist]
      exact_mod_cast (by omega : G.dist u v ≤ 8)
    exact diam_le_of_ediam_le G 8 hediam_le
  · push Not at hl₂_ge1
    have hl₁_gt1 : 1 < l₁ := by nlinarith
    set W : ℕ := 4 * Nat.ceil ((l₁ - 1) / (2 * (1 - Real.sqrt (1 - l₂ ^ 2))))
    have hW_ge4 : 4 ≤ W := by
      have hsq_lt : 1 - l₂ ^ 2 < 1 := by nlinarith
      have hsqrt_lt : Real.sqrt (1 - l₂ ^ 2) < 1 := by
        rw [Real.sqrt_lt' zero_lt_one]; linarith
      have hpos : 0 < (l₁ - 1) / (2 * (1 - Real.sqrt (1 - l₂ ^ 2))) :=
        div_pos (by linarith) (by linarith)
      have hceil_pos : 1 ≤ Nat.ceil ((l₁ - 1) / (2 * (1 - Real.sqrt (1 - l₂ ^ 2)))) :=
        Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hpos).ne'
      dsimp [W]
      omega
    let C₀ := planarPoint l₁ 0
    have hC₀_mem : C₀ ∈ planarRectangle l₁ l₂ := by
      rw [mem_planarRectangle]
      simp only [C₀, planarPoint_zero, planarPoint_one]
      exact ⟨⟨hl₁.le, le_rfl⟩, ⟨le_rfl, hl₂.le⟩⟩
    let M := planarPoint (l₁ / 2) (l₂ / 2)
    have hM_mem : M ∈ planarRectangle l₁ l₂ := by
      rw [mem_planarRectangle]
      simp only [M, planarPoint_zero, planarPoint_one]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hadj_C₀M : G.Adj ⟨C₀, hC₀_mem⟩ ⟨M, hM_mem⟩ := by
      change dist C₀ M = 1
      rw [dist_planarPoint, Real.sqrt_eq_one]
      linarith
    have hL_reach_M := planarRectangle_narrow_wiggle_from_center hl₂ hl₂_ge1 hl hsum_sq hM_mem
    have hall_M : ∀ u : planarRectangle l₁ l₂,
        G.Reachable ⟨M, hM_mem⟩ u ∧ G.dist ⟨M, hM_mem⟩ u ≤ W + 2 := by
      suffices hquad : ∀ u : planarRectangle l₁ l₂,
          l₁ / 2 ≤ u.1 0 → l₂ / 2 ≤ u.1 1 →
            G.Reachable ⟨M, hM_mem⟩ u ∧ G.dist ⟨M, hM_mem⟩ u ≤ W + 2 by
        intro u
        let σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦
          planarPoint (if l₁ / 2 ≤ u.1 0 then p 0 else l₁ - p 0)
            (if l₂ / 2 ≤ u.1 1 then p 1 else l₂ - p 1)
        have hσ_iso : Isometry σ := by
          rw [isometry_iff_dist_eq]; intro p q
          have hp_pt : p = planarPoint (p 0) (p 1) := by ext i; fin_cases i <;> simp
          have hq_pt : q = planarPoint (q 0) (q 1) := by ext i; fin_cases i <;> simp
          dsimp only [σ]
          conv_rhs => rw [hp_pt, hq_pt]
          rw [dist_planarPoint, dist_planarPoint]; congr 1; split_ifs <;> ring
        have hσ_maps : MapsTo σ (planarRectangle l₁ l₂) (planarRectangle l₁ l₂) := by
          intro p hp
          rw [mem_planarRectangle]
          simp only [σ, planarPoint_zero, planarPoint_one]
          have hp0 := (mem_planarRectangle.1 hp).1
          have hp1 := (mem_planarRectangle.1 hp).2
          refine ⟨?_, ?_⟩
          · split_ifs
            · exact hp0
            · exact ⟨by linarith [hp0.2], by linarith [hp0.1]⟩
          · split_ifs
            · exact hp1
            · exact ⟨by linarith [hp1.2], by linarith [hp1.1]⟩
        have hσ_invol : ∀ p, σ (σ p) = p := fun p ↦ by
          ext i; fin_cases i <;> dsimp [σ] <;> split_ifs <;> simp
        have hσM : σ M = M := by
          ext i
          fin_cases i <;>
            simp only [σ, M, Fin.zero_eta, Fin.mk_one, Fin.isValue,
              planarPoint_zero, planarPoint_one] <;>
            split_ifs <;> ring
        obtain ⟨hr_u, hd_u⟩ := hquad ⟨σ u.1, hσ_maps u.2⟩
          (by
            change l₁ / 2 ≤ (σ u.1) 0
            dsimp only [σ]; simp only [planarPoint_zero]
            split_ifs with h
            · exact h
            · linarith [(mem_planarRectangle.1 u.2).1.2])
          (by
            change l₂ / 2 ≤ (σ u.1) 1
            dsimp only [σ]; simp only [planarPoint_one]
            split_ifs with h
            · exact h
            · linarith [(mem_planarRectangle.1 u.2).2.2])
        have hpush := unitDistInduce_reachable_of_isometry hσ_iso hσ_maps hr_u
        have hpush_d := unitDistInduce_dist_le_of_isometry hσ_iso hσ_maps hr_u
        have hM_eq : (⟨σ M, hσ_maps hM_mem⟩ : planarRectangle l₁ l₂) = ⟨M, hM_mem⟩ :=
          Subtype.ext hσM
        have hu_eq : (⟨σ (σ u.1), hσ_maps (hσ_maps u.2)⟩ : planarRectangle l₁ l₂) = u :=
          Subtype.ext (hσ_invol u.1)
        rw [hM_eq, hu_eq] at hpush hpush_d
        exact ⟨hpush, hpush_d.trans hd_u⟩
      intro u hu0 hu1
      have hu_pt : u.1 = planarPoint (u.1 0) (u.1 1) := by ext i; fin_cases i <;> simp
      have hu0_le : u.1 0 ≤ l₁ := (mem_planarRectangle.1 u.2).1.2
      have hu1_le : u.1 1 ≤ l₂ := (mem_planarRectangle.1 u.2).2.2
      set θ_max : ℝ := Real.arcsin (l₂ / 2)
      have hθ_pos : 0 < θ_max := Real.arcsin_pos.2 (half_pos hl₂)
      have hθ_lt : θ_max < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 (by linarith)
      have hsin_θ : Real.sin θ_max = l₂ / 2 := Real.sin_arcsin (by linarith) (by linarith)
      have hcos_θ : Real.cos θ_max = l₁ / 2 := by
        rw [Real.cos_arcsin]
        have hsq : 1 - (l₂ / 2) ^ 2 = (l₁ / 2) ^ 2 := by linarith
        rw [hsq, Real.sqrt_sq (div_nonneg hl₁.le zero_le_two)]
      let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
        if t ≤ l₁ - 1 then planarPoint t 0
        else planarPoint (l₁ - Real.cos (t - (l₁ - 1))) (Real.sin (t - (l₁ - 1)))
      have hγ_cont : Continuous γ := by
        refine Continuous.if_le ?_ ?_ continuous_id continuous_const fun t ht ↦ ?_
        · have heq : (fun t : ℝ ↦ planarPoint t 0) = fun t : ℝ ↦
              t • planarPoint 1 0 + (0 : ℝ) • planarPoint 0 1 := by
            ext t i; fin_cases i <;> simp
          rw [heq]; fun_prop
        · have heq :
              (fun t : ℝ ↦
                planarPoint (l₁ - Real.cos (t - (l₁ - 1))) (Real.sin (t - (l₁ - 1)))) =
              fun t : ℝ ↦
                (l₁ - Real.cos (t - (l₁ - 1))) • planarPoint 1 0 +
                  Real.sin (t - (l₁ - 1)) • planarPoint 0 1 := by
            ext t i; fin_cases i <;> simp
          rw [heq]; fun_prop
        · simp [ht]
      have hγ_path : ∀ t ∈ Icc (0 : ℝ) ((l₁ - 1) + θ_max),
          ∃ hγ : γ t ∈ planarRectangle l₁ l₂,
            G.Reachable ⟨M, hM_mem⟩ ⟨γ t, hγ⟩ ∧ G.dist ⟨M, hM_mem⟩ ⟨γ t, hγ⟩ ≤ W + 1 := by
        intro t ht
        rcases le_or_gt t (l₁ - 1) with ht1 | ht1
        · have hγ_eq : γ t = planarPoint t 0 := by simp [γ, ht1]
          obtain ⟨ht_mem, hr_L, hd_L⟩ := hL_reach_M t ⟨ht.1, ht1⟩
          have hγ_mem : γ t ∈ planarRectangle l₁ l₂ := hγ_eq ▸ ht_mem
          refine ⟨hγ_mem, ?_⟩
          have hpt_eq : (⟨γ t, hγ_mem⟩ : planarRectangle l₁ l₂) = ⟨planarPoint t 0, ht_mem⟩ :=
            Subtype.ext hγ_eq
          rw [hpt_eq]
          exact ⟨hr_L, hd_L⟩
        · have hγ_eq :
              γ t = planarPoint (l₁ - Real.cos (t - (l₁ - 1))) (Real.sin (t - (l₁ - 1))) := by
            simp [γ, not_le.2 ht1]
          set θ := t - (l₁ - 1)
          have hθ_mem : θ ∈ Icc 0 θ_max := ⟨by linarith, by linarith [ht.2]⟩
          have hsin_nonneg : 0 ≤ Real.sin θ :=
            Real.sin_nonneg_of_nonneg_of_le_pi hθ_mem.1 (by linarith [hθ_mem.2, Real.pi_pos])
          have hsin_le : Real.sin θ ≤ l₂ / 2 := by
            rw [← hsin_θ]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [Real.pi_pos]) hθ_lt.le hθ_mem.2
          have hcos_le1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
          have hcos_ge : l₁ / 2 ≤ Real.cos θ := by
            rw [← hcos_θ]
            exact Real.cos_le_cos_of_nonneg_of_le_pi
              hθ_mem.1 (by linarith [Real.pi_pos]) hθ_mem.2
          have hγ_mem : γ t ∈ planarRectangle l₁ l₂ := by
            rw [hγ_eq, mem_planarRectangle]
            simp only [planarPoint_zero, planarPoint_one]
            exact ⟨⟨by linarith, by linarith⟩, ⟨hsin_nonneg, by linarith⟩⟩
          have hadj_C₀γ : G.Adj ⟨C₀, hC₀_mem⟩ ⟨γ t, hγ_mem⟩ := by
            change dist C₀ (γ t) = 1
            rw [hγ_eq, dist_planarPoint, Real.sqrt_eq_one]
            have hsq : (l₁ - (l₁ - Real.cos θ)) ^ 2 + (0 - Real.sin θ) ^ 2 =
                Real.cos θ ^ 2 + Real.sin θ ^ 2 := by ring
            rw [hsq, Real.cos_sq_add_sin_sq]
          have htri := (Adj.reachable hadj_C₀M.symm).dist_triangle_left ⟨γ t, hγ_mem⟩
          rw [G.dist_eq_one_iff_adj.2 hadj_C₀M.symm, G.dist_eq_one_iff_adj.2 hadj_C₀γ] at htri
          exact ⟨hγ_mem, (Adj.reachable hadj_C₀M.symm).trans (Adj.reachable hadj_C₀γ), by omega⟩
      have hd0 : 1 ≤ dist u.1 (γ 0) := by
        have hγ0 : γ 0 = planarPoint 0 0 := by simp [γ, show (0 : ℝ) ≤ l₁ - 1 by linarith]
        conv_rhs => rw [hu_pt, hγ0]
        rw [dist_planarPoint, Real.le_sqrt zero_le_one (by positivity)]
        nlinarith
      have hd_end : dist u.1 (γ ((l₁ - 1) + θ_max)) ≤ 1 := by
        have hγ_end : γ ((l₁ - 1) + θ_max) = M := by
          ext i
          fin_cases i
          · simp [γ, not_le.2 (show l₁ - 1 < (l₁ - 1) + θ_max by linarith), hcos_θ, M]; ring
          · simp [γ, not_le.2 (show l₁ - 1 < (l₁ - 1) + θ_max by linarith), hsin_θ, M]
        conv_lhs => rw [hu_pt, hγ_end]
        dsimp [M]
        rw [dist_planarPoint, Real.sqrt_le_left zero_le_one]
        nlinarith
      obtain ⟨t_star, ht_mem, ht_dist⟩ :=
        intermediate_value_Icc' (by linarith) (continuous_const.dist hγ_cont).continuousOn
          ⟨hd_end, hd0⟩
      obtain ⟨hγ_mem, hr, hd_path⟩ := hγ_path t_star ht_mem
      have hadj : G.Adj ⟨γ t_star, hγ_mem⟩ u := by
        change dist (γ t_star) u.1 = 1; rwa [_root_.dist_comm]
      have htri := hr.dist_triangle_left u
      rw [G.dist_eq_one_iff_adj.2 hadj] at htri
      exact ⟨hr.trans (Adj.reachable hadj), by omega⟩
    have hediam_le : G.ediam ≤ (4 + 2 * W : ℕ) := by
      refine ediam_le_of_edist_le fun u v ↦ ?_
      have hu : G.dist u ⟨M, hM_mem⟩ ≤ W + 2 := by
        rw [SimpleGraph.dist_comm]; exact (hall_M u).2
      have hv := (hall_M v).2
      have htri := (hall_M u).1.symm.dist_triangle_left v
      rw [← ((hall_M u).1.symm.trans (hall_M v).1).coe_dist_eq_edist]
      exact_mod_cast (by omega : G.dist u v ≤ 4 + 2 * W)
    have hdiam :
        ((unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (planarRectangle l₁ l₂)).diam ≤
          4 + 2 * W :=
      diam_le_of_ediam_le G (4 + 2 * W) hediam_le
    dsimp [W] at hdiam
    omega

end Papers.arxiv_2102_12815
