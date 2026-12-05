module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Mohar, "Min-max theorem for the game
   of Cops and Robber on geodesic spaces", arXiv:2112.03018, https://arxiv.org/abs/2112.03018.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Papers.arxiv_2112_03018.Defs

/-!
# Geodesic Interpolation, Concrete Geodesic Spaces, and Extrema Helpers

Geodesic ball-shift and interpolation lemmas, scoped geodesic space instances on intervals,
closed balls, and `ℓ_p` products, and real-valued extrema/Lipschitz helpers for the formalization
of Bojan Mohar, *Min-max theorem for the game of Cops and Robber on geodesic spaces*
(`arXiv:2112.03018`, `CR_geodesic_spaces_minmaxthm.tex`).

## Main declarations

- **Geodesic interpolation & ball-shift lemmas**:
  - `Papers.arxiv_2112_03018.exists_dist_eq_of_le`,
    `Papers.arxiv_2112_03018.exists_ball_shift`,
    `Papers.arxiv_2112_03018.exists_ball_shift_pi`,
    `Papers.arxiv_2112_03018.exists_ball_radius_shift`,
    `Papers.arxiv_2112_03018.exists_ball_radius_shift_pi`,
    `Papers.arxiv_2112_03018.exists_step_split`,
    `Papers.arxiv_2112_03018.exists_via_anchor`,
    `Papers.arxiv_2112_03018.exists_via_anchor_pi`.
- **Concrete compact geodesic space instances**:
  - `Papers.arxiv_2112_03018.isGeodesicSpace_of_convex`,
    `Papers.arxiv_2112_03018.instIsGeodesicSpaceUnitInterval`,
    `Papers.arxiv_2112_03018.instIsGeodesicSpaceClosedBall`,
    `Papers.arxiv_2112_03018.instIsGeodesicSpaceWithLpProd`,
    `Papers.arxiv_2112_03018.instCompactSpaceWithLpProd`.
- **Image extrema & Lipschitz continuity helpers**:
  - `Papers.arxiv_2112_03018.sInf_image_congr`, `Papers.arxiv_2112_03018.sSup_image_congr`,
    `Papers.arxiv_2112_03018.sInf_image_add_const`,
    `Papers.arxiv_2112_03018.sSup_image_add_const`,
    `Papers.arxiv_2112_03018.nonempty_image_closedBall`,
    `Papers.arxiv_2112_03018.continuous_of_two_mul_dist`.

## Source correspondence

- `CR_geodesic_spaces_minmaxthm.tex`:
  - Section 2: `exists_dist_eq_of_le`, `exists_ball_shift`,
    `exists_ball_radius_shift`, `exists_step_split`, `exists_via_anchor`, and concrete geodesic
    space instances.
  - Section 3 (Examples 1 & 3: the $n$-ball and the $\ell_p$ cylinder $B \times I$):
    `instIsGeodesicSpaceClosedBall`, `instIsGeodesicSpaceUnitInterval`,
    `instIsGeodesicSpaceWithLpProd`, `instCompactSpaceWithLpProd`.
  - Section 4: `exists_ball_shift`, `exists_ball_shift_pi`,
    `continuous_of_two_mul_dist`.
  - Sections 5–7: `exists_step_split`,
    `exists_via_anchor`, `exists_via_anchor_pi`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_03018

section ExtremaHelpers

/-! ### 1. Image Extrema and Lipschitz Continuity Helpers -/

/-- Congruence for `sInf` of an image over a set. -/
lemma sInf_image_congr {α : Type*} {s : Set α} {g₁ g₂ : α → ℝ}
    (h : ∀ x ∈ s, g₁ x = g₂ x) : sInf (g₁ '' s) = sInf (g₂ '' s) := by
  congr 1; ext y; constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, by simp [h x hx]⟩

/-- Congruence for `sSup` of an image over a set. -/
lemma sSup_image_congr {α : Type*} {s : Set α} {g₁ g₂ : α → ℝ}
    (h : ∀ x ∈ s, g₁ x = g₂ x) : sSup (g₁ '' s) = sSup (g₂ '' s) := by
  congr 1; ext y; constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, by simp [h x hx]⟩

/-- Shifting a bounded-below function by a constant shifts its `sInf` over a nonempty set. -/
lemma sInf_image_add_const {α : Type*} {s : Set α} (hs : s.Nonempty) (g : α → ℝ)
    (hb : BddBelow (g '' s)) (a : ℝ) :
    sInf ((fun x ↦ g x + a) '' s) = sInf (g '' s) + a := by
  have hb' : BddBelow ((fun x ↦ g x + a) '' s) := by
    obtain ⟨m, hm⟩ := hb
    exact ⟨m + a, by rintro _ ⟨x, hx, rfl⟩; linarith [hm ⟨x, hx, rfl⟩]⟩
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_csInf (hs.image g) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [sub_le_iff_le_add]
    exact csInf_le hb' ⟨x, hx, rfl⟩
  · refine le_csInf (hs.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    linarith [csInf_le hb ⟨x, hx, rfl⟩]

/-- Shifting a bounded-above function by a constant shifts its `sSup` over a nonempty set. -/
lemma sSup_image_add_const {α : Type*} {s : Set α} (hs : s.Nonempty) (g : α → ℝ)
    (hb : BddAbove (g '' s)) (a : ℝ) :
    sSup ((fun x ↦ g x + a) '' s) = sSup (g '' s) + a := by
  have hb' : BddAbove ((fun x ↦ g x + a) '' s) := by
    obtain ⟨m, hm⟩ := hb
    exact ⟨m + a, by rintro _ ⟨x, hx, rfl⟩; linarith [hm ⟨x, hx, rfl⟩]⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (hs.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    linarith [le_csSup hb ⟨x, hx, rfl⟩]
  · rw [← le_sub_iff_add_le]
    refine csSup_le (hs.image g) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [le_sub_iff_add_le]
    exact le_csSup hb' ⟨x, hx, rfl⟩

/-- The image of a closed ball of nonnegative radius under any function is nonempty. -/
lemma nonempty_image_closedBall {α : Type*} [PseudoMetricSpace α] (x : α) {R : ℝ}
    (hR : 0 ≤ R) (g : α → ℝ) : (g '' Metric.closedBall x R).Nonempty :=
  ⟨g x, x, Metric.mem_closedBall_self hR, rfl⟩

/-- Any function `g : X → (Fin k → X) → ℝ` satisfying a `2`-Lipschitz bound in the product
metric is jointly continuous on `X × (Fin k → X)`. -/
lemma continuous_of_two_mul_dist {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    (g : X → (Fin k → X) → ℝ)
    (hg : ∀ r r' c c', |g r c - g r' c'| ≤ 2 * dist (r, c) (r', c')) :
    Continuous (fun p : X × (Fin k → X) ↦ g p.1 p.2) := by
  refine continuous_iff_continuousAt.2 fun p ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ?_
  refine ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩
  rw [Real.dist_eq]
  exact (hg q.1 p.1 q.2 p.2).trans_lt (by linarith)

end ExtremaHelpers

section GeodesicLemmas

/-! ### 2. Geodesic Interpolation and Ball-Shift Lemmas -/

variable {X : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]

/-- Along a geodesic from `x` to `y`, any intermediate distance `t ∈ [0, dist x y]` is
realized by a point `z` with `dist x z = t` and `dist z y = dist x y - t`. -/
theorem exists_dist_eq_of_le {x y : X} {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ dist x y) :
    ∃ z : X, dist x z = t ∧ dist z y = dist x y - t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact ⟨y, rfl, by simp⟩
  have hd : 0 < dist x y := lt_of_le_of_lt ht0 hlt
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  have hs : t / dist x y ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg ht0 hd.le, (div_le_one hd).mpr ht⟩
  refine ⟨γ (t / dist x y), ?_, ?_⟩
  · rw [hγ.dist_source_apply hs, div_mul_cancel₀ _ hd.ne']
  · rw [hγ.dist_apply_target hs]
    field_simp [hd.ne']

/-- **Ball-shift lemma**: if `dist a b ≤ δ` and `dist a x ≤ t` with `0 ≤ t`, then there exists `y`
with `dist b y ≤ t` and `dist x y ≤ δ`. Used for mimicking strategies across perturbed positions. -/
theorem exists_ball_shift {a b x : X} {δ t : ℝ} (hab : dist a b ≤ δ) (hax : dist a x ≤ t)
    (ht : 0 ≤ t) : ∃ y : X, dist b y ≤ t ∧ dist x y ≤ δ := by
  by_cases hbx : dist b x ≤ t
  · exact ⟨x, hbx, by simpa only [dist_self] using (dist_nonneg (x := a) (y := b)).trans hab⟩
  have hlt : t < dist b x := not_le.mp hbx
  obtain ⟨y, hby, hyx⟩ := exists_dist_eq_of_le ht hlt.le
  refine ⟨y, hby.le, ?_⟩
  have htri : dist b x ≤ dist b a + dist a x := dist_triangle b a x
  rw [dist_comm b a] at htri
  rw [dist_comm x y, hyx]
  linarith

/-- Product version of `exists_ball_shift` for `Fin k → X` (with the sup metric). -/
theorem exists_ball_shift_pi {k : ℕ} {a b x : Fin k → X} {δ t : ℝ} (hab : dist a b ≤ δ)
    (hax : dist a x ≤ t) (ht : 0 ≤ t) : ∃ y : Fin k → X, dist b y ≤ t ∧ dist x y ≤ δ := by
  have hδ : 0 ≤ δ := (dist_nonneg (x := a) (y := b)).trans hab
  have hcoord : ∀ i : Fin k, ∃ y : X, dist (b i) y ≤ t ∧ dist (x i) y ≤ δ := fun i ↦
    exists_ball_shift ((dist_le_pi_dist a b i).trans hab) ((dist_le_pi_dist a x i).trans hax) ht
  choose y hyb hyx using hcoord
  refine ⟨y, (dist_pi_le_iff ht).2 hyb, (dist_pi_le_iff hδ).2 hyx⟩

/-- **Ball-radius shift lemma**: if `dist a x ≤ t` and `0 ≤ t'`, there exists `y` with
`dist a y ≤ t'` and `dist x y ≤ |t - t'|`. -/
theorem exists_ball_radius_shift {a x : X} {t t' : ℝ} (hax : dist a x ≤ t) (ht' : 0 ≤ t') :
    ∃ y : X, dist a y ≤ t' ∧ dist x y ≤ |t - t'| := by
  by_cases h : dist a x ≤ t'
  · exact ⟨x, h, by simpa only [dist_self] using abs_nonneg (t - t')⟩
  have hlt : t' < dist a x := not_le.mp h
  obtain ⟨y, hay, hyx⟩ := exists_dist_eq_of_le ht' hlt.le
  refine ⟨y, hay.le, ?_⟩
  rw [dist_comm x y, hyx]
  have hsub : dist a x - t' ≤ t - t' := sub_le_sub_right hax t'
  exact hsub.trans (le_abs_self (t - t'))

/-- Product version of `exists_ball_radius_shift` for `Fin k → X`. -/
theorem exists_ball_radius_shift_pi {k : ℕ} {a x : Fin k → X} {t t' : ℝ} (hax : dist a x ≤ t)
    (ht' : 0 ≤ t') : ∃ y : Fin k → X, dist a y ≤ t' ∧ dist x y ≤ |t - t'| := by
  have hcoord : ∀ i : Fin k, ∃ y : X, dist (a i) y ≤ t' ∧ dist (x i) y ≤ |t - t'| := fun i ↦
    exists_ball_radius_shift ((dist_le_pi_dist a x i).trans hax) ht'
  choose y hya hyx using hcoord
  refine ⟨y, (dist_pi_le_iff ht').2 hya, (dist_pi_le_iff (abs_nonneg _)).2 hyx⟩

/-- **Step-splitting lemma**: if `dist x y ≤ t₁ + t₂` with `t₁, t₂ ≥ 0`, then there is an
intermediate point `z` with `dist x z ≤ t₁` and `dist z y ≤ t₂`. -/
theorem exists_step_split {x y : X} {t₁ t₂ : ℝ} (hxy : dist x y ≤ t₁ + t₂) (ht₁ : 0 ≤ t₁)
    (ht₂ : 0 ≤ t₂) : ∃ z : X, dist x z ≤ t₁ ∧ dist z y ≤ t₂ := by
  by_cases hxyt : dist x y ≤ t₁
  · exact ⟨y, hxyt, by simpa only [dist_self] using ht₂⟩
  obtain ⟨z, hxz, hzy⟩ := exists_dist_eq_of_le ht₁ (not_le.mp hxyt).le
  exact ⟨z, hxz.le, by linarith⟩

/-- **Anchor-projection lemma**: if `dist x a ≤ δ` and `dist a r' ≤ t` with `0 ≤ t`, then there
is `r''` with `dist x r'' ≤ t` and `dist r'' r' ≤ δ`. -/
theorem exists_via_anchor {x a r' : X} {δ t : ℝ} (hxa : dist x a ≤ δ) (har' : dist a r' ≤ t)
    (ht : 0 ≤ t) : ∃ r'' : X, dist x r'' ≤ t ∧ dist r'' r' ≤ δ := by
  by_cases hxr' : dist x r' ≤ t
  · exact ⟨r', hxr', by simpa only [dist_self] using (dist_nonneg (x := x) (y := a)).trans hxa⟩
  obtain ⟨r'', hxr'', hr''r'⟩ := exists_dist_eq_of_le ht (not_le.mp hxr').le
  have htri : dist x r' ≤ dist x a + dist a r' := dist_triangle x a r'
  exact ⟨r'', hxr''.le, by linarith⟩

/-- Product version of `exists_via_anchor` for `Fin k → X`. -/
theorem exists_via_anchor_pi {k : ℕ} {x a r' : Fin k → X} {δ t : ℝ} (hxa : dist x a ≤ δ)
    (har' : dist a r' ≤ t) (ht : 0 ≤ t) : ∃ r'' : Fin k → X, dist x r'' ≤ t ∧ dist r'' r' ≤ δ := by
  have hδ : 0 ≤ δ := (dist_nonneg (x := x) (y := a)).trans hxa
  have hcoord : ∀ i : Fin k, ∃ r'' : X, dist (x i) r'' ≤ t ∧ dist r'' (r' i) ≤ δ := fun i ↦
    exists_via_anchor ((dist_le_pi_dist x a i).trans hxa) ((dist_le_pi_dist a r' i).trans har') ht
  choose r'' hx hr' using hcoord
  refine ⟨r'', (dist_pi_le_iff ht).2 hx, (dist_pi_le_iff hδ).2 hr'⟩

end GeodesicLemmas

section ConcreteGeodesicSpaces

/-! ### 3. Convex Subsets and $\ell_p$ Products of Geodesic Spaces -/

/-- Any convex subset of a real seminormed vector space is a geodesic space. -/
theorem isGeodesicSpace_of_convex {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) : TauCeti.IsGeodesicSpace s where
  exists_isGeodesicSegment x y := by
    let γ : ℝ → s := fun t ↦
      if ht : t ∈ Set.Icc (0 : ℝ) 1 then
        ⟨AffineMap.lineMap (x : E) (y : E) t,
          hs.lineMap_mem x.2 y.2 ht⟩
      else if t < 0 then x else y
    refine ⟨γ, ?_⟩
    have h0 : γ 0 = x := by
      apply Subtype.ext
      simp [γ]
    have h1 : γ 1 = y := by
      apply Subtype.ext
      simp [γ]
    refine ⟨h0, h1, fun s' hs' t' ht' ↦ ?_⟩
    simp only [γ, hs', ht', ↓reduceDIte]
    change dist (AffineMap.lineMap (x : E) (y : E) s') (AffineMap.lineMap (x : E) (y : E) t') =
      |s' - t'| * dist (x : E) (y : E)
    rw [dist_lineMap_lineMap, Real.dist_eq]

/-- Scoped geodesic space instance on the unit interval `[0, 1]`. -/
scoped instance instIsGeodesicSpaceUnitInterval : TauCeti.IsGeodesicSpace unitInterval :=
  isGeodesicSpace_of_convex (convex_Icc (0 : ℝ) 1)

/-- Scoped geodesic space instance on any closed ball in a real seminormed vector space. -/
scoped instance instIsGeodesicSpaceClosedBall {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (x : E) (r : ℝ) : TauCeti.IsGeodesicSpace (Metric.closedBall x r) :=
  isGeodesicSpace_of_convex (convex_closedBall x r)

private lemma dist_withLp_prod_of_le {p : ENNReal} [Fact (1 ≤ p)] {α β : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β] (a b : WithLp p (α × β))
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {γ₁ : ℝ → α} (hγ₁ : TauCeti.IsGeodesicSegment γ₁ a.fst b.fst)
    {γ₂ : ℝ → β} (hγ₂ : TauCeti.IsGeodesicSegment γ₂ a.snd b.snd) :
    dist (WithLp.toLp p (γ₁ s, γ₂ s)) (WithLp.toLp p (γ₁ t, γ₂ t)) = |s - t| * dist a b := by
  have h1 := hγ₁.dist_eq s hs t ht
  have h2 := hγ₂.dist_eq s hs t ht
  rcases p.dichotomy with rfl | hp
  · simp only [WithLp.prod_dist_eq_sup, WithLp.toLp_fst, WithLp.toLp_snd, h1, h2]
    rw [← mul_max_of_nonneg _ _ (abs_nonneg (s - t))]
  · have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
    have hinv : p.toReal * (1 / p.toReal) = 1 := mul_div_cancel₀ 1 hp0.ne'
    rw [WithLp.prod_dist_eq_add hp0, WithLp.prod_dist_eq_add hp0]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, h1, h2]
    rw [Real.mul_rpow (abs_nonneg _) dist_nonneg, Real.mul_rpow (abs_nonneg _) dist_nonneg,
      ← mul_add, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _)
        (add_nonneg (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _)),
      ← Real.rpow_mul (abs_nonneg _), hinv, Real.rpow_one]

/-- Scoped geodesic space instance on the `ℓ_p` product `WithLp p (α × β)` for `1 ≤ p ≤ ∞`. -/
scoped instance instIsGeodesicSpaceWithLpProd {p : ENNReal} [Fact (1 ≤ p)] {α β : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β] [TauCeti.IsGeodesicSpace α]
    [TauCeti.IsGeodesicSpace β] : TauCeti.IsGeodesicSpace (WithLp p (α × β)) where
  exists_isGeodesicSegment a b := by
    obtain ⟨γ₁, hγ₁⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment a.fst b.fst
    obtain ⟨γ₂, hγ₂⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment a.snd b.snd
    refine ⟨fun t ↦ WithLp.toLp p (γ₁ t, γ₂ t), ?_, ?_, fun s hs t ht ↦ ?_⟩
    · exact (WithLp.equiv p (α × β)).injective (Prod.ext hγ₁.source hγ₂.source)
    · exact (WithLp.equiv p (α × β)).injective (Prod.ext hγ₁.target hγ₂.target)
    · exact dist_withLp_prod_of_le a b hs ht hγ₁ hγ₂

/-- Scoped compact space instance on the `ℓ_p` product `WithLp p (α × β)`. -/
scoped instance instCompactSpaceWithLpProd {p : ENNReal} {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [CompactSpace α] [CompactSpace β] :
    CompactSpace (WithLp p (α × β)) :=
  (WithLp.homeomorphProd p α β).symm.compactSpace

end ConcreteGeodesicSpaces

end Papers.arxiv_2112_03018

end
