module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant Raj, Francis Bach, "Convergence of
   Uncertainty Sampling for Active Learning", arXiv:2110.15784 (v1),
   https://arxiv.org/abs/2110.15784. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Multi-Class Structured Feature Map, Margin Differences, and Top-Two Selectors

Formalization of the structured multi-class weight space `MultiClassWeight k E`, the blockwise
feature map $\phi(x, y)$, margin differences $\delta_x(y, y') = \phi(x, y) - \phi(x, y')$,
deterministic top-score and competitor selectors (`argmaxFin`, `multiClassCompetitor`,
`multiClassTopClass`, `multiClassSecondClass`), and their Borel measurability from Raj and Bach
(2021), *Convergence of Uncertainty Sampling for Active Learning* (`arXiv:2110.15784v1`), Section
2.2, Section 3.2, and Appendix B.

## Main declarations

- `Papers.arxiv_2110_15784.MultiClassWeight`: stacked `k`-class weight space `PiLp 2`.
- `Papers.arxiv_2110_15784.multiClassFeature`, `Papers.arxiv_2110_15784.multiClassDelta`:
  block feature map $\phi(x, y)$ and margin vector $\delta_x(y, y') = \phi(x, y) - \phi(x, y')$.
- `Papers.arxiv_2110_15784.norm_multiClassDelta_sq`,
  `Papers.arxiv_2110_15784.inner_multiClassFeature`,
  `Papers.arxiv_2110_15784.inner_multiClassDelta`: Euclidean norm and inner-product identities.
- `Papers.arxiv_2110_15784.argmaxFin`, `Papers.arxiv_2110_15784.multiClassCompetitor`,
  `Papers.arxiv_2110_15784.multiClassTopClass`,
  `Papers.arxiv_2110_15784.multiClassSecondClass`: deterministic tie-broken class maximizers.
- `Papers.arxiv_2110_15784.abs_top_sub_second_le_abs_delta`: margin gap inequality
  $|s(y_{(1)}^\star) - s(y_{(2)}^\star)| \le |\langle \theta, \delta_x(y, y^\star) \rangle|$.
- `Papers.arxiv_2110_15784.measurable_multiClassCompetitor`,
  `Papers.arxiv_2110_15784.measurable_multiClassDelta_competitor`,
  `Papers.arxiv_2110_15784.measurable_multiClassTopScore`,
  `Papers.arxiv_2110_15784.measurable_multiClassTrueScore`: joint Borel measurability.
-/

public section

namespace Papers.arxiv_2110_15784

open scoped InnerProductSpace

/-- Multi-class weight vector stacking `k` class predictors in `L²` product space. -/
abbrev MultiClassWeight (k : ℕ) (E : Type*) := PiLp 2 (fun _ : Fin k => E)

section MultiClassFeatures

variable {E : Type*} [NormedAddCommGroup E]

/-- Structured multi-class feature map placing `x` in block `y` and `0` elsewhere. -/
noncomputable def multiClassFeature {k : ℕ} (x : E) (y : Fin k) : MultiClassWeight k E :=
  WithLp.toLp 2 (fun i => if i = y then x else 0)

/-- Definitional formula for `multiClassFeature`. -/
theorem multiClassFeature_def {k : ℕ} (x : E) (y : Fin k) :
    multiClassFeature x y = WithLp.toLp 2 (fun i => if i = y then x else 0) := by
  unfold multiClassFeature
  rfl

/-- Coordinate evaluation of `multiClassFeature`. -/
@[simp]
theorem multiClassFeature_apply {k : ℕ} (x : E) (y i : Fin k) :
    multiClassFeature x y i = if i = y then x else 0 := by
  unfold multiClassFeature
  rfl

/-- Difference of structured feature maps `multiClassFeature x y - multiClassFeature x y'`. -/
noncomputable def multiClassDelta {k : ℕ} (x : E) (y y' : Fin k) : MultiClassWeight k E :=
  multiClassFeature x y - multiClassFeature x y'

/-- Definitional formula for `multiClassDelta`. -/
theorem multiClassDelta_def {k : ℕ} (x : E) (y y' : Fin k) :
    multiClassDelta x y y' = multiClassFeature x y - multiClassFeature x y' := by
  unfold multiClassDelta
  rfl

/-- Coordinate evaluation of `multiClassDelta`. -/
@[simp]
theorem multiClassDelta_apply {k : ℕ} (x : E) (y y' i : Fin k) :
    multiClassDelta x y y' i = (if i = y then x else 0) - (if i = y' then x else 0) := by
  unfold multiClassDelta
  simp [multiClassFeature_apply]

/-- Squared Euclidean norm of `multiClassDelta x y y'`. -/
theorem norm_multiClassDelta_sq {k : ℕ} (x : E) (y y' : Fin k) :
    ‖multiClassDelta x y y'‖ ^ 2 = if y = y' then 0 else 2 * ‖x‖ ^ 2 := by
  split_ifs with h
  · subst h
    simp [multiClassDelta_def]
  · rw [PiLp.norm_sq_eq_of_L2]
    have hsum : (∑ i : Fin k, ‖multiClassDelta x y y' i‖ ^ 2) =
        ‖multiClassDelta x y y' y‖ ^ 2 + ‖multiClassDelta x y y' y'‖ ^ 2 := by
      rw [Finset.sum_eq_add y y' h]
      · rintro i _ ⟨hiy, hiy'⟩
        simp only [multiClassDelta_apply, hiy, hiy', ite_false, sub_self, norm_zero,
          zero_pow two_ne_zero]
      · intro hy
        exact False.elim (hy (Finset.mem_univ y))
      · intro hy'
        exact False.elim (hy' (Finset.mem_univ y'))
    rw [hsum]
    have hne : y' ≠ y := Ne.symm h
    simp only [multiClassDelta_apply, ite_true, h, ite_false, hne, sub_zero, zero_sub]
    rw [norm_neg, two_mul]

/-- Continuity of `x ↦ multiClassFeature x y` for each fixed class `y`. -/
theorem continuous_multiClassFeature {k : ℕ} (y : Fin k) :
    Continuous (fun x : E => multiClassFeature (E := E) x y) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin k => E)).comp (continuous_pi fun i => ?_)
  by_cases hi : i = y
  · simp only [hi, ↓reduceIte]
    exact continuous_id
  · simp only [hi, ↓reduceIte]
    exact continuous_const

/-- Continuity of `x ↦ multiClassDelta x y y'` for fixed classes `y, y'`. -/
theorem continuous_multiClassDelta {k : ℕ} (y y' : Fin k) :
    Continuous (fun x : E => multiClassDelta (E := E) x y y') :=
  (continuous_multiClassFeature y).sub (continuous_multiClassFeature y')

/-- Joint continuity of `(x, y, y') ↦ multiClassDelta x y y'` on `E × Fin k × Fin k`. -/
theorem continuous_multiClassDelta_prod {k : ℕ} :
    Continuous (fun q : E × Fin k × Fin k => multiClassDelta (E := E) q.1 q.2.1 q.2.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀, c₀⟩
  have hopen : IsOpen (Prod.snd ⁻¹' ({(y₀, c₀)} : Set (Fin k × Fin k))) :=
    (isOpen_discrete ({(y₀, c₀)} : Set (Fin k × Fin k))).preimage
      (continuous_snd : Continuous (Prod.snd : E × Fin k × Fin k → Fin k × Fin k))
  have hev : (fun q : E × Fin k × Fin k => multiClassDelta (E := E) q.1 q.2.1 q.2.2) =ᶠ[
      nhds (x₀, y₀, c₀)] fun q => multiClassDelta (E := E) q.1 y₀ c₀ := by
    filter_upwards [hopen.mem_nhds rfl] with q hq
    rcases q with ⟨x, y, c⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
    rfl
  exact ((continuous_multiClassDelta y₀ c₀).comp continuous_fst).continuousAt.congr hev.symm

end MultiClassFeatures

section Selectors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner product with `multiClassFeature x y` extracts the `y`-th block inner product. -/
@[simp]
theorem inner_multiClassFeature {k : ℕ} (θ : MultiClassWeight k E) (x : E) (y : Fin k) :
    ⟪θ, multiClassFeature x y⟫_ℝ = ⟪θ y, x⟫_ℝ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single y]
  · simp
  · intro i _ hi
    simp only [multiClassFeature_apply, hi, ite_false, inner_zero_right]
  · intro hy
    exact False.elim (hy (Finset.mem_univ y))

/-- Inner product with `multiClassDelta x y y'` equals `⟪θ y, x⟫_ℝ - ⟪θ y', x⟫_ℝ`. -/
@[simp]
theorem inner_multiClassDelta {k : ℕ} (θ : MultiClassWeight k E) (x : E) (y y' : Fin k) :
    ⟪θ, multiClassDelta x y y'⟫_ℝ = ⟪θ y, x⟫_ℝ - ⟪θ y', x⟫_ℝ := by
  simp [multiClassDelta_def, inner_sub_right]

/-- Deterministic smallest-index maximizer of `f` over a nonempty subset `S : Finset (Fin k)`. -/
noncomputable def argmaxFin {k : ℕ} (S : Finset (Fin k)) (hne : S.Nonempty)
    (f : Fin k → ℝ) : Fin k :=
  (@Finset.filter (Fin k) (fun z => f z = S.sup' hne f) (Classical.decPred _) S).min'
    (by
      obtain ⟨z₀, hz₀, hmax⟩ := Finset.exists_max_image S f hne
      have hsup : S.sup' hne f = f z₀ :=
        le_antisymm (Finset.sup'_le _ _ fun z hz => hmax z hz) (Finset.le_sup' f hz₀)
      exact ⟨z₀, (@Finset.mem_filter (Fin k) (fun z => f z = S.sup' hne f)
        (Classical.decPred _) S z₀).mpr ⟨hz₀, hsup.symm⟩⟩)

/-- Membership of `argmaxFin S hne f` in `S`. -/
theorem argmaxFin_mem {k : ℕ} (S : Finset (Fin k)) (hne : S.Nonempty)
    (f : Fin k → ℝ) : argmaxFin S hne f ∈ S :=
  ((@Finset.mem_filter (Fin k) (fun z => f z = S.sup' hne f) (Classical.decPred _) S _).mp
    (Finset.min'_mem
      (@Finset.filter (Fin k) (fun z => f z = S.sup' hne f) (Classical.decPred _) S) _)).1

/-- Maximality of `argmaxFin S hne f` on `S`. -/
theorem le_argmaxFin {k : ℕ} (S : Finset (Fin k)) (hne : S.Nonempty)
    (f : Fin k → ℝ) {z : Fin k} (hz : z ∈ S) : f z ≤ f (argmaxFin S hne f) := by
  have hEq : f (argmaxFin S hne f) = S.sup' hne f :=
    ((@Finset.mem_filter (Fin k) (fun z => f z = S.sup' hne f) (Classical.decPred _) S _).mp
      (Finset.min'_mem
        (@Finset.filter (Fin k) (fun z => f z = S.sup' hne f) (Classical.decPred _) S) _)).2
  rw [hEq]
  exact Finset.le_sup' f hz

/-- Exact characterization of `argmaxFin S hne f = c`. -/
theorem argmaxFin_eq_iff {k : ℕ} (S : Finset (Fin k)) (hne : S.Nonempty)
    (f : Fin k → ℝ) (c : Fin k) :
    argmaxFin S hne f = c ↔
      c ∈ S ∧ S.sup' hne f ≤ f c ∧ ∀ z ∈ S, z < c → f z < f c := by
  have hEqSup : f (argmaxFin S hne f) = S.sup' hne f :=
    ((@Finset.mem_filter (Fin k) (fun z => f z = S.sup' hne f) (Classical.decPred _) S _).mp
      (Finset.min'_mem
        (@Finset.filter (Fin k) (fun z => f z = S.sup' hne f) (Classical.decPred _) S) _)).2
  constructor
  · rintro rfl
    refine ⟨argmaxFin_mem S hne f,
      Finset.sup'_le hne f (fun z hz => le_argmaxFin S hne f hz), fun z hz hlt => ?_⟩
    refine lt_of_le_of_ne (le_argmaxFin S hne f hz) fun heq => ?_
    have hz_mem : z ∈ @Finset.filter (Fin k) (fun w => f w = S.sup' hne f)
        (Classical.decPred _) S :=
      (@Finset.mem_filter (Fin k) (fun w => f w = S.sup' hne f)
        (Classical.decPred _) S z).mpr ⟨hz, heq.trans hEqSup⟩
    exact absurd (Finset.min'_le _ z hz_mem) (not_le_of_gt hlt)
  · rintro ⟨hc, hle, hlt⟩
    have hc_eq : f c = S.sup' hne f := le_antisymm (Finset.le_sup' f hc) hle
    have hc_mem : c ∈ @Finset.filter (Fin k) (fun w => f w = S.sup' hne f)
        (Classical.decPred _) S :=
      (@Finset.mem_filter (Fin k) (fun w => f w = S.sup' hne f)
        (Classical.decPred _) S c).mpr ⟨hc, hc_eq⟩
    have hle_c : argmaxFin S hne f ≤ c := Finset.min'_le _ c hc_mem
    have hc_le : c ≤ argmaxFin S hne f := by
      by_contra hnot
      have hlt_c : argmaxFin S hne f < c := lt_of_not_ge hnot
      have hlt_val := hlt (argmaxFin S hne f) (argmaxFin_mem S hne f) hlt_c
      linarith
    exact le_antisymm hle_c hc_le

/-- Highest-scoring competing class `z ≠ y` for predictor `θ` and input `x`. -/
noncomputable def multiClassCompetitor {k : ℕ} (hk : 2 ≤ k) (θ : MultiClassWeight k E)
    (x : E) (y : Fin k) : Fin k :=
  argmaxFin (Finset.univ.erase y)
    (by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ,
        Fintype.card_fin]
      omega)
    (fun z => ⟪θ z, x⟫_ℝ)

/-- Definitional formula for `multiClassCompetitor`. -/
theorem multiClassCompetitor_def {k : ℕ} (hk : 2 ≤ k) (θ : MultiClassWeight k E)
    (x : E) (y : Fin k) :
    multiClassCompetitor hk θ x y =
      argmaxFin (Finset.univ.erase y)
        (by
          rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ,
            Fintype.card_fin]
          omega)
        (fun z => ⟪θ z, x⟫_ℝ) := by
  unfold multiClassCompetitor
  rfl

/-- The competing class `multiClassCompetitor hk θ x y` is distinct from `y`. -/
theorem multiClassCompetitor_ne {k : ℕ} (hk : 2 ≤ k) (θ : MultiClassWeight k E)
    (x : E) (y : Fin k) : multiClassCompetitor hk θ x y ≠ y :=
  Finset.ne_of_mem_erase (argmaxFin_mem _ _ _)

/-- `multiClassCompetitor hk θ x y` maximizes `z ↦ ⟪θ z, x⟫_ℝ` over all `z ≠ y`. -/
theorem le_inner_multiClassCompetitor {k : ℕ} (hk : 2 ≤ k) (θ : MultiClassWeight k E)
    (x : E) {y z : Fin k} (hz : z ≠ y) :
    ⟪θ z, x⟫_ℝ ≤ ⟪θ (multiClassCompetitor hk θ x y), x⟫_ℝ :=
  le_argmaxFin (Finset.univ.erase y) _ (fun w => ⟪θ w, x⟫_ℝ)
    (Finset.mem_erase_of_ne_of_mem hz (Finset.mem_univ z))

/-- Top-scoring class `y₁*` maximizing `z ↦ ⟪θ z, x⟫_ℝ` over all `z : Fin k`. -/
noncomputable def multiClassTopClass {k : ℕ} [NeZero k] (θ : MultiClassWeight k E)
    (x : E) : Fin k :=
  argmaxFin Finset.univ Finset.univ_nonempty (fun z => ⟪θ z, x⟫_ℝ)

/-- `multiClassTopClass θ x` maximizes `z ↦ ⟪θ z, x⟫_ℝ` over all `z : Fin k`. -/
theorem le_inner_multiClassTopClass {k : ℕ} [NeZero k] (θ : MultiClassWeight k E)
    (x : E) (z : Fin k) :
    ⟪θ z, x⟫_ℝ ≤ ⟪θ (multiClassTopClass θ x), x⟫_ℝ :=
  le_argmaxFin Finset.univ Finset.univ_nonempty (fun w => ⟪θ w, x⟫_ℝ) (Finset.mem_univ z)

/-- Second-highest-scoring class `y₂*` maximizing `z ↦ ⟪θ z, x⟫_ℝ` over `z ≠ y₁*`. -/
noncomputable def multiClassSecondClass {k : ℕ} (hk : 2 ≤ k) (θ : MultiClassWeight k E)
    (x : E) : Fin k :=
  @multiClassCompetitor E _ _ k hk θ x (@multiClassTopClass E _ _ k ⟨by omega⟩ θ x)

/-- `multiClassSecondClass hk θ x` equals `multiClassCompetitor hk θ x (multiClassTopClass θ x)`. -/
theorem multiClassSecondClass_eq_competitor {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    (θ : MultiClassWeight k E) (x : E) :
    multiClassSecondClass hk θ x = multiClassCompetitor hk θ x (multiClassTopClass θ x) := by
  unfold multiClassSecondClass multiClassTopClass
  rfl

/-- `multiClassSecondClass hk θ x` is distinct from `multiClassTopClass θ x`. -/
theorem multiClassSecondClass_ne {k : ℕ} (hk : 2 ≤ k) [NeZero k] (θ : MultiClassWeight k E)
    (x : E) : multiClassSecondClass hk θ x ≠ multiClassTopClass θ x :=
  multiClassCompetitor_ne hk θ x (multiClassTopClass θ x)

/-- `multiClassSecondClass hk θ x` maximizes `z ↦ ⟪θ z, x⟫_ℝ` over `z ≠ multiClassTopClass θ x`. -/
theorem le_inner_multiClassSecondClass {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    (θ : MultiClassWeight k E) (x : E) {z : Fin k} (hz : z ≠ multiClassTopClass θ x) :
    ⟪θ z, x⟫_ℝ ≤ ⟪θ (multiClassSecondClass hk θ x), x⟫_ℝ :=
  le_inner_multiClassCompetitor hk θ x hz

/-- Top-two score gap is bounded above by the margin magnitude of any class `y`. -/
theorem abs_top_sub_second_le_abs_delta {k : ℕ} (hk : 2 ≤ k) [NeZero k]
    (θ : MultiClassWeight k E) (x : E) (y : Fin k) :
    |⟪θ (multiClassTopClass θ x), x⟫_ℝ - ⟪θ (multiClassSecondClass hk θ x), x⟫_ℝ| ≤
      |⟪θ, multiClassDelta x y (multiClassCompetitor hk θ x y)⟫_ℝ| := by
  set y₁ := multiClassTopClass θ x
  set y₂ := multiClassSecondClass hk θ x
  have htop : ⟪θ y₂, x⟫_ℝ ≤ ⟪θ y₁, x⟫_ℝ := le_inner_multiClassTopClass θ x y₂
  rw [abs_of_nonneg (sub_nonneg.mpr htop), inner_multiClassDelta]
  by_cases hy : y = y₁
  · subst hy
    set y' := multiClassCompetitor hk θ x y₁
    have hy'1 : y' ≠ y₁ := multiClassCompetitor_ne hk θ x y₁
    have h1 : ⟪θ y', x⟫_ℝ ≤ ⟪θ y₂, x⟫_ℝ := le_inner_multiClassSecondClass hk θ x hy'1
    have h2 : ⟪θ y₂, x⟫_ℝ ≤ ⟪θ y', x⟫_ℝ :=
      le_inner_multiClassCompetitor hk θ x (multiClassSecondClass_ne hk θ x)
    exact le_trans (by linarith) (le_abs_self _)
  · set y' := multiClassCompetitor hk θ x y
    have h1 : ⟪θ y, x⟫_ℝ ≤ ⟪θ y₂, x⟫_ℝ := le_inner_multiClassSecondClass hk θ x hy
    have h2 : ⟪θ y₁, x⟫_ℝ ≤ ⟪θ y', x⟫_ℝ := le_inner_multiClassCompetitor hk θ x (Ne.symm hy)
    exact le_trans (by linarith) (neg_le_abs _)

end Selectors

section Measurability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

private lemma erase_univ_nonempty {k : ℕ} (hk : 2 ≤ k) (y : Fin k) :
    (Finset.univ.erase y).Nonempty := by
  rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ,
    Fintype.card_fin]
  omega

private lemma measurable_fin_of_singleton {α : Type*} [MeasurableSpace α] {k : ℕ}
    (f : α → Fin k) (hsingleton : ∀ c : Fin k, MeasurableSet (f ⁻¹' {c})) :
    Measurable f := by
  intro s _
  classical
  have hpre : f ⁻¹' s = ⋃ c : Fin k, if c ∈ s then f ⁻¹' {c} else ∅ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hp
      exact ⟨f p, by simp [hp]⟩
    · rintro ⟨c, hc⟩
      split_ifs at hc with hcs
      · exact hc ▸ hcs
      · exact False.elim hc
  rw [hpre]
  refine MeasurableSet.iUnion fun c => ?_
  split_ifs
  · exact hsingleton c
  · exact MeasurableSet.empty

/-- Borel measurability of `(x, θ) ↦ multiClassCompetitor hk θ x y` for each fixed `y`. -/
theorem measurable_multiClassCompetitor_of_y {k : ℕ} (hk : 2 ≤ k) (y : Fin k) :
    Measurable (fun p : E × MultiClassWeight k E => multiClassCompetitor hk p.2 p.1 y) := by
  have hscore : ∀ z : Fin k,
      Measurable (fun p : E × MultiClassWeight k E => ⟪p.2 z, p.1⟫_ℝ) := fun z =>
    (((PiLp.continuous_apply 2 (fun _ : Fin k => E) z).comp continuous_snd).inner
      continuous_fst).measurable
  have hsup : Measurable (fun p : E × MultiClassWeight k E =>
      (Finset.univ.erase y).sup' (erase_univ_nonempty hk y) (fun z => ⟪p.2 z, p.1⟫_ℝ)) :=
    (Continuous.finset_sup'_apply (erase_univ_nonempty hk y) fun z _ =>
      ((PiLp.continuous_apply 2 (fun _ : Fin k => E) z).comp continuous_snd).inner
        continuous_fst).measurable
  refine measurable_fin_of_singleton _ fun c => ?_
  by_cases hc : c ∈ Finset.univ.erase y
  · have hpre :
        (fun p : E × MultiClassWeight k E => multiClassCompetitor hk p.2 p.1 y) ⁻¹' {c} =
          {p : E × MultiClassWeight k E |
            (Finset.univ.erase y).sup' (erase_univ_nonempty hk y) (fun z => ⟪p.2 z, p.1⟫_ℝ) ≤
              ⟪p.2 c, p.1⟫_ℝ} ∩
          ⋂ z ∈ (Finset.univ.erase y).filter (· < c),
            {p : E × MultiClassWeight k E | ⟪p.2 z, p.1⟫_ℝ < ⟪p.2 c, p.1⟫_ℝ} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_filter, Set.mem_ofPred_eq]
      rw [multiClassCompetitor_def, argmaxFin_eq_iff]
      tauto
    rw [hpre]
    refine (measurableSet_le hsup (hscore c)).inter ?_
    exact Finset.measurableSet_biInter _ fun z _ => measurableSet_lt (hscore z) (hscore c)
  · have hpre :
        (fun p : E × MultiClassWeight k E => multiClassCompetitor hk p.2 p.1 y) ⁻¹' {c} = ∅ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rw [multiClassCompetitor_def, argmaxFin_eq_iff]
      exact fun h => hc h.1
    rw [hpre]
    exact MeasurableSet.empty

/-- Joint Borel measurability of `(x, y, θ) ↦ multiClassCompetitor hk θ x y`. -/
theorem measurable_multiClassCompetitor {k : ℕ} (hk : 2 ≤ k) :
    Measurable (fun p : E × Fin k × MultiClassWeight k E =>
      multiClassCompetitor hk p.2.2 p.1 p.2.1) := by
  let f : E × Fin k × MultiClassWeight k E → Fin k :=
    fun p => multiClassCompetitor hk p.2.2 p.1 p.2.1
  let proj : E × Fin k × MultiClassWeight k E → E × MultiClassWeight k E :=
    fun p => (p.1, p.2.2)
  have hproj : Measurable proj := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  refine measurable_fin_of_singleton f fun c => ?_
  have hpre : f ⁻¹' {c} =
      ⋃ y₀ : Fin k,
        ((fun p : E × Fin k × MultiClassWeight k E => p.2.1) ⁻¹' {y₀} ∩
         proj ⁻¹' ((fun q : E × MultiClassWeight k E => multiClassCompetitor hk q.2 q.1 y₀) ⁻¹'
           {c})) := by
    ext p
    simp only [f, proj, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
      Set.mem_inter_iff]
    constructor
    · intro hp
      exact ⟨p.2.1, rfl, hp⟩
    · rintro ⟨y₀, rfl, hp⟩
      exact hp
  rw [hpre]
  refine MeasurableSet.iUnion fun y₀ => MeasurableSet.inter ?_ ?_
  · exact (measurableSet_singleton y₀).preimage (measurable_fst.comp measurable_snd)
  · exact ((measurable_multiClassCompetitor_of_y hk y₀) (measurableSet_singleton c)).preimage
      hproj

/-- Joint Borel measurability of
`(x, y, θ) ↦ multiClassDelta x y (multiClassCompetitor hk θ x y)`. -/
theorem measurable_multiClassDelta_competitor {k : ℕ} (hk : 2 ≤ k) :
    Measurable (fun p : E × Fin k × MultiClassWeight k E =>
      multiClassDelta p.1 p.2.1 (multiClassCompetitor hk p.2.2 p.1 p.2.1)) :=
  (continuous_multiClassDelta_prod (E := E)).measurable.comp
    (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_multiClassCompetitor hk)))

/-- Joint Borel measurability of `(x, θ) ↦ ⟪θ (multiClassTopClass θ x), x⟫_ℝ`. -/
theorem measurable_multiClassTopScore {k : ℕ} [NeZero k] :
    Measurable (fun q : E × MultiClassWeight k E =>
      ⟪q.2 (multiClassTopClass q.2 q.1), q.1⟫_ℝ) := by
  have hscore_cont :
      ∀ c : Fin k, Continuous (fun q : E × MultiClassWeight k E => ⟪q.2 c, q.1⟫_ℝ) :=
    fun c =>
      ((PiLp.continuous_apply 2 (fun _ : Fin k => E) c).comp continuous_snd).inner continuous_fst
  have htop : (fun q : E × MultiClassWeight k E =>
      ⟪q.2 (multiClassTopClass q.2 q.1), q.1⟫_ℝ) =
      fun q => Finset.univ.sup' Finset.univ_nonempty (fun c => ⟪q.2 c, q.1⟫_ℝ) := by
    ext q
    exact le_antisymm (Finset.le_sup' (fun c => ⟪q.2 c, q.1⟫_ℝ) (Finset.mem_univ _))
      (Finset.sup'_le _ _ fun c _ => le_inner_multiClassTopClass q.2 q.1 c)
  rw [htop]
  exact (Continuous.finset_sup'_apply Finset.univ_nonempty fun c _ => hscore_cont c).measurable

/-- Joint Borel measurability of `(x, y, θ) ↦ ⟪θ y, x⟫_ℝ`. -/
theorem measurable_multiClassTrueScore {k : ℕ} :
    Measurable (fun q : E × Fin k × MultiClassWeight k E => ⟪q.2.2 q.2.1, q.1⟫_ℝ) := by
  have hsum : (fun q : E × Fin k × MultiClassWeight k E => ⟪q.2.2 q.2.1, q.1⟫_ℝ) =
      fun q => ∑ c : Fin k, if q.2.1 = c then ⟪q.2.2 c, q.1⟫_ℝ else 0 := by
    ext q
    simp
  rw [hsum]
  refine Finset.measurable_sum Finset.univ fun c _ => ?_
  have heq : MeasurableSet {q : E × Fin k × MultiClassWeight k E | q.2.1 = c} :=
    (measurableSet_singleton c).preimage (measurable_fst.comp measurable_snd)
  have hsc : Measurable (fun q : E × Fin k × MultiClassWeight k E => ⟪q.2.2 c, q.1⟫_ℝ) :=
    (((PiLp.continuous_apply 2 (fun _ : Fin k => E) c).comp
      (continuous_snd.comp continuous_snd)).inner continuous_fst).measurable
  exact Measurable.ite heq hsc measurable_const

end Measurability

end Papers.arxiv_2110_15784
