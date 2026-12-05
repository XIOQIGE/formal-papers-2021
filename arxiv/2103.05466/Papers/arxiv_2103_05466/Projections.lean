module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Farhat, Anouar Ben Mabrouk, "A mixed
   multifractal analysis for quasi Ahlfors vector-valued measures", arXiv:2103.05466,
   https://arxiv.org/abs/2103.05466. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.MeasureTheory.Geometric.ProjectionGrassmannian
public import Papers.arxiv_2103_05466.ConvexityAndBounds
public import Papers.arxiv_2103_05466.Spectrum

/-!
# Orthogonal Projections: Measures, Regularity, Supports, and Dimension Invariance

Positive orthogonal projection theory for mixed multifractal measures and dimensions
(Section 5.2 of `arXiv:2103.05466v1`) under standard Lean axioms:

1. **Projected measures and ball bounds**: `projMeasure`, pushforward probability preservation,
   1-Lipschitz ball-pullback domination (`measure_ball_le_projMeasure_ball`), and reverse
   bi-Lipschitz ball bounds (`projMeasure_ball_le_of_bilipschitz`).
2. **Regularity, support, and measure equivalence**: preservation of `IsQuasiAhlforsMeasure`,
   `IsAhlforsMeasure`, `IsDoublingMeasure`, `support`, `commonSupport`, and `jointSupport`,
   together with bi-Lipschitz equivalence of `mixedHausdorffMeasure` and `mixedPackingMeasure`
   (`mixedMeasures_proj_equiv`).
3. **Mixed and gauge dimension invariance**: exact preservation of `mixedHausdorffDim`,
   `mixedPackingDim`, `nuHausdorffDim`, and `nuPackingDim` under projections bi-Lipschitz on
   `jointSupport μ ν`.

## Main declarations

- `projMeasure`, `projMeasure_def`, `projMeasure_apply`, `instIsProbabilityMeasureProjMeasure`,
  `isProbabilityMeasure_projMeasure`
- `dist_proj_le_of_mem_projectionGrassmannian`,
  `ball_subset_preimage_ball_of_mem_projectionGrassmannian`, `measure_ball_le_projMeasure_ball`,
  `projMeasure_ball_le_of_bilipschitz`
- `isQuasiAhlforsMeasure_projMeasure_of_bilipschitz`,
  `isAhlforsMeasure_projMeasure_of_bilipschitz`, `isClosed_image_of_bilipschitz`,
  `support_projMeasure_eq_image_support_of_bilipschitz`,
  `commonSupport_projMeasure_eq_image_of_bilipschitz`,
  `jointSupport_projMeasure_eq_image_of_bilipschitz`,
  `isDoublingMeasure_projMeasure_of_bilipschitz`
- `projMeasure_ball_equiv_of_isDoublingMeasure`, `mixedMeasures_proj_equiv`,
  `mixedHausdorffDim_proj_eq`, `mixedPackingDim_proj_eq`, `nuHausdorffDim_proj_eq`,
  `nuPackingDim_proj_eq`

## Source correspondence

- `main.tex` (`arXiv:2103.05466v1`): Section 5.2 (lines 1112--1155),
  `\label{projectionresult}` and `\label{5.3}`.
-/

@[expose] public section

open Filter Function Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_05466

/-! ### Private Measure, Power, Radius, and Metric Helpers -/

private lemma measure_ball_pos_of_mem_support {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hx : x ∈ μ.support) (hr : 0 < r) : 0 < μ (Metric.ball x r) :=
  (Measure.mem_support_iff_forall x).mp hx (Metric.ball x r) (Metric.ball_mem_nhds x hr)

private lemma rpow_le_rpow_of_nonpos {a b : ℝ≥0∞} {p : ℝ} (hp : p ≤ 0) (hab : a ≤ b) :
    b ^ p ≤ a ^ p := by
  simpa [ENNReal.rpow_neg] using
    ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hab (neg_nonneg.mpr hp))

private lemma ennreal_ofReal_mul_rpow {K : ℝ} (hK : 0 < K) (u : ℝ≥0∞) (p : ℝ) :
    (ENNReal.ofReal K * u) ^ p = ENNReal.ofReal (K ^ p) * u ^ p := by
  rcases le_or_gt 0 p with hp | hp
  · rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ENNReal.ofReal_rpow_of_pos hK]
  · rcases eq_or_ne u 0 with rfl | hu0
    · simp [ENNReal.zero_rpow_of_neg hp,
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hK p)).ne']
    · rcases eq_or_ne u ⊤ with rfl | hutop
      · simp [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK).ne', ENNReal.top_rpow_of_neg hp]
      · rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hutop, ENNReal.ofReal_rpow_of_pos hK]

private lemma mul_iInf_prop {p : Prop} {c : ℝ≥0∞} (hc0 : c ≠ 0) (f : p → ℝ≥0∞) :
    c * ⨅ h : p, f h = ⨅ h : p, c * f h := by
  by_cases hp : p
  · simp [hp]
  · simp [hp, ENNReal.mul_top hc0]

private lemma rpow_le_rpow_bounds {u v : ℝ≥0∞} {K₁ K₂ p : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hlo : ENNReal.ofReal K₁ * u ≤ v) (hhi : v ≤ ENNReal.ofReal K₂ * u) :
    ENNReal.ofReal (min (K₁ ^ p) (K₂ ^ p)) * u ^ p ≤ v ^ p ∧
      v ^ p ≤ ENNReal.ofReal (max (K₁ ^ p) (K₂ ^ p)) * u ^ p := by
  rcases le_or_gt 0 p with hp | hp
  · refine ⟨?_, ?_⟩
    · calc ENNReal.ofReal (min (K₁ ^ p) (K₂ ^ p)) * u ^ p
          ≤ ENNReal.ofReal (K₁ ^ p) * u ^ p :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_left _ _)) le_rfl
        _ = (ENNReal.ofReal K₁ * u) ^ p := (ennreal_ofReal_mul_rpow hK₁ u p).symm
        _ ≤ v ^ p := ENNReal.rpow_le_rpow hlo hp
    · calc v ^ p ≤ (ENNReal.ofReal K₂ * u) ^ p := ENNReal.rpow_le_rpow hhi hp
        _ = ENNReal.ofReal (K₂ ^ p) * u ^ p := ennreal_ofReal_mul_rpow hK₂ u p
        _ ≤ ENNReal.ofReal (max (K₁ ^ p) (K₂ ^ p)) * u ^ p :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl
  · refine ⟨?_, ?_⟩
    · calc ENNReal.ofReal (min (K₁ ^ p) (K₂ ^ p)) * u ^ p
          ≤ ENNReal.ofReal (K₂ ^ p) * u ^ p :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_right _ _)) le_rfl
        _ = (ENNReal.ofReal K₂ * u) ^ p := (ennreal_ofReal_mul_rpow hK₂ u p).symm
        _ ≤ v ^ p := rpow_le_rpow_of_nonpos hp.le hhi
    · calc v ^ p ≤ (ENNReal.ofReal K₁ * u) ^ p := rpow_le_rpow_of_nonpos hp.le hlo
        _ = ENNReal.ofReal (K₁ ^ p) * u ^ p := ennreal_ofReal_mul_rpow hK₁ u p
        _ ≤ ENNReal.ofReal (max (K₁ ^ p) (K₂ ^ p)) * u ^ p :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl

private lemma eventually_ball_pos_lt_one {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ν.support) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < ν (Metric.ball x r) ∧ ν (Metric.ball x r) < 1 := by
  obtain ⟨δ, hδ, hlt⟩ := hν.measure_ball_lt_one_eventually
  exact eventually_nhdsWithin_iff.mpr <| Metric.eventually_nhds_iff.mpr
    ⟨δ, hδ, fun y hy hy0 ↦ ⟨measure_ball_pos_of_mem_support hx hy0,
      hlt y hy0 (by rwa [Real.dist_eq, sub_zero, abs_of_pos hy0] at hy) x⟩⟩

private lemma foldr_min_pos :
    ∀ (l : List ℝ) (a : ℝ), 0 < a → (∀ x ∈ l, 0 < x) → 0 < l.foldr min a
  | [], _, ha, _ => ha
  | x :: xs, a, ha, hl => lt_min (hl x List.mem_cons_self)
      (foldr_min_pos xs a ha fun y hy ↦ hl y (List.mem_cons_of_mem x hy))

private lemma foldr_min_le_init : ∀ (l : List ℝ) (a : ℝ), l.foldr min a ≤ a
  | [], _ => le_rfl
  | x :: xs, a => (min_le_right x _).trans (foldr_min_le_init xs a)

private lemma foldr_min_le_of_mem : ∀ (l : List ℝ) (a x : ℝ), x ∈ l → l.foldr min a ≤ x
  | [], _, _, hx => nomatch hx
  | y :: ys, a, x, hx => (List.mem_cons.mp hx).elim (fun h ↦ h ▸ min_le_left _ _) fun h ↦
      (min_le_right y _).trans (foldr_min_le_of_mem ys a x h)

private lemma dist_ge_add_of_disjoint_ball {d : ℕ} {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : Disjoint (Metric.ball x₁ r₁) (Metric.ball x₂ r₂)) : r₁ + r₂ ≤ dist x₁ x₂ := by
  by_contra hlt; push Not at hlt
  rcases lt_or_ge (dist x₁ x₂) r₁ with h1 | _
  · exact Set.disjoint_left.mp hdisj (by simpa [Metric.mem_ball, dist_comm] using h1)
      (Metric.mem_ball_self hr₂)
  · let z : EuclideanSpace ℝ (Fin d) := x₁ + (r₁ / (r₁ + r₂)) • (x₂ - x₁)
    have hsum : 0 < r₁ + r₂ := add_pos hr₁ hr₂
    have hz₁ : dist z x₁ < r₁ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        ← dist_eq_norm]
      have hfrac : r₁ / (r₁ + r₂) * dist x₂ x₁ < r₁ / (r₁ + r₂) * (r₁ + r₂) :=
        mul_lt_mul_of_pos_left (by rwa [dist_comm]) (by positivity)
      rwa [div_mul_cancel₀ _ hsum.ne'] at hfrac
    have hz₂ : dist z x₂ < r₂ := by
      have hsub : z - x₂ = (-(r₂ / (r₁ + r₂))) • (x₂ - x₁) := by
        have hcoeff : r₁ / (r₁ + r₂) - 1 = -(r₂ / (r₁ + r₂)) := by
          field_simp [hsum.ne']; ring
        calc x₁ + (r₁ / (r₁ + r₂)) • (x₂ - x₁) - x₂
            = (r₁ / (r₁ + r₂) - 1) • (x₂ - x₁) := by rw [sub_smul, one_smul]; abel
          _ = (-(r₂ / (r₁ + r₂))) • (x₂ - x₁) := by rw [hcoeff]
      rw [dist_eq_norm, hsub, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity),
        ← dist_eq_norm]
      have hfrac : r₂ / (r₁ + r₂) * dist x₂ x₁ < r₂ / (r₁ + r₂) * (r₁ + r₂) :=
        mul_lt_mul_of_pos_left (by rwa [dist_comm]) (by positivity)
      rwa [div_mul_cancel₀ _ hsum.ne'] at hfrac
    exact Set.disjoint_left.mp hdisj (Metric.mem_ball.mpr hz₁) (Metric.mem_ball.mpr hz₂)

private lemma disjoint_ball_of_add_le_dist {d : ℕ} {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    {r₁ r₂ : ℝ} (h : r₁ + r₂ ≤ dist x₁ x₂) :
    Disjoint (Metric.ball x₁ r₁) (Metric.ball x₂ r₂) :=
  disjoint_left.mpr fun z hz₁ hz₂ ↦ by
    rw [Metric.mem_ball] at hz₁ hz₂
    have htri := dist_triangle x₁ z x₂
    rw [dist_comm x₁ z] at htri
    linarith

/-! ### Projected Measures, Ball Bounds, Regularity, and Supports -/

section ProjectedMeasuresAndRegularity

/-- Orthogonal projection of a Borel measure $\mu$ on $\mathbb{R}^d$ along an endomorphism
$P : \mathbb{R}^d \to_L \mathbb{R}^d$, defined as the pushforward $\mu \circ P^{-1}$. -/
noncomputable def projMeasure {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  μ.map P

/-- Definitional unfolding of `projMeasure`. -/
theorem projMeasure_def {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : projMeasure P μ = μ.map P := rfl

/-- Measurable-set evaluation of `projMeasure`: $(P_\# \mu)(A) = \mu(P^{-1}(A))$. -/
@[simp, grind =] theorem projMeasure_apply {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) : projMeasure P μ A = μ (P ⁻¹' A) :=
  Measure.map_apply P.continuous.measurable hA

/-- Orthogonal projection preserves Borel probability measures. -/
instance instIsProbabilityMeasureProjMeasure {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (projMeasure P μ) :=
  (Measure.isProbabilityMeasure_map_iff P.continuous.measurable.aemeasurable).mpr inferInstance

/-- Explicit theorem form: `IsProbabilityMeasure (projMeasure P μ)`. -/
theorem isProbabilityMeasure_projMeasure {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (projMeasure P μ) := inferInstance

/-- Any orthogonal projection $P \in \mathrm{Gr}_m(\mathbb{R}^d)$ is 1-Lipschitz. -/
theorem dist_proj_le_of_mem_projectionGrassmannian {d m : ℕ}
    {P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hP : P ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m)
    (x y : EuclideanSpace ℝ (Fin d)) : dist (P x) (P y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact (P.le_opNorm (x - y)).trans
    (mul_le_of_le_one_left (norm_nonneg _)
      (MeasureTheory.norm_le_one_of_mem_projectionGrassmannian hP))

/-- Every open ball $B(x, r)$ maps into $B(P x, r)$ under $P \in \mathrm{Gr}_m(\mathbb{R}^d)$. -/
theorem ball_subset_preimage_ball_of_mem_projectionGrassmannian {d m : ℕ}
    {P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hP : P ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Metric.ball x r ⊆ P ⁻¹' Metric.ball (P x) r := fun y hy ↦ by
  rw [mem_preimage, Metric.mem_ball]
  exact (dist_proj_le_of_mem_projectionGrassmannian hP y x).trans_lt (Metric.mem_ball.mp hy)

/-- Every orthogonal projection $P \in \mathrm{Gr}_m(\mathbb{R}^d)$ satisfies
$\mu(B(x, r)) \le (P_\# \mu)(B(P x, r))$ for all $x \in \mathbb{R}^d$ and $r \in \mathbb{R}$. -/
theorem measure_ball_le_projMeasure_ball {d m : ℕ}
    {P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hP : P ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    μ (Metric.ball x r) ≤ projMeasure P μ (Metric.ball (P x) r) := by
  rw [projMeasure_apply P μ measurableSet_ball]
  exact measure_mono (ball_subset_preimage_ball_of_mem_projectionGrassmannian hP x r)

/-- Reverse ball bound when $P$ is $c$-bi-Lipschitz on a set $S$ carrying $\mu$:
$(P_\# \mu)(B(P x, c r)) \le \mu(B(x, r))$ for all $x \in S$. -/
theorem projMeasure_ball_le_of_bilipschitz {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : μ.support ⊆ S) {c : ℝ} (hc : 0 < c)
    (hbilip : ∀ x ∈ S, ∀ y ∈ S, c * dist x y ≤ dist (P x) (P y))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) (r : ℝ) :
    projMeasure P μ (Metric.ball (P x) (c * r)) ≤ μ (Metric.ball x r) := by
  classical
  rw [projMeasure_apply P μ measurableSet_ball]
  have hcomp : μ (P ⁻¹' Metric.ball (P x) (c * r) ∩ μ.supportᶜ) = 0 :=
    measure_mono_null inter_subset_right Measure.measure_compl_support
  have hsplit : P ⁻¹' Metric.ball (P x) (c * r) ⊆
      Metric.ball x r ∪ (P ⁻¹' Metric.ball (P x) (c * r) ∩ μ.supportᶜ) := fun y hy ↦ by
    by_cases hys : y ∈ μ.support
    · left; rw [Metric.mem_ball]
      exact (mul_lt_mul_iff_right₀ hc).mp
        ((hbilip y (hS hys) x hx).trans_lt (Metric.mem_ball.mp hy))
    · exact Or.inr ⟨hy, hys⟩
  exact (measure_mono hsplit).trans ((measure_union_le _ _).trans (by rw [hcomp, add_zero]))

/-- Quasi-Ahlfors regularity of `projMeasure P ν` whenever $P$ is bi-Lipschitz on
$\mathrm{supp}(\nu)$. -/
theorem isQuasiAhlforsMeasure_projMeasure_of_bilipschitz {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {c : ℝ} (hc : 0 < c)
    (hbilip : ∀ x ∈ ν.support, ∀ y ∈ ν.support, c * dist x y ≤ dist (P x) (P y)) :
    IsQuasiAhlforsMeasure (projMeasure P ν) α := by
  classical
  obtain ⟨hα, M, hM, δ, hδ, hbound⟩ := hν
  refine ⟨hα, M / c ^ α, div_pos hM (Real.rpow_pos_of_pos hc _), c * δ, mul_pos hc hδ,
    fun U hU ↦ ?_⟩
  let V : Set (EuclideanSpace ℝ (Fin d)) := P ⁻¹' closure U ∩ ν.support
  have hν_le : projMeasure P ν U ≤ ν V := by
    refine (measure_mono subset_closure).trans ?_
    rw [projMeasure_apply P ν isClosed_closure.measurableSet]
    have h0 : ν (P ⁻¹' closure U ∩ ν.supportᶜ) = 0 :=
      measure_mono_null inter_subset_right Measure.measure_compl_support
    have hsplit : P ⁻¹' closure U ⊆ V ∪ (P ⁻¹' closure U ∩ ν.supportᶜ) := fun y hy ↦
      if hys : y ∈ ν.support then Or.inl ⟨hy, hys⟩ else Or.inr ⟨hy, hys⟩
    exact (measure_mono hsplit).trans ((measure_union_le _ _).trans (by rw [h0, add_zero]))
  have hdiam_le : Metric.ediam V ≤ (ENNReal.ofReal c)⁻¹ * Metric.ediam U := by
    rw [Metric.ediam_le_iff]
    intro x hx y hy
    have hc_ne0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
    have hmul : ENNReal.ofReal c * edist x y ≤ Metric.ediam U := by
      calc ENNReal.ofReal c * edist x y
          = ENNReal.ofReal (c * dist x y) := by
            rw [edist_dist, ENNReal.ofReal_mul hc.le]
        _ ≤ ENNReal.ofReal (dist (P x) (P y)) :=
            ENNReal.ofReal_le_ofReal (hbilip x hx.2 y hy.2)
        _ = edist (P x) (P y) := (edist_dist _ _).symm
        _ ≤ Metric.ediam (closure U) := Metric.edist_le_ediam_of_mem hx.1 hy.1
        _ = Metric.ediam U := Metric.ediam_closure (s := U)
    calc edist x y = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * edist x y) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal c)⁻¹ * Metric.ediam U := mul_le_mul' le_rfl hmul
  have hcinv_ne0 : (ENNReal.ofReal c)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hcinv_top : (ENNReal.ofReal c)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne'
  have hdiam_lt : Metric.ediam V < ENNReal.ofReal δ := by
    refine hdiam_le.trans_lt ?_
    calc (ENNReal.ofReal c)⁻¹ * Metric.ediam U
        < (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal (c * δ) :=
          ENNReal.mul_lt_mul_right hcinv_ne0 hcinv_top hU
      _ = ENNReal.ofReal δ := by
          rw [ENNReal.ofReal_mul hc.le, ← mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top, one_mul]
  calc projMeasure P ν U ≤ ν V := hν_le
    _ ≤ ENNReal.ofReal M * (Metric.ediam V) ^ α := hbound V hdiam_lt
    _ ≤ ENNReal.ofReal M * ((ENNReal.ofReal c)⁻¹ * Metric.ediam U) ^ α :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hdiam_le hα.le)
    _ = ENNReal.ofReal (M / c ^ α) * (Metric.ediam U) ^ α := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hα.le, ← ENNReal.ofReal_inv_of_pos hc,
          ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hc), ← mul_assoc,
          ← ENNReal.ofReal_mul hM.le, Real.inv_rpow hc.le, ← div_eq_mul_inv]

/-- Closedness of the image $P(S)$ when $S$ is closed and $P$ is bi-Lipschitz on $S$. -/
theorem isClosed_image_of_bilipschitz {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsClosed S) {c : ℝ} (hc : 0 < c)
    (hbilip : ∀ x ∈ S, ∀ y ∈ S, c * dist x y ≤ dist (P x) (P y)) : IsClosed (P '' S) := by
  classical
  refine IsSeqClosed.isClosed fun u y hu hy ↦ ?_
  choose x hxS hPx using hu
  have hx_cauchy : CauchySeq x := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (c * ε) (mul_pos hc hε)
    refine ⟨N, fun m hm n hn ↦ (mul_lt_mul_iff_right₀ hc).mp ?_⟩
    exact (hbilip (x m) (hxS m) (x n) (hxS n)).trans_lt
      (by simpa [hPx] using hN m hm n hn)
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  have hx₀S : x₀ ∈ S := hS.mem_of_tendsto hx₀ (Eventually.of_forall hxS)
  have hP_lim : Tendsto (fun n ↦ P (x n)) atTop (𝓝 (P x₀)) :=
    P.continuous.continuousAt.tendsto.comp hx₀
  exact ⟨x₀, hx₀S, tendsto_nhds_unique hP_lim (by simpa [hPx] using hy)⟩

/-- Exact support identity $\mathrm{supp}(P_\# \mu) = P(\mathrm{supp}(\mu))$ whenever $P$ is
bi-Lipschitz on $\mathrm{supp}(\mu)$. -/
theorem support_projMeasure_eq_image_support_of_bilipschitz {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {c : ℝ} (hc : 0 < c)
    (hbilip : ∀ x ∈ μ.support, ∀ y ∈ μ.support, c * dist x y ≤ dist (P x) (P y)) :
    (projMeasure P μ).support = P '' μ.support := by
  ext y; constructor
  · intro hy
    by_contra hnot
    have hcl : IsClosed (P '' μ.support) :=
      isClosed_image_of_bilipschitz P Measure.isClosed_support hc hbilip
    have h0 : projMeasure P μ (P '' μ.support)ᶜ = 0 := by
      rw [projMeasure_apply P μ hcl.isOpen_compl.measurableSet]
      have hsub : P ⁻¹' (P '' μ.support)ᶜ ⊆ μ.supportᶜ :=
        fun x hx hxs ↦ hx ⟨x, hxs, rfl⟩
      exact measure_mono_null hsub Measure.measure_compl_support
    exact ((Measure.mem_support_iff_forall y).mp hy _
      (hcl.isOpen_compl.mem_nhds hnot)).ne' h0
  · rintro ⟨x, hx, rfl⟩
    refine (Measure.mem_support_iff_forall (P x)).mpr fun s hs ↦ ?_
    obtain ⟨U, hUs, hUopen, hxU⟩ := _root_.mem_nhds_iff.mp hs
    refine lt_of_lt_of_le ?_ (measure_mono hUs)
    rw [projMeasure_apply P μ hUopen.measurableSet]
    exact (Measure.mem_support_iff_forall x).mp hx _
      ((P.continuous.isOpen_preimage U hUopen).mem_nhds hxU)

/-- Preservation of Ahlfors regularity under orthogonal projections bi-Lipschitz on
$\mathrm{supp}(\nu)$. -/
theorem isAhlforsMeasure_projMeasure_of_bilipschitz {d m : ℕ}
    {P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hP : P ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hν : IsAhlforsMeasure ν α)
    {c : ℝ} (hc : 0 < c)
    (hbilip : ∀ x ∈ ν.support, ∀ y ∈ ν.support, c * dist x y ≤ dist (P x) (P y)) :
    IsAhlforsMeasure (projMeasure P ν) α := by
  refine ⟨isQuasiAhlforsMeasure_projMeasure_of_bilipschitz P hν.1 hc hbilip, ?_⟩
  obtain ⟨_, c₀, hc₀, δ, hδ, hlow⟩ := hν
  refine ⟨c₀, hc₀, δ, hδ, fun y hy r hr hrδ ↦ ?_⟩
  rw [support_projMeasure_eq_image_support_of_bilipschitz P ν hc hbilip] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact (hlow x hx r hr hrδ).trans (measure_ball_le_projMeasure_ball hP ν x r)

/-- Exact common-support identity under a projection bi-Lipschitz on `jointSupport μ ν`. -/
theorem commonSupport_projMeasure_eq_image_of_bilipschitz {d k : ℕ}
    (P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) {c : ℝ} (hc : 0 < c)
    (hbilip : ∀ x ∈ jointSupport μ ν, ∀ y ∈ jointSupport μ ν,
      c * dist x y ≤ dist (P x) (P y)) :
    commonSupport (fun j ↦ projMeasure P (μ j)) (projMeasure P ν) =
      P '' commonSupport μ ν := by
  have hμ_sup : ∀ j, (projMeasure P (μ j)).support = P '' (μ j).support := fun j ↦
    support_projMeasure_eq_image_support_of_bilipschitz P (μ j) hc
      fun x hx y hy ↦ hbilip x (Or.inl (mem_vectorSupport_iff.mpr ⟨j, hx⟩))
        y (Or.inl (mem_vectorSupport_iff.mpr ⟨j, hy⟩))
  have hν_sup : (projMeasure P ν).support = P '' ν.support :=
    support_projMeasure_eq_image_support_of_bilipschitz P ν hc
      fun x hx y hy ↦ hbilip x (Or.inr hx) y (Or.inr hy)
  have hinj : InjOn P (jointSupport μ ν) := fun x hx y hy hxy ↦ by
    have hle := hbilip x hx y hy
    rw [hxy, dist_self] at hle
    exact eq_of_dist_eq_zero (le_antisymm (nonpos_of_mul_nonpos_right hle hc) dist_nonneg)
  ext y; simp only [mem_commonSupport_iff, hμ_sup, hν_sup, mem_image]
  constructor
  · rintro ⟨hμy, x, hxν, rfl⟩
    refine ⟨x, ⟨fun j ↦ ?_, hxν⟩, rfl⟩
    obtain ⟨xj, hxj, hPx⟩ := hμy j
    have heq : xj = x := hinj (Or.inl (mem_vectorSupport_iff.mpr ⟨j, hxj⟩)) (Or.inr hxν) hPx
    rwa [← heq]
  · rintro ⟨x, ⟨hxμ, hxν⟩, rfl⟩
    exact ⟨fun j ↦ ⟨x, hxμ j, rfl⟩, ⟨x, hxν, rfl⟩⟩

/-- Exact joint-support identity under a projection bi-Lipschitz on `jointSupport μ ν`. -/
theorem jointSupport_projMeasure_eq_image_of_bilipschitz {d k : ℕ}
    (P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) {c : ℝ} (hc : 0 < c)
    (hbilip : ∀ x ∈ jointSupport μ ν, ∀ y ∈ jointSupport μ ν,
      c * dist x y ≤ dist (P x) (P y)) :
    jointSupport (fun j ↦ projMeasure P (μ j)) (projMeasure P ν) =
      P '' jointSupport μ ν := by
  have hμ_sup : ∀ j, (projMeasure P (μ j)).support = P '' (μ j).support := fun j ↦
    support_projMeasure_eq_image_support_of_bilipschitz P (μ j) hc
      fun x hx y hy ↦ hbilip x (Or.inl (mem_vectorSupport_iff.mpr ⟨j, hx⟩))
        y (Or.inl (mem_vectorSupport_iff.mpr ⟨j, hy⟩))
  have hν_sup : (projMeasure P ν).support = P '' ν.support :=
    support_projMeasure_eq_image_support_of_bilipschitz P ν hc
      fun x hx y hy ↦ hbilip x (Or.inr hx) y (Or.inr hy)
  ext y; simp only [mem_jointSupport_iff, mem_vectorSupport_iff, hμ_sup, hν_sup, mem_image]
  constructor
  · rintro (⟨j, x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, Or.inl ⟨j, hx⟩, rfl⟩
    · exact ⟨x, Or.inr hx, rfl⟩
  · rintro ⟨x, ⟨j, hx⟩ | hx, rfl⟩
    · exact Or.inl ⟨j, x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩

/-- Preservation of `IsDoublingMeasure` under projections bi-Lipschitz on $\mathrm{supp}(\mu)$. -/
theorem isDoublingMeasure_projMeasure_of_bilipschitz {d m : ℕ}
    {P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hP : P ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m)
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ_dbl : IsDoublingMeasure μ) {c : ℝ} (hc : 0 < c)
    (hbilip : ∀ x ∈ μ.support, ∀ y ∈ μ.support, c * dist x y ≤ dist (P x) (P y)) :
    IsDoublingMeasure (projMeasure P μ) := by
  let a : ℝ := max 2 (5 / c)
  have ha : 1 < a := by linarith [le_max_left (2 : ℝ) (5 / c)]
  obtain ⟨_, C, hC, r₀, hr₀, hball⟩ :=
    (isUnifDoublingOn_iff_of_one_lt (by norm_num : (1 : ℝ) < 5) ha μ μ.support).mp hμ_dbl
  refine ⟨by norm_num, C, hC, r₀, hr₀, fun y hy r hr hrr₀ ↦ ?_⟩
  rw [support_projMeasure_eq_image_support_of_bilipschitz P μ hc hbilip] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have h5c : 5 * r = c * ((5 / c) * r) := by field_simp [hc.ne']
  calc projMeasure P μ (Metric.ball (P x) (5 * r))
      = projMeasure P μ (Metric.ball (P x) (c * ((5 / c) * r))) := by rw [h5c]
    _ ≤ μ (Metric.ball x ((5 / c) * r)) :=
        projMeasure_ball_le_of_bilipschitz P μ Subset.rfl hc hbilip hx _
    _ ≤ μ (Metric.ball x (a * r)) := measure_mono (Metric.ball_subset_ball
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le))
    _ ≤ ENNReal.ofReal C * μ (Metric.ball x r) := hball x hx r hr hrr₀
    _ ≤ ENNReal.ofReal C * projMeasure P μ (Metric.ball (P x) r) :=
        mul_le_mul' le_rfl (measure_ball_le_projMeasure_ball hP μ x r)

end ProjectedMeasuresAndRegularity

/-! ### Mixed Measure and Dimension Invariance -/

section ProjectionInvariance

/-- Uniform two-sided ball-mass comparability between a doubling measure $\rho$ and its
projection $P_\# \rho$ at scaled radii $s r$ whenever $P$ is bi-Lipschitz on a superset $S \supseteq
\mathrm{supp}(\rho)$. -/
theorem projMeasure_ball_equiv_of_isDoublingMeasure {d m : ℕ}
    {P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hP : P ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m)
    {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    (hρ_dbl : IsDoublingMeasure ρ) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : ρ.support ⊆ S)
    {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hbilip : ∀ x ∈ S, ∀ y ∈ S, c * dist x y ≤ dist (P x) (P y)) :
    ∃ K₁ K₂ δ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ 0 < δ ∧
      ∀ x ∈ ρ.support, ∀ r : ℝ, 0 < r → r < δ →
        ENNReal.ofReal K₁ * ρ (Metric.ball x r) ≤ projMeasure P ρ (Metric.ball (P x) (s * r)) ∧
        projMeasure P ρ (Metric.ball (P x) (s * r)) ≤ ENNReal.ofReal K₂ * ρ (Metric.ball x r) := by
  let a : ℝ := max 2 (max (1 / s) (s / c))
  have ha : 1 < a := by linarith [le_max_left (2 : ℝ) (max (1 / s) (s / c))]
  obtain ⟨_, C, hC, r₀, hr₀, hball⟩ :=
    (isUnifDoublingOn_iff_of_one_lt (by norm_num : (1 : ℝ) < 5) ha ρ ρ.support).mp hρ_dbl
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨C⁻¹, C, min r₀ (r₀ / s), inv_pos.mpr hC_pos, hC_pos,
    lt_min hr₀ (div_pos hr₀ hs), fun x hx r hr hrδ ↦ ⟨?_, ?_⟩⟩
  · have hsr_lt : s * r < r₀ := by
      have h1 := hrδ.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀ hs, mul_comm] at h1
    have hr_le : r ≤ a * (s * r) := by
      calc r = (1 / s) * (s * r) := by field_simp [hs.ne']
        _ ≤ a * (s * r) := mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_right _ _)) (mul_pos hs hr).le
    have hC_ge :
        ρ (Metric.ball x r) ≤ ENNReal.ofReal C * projMeasure P ρ (Metric.ball (P x) (s * r)) :=
      (measure_mono (Metric.ball_subset_ball hr_le)).trans
        ((hball x hx (s * r) (mul_pos hs hr) hsr_lt).trans
          (mul_le_mul' le_rfl (measure_ball_le_projMeasure_ball hP ρ x (s * r))))
    calc ENNReal.ofReal C⁻¹ * ρ (Metric.ball x r)
        ≤ ENNReal.ofReal C⁻¹ *
            (ENNReal.ofReal C * projMeasure P ρ (Metric.ball (P x) (s * r))) :=
          mul_le_mul' le_rfl hC_ge
      _ = projMeasure P ρ (Metric.ball (P x) (s * r)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hC_pos.le),
            inv_mul_cancel₀ hC_pos.ne', ENNReal.ofReal_one, one_mul]
  · have hsr_eq : s * r = c * ((s / c) * r) := by field_simp [hc.ne']
    have hsc_le : (s / c) * r ≤ a * r :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hr.le
    calc projMeasure P ρ (Metric.ball (P x) (s * r))
        = projMeasure P ρ (Metric.ball (P x) (c * ((s / c) * r))) := by rw [hsr_eq]
      _ ≤ ρ (Metric.ball x ((s / c) * r)) :=
          projMeasure_ball_le_of_bilipschitz P ρ hS hc hbilip (hS hx) _
      _ ≤ ρ (Metric.ball x (a * r)) := measure_mono (Metric.ball_subset_ball hsc_le)
      _ ≤ ENNReal.ofReal C * ρ (Metric.ball x r) :=
          hball x hx r hr (hrδ.trans_le (min_le_left _ _))

private lemma mixedBallWeight_proj_equiv {d k m : ℕ}
    {P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hP : P ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m)
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (hμ_dbl : ∀ j, IsDoublingMeasure (μ j))
    (hν_dbl : IsDoublingMeasure ν) {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hbilip : ∀ x ∈ jointSupport μ ν, ∀ y ∈ jointSupport μ ν, c * dist x y ≤ dist (P x) (P y))
    (q : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    ∃ K₁ K₂ δ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ 0 < δ ∧
      ∀ x ∈ commonSupport μ ν, ∀ r : ℝ, 0 < r → r < δ →
        ENNReal.ofReal K₁ * mixedBallWeight μ ν q t x r ≤
          mixedBallWeight (fun j ↦ projMeasure P (μ j)) (projMeasure P ν) q t (P x) (s * r) ∧
        mixedBallWeight (fun j ↦ projMeasure P (μ j)) (projMeasure P ν) q t (P x) (s * r) ≤
          ENNReal.ofReal K₂ * mixedBallWeight μ ν q t x r := by
  classical
  have hμ_sub : ∀ j : Fin k, (μ j).support ⊆ jointSupport μ ν := fun j _ hx ↦
    Or.inl (mem_vectorSupport_iff.mpr ⟨j, hx⟩)
  have hν_sub : ν.support ⊆ jointSupport μ ν := fun _ hx ↦ Or.inr hx
  have hμ_eq : ∀ j : Fin k, ∃ K₁ K₂ δ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ 0 < δ ∧
      ∀ x ∈ (μ j).support, ∀ r : ℝ, 0 < r → r < δ →
        ENNReal.ofReal K₁ * μ j (Metric.ball x r) ≤
          projMeasure P (μ j) (Metric.ball (P x) (s * r)) ∧
        projMeasure P (μ j) (Metric.ball (P x) (s * r)) ≤
          ENNReal.ofReal K₂ * μ j (Metric.ball x r) := fun j ↦
    projMeasure_ball_equiv_of_isDoublingMeasure hP (hμ_dbl j) (hμ_sub j) hc hs hbilip
  choose A₁ A₂ δμ hA₁ hA₂ hδμ hμ_bd using hμ_eq
  obtain ⟨B₁, B₂, δν, hB₁, hB₂, hδν, hν_bd⟩ :=
    projMeasure_ball_equiv_of_isDoublingMeasure hP hν_dbl hν_sub hc hs hbilip
  let δ : ℝ := (List.ofFn δμ).foldr min δν
  have hδ : 0 < δ := foldr_min_pos (List.ofFn δμ) δν hδν fun y hy ↦ by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy; exact hδμ j
  have hδ_le_ν : δ ≤ δν := foldr_min_le_init (List.ofFn δμ) δν
  have hδ_le_μ : ∀ j : Fin k, δ ≤ δμ j := fun j ↦
    foldr_min_le_of_mem (List.ofFn δμ) δν (δμ j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
  let c₁ : Fin k → ℝ := fun j ↦ min ((A₁ j) ^ (q.ofLp j)) ((A₂ j) ^ (q.ofLp j))
  let c₂ : Fin k → ℝ := fun j ↦ max ((A₁ j) ^ (q.ofLp j)) ((A₂ j) ^ (q.ofLp j))
  let d₁ : ℝ := min (B₁ ^ t) (B₂ ^ t); let d₂ : ℝ := max (B₁ ^ t) (B₂ ^ t)
  have hc₁ : ∀ j, 0 < c₁ j := fun j ↦
    lt_min (Real.rpow_pos_of_pos (hA₁ j) _) (Real.rpow_pos_of_pos (hA₂ j) _)
  have hc₂ : ∀ j, 0 < c₂ j := fun j ↦
    lt_max_of_lt_left (Real.rpow_pos_of_pos (hA₁ j) _)
  have hd₁ : 0 < d₁ := lt_min (Real.rpow_pos_of_pos hB₁ _) (Real.rpow_pos_of_pos hB₂ _)
  have hd₂ : 0 < d₂ := lt_max_of_lt_left (Real.rpow_pos_of_pos hB₁ _)
  refine ⟨(∏ j : Fin k, c₁ j) * d₁, (∏ j : Fin k, c₂ j) * d₂, δ,
    mul_pos (Finset.prod_pos fun j _ ↦ hc₁ j) hd₁,
    mul_pos (Finset.prod_pos fun j _ ↦ hc₂ j) hd₂, hδ, fun x hx r hr hrδ ↦ ?_⟩
  obtain ⟨hxμ, hxν⟩ := mem_commonSupport_iff.mp hx
  have hprod_bd : ∀ j : Fin k,
      ENNReal.ofReal (c₁ j) * (μ j (Metric.ball x r)) ^ (q.ofLp j) ≤
        (projMeasure P (μ j) (Metric.ball (P x) (s * r))) ^ (q.ofLp j) ∧
      (projMeasure P (μ j) (Metric.ball (P x) (s * r))) ^ (q.ofLp j) ≤
        ENNReal.ofReal (c₂ j) * (μ j (Metric.ball x r)) ^ (q.ofLp j) := fun j ↦
    let ⟨hlo, hhi⟩ := hμ_bd j x (hxμ j) r hr (hrδ.trans_le (hδ_le_μ j))
    rpow_le_rpow_bounds (hA₁ j) (hA₂ j) hlo hhi
  obtain ⟨hlo_ν, hhi_ν⟩ := hν_bd x hxν r hr (hrδ.trans_le hδ_le_ν)
  have hν_pbd := rpow_le_rpow_bounds (p := t) hB₁ hB₂ hlo_ν hhi_ν
  have hprod_lo : ENNReal.ofReal (∏ j : Fin k, c₁ j) *
      (∏ j : Fin k, (μ j (Metric.ball x r)) ^ (q.ofLp j)) ≤
      ∏ j : Fin k, (projMeasure P (μ j) (Metric.ball (P x) (s * r))) ^ (q.ofLp j) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ (hc₁ j).le), ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun j _ ↦ (hprod_bd j).1
  have hprod_hi :
      (∏ j : Fin k, (projMeasure P (μ j) (Metric.ball (P x) (s * r))) ^ (q.ofLp j)) ≤
      ENNReal.ofReal (∏ j : Fin k, c₂ j) *
        ∏ j : Fin k, (μ j (Metric.ball x r)) ^ (q.ofLp j) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ (hc₂ j).le), ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun j _ ↦ (hprod_bd j).2
  rw [mixedBallWeight_def, mixedBallWeight_def]
  refine ⟨?_, ?_⟩
  · rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ (hc₁ j).le)]
    calc (ENNReal.ofReal (∏ j, c₁ j) * ENNReal.ofReal d₁) *
          ((∏ j, (μ j (Metric.ball x r)) ^ (q.ofLp j)) * (ν (Metric.ball x r)) ^ t)
        = (ENNReal.ofReal (∏ j, c₁ j) * (∏ j, (μ j (Metric.ball x r)) ^ (q.ofLp j))) *
            (ENNReal.ofReal d₁ * (ν (Metric.ball x r)) ^ t) := by ring
      _ ≤ (∏ j, (projMeasure P (μ j) (Metric.ball (P x) (s * r))) ^ (q.ofLp j)) *
            (projMeasure P ν (Metric.ball (P x) (s * r))) ^ t :=
          mul_le_mul' hprod_lo hν_pbd.1
  · rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ (hc₂ j).le)]
    calc (∏ j, (projMeasure P (μ j) (Metric.ball (P x) (s * r))) ^ (q.ofLp j)) *
          (projMeasure P ν (Metric.ball (P x) (s * r))) ^ t
        ≤ (ENNReal.ofReal (∏ j, c₂ j) * (∏ j, (μ j (Metric.ball x r)) ^ (q.ofLp j))) *
            (ENNReal.ofReal d₂ * (ν (Metric.ball x r)) ^ t) :=
          mul_le_mul' hprod_hi hν_pbd.2
      _ = (ENNReal.ofReal (∏ j, c₂ j) * ENNReal.ofReal d₂) *
            ((∏ j, (μ j (Metric.ball x r)) ^ (q.ofLp j)) * (ν (Metric.ball x r)) ^ t) := by ring

/-- Two-sided comparability of mixed Hausdorff and packing measures on $E \subseteq
\mathrm{commonSupport}(\mu, \nu)$ and its projection $P(E)$ under projections bi-Lipschitz on
$\mathrm{jointSupport}(\mu, \nu)$. -/
theorem mixedMeasures_proj_equiv {d k m : ℕ}
    {P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hP : P ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m)
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (hμ_dbl : ∀ j, IsDoublingMeasure (μ j))
    (hν_dbl : IsDoublingMeasure ν) {c : ℝ} (hc : 0 < c)
    (hbilip : ∀ x ∈ jointSupport μ ν, ∀ y ∈ jointSupport μ ν, c * dist x y ≤ dist (P x) (P y))
    (q : EuclideanSpace ℝ (Fin k)) (t : ℝ) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ commonSupport μ ν) :
    let μ_P := fun j ↦ projMeasure P (μ j); let ν_P := projMeasure P ν
    (∃ C₁ > (0 : ℝ), mixedHausdorffMeasure μ ν q t E ≤
        ENNReal.ofReal C₁ * mixedHausdorffMeasure μ_P ν_P q t (P '' E)) ∧
    (∃ C₂ > (0 : ℝ), mixedHausdorffMeasure μ_P ν_P q t (P '' E) ≤
        ENNReal.ofReal C₂ * mixedHausdorffMeasure μ ν q t E) ∧
    (∃ C₃ > (0 : ℝ), mixedPackingMeasure μ ν q t E ≤
        ENNReal.ofReal C₃ * mixedPackingMeasure μ_P ν_P q t (P '' E)) ∧
    (∃ C₄ > (0 : ℝ), mixedPackingMeasure μ_P ν_P q t (P '' E) ≤
        ENNReal.ofReal C₄ * mixedPackingMeasure μ ν q t E) := by
  classical
  intro μ_P ν_P
  let c₀ : ℝ := min 1 c; have hc₀ : 0 < c₀ := lt_min zero_lt_one hc
  have hc₀_le1 : c₀ ≤ 1 := min_le_left _ _; have hc₀_lec : c₀ ≤ c := min_le_right _ _
  obtain ⟨K₁, K₂, δ₁, hK₁, hK₂, hδ₁, hbd₁⟩ :=
    mixedBallWeight_proj_equiv hP μ ν hμ_dbl hν_dbl hc zero_lt_one hbilip q t
  obtain ⟨L₁, L₂, δ₂, hL₁, _, hδ₂, hbd₂⟩ :=
    mixedBallWeight_proj_equiv hP μ ν hμ_dbl hν_dbl hc hc₀ hbilip q t
  have hL₁_inv_top : ENNReal.ofReal L₁⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hL₁_inv_ne0 : ENNReal.ofReal L₁⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hL₁)).ne'
  have hK₂_top : ENNReal.ofReal K₂ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hK₂_ne0 : ENNReal.ofReal K₂ ≠ 0 := (ENNReal.ofReal_pos.mpr hK₂).ne'
  have hinj : InjOn P E := fun x hx y hy hxy ↦ by
    have hle := hbilip x (commonSupport_subset_jointSupport μ ν (hE hx))
      y (commonSupport_subset_jointSupport μ ν (hE hy))
    rw [hxy, dist_self] at hle
    exact eq_of_dist_eq_zero (le_antisymm (nonpos_of_mul_nonpos_right hle hc) dist_nonneg)
  have hH_pre_lo : ∀ F ⊆ E, mixedHausdorffPre μ ν q t F ≤
      ENNReal.ofReal L₁⁻¹ * mixedHausdorffPre μ_P ν_P q t (P '' F) := fun F hFE ↦ by
    refine iSup₂_le fun ε₀ hε₀ ↦ ?_
    let ε : ℝ := min (c₀ * ε₀) (c₀ * δ₂)
    have hε : 0 < ε := lt_min (mul_pos hc₀ hε₀) (mul_pos hc₀ hδ₂)
    have haux : mixedHausdorffPreAux μ ν q t ε₀ F ≤
        ENNReal.ofReal L₁⁻¹ * mixedHausdorffPreAux μ_P ν_P q t ε (P '' F) := by
      rw [mixedHausdorffPreAux_def, mixedHausdorffPreAux_def,
        ENNReal.mul_iInf (fun htop _ ↦ (hL₁_inv_top htop).elim)]
      refine le_iInf fun S ↦ ?_
      rw [ENNReal.mul_iInf (fun htop _ ↦ (hL₁_inv_top htop).elim)]
      refine le_iInf fun y ↦ ?_
      rw [ENNReal.mul_iInf (fun htop _ ↦ (hL₁_inv_top htop).elim)]
      refine le_iInf fun r ↦ ?_
      rw [mul_iInf_prop hL₁_inv_ne0]
      refine le_iInf fun hc_cov ↦ ?_
      let x : ℕ → EuclideanSpace ℝ (Fin d) := fun i ↦
        if h : y i ∈ P '' F then h.choose else 0
      have hx_mem : ∀ i ∈ S, x i ∈ F ∧ P (x i) = y i := fun i hi ↦ by
        have hyF : y i ∈ P '' F := (hc_cov.1 i hi).1
        dsimp [x]; rw [dite_eq_left hyF]; exact hyF.choose_spec
      let r' : ℕ → ℝ := fun i ↦ r i / c₀
      have hcov' : IsCenteredCovering ε₀ F S x r' := by
        refine ⟨fun i hi ↦ ⟨(hx_mem i hi).1, div_pos (hc_cov.1 i hi).2.1 hc₀, ?_⟩,
          fun z hz ↦ ?_⟩
        · calc 2 * r' i = (2 * r i) / c₀ := by dsimp [r']; ring
            _ < ε / c₀ := div_lt_div_of_pos_right (hc_cov.1 i hi).2.2 hc₀
            _ ≤ (c₀ * ε₀) / c₀ := div_le_div_of_nonneg_right (min_le_left _ _) hc₀.le
            _ = ε₀ := by field_simp [hc₀.ne']
        · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hc_cov.2 ⟨z, hz, rfl⟩)
          refine mem_iUnion₂.mpr ⟨i, hi, ?_⟩; rw [Metric.mem_ball] at hzi ⊢
          have hdist : c₀ * dist z (x i) ≤ dist (P z) (y i) :=
            (hx_mem i hi).2 ▸ ((mul_le_mul_of_nonneg_right hc₀_lec dist_nonneg).trans
              (hbilip z (commonSupport_subset_jointSupport μ ν (hE (hFE hz)))
                (x i) (commonSupport_subset_jointSupport μ ν (hE (hFE (hx_mem i hi).1)))))
          exact (lt_div_iff₀' hc₀).mpr (hdist.trans_lt hzi)
      refine ((iInf₂_le S x).trans (iInf₂_le r' hcov')).trans ?_
      rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun i ↦ ?_
      have hr'_pos : 0 < r' i.1 := div_pos (hc_cov.1 i.1 i.2).2.1 hc₀
      have hr'_lt : r' i.1 < δ₂ := by
        have h2c : (2 * r i.1) / (2 * c₀) = r' i.1 := by dsimp [r']; field_simp [hc₀.ne']
        calc r' i.1 = (2 * r i.1) / (2 * c₀) := h2c.symm
          _ < ε / (2 * c₀) := div_lt_div_of_pos_right (hc_cov.1 i.1 i.2).2.2 (by positivity)
          _ ≤ (c₀ * δ₂) / (2 * c₀) := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = δ₂ / 2 := by field_simp [hc₀.ne']
          _ < δ₂ := half_lt_self hδ₂
      obtain ⟨hlo, _⟩ := hbd₂ (x i.1) (hE (hFE (hx_mem i.1 i.2).1)) (r' i.1) hr'_pos hr'_lt
      rw [show c₀ * r' i.1 = r i.1 by dsimp [r']; field_simp [hc₀.ne'], (hx_mem i.1 i.2).2]
        at hlo
      calc mixedBallWeight μ ν q t (x i.1) (r' i.1)
          = ENNReal.ofReal L₁⁻¹ * (ENNReal.ofReal L₁ *
              mixedBallWeight μ ν q t (x i.1) (r' i.1)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hL₁.le),
              inv_mul_cancel₀ hL₁.ne', ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal L₁⁻¹ * mixedBallWeight μ_P ν_P q t (y i.1) (r i.1) :=
            mul_le_mul' le_rfl hlo
    exact haux.trans (mul_le_mul' le_rfl (mixedHausdorffPreAux_le_mixedHausdorffPre _ _ _ _ hε _))
  have hH_lo : mixedHausdorffMeasure μ ν q t E ≤
      ENNReal.ofReal L₁⁻¹ * mixedHausdorffMeasure μ_P ν_P q t (P '' E) :=
    iSup₂_le fun F hFE ↦ (hH_pre_lo F hFE).trans (mul_le_mul' le_rfl
      ((mixedHausdorffPre_le_mixedHausdorffMeasure _ _ _ _ _).trans
        (mixedHausdorffMeasure_mono _ _ _ _ (image_mono hFE))))
  have hH_hi : mixedHausdorffMeasure μ_P ν_P q t (P '' E) ≤
      ENNReal.ofReal K₂ * mixedHausdorffMeasure μ ν q t E := by
    refine iSup₂_le fun F' hF'E ↦ iSup₂_le fun ε₀ hε₀ ↦ ?_
    let F : Set (EuclideanSpace ℝ (Fin d)) := E ∩ P ⁻¹' F'
    have hFE : F ⊆ E := inter_subset_left
    have hPF_eq : P '' F = F' := subset_antisymm (fun _ ⟨_, hxF, hPx⟩ ↦ hPx ▸ hxF.2)
      fun y hyF' ↦ let ⟨x, hxE, hPx⟩ := hF'E hyF'; ⟨x, ⟨hxE, by rwa [mem_preimage, hPx]⟩, hPx⟩
    let ε : ℝ := min ε₀ δ₁
    have hε : 0 < ε := lt_min hε₀ hδ₁
    have haux : mixedHausdorffPreAux μ_P ν_P q t ε₀ F' ≤
        ENNReal.ofReal K₂ * mixedHausdorffPreAux μ ν q t ε F := by
      rw [mixedHausdorffPreAux_def, mixedHausdorffPreAux_def,
        ENNReal.mul_iInf (fun htop _ ↦ (hK₂_top htop).elim)]
      refine le_iInf fun S ↦ ?_
      rw [ENNReal.mul_iInf (fun htop _ ↦ (hK₂_top htop).elim)]
      refine le_iInf fun x ↦ ?_
      rw [ENNReal.mul_iInf (fun htop _ ↦ (hK₂_top htop).elim)]
      refine le_iInf fun r ↦ ?_
      rw [mul_iInf_prop hK₂_ne0]
      refine le_iInf fun hc_cov ↦ ?_
      have hcov' : IsCenteredCovering ε₀ F' S (fun i ↦ P (x i)) r := by
        refine ⟨fun i hi ↦ ⟨hPF_eq ▸ mem_image_of_mem P (hc_cov.1 i hi).1,
          (hc_cov.1 i hi).2.1, (hc_cov.1 i hi).2.2.trans_le (min_le_left _ _)⟩, fun z' hz' ↦ ?_⟩
        obtain ⟨z, hzF, rfl⟩ := hPF_eq ▸ hz'
        obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hc_cov.2 hzF)
        refine mem_iUnion₂.mpr ⟨i, hi, ?_⟩; rw [Metric.mem_ball] at hzi ⊢
        exact (dist_proj_le_of_mem_projectionGrassmannian hP z (x i)).trans_lt hzi
      refine ((iInf₂_le S (fun i ↦ P (x i))).trans (iInf₂_le r hcov')).trans ?_
      rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun i ↦ ?_
      have hr_lt : r i.1 < δ₁ := by
        linarith [(hc_cov.1 i.1 i.2).2.1, (hc_cov.1 i.1 i.2).2.2, min_le_right ε₀ δ₁]
      obtain ⟨_, hhi⟩ := hbd₁ (x i.1) (hE (hFE (hc_cov.1 i.1 i.2).1)) (r i.1)
        (hc_cov.1 i.1 i.2).2.1 hr_lt
      simpa using hhi
    exact haux.trans (mul_le_mul' le_rfl
      ((mixedHausdorffPreAux_le_mixedHausdorffPre _ _ _ _ hε _).trans
        ((mixedHausdorffPre_le_mixedHausdorffMeasure _ _ _ _ _).trans
          (mixedHausdorffMeasure_mono _ _ _ _ hFE))))
  have hP_pre_lo : ∀ F ⊆ E, mixedPackingPre μ ν q t F ≤
      ENNReal.ofReal L₁⁻¹ * mixedPackingPre μ_P ν_P q t (P '' F) := fun F hFE ↦ by
    rw [mixedPackingPre_def, mixedPackingPre_def,
      ENNReal.mul_iInf (fun htop _ ↦ (hL₁_inv_top htop).elim)]
    refine le_iInf fun ε₀ ↦ ?_
    rw [mul_iInf_prop hL₁_inv_ne0]
    refine le_iInf fun hε₀ ↦ ?_
    let ε : ℝ := min ε₀ δ₂
    have hε : 0 < ε := lt_min hε₀ hδ₂
    have haux : mixedPackingPreAux μ ν q t ε F ≤
        ENNReal.ofReal L₁⁻¹ * mixedPackingPreAux μ_P ν_P q t ε₀ (P '' F) := by
      refine iSup₂_le fun S x ↦ iSup₂_le fun r hp ↦ ?_
      let y : ℕ → EuclideanSpace ℝ (Fin d) := fun i ↦ P (x i)
      let r' : ℕ → ℝ := fun i ↦ c₀ * r i
      have hp' : IsCenteredPacking ε₀ (P '' F) S y r' := by
        refine ⟨fun i hi ↦ ⟨mem_image_of_mem P (hp.1 i hi).1,
          mul_pos hc₀ (hp.1 i hi).2.1, ?_⟩, fun i hi j hj hij ↦ ?_⟩
        · calc 2 * r' i = c₀ * (2 * r i) := by dsimp [r']; ring
            _ ≤ 1 * (2 * r i) := mul_le_mul_of_nonneg_right hc₀_le1
                (by linarith [(hp.1 i hi).2.1])
            _ < ε := by rw [one_mul]; exact (hp.1 i hi).2.2
            _ ≤ ε₀ := min_le_left _ _
        · have hdisj := dist_ge_add_of_disjoint_ball (hp.1 i hi).2.1 (hp.1 j hj).2.1
            (hp.2 hi hj hij)
          refine disjoint_ball_of_add_le_dist ?_
          calc r' i + r' j = c₀ * (r i + r j) := by dsimp [r']; ring
            _ ≤ c₀ * dist (x i) (x j) := mul_le_mul_of_nonneg_left hdisj hc₀.le
            _ ≤ c * dist (x i) (x j) := mul_le_mul_of_nonneg_right hc₀_lec dist_nonneg
            _ ≤ dist (y i) (y j) :=
                hbilip (x i) (commonSupport_subset_jointSupport μ ν (hE (hFE (hp.1 i hi).1)))
                  (x j) (commonSupport_subset_jointSupport μ ν (hE (hFE (hp.1 j hj).1)))
      refine le_trans ?_ (mul_le_mul' le_rfl (le_iSup₂_of_le S y (le_iSup₂_of_le r' hp' le_rfl)))
      rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun i ↦ ?_
      have hr_lt : r i.1 < δ₂ := by
        linarith [(hp.1 i.1 i.2).2.1, (hp.1 i.1 i.2).2.2, min_le_right ε₀ δ₂]
      obtain ⟨hlo, _⟩ := hbd₂ (x i.1) (hE (hFE (hp.1 i.1 i.2).1)) (r i.1)
        (hp.1 i.1 i.2).2.1 hr_lt
      calc mixedBallWeight μ ν q t (x i.1) (r i.1)
          = ENNReal.ofReal L₁⁻¹ * (ENNReal.ofReal L₁ *
              mixedBallWeight μ ν q t (x i.1) (r i.1)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hL₁.le),
              inv_mul_cancel₀ hL₁.ne', ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal L₁⁻¹ * mixedBallWeight μ_P ν_P q t (y i.1) (r' i.1) :=
            mul_le_mul' le_rfl hlo
    exact (iInf₂_le ε hε).trans haux
  have hP_lo : mixedPackingMeasure μ ν q t E ≤
      ENNReal.ofReal L₁⁻¹ * mixedPackingMeasure μ_P ν_P q t (P '' E) := by
    rw [mixedPackingMeasure_def, mixedPackingMeasure_def,
      ENNReal.mul_iInf (fun htop _ ↦ (hL₁_inv_top htop).elim)]
    refine le_iInf fun u ↦ ?_
    rw [mul_iInf_prop hL₁_inv_ne0]
    refine le_iInf fun hu ↦ ?_
    let v : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ E ∩ P ⁻¹' u n
    have hv : E ⊆ ⋃ n, v n := fun x hx ↦
      let ⟨n, hn⟩ := mem_iUnion.mp (hu (mem_image_of_mem P hx)); mem_iUnion.mpr ⟨n, hx, hn⟩
    refine (iInf₂_le v hv).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n ↦ (hP_pre_lo (v n) inter_subset_left).trans
      (mul_le_mul' le_rfl (mixedPackingPre_mono _ _ _ _ (image_preimage_subset P (u n) |>
        fun h ↦ (image_mono inter_subset_right).trans h)))
  have hP_pre_hi : ∀ F' ⊆ P '' E, mixedPackingPre μ_P ν_P q t F' ≤
      ENNReal.ofReal K₂ * mixedPackingPre μ ν q t (E ∩ P ⁻¹' F') := fun F' hF'E ↦ by
    let F : Set (EuclideanSpace ℝ (Fin d)) := E ∩ P ⁻¹' F'
    have hPF_eq : P '' F = F' := subset_antisymm (fun _ ⟨_, hxF, hPx⟩ ↦ hPx ▸ hxF.2)
      fun y hyF' ↦ let ⟨x, hxE, hPx⟩ := hF'E hyF'; ⟨x, ⟨hxE, by rwa [mem_preimage, hPx]⟩, hPx⟩
    rw [mixedPackingPre_def, mixedPackingPre_def,
      ENNReal.mul_iInf (fun htop _ ↦ (hK₂_top htop).elim)]
    refine le_iInf fun ε₀ ↦ ?_
    rw [mul_iInf_prop hK₂_ne0]
    refine le_iInf fun hε₀ ↦ ?_
    let ε : ℝ := min (c₀ * ε₀) (c₀ * δ₁)
    have hε : 0 < ε := lt_min (mul_pos hc₀ hε₀) (mul_pos hc₀ hδ₁)
    have haux : mixedPackingPreAux μ_P ν_P q t ε F' ≤
        ENNReal.ofReal K₂ * mixedPackingPreAux μ ν q t ε₀ F := by
      refine iSup₂_le fun S y ↦ iSup₂_le fun r hp ↦ ?_
      let x : ℕ → EuclideanSpace ℝ (Fin d) := fun i ↦
        if h : y i ∈ P '' F then h.choose else 0
      have hx_mem : ∀ i ∈ S, x i ∈ F ∧ P (x i) = y i := fun i hi ↦ by
        have hyF : y i ∈ P '' F := hPF_eq ▸ (hp.1 i hi).1
        dsimp [x]; rw [dite_eq_left hyF]; exact hyF.choose_spec
      have hp' : IsCenteredPacking ε₀ F S x r := by
        refine ⟨fun i hi ↦ ⟨(hx_mem i hi).1, (hp.1 i hi).2.1, ?_⟩, fun i hi j hj hij ↦ ?_⟩
        · calc 2 * r i < ε := (hp.1 i hi).2.2
            _ ≤ c₀ * ε₀ := min_le_left _ _
            _ ≤ 1 * ε₀ := mul_le_mul_of_nonneg_right hc₀_le1 hε₀.le
            _ = ε₀ := one_mul _
        · have hdisj := dist_ge_add_of_disjoint_ball (hp.1 i hi).2.1 (hp.1 j hj).2.1
            (hp.2 hi hj hij)
          refine disjoint_ball_of_add_le_dist ?_
          calc r i + r j ≤ dist (y i) (y j) := hdisj
            _ = dist (P (x i)) (P (x j)) := by rw [(hx_mem i hi).2, (hx_mem j hj).2]
            _ ≤ dist (x i) (x j) := dist_proj_le_of_mem_projectionGrassmannian hP _ _
      refine le_trans ?_ (mul_le_mul' le_rfl (le_iSup₂_of_le S x (le_iSup₂_of_le r hp' le_rfl)))
      rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun i ↦ ?_
      have hr_lt : r i.1 < δ₁ := by
        have h2r_lt : 2 * r i.1 < c₀ * δ₁ := (hp.1 i.1 i.2).2.2.trans_le (min_le_right _ _)
        have h1 : c₀ * δ₁ ≤ 1 * δ₁ := mul_le_mul_of_nonneg_right hc₀_le1 hδ₁.le
        linarith [(hp.1 i.1 i.2).2.1]
      obtain ⟨_, hhi⟩ := hbd₁ (x i.1) (hE (hx_mem i.1 i.2).1.1) (r i.1) (hp.1 i.1 i.2).2.1 hr_lt
      simpa [(hx_mem i.1 i.2).2] using hhi
    exact (iInf₂_le ε hε).trans haux
  have hP_hi : mixedPackingMeasure μ_P ν_P q t (P '' E) ≤
      ENNReal.ofReal K₂ * mixedPackingMeasure μ ν q t E := by
    rw [mixedPackingMeasure_def, mixedPackingMeasure_def,
      ENNReal.mul_iInf (fun htop _ ↦ (hK₂_top htop).elim)]
    refine le_iInf fun u ↦ ?_
    rw [mul_iInf_prop hK₂_ne0]
    refine le_iInf fun hu ↦ ?_
    let w : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ P '' (E ∩ u n)
    have hw : P '' E ⊆ ⋃ n, w n := by
      rintro _ ⟨x, hxE, rfl⟩
      obtain ⟨n, hxn⟩ := mem_iUnion.mp (hu hxE)
      exact mem_iUnion.mpr ⟨n, x, ⟨hxE, hxn⟩, rfl⟩
    refine (iInf₂_le w hw).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n ↦ ?_
    have hw_sub : w n ⊆ P '' E := image_mono inter_subset_left
    have hpre_sub : E ∩ P ⁻¹' w n ⊆ u n := by
      rintro x ⟨hxE, z, ⟨hzE, hzu⟩, hPz⟩
      rwa [← hinj hzE hxE hPz]
    exact (hP_pre_hi (w n) hw_sub).trans
      (mul_le_mul' le_rfl (mixedPackingPre_mono _ _ _ _ hpre_sub))
  exact ⟨⟨L₁⁻¹, inv_pos.mpr hL₁, hH_lo⟩, ⟨K₂, hK₂, hH_hi⟩,
    ⟨L₁⁻¹, inv_pos.mpr hL₁, hP_lo⟩, ⟨K₂, hK₂, hP_hi⟩⟩

private lemma dim_eq_of_measure_equiv
    {f g : ℝ → ℝ≥0∞}
    (hle : ∀ t, ∃ C₁ > (0 : ℝ), f t ≤ ENNReal.ofReal C₁ * g t)
    (hge : ∀ t, ∃ C₂ > (0 : ℝ), g t ≤ ENNReal.ofReal C₂ * f t) :
    sInf (((↑) : ℝ → EReal) '' {t : ℝ | f t = 0}) =
      sInf (((↑) : ℝ → EReal) '' {t : ℝ | g t = 0}) := by
  have hzero : ∀ t, f t = 0 ↔ g t = 0 := fun t ↦ by
    obtain ⟨C₁, _, h1⟩ := hle t; obtain ⟨C₂, _, h2⟩ := hge t
    exact ⟨fun hf ↦ nonpos_iff_eq_zero.mp (by rw [hf, mul_zero] at h2; exact h2),
      fun hg ↦ nonpos_iff_eq_zero.mp (by rw [hg, mul_zero] at h1; exact h1)⟩
  simp only [hzero]

/-- Invariance of `mixedHausdorffDim` under projections bi-Lipschitz on `jointSupport μ ν`. -/
theorem mixedHausdorffDim_proj_eq {d k m : ℕ}
    {P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hP : P ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m)
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (hμ_dbl : ∀ j, IsDoublingMeasure (μ j))
    (hν_dbl : IsDoublingMeasure ν) {c : ℝ} (hc : 0 < c)
    (hbilip : ∀ x ∈ jointSupport μ ν, ∀ y ∈ jointSupport μ ν, c * dist x y ≤ dist (P x) (P y))
    (q : EuclideanSpace ℝ (Fin k)) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ commonSupport μ ν) :
    mixedHausdorffDim (fun j ↦ projMeasure P (μ j)) (projMeasure P ν) q (P '' E) =
      mixedHausdorffDim μ ν q E := by
  symm
  rw [mixedHausdorffDim_def, mixedHausdorffDim_def]
  exact dim_eq_of_measure_equiv
    (fun t ↦ (mixedMeasures_proj_equiv hP μ ν hμ_dbl hν_dbl hc hbilip q t hE).1)
    (fun t ↦ (mixedMeasures_proj_equiv hP μ ν hμ_dbl hν_dbl hc hbilip q t hE).2.1)

/-- Invariance of `mixedPackingDim` under projections bi-Lipschitz on `jointSupport μ ν`. -/
theorem mixedPackingDim_proj_eq {d k m : ℕ}
    {P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hP : P ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m)
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (hμ_dbl : ∀ j, IsDoublingMeasure (μ j))
    (hν_dbl : IsDoublingMeasure ν) {c : ℝ} (hc : 0 < c)
    (hbilip : ∀ x ∈ jointSupport μ ν, ∀ y ∈ jointSupport μ ν, c * dist x y ≤ dist (P x) (P y))
    (q : EuclideanSpace ℝ (Fin k)) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ⊆ commonSupport μ ν) :
    mixedPackingDim (fun j ↦ projMeasure P (μ j)) (projMeasure P ν) q (P '' E) =
      mixedPackingDim μ ν q E := by
  symm
  rw [mixedPackingDim_def, mixedPackingDim_def]
  exact dim_eq_of_measure_equiv
    (fun t ↦ (mixedMeasures_proj_equiv hP μ ν hμ_dbl hν_dbl hc hbilip q t hE).2.2.1)
    (fun t ↦ (mixedMeasures_proj_equiv hP μ ν hμ_dbl hν_dbl hc hbilip q t hE).2.2.2)

/-- Invariance of `nuHausdorffDim` under projections bi-Lipschitz on $\mathrm{supp}(\nu)$. -/
theorem nuHausdorffDim_proj_eq {d m : ℕ}
    {P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hP : P ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m)
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (hν_dbl : IsDoublingMeasure ν) {c : ℝ} (hc : 0 < c)
    (hbilip : ∀ x ∈ ν.support, ∀ y ∈ ν.support, c * dist x y ≤ dist (P x) (P y))
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ ν.support) :
    nuHausdorffDim (projMeasure P ν) (P '' E) = nuHausdorffDim ν E := by
  rw [nuHausdorffDim_def, nuHausdorffDim_def]
  have h0 := mixedHausdorffDim_proj_eq hP (Fin.elim0 : Fin 0 → Measure (EuclideanSpace ℝ (Fin d)))
    ν (fun j ↦ Fin.elim0 j) hν_dbl hc
    (fun x hx y hy ↦ by
      simp only [jointSupport_def, vectorSupport_eq_iUnion, iUnion_of_empty, empty_union] at hx hy
      exact hbilip x hx y hy)
    0 (E := E) (by simpa [commonSupport_def] using hE)
  simpa using h0

/-- Invariance of `nuPackingDim` under projections bi-Lipschitz on $\mathrm{supp}(\nu)$. -/
theorem nuPackingDim_proj_eq {d m : ℕ}
    {P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hP : P ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m)
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (hν_dbl : IsDoublingMeasure ν) {c : ℝ} (hc : 0 < c)
    (hbilip : ∀ x ∈ ν.support, ∀ y ∈ ν.support, c * dist x y ≤ dist (P x) (P y))
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ ν.support) :
    nuPackingDim (projMeasure P ν) (P '' E) = nuPackingDim ν E := by
  rw [nuPackingDim_def, nuPackingDim_def]
  have h0 := mixedPackingDim_proj_eq hP (Fin.elim0 : Fin 0 → Measure (EuclideanSpace ℝ (Fin d)))
    ν (fun j ↦ Fin.elim0 j) hν_dbl hc
    (fun x hx y hy ↦ by
      simp only [jointSupport_def, vectorSupport_eq_iUnion, iUnion_of_empty, empty_union] at hx hy
      exact hbilip x hx y hy)
    0 (E := E) (by simpa [commonSupport_def] using hE)
  simpa using h0

end ProjectionInvariance

end Papers.arxiv_2103_05466
