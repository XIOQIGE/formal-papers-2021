module

/- Source paper attribution (adapted work):
   Adapted from: Nagisa Sugishita, Andreas Grothey, Ken McKinnon,
   "Incremental cutting-plane method and its application",
   arXiv:2110.12533 (v1), https://arxiv.org/abs/2110.12533.
   Copyright (c) 2021 Nagisa Sugishita, Andreas Grothey, Ken McKinnon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Papers.arxiv_2110_12533.Model

import PaperLib.Analysis.Convex.FenchelRockafellar

/-!
# Projected-Subgradient Representation, Step Bounds, and Fundamental Inequality

Formalization of the projected-subgradient representation of the incremental cutting-plane step,
iterate displacement bounds, and the fundamental quadratic distance inequality under bounded-delay
cut windows.

## Main declarations

- **Projected-subgradient representation**:
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.subdifferential_finset_sum_coe`,
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.exists_alpha_eq_metricProj_sub`.
- **One-step and multi-step iterate bounds**:
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.windowMax`,
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.norm_succ_sub_le`,
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.norm_sub_le_windowMax`.
- **Delayed step-size envelope and fundamental inequality**:
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.extStep`,
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.delayedWindowMax`,
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.windowMax_le_delayedWindowMax`,
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.delayedWindowMax_const`,
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.delayedWindowMax_antitone`,
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.norm_succ_sub_sq_le`,
  `Optimization.IncrementalCuttingPlane.norm_succ_sub_sq_le_of_evaluatesAllWithin`,
  `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.norm_succ_sub_sq_le_euclidean`,
  `Optimization.IncrementalCuttingPlane.norm_succ_sub_sq_le_euclidean_of_evaluatesAllWithin`.

## Source correspondence

Read against `body.tex` (Section 2.2, lines 150–333):

- `\label{lemma_cp_on_convex_projection}` (lines 156–230):
  `subdifferential_finset_sum_coe`, `exists_alpha_eq_metricProj_sub`.
- `\label{lemma_cp_on_convex_one_step_bound}` (lines 234–265):
  `windowMax`, `norm_succ_sub_le`, `norm_sub_le_windowMax`.
- `\label{lemma_cp_on_convex_fundamental_inequality}` (lines 269–332):
  `extStep`, `delayedWindowMax`, `windowMax_le_delayedWindowMax`, `delayedWindowMax_const`,
  `delayedWindowMax_antitone`, `norm_succ_sub_sq_le`, `norm_succ_sub_sq_le_of_evaluatesAllWithin`,
  `norm_succ_sub_sq_le_euclidean`, `norm_succ_sub_sq_le_euclidean_of_evaluatesAllWithin`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane

/-! ### Projected-subgradient representation -/

private lemma convex_epigraph_coe_of_convexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → ℝ} (hconv : ConvexOn ℝ Set.univ φ) :
    Convex ℝ {q : H × ℝ | (φ q.1 : EReal) ≤ q.2} := by
  convert hconv.convex_epigraph using 1; ext ⟨z, r⟩; simp [EReal.coe_le_coe_iff]

private lemma coe_sum_ereal {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ((∑ i ∈ s, a i : ℝ) : EReal) = ∑ i ∈ s, (a i : EReal) := by
  classical induction s using Finset.induction_on <;> simp [*]

/-- Finite-sum Moreau–Rockafellar subdifferential rule on a real Hilbert space for globally
convex continuous real-valued functions. -/
theorem subdifferential_finset_sum_coe {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (s : Finset ι) (φ : ι → H → ℝ)
    (hconv : ∀ i ∈ s, ConvexOn ℝ Set.univ (φ i)) (hcont : ∀ i ∈ s, Continuous (φ i))
    (p : H) :
    TauCeti.subdifferential (innerₗ H) (fun y ↦ (∑ i ∈ s, φ i y : EReal)) p =
      {w : H | ∃ v : ι → H,
        (∀ i ∈ s, v i ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (φ i y : EReal)) p) ∧
        w = ∑ i ∈ s, v i} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext w
    simp only [Finset.sum_empty, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, true_and, exists_const, Set.mem_ofPred_eq]
    rw [show (fun _y : H ↦ (0 : EReal)) = fun _ ↦ ((0 : ℝ) : EReal) from rfl,
      TauCeti.mem_subdifferential_coe_iff (innerₗ H) (fun _ ↦ 0)]
    refine ⟨fun h ↦ norm_le_zero_iff.1 (by
      have hle := h (p + w)
      rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_self_eq_norm_sq, zero_add] at hle
      nlinarith [norm_nonneg w]), fun h y ↦ by simp [h]⟩
  | @insert a s ha ih =>
    have hconv_s : ConvexOn ℝ Set.univ (fun y ↦ ∑ i ∈ s, φ i y) :=
      ⟨convex_univ, fun x _ y _ c d hc hd hcd ↦ by
        simp only [smul_eq_mul, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i hi ↦
          (hconv i (Finset.mem_insert_of_mem hi)).2 trivial trivial hc hd hcd⟩
    have hqual : ∃ x₀ : H, (φ a x₀ : EReal) ≠ ⊤ ∧ ((∑ i ∈ s, φ i x₀ : ℝ) : EReal) ≠ ⊤ ∧
        ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, ((∑ i ∈ s, φ i w : ℝ) : EReal) ≤ M :=
      ⟨p, EReal.coe_ne_top _, EReal.coe_ne_top _, (∑ i ∈ s, φ i p) + 1,
        ((continuous_finsetSum s fun i hi ↦
          hcont i (Finset.mem_insert_of_mem hi)).continuousAt.eventually
          (isOpen_Iio.mem_nhds (lt_add_one (∑ i ∈ s, φ i p)))).mono fun _ hw ↦
          EReal.coe_le_coe_iff.2 hw.le⟩
    rw [show (fun y : H ↦ (∑ i ∈ insert a s, φ i y : EReal)) =
        (fun y ↦ (φ a y : EReal)) + (fun y ↦ ((∑ i ∈ s, φ i y : ℝ) : EReal)) from
        funext fun y ↦ by simp only [Pi.add_apply, Finset.sum_insert ha, coe_sum_ereal],
      TauCeti.subdifferential_innerₗ_add_eq
        (convex_epigraph_coe_of_convexOn (hconv a (Finset.mem_insert_self a s)))
        (convex_epigraph_coe_of_convexOn hconv_s) (fun _ ↦ EReal.coe_ne_bot _)
        (fun _ ↦ EReal.coe_ne_bot _) hqual p,
      show (fun y : H ↦ ((∑ i ∈ s, φ i y : ℝ) : EReal)) =
        fun y ↦ (∑ i ∈ s, φ i y : EReal) from funext fun y ↦ coe_sum_ereal s _,
      ih (fun i hi ↦ hconv i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hcont i (Finset.mem_insert_of_mem hi))]
    ext w; rw [Set.mem_add]; simp only [Set.mem_ofPred_eq]; constructor
    · rintro ⟨va, hva, vs, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨fun i ↦ if i = a then va else v i, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | his
        · simp [hva]
        · simp [show i ≠ a from fun h ↦ ha (h ▸ his), hv i his]
      · rw [Finset.sum_insert ha, ite_eq_left rfl]
        exact congrArg (va + ·) (Finset.sum_congr rfl fun i his ↦ by
          simp [show i ≠ a from fun h ↦ ha (h ▸ his)])
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v a, hv a (Finset.mem_insert_self a s), ∑ i ∈ s, v i,
        ⟨v, fun i hi ↦ hv i (Finset.mem_insert_of_mem hi), rfl⟩, (Finset.sum_insert ha).symm⟩

private lemma mem_convexHull_finset_image {ι H : Type*} [AddCommGroup H] [Module ℝ H]
    {s : Finset ι} {ψ : ι → H} {x : H} (hx : x ∈ convexHull ℝ (ψ '' (s : Set ι))) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, i ∉ s → w i = 0) ∧
      ∑ i ∈ s, w i = 1 ∧ ∑ i ∈ s, w i • ψ i = x := by
  classical
  refine convexHull_min (t := {y | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, i ∉ s → w i = 0) ∧
      ∑ i ∈ s, w i = 1 ∧ ∑ i ∈ s, w i • ψ i = y}) ?_ ?_ hx
  · rintro _ ⟨i, hi, rfl⟩; rw [Finset.mem_coe] at hi
    exact ⟨fun j ↦ if j = i then 1 else 0, fun j ↦ by dsimp only; split_ifs <;> norm_num,
      fun j hj ↦ by dsimp only; rw [ite_eq_right_iff]; exact fun h ↦ absurd (h ▸ hi) hj,
      by simp [Finset.sum_ite_eq', hi], by simp [Finset.sum_ite_eq', hi]⟩
  · rintro y₁ ⟨w₁, hw₁_nn, hw₁_out, hw₁_sum, rfl⟩
      y₂ ⟨w₂, hw₂_nn, hw₂_out, hw₂_sum, rfl⟩ a b ha hb hab
    refine ⟨fun j ↦ a * w₁ j + b * w₂ j,
      fun j ↦ add_nonneg (mul_nonneg ha (hw₁_nn j)) (mul_nonneg hb (hw₂_nn j)),
      fun j hj ↦ by simp [hw₁_out j hj, hw₂_out j hj], ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁_sum, hw₂_sum, mul_one]; exact hab
    · simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]

/-- Projected-subgradient representation of one incremental regularized cutting-plane step:
`xSeq (k + 1)` is the Euclidean projection onto `X` of `xSeq k` shifted by `-t k` times a sum of
convex combinations of component subgradients from `cutWindow W I k i`. -/
theorem exists_alpha_eq_metricProj_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ} {fᵢ : Fin m → H → ℝ} {X : Set H}
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) {W : ℕ} {t : ℕ → ℝ} (ht : ∀ j, 0 < t j)
    {I : ℕ → Finset (Fin m)} {xSeq : ℕ → H} {gSeq : ℕ → Fin m → H}
    (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq) (k : ℕ) :
    ∃ α : Fin m → ℕ → ℝ,
      xSeq (k + 1) =
        Optimization.metricProj X
          (xSeq k - t k • ∑ i : Fin m, ∑ l ∈ cutWindow W I k i, α i l • gSeq (k - l) i) ∧
      (∀ i : Fin m,
        ∑ l ∈ cutWindow W I k i, α i l = if (cutWindow W I k i).Nonempty then 1 else 0) ∧
      (∀ i l, 0 ≤ α i l) ∧
      (∀ i l, l ∉ cutWindow W I k i → α i l = 0) := by
  classical
  have ht_pos : 0 < t k := ht k
  have hx_succ_prox : xSeq (k + 1) = VariationalAnalysis.proximalOp
      (regCuttingPotential fᵢ X W I xSeq gSeq k) ⟨t k, ht_pos.le⟩ (xSeq k) := by
    rw [hseq.2.2 k, regCuttingArgmin_eq_proximalOp fᵢ X W t I xSeq gSeq ht_pos]
  have hsub_pot : (t k)⁻¹ • (xSeq k - xSeq (k + 1)) ∈
      TauCeti.subdifferential (innerₗ H) (regCuttingPotential fᵢ X W I xSeq gSeq k)
        (xSeq (k + 1)) :=
    (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
      (isProperPotential_regCuttingPotential fᵢ ⟨xSeq 0, hseq.1⟩ W I xSeq gSeq k)
      (convex_epigraph_regCuttingPotential fᵢ hX_conv W I xSeq gSeq k)
      (lowerSemicontinuous_regCuttingPotential fᵢ hX_cl W I xSeq gSeq k)
      (by exact ht_pos : (0 : ℝ≥0) < ⟨t k, ht_pos.le⟩)).1 hx_succ_prox
  let modelSum : H → ℝ := fun y ↦ ∑ i : Fin m, componentModel fᵢ W I xSeq gSeq k i y
  have hqual : ∃ x₀ : H, VariationalAnalysis.charIndicator X x₀ ≠ ⊤ ∧
      (modelSum x₀ : EReal) ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, (modelSum w : EReal) ≤ M :=
    ⟨xSeq 0, by simp [VariationalAnalysis.charIndicator_of_mem hseq.1], EReal.coe_ne_top _,
      modelSum (xSeq 0) + 1,
      ((continuous_totalObj (continuous_componentModel fᵢ W I xSeq gSeq k)).continuousAt.eventually
        (isOpen_Iio.mem_nhds (lt_add_one (modelSum (xSeq 0))))).mono fun _ hw ↦
        EReal.coe_le_coe_iff.2 hw.le⟩
  rw [show regCuttingPotential fᵢ X W I xSeq gSeq k =
      VariationalAnalysis.charIndicator X + (fun y ↦ (modelSum y : EReal)) from
      funext fun y ↦ by rw [regCuttingPotential_def, Pi.add_apply, add_comm],
    TauCeti.subdifferential_innerₗ_add_eq
      (VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hX_conv)
      (convex_epigraph_coe_of_convexOn (convexOn_totalObj convex_univ
        (convexOn_componentModel fᵢ W I xSeq gSeq k)))
      (VariationalAnalysis.charIndicator_ne_bot X) (fun _ ↦ EReal.coe_ne_bot _) hqual] at hsub_pot
  rcases Set.mem_add.1 hsub_pot with ⟨n, hn, gSum, hgSum, heq_sub⟩
  rw [show (fun y : H ↦ (modelSum y : EReal)) =
      fun y ↦ (∑ i : Fin m, componentModel fᵢ W I xSeq gSeq k i y : EReal) from
      funext fun y ↦ coe_sum_ereal Finset.univ _,
    subdifferential_finset_sum_coe Finset.univ (componentModel fᵢ W I xSeq gSeq k)
      (fun i _ ↦ convexOn_componentModel fᵢ W I xSeq gSeq k i)
      (fun i _ ↦ continuous_componentModel fᵢ W I xSeq gSeq k i) (xSeq (k + 1))] at hgSum
  rcases hgSum with ⟨v, hv, rfl⟩
  have hcomp_alpha : ∀ i : Fin m, ∃ αᵢ : ℕ → ℝ,
      (∑ l ∈ cutWindow W I k i, αᵢ l • gSeq (k - l) i = v i) ∧
      (∑ l ∈ cutWindow W I k i, αᵢ l = if (cutWindow W I k i).Nonempty then 1 else 0) ∧
      (∀ l, 0 ≤ αᵢ l) ∧ (∀ l, l ∉ cutWindow W I k i → αᵢ l = 0) := by
    intro i; have hvi := hv i (Finset.mem_univ i)
    by_cases hne : (cutWindow W I k i).Nonempty
    · rw [subdifferential_componentModel_eq_convexHull fᵢ W I xSeq gSeq k i hne] at hvi
      obtain ⟨w, hw_nn, hw_out, hw_sum, hw_eq⟩ := mem_convexHull_finset_image hvi
      have hact_sub := TauCeti.activeMaxAffineSet_subset hne
        (fun l ↦ fᵢ i (xSeq (k - l))) (fun l ↦ gSeq (k - l) i) (fun l ↦ xSeq (k - l))
        (xSeq (k + 1))
      refine ⟨w, ?_, ?_, hw_nn, fun l hl ↦ hw_out l fun ha ↦ hl (hact_sub ha)⟩
      · exact hw_eq ▸ (Finset.sum_subset hact_sub fun l _ hl ↦ by rw [hw_out l hl, zero_smul]).symm
      · rw [ite_eq_left hne, ← hw_sum]
        exact (Finset.sum_subset hact_sub fun l _ hl ↦ hw_out l hl).symm
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [subdifferential_componentModel_of_empty fᵢ W I xSeq gSeq k i hne,
        Set.mem_singleton_iff] at hvi
      exact ⟨fun _ ↦ 0, by simp [hne, hvi], by simp [hne], fun _ ↦ le_rfl, fun _ _ ↦ rfl⟩
  choose α hα_eq hα_sum hα_nn hα_out using hcomp_alpha
  refine ⟨α, ?_, hα_sum, hα_nn, hα_out⟩
  let u : H := xSeq k - t k • ∑ i : Fin m, ∑ l ∈ cutWindow W I k i, α i l • gSeq (k - l) i
  refine (Optimization.eq_metricProj_iff ⟨xSeq 0, hseq.1⟩ hX_cl hX_conv).2
    ⟨mem_of_isIncrementalCuttingPlaneSeq hX_cl hX_conv ht hseq (k + 1), fun y hy ↦ ?_⟩
  have hny := ((VariationalAnalysis.mem_subdifferential_charIndicator_iff (innerₗ H)).1 hn).2 y hy
  rw [innerₗ_apply_apply, real_inner_comm] at hny
  have hn_eq : n = (t k)⁻¹ • (u - xSeq (k + 1)) := by
    rw [eq_sub_iff_add_eq.2 heq_sub, Finset.sum_congr rfl fun i _ ↦ (hα_eq i).symm]
    conv_lhs => rhs; rw [show ∑ i : Fin m, ∑ l ∈ cutWindow W I k i, α i l • gSeq (k - l) i =
      (t k)⁻¹ • (t k • ∑ i : Fin m, ∑ l ∈ cutWindow W I k i, α i l • gSeq (k - l) i) by
      rw [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]]
    dsimp only [u]; module
  rw [hn_eq, real_inner_smul_left] at hny
  have hmul := mul_le_mul_of_nonneg_left hny ht_pos.le
  rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul

/-! ### Iterate step bounds -/

/-- Window maximum `max_{s ≤ j < k} t j` for a nonempty half-open range `s < k`. -/
def windowMax (t : ℕ → ℝ) (s k : ℕ) (hsk : s < k) : ℝ :=
  (Finset.Ico s k).sup' (Finset.nonempty_Ico.2 hsk) t
/-- Definitional unfolding of `windowMax`. -/
theorem windowMax_def (t : ℕ → ℝ) (s k : ℕ) (hsk : s < k) :
    windowMax t s k hsk = (Finset.Ico s k).sup' (Finset.nonempty_Ico.2 hsk) t := rfl
/-- Every step size `t j` with `s ≤ j < k` is bounded above by `windowMax t s k hsk`. -/
theorem le_windowMax (t : ℕ → ℝ) {s k j : ℕ} (hsk : s < k) (hjs : s ≤ j) (hjk : j < k) :
    t j ≤ windowMax t s k hsk := Finset.le_sup' t (Finset.mem_Ico.2 ⟨hjs, hjk⟩)
/-- Upper-bound characterization of `windowMax t s k hsk`. -/
@[simp, grind =] theorem windowMax_le_iff (t : ℕ → ℝ) {s k : ℕ} (hsk : s < k) {b : ℝ} :
    windowMax t s k hsk ≤ b ↔ ∀ j, s ≤ j → j < k → t j ≤ b := by
  rw [windowMax_def, Finset.sup'_le_iff]; simp [Finset.mem_Ico]

section HilbertStepBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}

private lemma norm_weighted_subgradients_le {fᵢ : Fin m → H → ℝ} {X : Set H}
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) {C : ℝ} (hC : 0 ≤ C)
    (hC_bound : ∀ i : Fin m, ∀ x ∈ X,
      ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x, ‖g‖ ≤ C)
    {W : ℕ} {t : ℕ → ℝ} (ht : ∀ j, 0 < t j) {I : ℕ → Finset (Fin m)}
    {xSeq : ℕ → H} {gSeq : ℕ → Fin m → H}
    (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq) {k : ℕ} {α : Fin m → ℕ → ℝ}
    (hα_sum : ∀ i : Fin m,
      ∑ l ∈ cutWindow W I k i, α i l = if (cutWindow W I k i).Nonempty then 1 else 0)
    (hα_nn : ∀ i l, 0 ≤ α i l) :
    ‖∑ i : Fin m, ∑ l ∈ cutWindow W I k i, α i l • gSeq (k - l) i‖ ≤ (m : ℝ) * C := by
  calc ‖∑ i : Fin m, ∑ l ∈ cutWindow W I k i, α i l • gSeq (k - l) i‖
      ≤ ∑ i : Fin m, ‖∑ l ∈ cutWindow W I k i, α i l • gSeq (k - l) i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin m, ∑ l ∈ cutWindow W I k i, α i l * ‖gSeq (k - l) i‖ :=
        Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans_eq <|
          Finset.sum_congr rfl fun l _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hα_nn i l)]
    _ ≤ ∑ i : Fin m, (∑ l ∈ cutWindow W I k i, α i l) * C :=
        Finset.sum_le_sum fun i _ ↦ (Finset.sum_le_sum fun l hl ↦
          mul_le_mul_of_nonneg_left (hC_bound i (xSeq (k - l))
            (mem_of_isIncrementalCuttingPlaneSeq hX_cl hX_conv ht hseq (k - l))
            _ (hseq.2.1 (k - l) i (mem_cutWindow_iff.1 hl).2.2)) (hα_nn i l)).trans_eq
          (Finset.sum_mul _ _ C).symm
    _ ≤ ∑ _i : Fin m, C := Finset.sum_le_sum fun i _ ↦ by
        rw [hα_sum i]; split_ifs <;> [rw [one_mul]; (rw [zero_mul]; exact hC)]
    _ = (m : ℝ) * C := by simp [nsmul_eq_mul]

/-- One-step iterate displacement bound `‖xSeq (k + 1) - xSeq k‖ ≤ t k * m * C`. -/
theorem norm_succ_sub_le {fᵢ : Fin m → H → ℝ} {X : Set H}
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) {C : ℝ} (hC : 0 ≤ C)
    (hC_bound : ∀ i : Fin m, ∀ x ∈ X,
      ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x, ‖g‖ ≤ C)
    {W : ℕ} {t : ℕ → ℝ} (ht : ∀ j, 0 < t j) {I : ℕ → Finset (Fin m)}
    {xSeq : ℕ → H} {gSeq : ℕ → Fin m → H}
    (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq) (k : ℕ) :
    ‖xSeq (k + 1) - xSeq k‖ ≤ t k * (m : ℝ) * C := by
  obtain ⟨α, hproj, hα_sum, hα_nn, -⟩ := exists_alpha_eq_metricProj_sub hX_cl hX_conv ht hseq k
  let gComb : H := ∑ i : Fin m, ∑ l ∈ cutWindow W I k i, α i l • gSeq (k - l) i
  have hnonexp : ‖xSeq (k + 1) - xSeq k‖ ≤ t k * ‖gComb‖ := by
    have hxk := mem_of_isIncrementalCuttingPlaneSeq hX_cl hX_conv ht hseq k
    rw [hproj]
    simpa only [Optimization.metricProj_eq_self hxk, dist_eq_norm, NNReal.coe_one, one_mul,
      sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (ht k).le] using
      (Optimization.lipschitzWith_one_metricProj X).dist_le_mul (xSeq k - t k • gComb) (xSeq k)
  calc ‖xSeq (k + 1) - xSeq k‖ ≤ t k * ‖gComb‖ := hnonexp
    _ ≤ t k * ((m : ℝ) * C) := mul_le_mul_of_nonneg_left
        (norm_weighted_subgradients_le hX_cl hX_conv hC hC_bound ht hseq hα_sum hα_nn) (ht k).le
    _ = t k * (m : ℝ) * C := (mul_assoc _ _ _).symm

/-- Multi-step iterate displacement bound
`‖xSeq k - xSeq s‖ ≤ windowMax t s k hsk * (k - s) * m * C` for any `s < k`. -/
theorem norm_sub_le_windowMax {fᵢ : Fin m → H → ℝ} {X : Set H}
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) {C : ℝ} (hC : 0 ≤ C)
    (hC_bound : ∀ i : Fin m, ∀ x ∈ X,
      ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x, ‖g‖ ≤ C)
    {W : ℕ} {t : ℕ → ℝ} (ht : ∀ j, 0 < t j) {I : ℕ → Finset (Fin m)}
    {xSeq : ℕ → H} {gSeq : ℕ → Fin m → H}
    (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq) {s k : ℕ} (hsk : s < k) :
    ‖xSeq k - xSeq s‖ ≤ windowMax t s k hsk * ((k - s : ℕ) * (m : ℝ) * C) := by
  have hmC : 0 ≤ (m : ℝ) * C := mul_nonneg (Nat.cast_nonneg m) hC
  calc ‖xSeq k - xSeq s‖
      ≤ ∑ l ∈ Finset.range (k - s), ‖xSeq (s + l + 1) - xSeq (s + l)‖ := by
        have hsum := Finset.sum_range_sub (fun l ↦ xSeq (s + l)) (k - s)
        rw [add_zero, Nat.add_sub_cancel' hsk.le] at hsum
        rw [← hsum]; simpa only [add_assoc] using norm_sum_le (Finset.range (k - s))
          (fun l ↦ xSeq (s + (l + 1)) - xSeq (s + l))
    _ ≤ ∑ _l ∈ Finset.range (k - s), windowMax t s k hsk * ((m : ℝ) * C) := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hstep : ‖xSeq (s + l + 1) - xSeq (s + l)‖ ≤ t (s + l) * ((m : ℝ) * C) := by
          simpa only [mul_assoc] using norm_succ_sub_le hX_cl hX_conv hC hC_bound ht hseq (s + l)
        exact hstep.trans (mul_le_mul_of_nonneg_right
          (le_windowMax t hsk (Nat.le_add_right s l) (by have := Finset.mem_range.1 hl; omega)) hmC)
    _ = windowMax t s k hsk * ((k - s : ℕ) * (m : ℝ) * C) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
end HilbertStepBounds

/-! ### Delayed step-size envelope and fundamental inequality -/

/-- Step-size sequence extended to `ℤ` by `t 0` on negative indices. -/
def extStep (t : ℕ → ℝ) (j : ℤ) : ℝ := if 0 ≤ j then t j.toNat else t 0
/-- Definitional unfolding of `extStep`. -/
theorem extStep_def (t : ℕ → ℝ) (j : ℤ) : extStep t j = if 0 ≤ j then t j.toNat else t 0 := rfl
/-- On nonnegative integer indices `n : ℕ`, `extStep t (n : ℤ)` evaluates to `t n`. -/
@[simp, grind =] theorem extStep_natCast (t : ℕ → ℝ) (n : ℕ) : extStep t (n : ℤ) = t n := by
  rw [extStep_def, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]
/-- On negative integer indices `j < 0`, `extStep t j` evaluates to `t 0`. -/
@[simp, grind =] theorem extStep_of_neg (t : ℕ → ℝ) {j : ℤ} (hj : j < 0) : extStep t j = t 0 := by
  rw [extStep_def, ite_eq_right (not_le.2 hj)]
/-- On nonnegative integer indices `0 ≤ j`, `extStep t j` evaluates to `t j.toNat`. -/
theorem extStep_of_nonneg (t : ℕ → ℝ) {j : ℤ} (hj : 0 ≤ j) : extStep t j = t j.toNat := by
  rw [extStep_def, ite_eq_left hj]
/-- Nonnegativity of `extStep` whenever `t` is nonnegative. -/
theorem extStep_nonneg {t : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n) (j : ℤ) : 0 ≤ extStep t j := by
  by_cases hj : 0 ≤ j <;> simp [extStep_def, hj, ht]

/-- Maximum of `extStep t` over the delayed window `[k - W, k - 1]` for `1 ≤ W`. -/
def delayedWindowMax (t : ℕ → ℝ) (W k : ℕ) (hW : 1 ≤ W) : ℝ :=
  (Finset.Icc ((k : ℤ) - W) ((k : ℤ) - 1)).sup'
    ⟨(k : ℤ) - 1, Finset.mem_Icc.2 ⟨by omega, le_rfl⟩⟩ (extStep t)
/-- Definitional unfolding of `delayedWindowMax`. -/
theorem delayedWindowMax_def (t : ℕ → ℝ) (W k : ℕ) (hW : 1 ≤ W) :
    delayedWindowMax t W k hW = (Finset.Icc ((k : ℤ) - W) ((k : ℤ) - 1)).sup'
      ⟨(k : ℤ) - 1, Finset.mem_Icc.2 ⟨by omega, le_rfl⟩⟩ (extStep t) := rfl
/-- Every extended step size in `[k - W, k - 1]` is bounded above by `delayedWindowMax t W k hW`. -/
theorem le_delayedWindowMax (t : ℕ → ℝ) {W k : ℕ} (hW : 1 ≤ W) {j : ℤ}
    (hj1 : (k : ℤ) - W ≤ j) (hj2 : j ≤ (k : ℤ) - 1) :
    extStep t j ≤ delayedWindowMax t W k hW :=
  Finset.le_sup' (extStep t) (Finset.mem_Icc.2 ⟨hj1, hj2⟩)
/-- Upper-bound characterization of `delayedWindowMax t W k hW`. -/
@[simp, grind =] theorem delayedWindowMax_le_iff (t : ℕ → ℝ) {W k : ℕ} (hW : 1 ≤ W) {b : ℝ} :
    delayedWindowMax t W k hW ≤ b ↔
      ∀ j : ℤ, (k : ℤ) - W ≤ j → j ≤ (k : ℤ) - 1 → extStep t j ≤ b := by
  rw [delayedWindowMax_def]; refine (Finset.sup'_le_iff _ _).trans ?_; simp [Finset.mem_Icc]
/-- Nonnegativity of `delayedWindowMax` when `t` is nonnegative. -/
theorem delayedWindowMax_nonneg {t : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n) (W k : ℕ) (hW : 1 ≤ W) :
    0 ≤ delayedWindowMax t W k hW :=
  (extStep_nonneg ht ((k : ℤ) - 1)).trans (le_delayedWindowMax t hW (by omega) le_rfl)
/-- Every sub-window maximum `windowMax t (k - l) k _` for `0 < l ≤ W` and `l ≤ k` is bounded
above by `delayedWindowMax t W k hW`. -/
theorem windowMax_le_delayedWindowMax (t : ℕ → ℝ) {W k l : ℕ} (hW : 1 ≤ W)
    (hl0 : 0 < l) (hlW : l ≤ W) (hlk : l ≤ k) :
    windowMax t (k - l) k (by omega) ≤ delayedWindowMax t W k hW := by
  rw [windowMax_le_iff]; intro j hjs hjk; rw [← extStep_natCast t j]
  exact le_delayedWindowMax t hW (by omega) (by omega)
/-- For a constant step-size sequence `∀ j, t j = c`, `delayedWindowMax t W k hW = c`. -/
theorem delayedWindowMax_const {t : ℕ → ℝ} {c : ℝ} (ht : ∀ j, t j = c) (W k : ℕ) (hW : 1 ≤ W) :
    delayedWindowMax t W k hW = c := by
  refine le_antisymm ((delayedWindowMax_le_iff t hW).2 fun j _ _ ↦ ?_) ?_
  · by_cases hj : 0 ≤ j <;> simp [extStep_def, hj, ht]
  · have hle := le_delayedWindowMax t hW (j := (k : ℤ) - 1) (by omega) le_rfl
    by_cases hk : 1 ≤ k
    · rwa [extStep_of_nonneg t (by omega), ht] at hle
    · rwa [extStep_of_neg t (by omega), ht] at hle
/-- For an antitone step-size sequence, `delayedWindowMax t W k hW = t (k - W)`. -/
theorem delayedWindowMax_antitone {t : ℕ → ℝ} (ht : Antitone t) (W k : ℕ) (hW : 1 ≤ W) :
    delayedWindowMax t W k hW = t (k - W) := by
  refine le_antisymm ((delayedWindowMax_le_iff t hW).2 fun j hj1 _ ↦ ?_) ?_
  · by_cases hj : 0 ≤ j
    · rw [extStep_of_nonneg t hj]; exact ht (by omega)
    · rw [extStep_of_neg t (not_le.1 hj), Nat.sub_eq_zero_of_le (by omega : k ≤ W)]
  · have hle := le_delayedWindowMax t hW (j := (k : ℤ) - W) le_rfl (by omega)
    by_cases hWk : W ≤ k
    · rwa [extStep_of_nonneg t (by omega), show ((k : ℤ) - W).toNat = k - W by omega] at hle
    · rw [extStep_of_neg t (by omega)] at hle; rwa [Nat.sub_eq_zero_of_le (not_le.1 hWk).le]

section HilbertFundamentalInequality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}

private lemma neg_inner_subgradient_le {fᵢ : Fin m → H → ℝ} {X : Set H}
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) {C : ℝ} (hC : 0 ≤ C)
    (hC_bound : ∀ i : Fin m, ∀ x ∈ X,
      ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x, ‖g‖ ≤ C)
    (hsub_ne : ∀ i : Fin m, ∀ x ∈ X,
      (TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x).Nonempty)
    {W : ℕ} (hW : 1 ≤ W) {t : ℕ → ℝ} (ht : ∀ j, 0 < t j) {I : ℕ → Finset (Fin m)}
    {xSeq : ℕ → H} {gSeq : ℕ → Fin m → H}
    (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq)
    {y : H} {k : ℕ} {i : Fin m} {l : ℕ} (hl : l ∈ cutWindow W I k i) :
    -⟪gSeq (k - l) i, xSeq k - y⟫ ≤
      -(fᵢ i (xSeq k) - fᵢ i y) + 2 * delayedWindowMax t W k hW * (m : ℝ) * C ^ 2 * W := by
  have hlk := le_of_mem_cutWindow hl; have hlW := lt_of_mem_cutWindow hl
  have hxk := mem_of_isIncrementalCuttingPlaneSeq hX_cl hX_conv ht hseq k
  have hxkl := mem_of_isIncrementalCuttingPlaneSeq hX_cl hX_conv ht hseq (k - l)
  have hgkl := hseq.2.1 (k - l) i (mem_cutWindow_iff.1 hl).2.2
  have hsub1 : fᵢ i (xSeq (k - l)) + ⟪gSeq (k - l) i, y - xSeq (k - l)⟫ ≤ fᵢ i y := by
    simpa only [innerₗ_apply_apply, real_inner_comm] using
      (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (fᵢ i)).1 hgkl y
  have hinner_split : -⟪gSeq (k - l) i, xSeq k - y⟫ =
      ⟪gSeq (k - l) i, y - xSeq (k - l)⟫ - ⟪gSeq (k - l) i, xSeq k - xSeq (k - l)⟫ := by
    rw [show xSeq k - y = (xSeq k - xSeq (k - l)) - (y - xSeq (k - l)) by abel, inner_sub_right]
    ring
  have hcs : -⟪gSeq (k - l) i, xSeq k - xSeq (k - l)⟫ ≤ C * ‖xSeq k - xSeq (k - l)‖ :=
    ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_right (hC_bound i _ hxkl _ hgkl) (norm_nonneg _))
  have hlip : fᵢ i (xSeq k) - fᵢ i (xSeq (k - l)) ≤ C * ‖xSeq k - xSeq (k - l)‖ :=
    (abs_le.1 (lipschitzOn_of_subdifferential_norm_le (fun x hx ↦
      let ⟨g, hg⟩ := hsub_ne i x hx; ⟨g, hg, hC_bound i x hx g hg⟩)
      (xSeq k) hxk (xSeq (k - l)) hxkl)).2
  have hdel_nn := delayedWindowMax_nonneg (fun n ↦ (ht n).le) W k hW
  have hdist : ‖xSeq k - xSeq (k - l)‖ ≤ delayedWindowMax t W k hW * (m : ℝ) * C * W := by
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · simp only [Nat.sub_zero, sub_self, norm_zero]; positivity
    · have hsk : k - l < k := by omega
      have hmul_le : ((k - (k - l) : ℕ) : ℝ) * (m : ℝ) * C ≤ (W : ℝ) * (m : ℝ) * C :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by omega : k - (k - l) ≤ W)) (Nat.cast_nonneg m)) hC
      have h1 : windowMax t (k - l) k hsk * ((k - (k - l) : ℕ) * (m : ℝ) * C) ≤
          delayedWindowMax t W k hW * ((W : ℝ) * (m : ℝ) * C) :=
        mul_le_mul (windowMax_le_delayedWindowMax t hW hl0 hlW.le hlk)
          (by simpa only [mul_assoc] using hmul_le) (by positivity) hdel_nn
      exact (norm_sub_le_windowMax hX_cl hX_conv hC hC_bound ht hseq hsk).trans
        (h1.trans_eq (by ring))
  calc -⟪gSeq (k - l) i, xSeq k - y⟫
      ≤ -(fᵢ i (xSeq k) - fᵢ i y) + 2 * C * ‖xSeq k - xSeq (k - l)‖ := by
        rw [hinner_split]; linarith
    _ ≤ -(fᵢ i (xSeq k) - fᵢ i y) + 2 * C * (delayedWindowMax t W k hW * (m : ℝ) * C * W) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hdist (by positivity)) _
    _ = -(fᵢ i (xSeq k) - fᵢ i y) + 2 * delayedWindowMax t W k hW * (m : ℝ) * C ^ 2 * W := by ring

/-- Fundamental quadratic distance inequality for the incremental regularized cutting-plane
iteration when all component cut windows `cutWindow W I k i` are nonempty. -/
theorem norm_succ_sub_sq_le {fᵢ : Fin m → H → ℝ} {X : Set H}
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) {C : ℝ} (hC : 0 < C)
    (hC_bound : ∀ i : Fin m, ∀ x ∈ X,
      ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x, ‖g‖ ≤ C)
    (hsub_ne : ∀ i : Fin m, ∀ x ∈ X,
      (TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x).Nonempty)
    {W : ℕ} (hW : 1 ≤ W) {t : ℕ → ℝ} (ht : ∀ j, 0 < t j) {I : ℕ → Finset (Fin m)}
    {xSeq : ℕ → H} {gSeq : ℕ → Fin m → H}
    (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq)
    {y : H} (hy : y ∈ X) {k : ℕ} (hne : ∀ i : Fin m, (cutWindow W I k i).Nonempty) :
    ‖xSeq (k + 1) - y‖ ^ 2 ≤
      ‖xSeq k - y‖ ^ 2 - 2 * t k * (totalObj fᵢ (xSeq k) - totalObj fᵢ y) +
        4 * t k * delayedWindowMax t W k hW * (m : ℝ) ^ 2 * C ^ 2 * W +
        (t k) ^ 2 * (m : ℝ) ^ 2 * C ^ 2 := by
  obtain ⟨α, hproj, hα_sum, hα_nn, -⟩ := exists_alpha_eq_metricProj_sub hX_cl hX_conv ht hseq k
  let gComb : H := ∑ i : Fin m, ∑ l ∈ cutWindow W I k i, α i l • gSeq (k - l) i
  have hnonexp : ‖xSeq (k + 1) - y‖ ≤ ‖(xSeq k - t k • gComb) - y‖ := by
    rw [hproj]; simpa only [Optimization.metricProj_eq_self hy, dist_eq_norm, NNReal.coe_one,
      one_mul] using
      (Optimization.lipschitzWith_one_metricProj X).dist_le_mul (xSeq k - t k • gComb) y
  have hsq_le : ‖xSeq (k + 1) - y‖ ^ 2 ≤
      ‖xSeq k - y‖ ^ 2 - 2 * t k * ⟪gComb, xSeq k - y⟫ + (t k) ^ 2 * ‖gComb‖ ^ 2 := by
    have hexp : ‖(xSeq k - t k • gComb) - y‖ ^ 2 =
        ‖xSeq k - y‖ ^ 2 - 2 * t k * ⟪gComb, xSeq k - y⟫ + (t k) ^ 2 * ‖gComb‖ ^ 2 := by
      rw [show (xSeq k - t k • gComb) - y = (xSeq k - y) - t k • gComb by abel,
        norm_sub_sq_real (xSeq k - y) (t k • gComb), real_inner_smul_right,
        real_inner_comm (xSeq k - y) gComb, norm_smul, Real.norm_of_nonneg (ht k).le, mul_pow]
      ring
    exact hexp ▸ pow_le_pow_left₀ (norm_nonneg _) hnonexp 2
  have hinner_sum : -⟪gComb, xSeq k - y⟫ =
      ∑ i : Fin m, ∑ l ∈ cutWindow W I k i, α i l * (-⟪gSeq (k - l) i, xSeq k - y⟫) := by
    dsimp only [gComb]; simp only [sum_inner, real_inner_smul_left, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  let err : ℝ := 2 * delayedWindowMax t W k hW * (m : ℝ) * C ^ 2 * W
  have hsum_le :
      -⟪gComb, xSeq k - y⟫ ≤ -(totalObj fᵢ (xSeq k) - totalObj fᵢ y) + (m : ℝ) * err := by
    rw [hinner_sum]
    calc ∑ i : Fin m, ∑ l ∈ cutWindow W I k i, α i l * (-⟪gSeq (k - l) i, xSeq k - y⟫)
        ≤ ∑ i : Fin m, ∑ l ∈ cutWindow W I k i, α i l * (-(fᵢ i (xSeq k) - fᵢ i y) + err) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left
            (neg_inner_subgradient_le hX_cl hX_conv hC.le hC_bound hsub_ne hW ht hseq hl)
            (hα_nn i l)
      _ = ∑ i : Fin m, (-(fᵢ i (xSeq k) - fᵢ i y) + err) := Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_mul, hα_sum i, ite_eq_left (hne i), one_mul]
      _ = -(totalObj fᵢ (xSeq k) - totalObj fᵢ y) + (m : ℝ) * err := by
          simp only [totalObj_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
            Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have hfirst : -2 * t k * ⟪gComb, xSeq k - y⟫ ≤
      -2 * t k * (totalObj fᵢ (xSeq k) - totalObj fᵢ y) +
        4 * t k * delayedWindowMax t W k hW * (m : ℝ) ^ 2 * C ^ 2 * W :=
    ((mul_le_mul_of_nonneg_left hsum_le (mul_nonneg zero_le_two (ht k).le)).trans_eq
      (by dsimp only [err]; ring)).trans_eq' (by ring)
  have hsq_g : ‖gComb‖ ^ 2 ≤ (m : ℝ) ^ 2 * C ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg gComb)
      (norm_weighted_subgradients_le hX_cl hX_conv hC.le hC_bound ht hseq hα_sum hα_nn) 2
  have hsecond : (t k) ^ 2 * ‖gComb‖ ^ 2 ≤ (t k) ^ 2 * (m : ℝ) ^ 2 * C ^ 2 :=
    (mul_le_mul_of_nonneg_left hsq_g (sq_nonneg _)).trans_eq (by ring)
  linarith

/-- Fundamental quadratic distance inequality for all `k ≥ W - 1` under the bounded-delay
evaluation schedule assumption `EvaluatesAllWithin W I`. -/
theorem norm_succ_sub_sq_le_of_evaluatesAllWithin {fᵢ : Fin m → H → ℝ} {X : Set H}
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) {C : ℝ} (hC : 0 < C)
    (hC_bound : ∀ i : Fin m, ∀ x ∈ X,
      ∀ g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x, ‖g‖ ≤ C)
    (hsub_ne : ∀ i : Fin m, ∀ x ∈ X,
      (TauCeti.subdifferential (innerₗ H) (fun z ↦ (fᵢ i z : EReal)) x).Nonempty)
    {W : ℕ} (hW : 1 ≤ W) {t : ℕ → ℝ} (ht : ∀ j, 0 < t j) {I : ℕ → Finset (Fin m)}
    (hI : EvaluatesAllWithin W I) {xSeq : ℕ → H} {gSeq : ℕ → Fin m → H}
    (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq)
    {y : H} (hy : y ∈ X) {k : ℕ} (hk : W - 1 ≤ k) :
    ‖xSeq (k + 1) - y‖ ^ 2 ≤
      ‖xSeq k - y‖ ^ 2 - 2 * t k * (totalObj fᵢ (xSeq k) - totalObj fᵢ y) +
        4 * t k * delayedWindowMax t W k hW * (m : ℝ) ^ 2 * C ^ 2 * W +
        (t k) ^ 2 * (m : ℝ) ^ 2 * C ^ 2 :=
  norm_succ_sub_sq_le hX_cl hX_conv hC hC_bound hsub_ne hW ht hseq hy
    (cutWindow_nonempty_of_evaluatesAllWithin hW hI hk)

end HilbertFundamentalInequality
section EuclideanFundamentalInequality
variable {n m : ℕ}

/-- Euclidean specialization of `norm_succ_sub_sq_le`, deriving subdifferentiability from global
convexity `ConvexOn ℝ Set.univ (fᵢ i)`. -/
theorem norm_succ_sub_sq_le_euclidean {fᵢ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i : Fin m, ConvexOn ℝ Set.univ (fᵢ i)) {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) {C : ℝ} (hC : 0 < C)
    (hC_bound : ∀ i : Fin m, ∀ x ∈ X,
      ∀ g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (fᵢ i z : EReal)) x, ‖g‖ ≤ C)
    {W : ℕ} (hW : 1 ≤ W) {t : ℕ → ℝ} (ht : ∀ j, 0 < t j) {I : ℕ → Finset (Fin m)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {gSeq : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ X) {k : ℕ}
    (hne : ∀ i : Fin m, (cutWindow W I k i).Nonempty) :
    ‖xSeq (k + 1) - y‖ ^ 2 ≤
      ‖xSeq k - y‖ ^ 2 - 2 * t k * (totalObj fᵢ (xSeq k) - totalObj fᵢ y) +
        4 * t k * delayedWindowMax t W k hW * (m : ℝ) ^ 2 * C ^ 2 * W +
        (t k) ^ 2 * (m : ℝ) ^ 2 * C ^ 2 :=
  norm_succ_sub_sq_le hX_cl hX_conv hC hC_bound
    (fun i x _ ↦ (nonempty_subdifferential_euclidean_of_convexOn (hf i)).2 x)
    hW ht hseq hy hne

/-- Euclidean specialization of `norm_succ_sub_sq_le_of_evaluatesAllWithin` under global convexity
and bounded-delay evaluation `EvaluatesAllWithin W I`. -/
theorem norm_succ_sub_sq_le_euclidean_of_evaluatesAllWithin
    {fᵢ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i : Fin m, ConvexOn ℝ Set.univ (fᵢ i))
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    {C : ℝ} (hC : 0 < C)
    (hC_bound : ∀ i : Fin m, ∀ x ∈ X,
      ∀ g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (fᵢ i z : EReal)) x, ‖g‖ ≤ C)
    {W : ℕ} (hW : 1 ≤ W) {t : ℕ → ℝ} (ht : ∀ j, 0 < t j) {I : ℕ → Finset (Fin m)}
    (hI : EvaluatesAllWithin W I) {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {gSeq : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hseq : IsIncrementalCuttingPlaneSeq fᵢ X W t I xSeq gSeq)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ X) {k : ℕ} (hk : W - 1 ≤ k) :
    ‖xSeq (k + 1) - y‖ ^ 2 ≤
      ‖xSeq k - y‖ ^ 2 - 2 * t k * (totalObj fᵢ (xSeq k) - totalObj fᵢ y) +
        4 * t k * delayedWindowMax t W k hW * (m : ℝ) ^ 2 * C ^ 2 * W +
        (t k) ^ 2 * (m : ℝ) ^ 2 * C ^ 2 :=
  norm_succ_sub_sq_le_euclidean hf hX_cl hX_conv hC hC_bound hW ht hseq hy
    (cutWindow_nonempty_of_evaluatesAllWithin hW hI hk)
end EuclideanFundamentalInequality
end Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane
end
