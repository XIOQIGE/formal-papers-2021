module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yekini Shehu, Olaniyi S. Iyiola, Xiao-Huan
   Li, Qiao-Li Dong, "Convergence Analysis of Projection Method for Variational Inequalities",
   arXiv:2101.09081 (v1), https://arxiv.org/abs/2101.09081, DOI:
   https://doi.org/10.1007/s40314-019-0955-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09081.Boundedness

import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Convergence Analysis of the Inertial Projection-Type Method

This module formalizes the weak and finite-dimensional strong convergence theorems from Section 4
(`YN_Weak-PseudoVI_012018__1_.tex:415-742`) and Section 8 (Appendix,
`YN_Weak-PseudoVI_012018__1_.tex:1366-1435`) of Yekini Shehu, Olaniyi S. Iyiola, Xiao-Huan Li, and
Qiao-Li Dong, *Convergence Analysis of Projection Method for Variational Inequalities*
(`arXiv:2101.09081v1`). The Step 1 ambient-start Armijo counterexample and Lemmas 4.1–4.2 live in
`Papers.arxiv_2101_09081.Boundedness`; this file establishes membership of weak cluster points in
$\mathrm{SOL}$, weak convergence of the full sequence in arbitrary real Hilbert spaces (for monotone
and pseudo-monotone operators), and strong norm convergence in finite-dimensional spaces.

## Main declarations

- **Weak cluster points and global convergence**:
  `Papers.arxiv_2101_09081.mem_viSolSet_of_tendsto_subseq_toWeakSpace`,
  `Papers.arxiv_2101_09081.mem_viSolSet_of_tendsto_subseq_toWeakSpace_rawAlgSeq`,
  `Papers.arxiv_2101_09081.existsUnique_tendsto_toWeakSpace_algSeq`,
  `Papers.arxiv_2101_09081.tendsto_toWeakSpace_algSeq`,
  `Papers.arxiv_2101_09081.tendsto_toWeakSpace_rawAlgSeq`,
  `Papers.arxiv_2101_09081.isUniformContinuousOnBounded_of_continuousOn_of_properSpace`,
  `Papers.arxiv_2101_09081.tendsto_algSeq_of_finiteDimensional`,
  `Papers.arxiv_2101_09081.mem_viSolSet_of_tendsto_subseq_toWeakSpace_of_pseudoMonotone_on`,
  `Papers.arxiv_2101_09081.mem_viSolSet_of_tendsto_subseq_toWeakSpace_of_pseudoMonotone`,
  `Papers.arxiv_2101_09081.tendsto_toWeakSpace_algSeq_of_pseudoMonotone_on`,
  `Papers.arxiv_2101_09081.tendsto_toWeakSpace_algSeq_of_pseudoMonotone`,
  `Papers.arxiv_2101_09081.tendsto_toWeakSpace_rawAlgSeq_of_pseudoMonotone`.

## Source correspondence

Anchored to `YN_Weak-PseudoVI_012018__1_.tex` (`arXiv:2101.09081v1`, Sections 4 and 8):

- Section 4 (`YN_Weak-PseudoVI_012018__1_.tex:415-742`):
  - Lemma 4.3 (`YN_Weak-PseudoVI_012018__1_.tex:669-705`):
    `Papers.arxiv_2101_09081.mem_viSolSet_of_tendsto_subseq_toWeakSpace`,
    `Papers.arxiv_2101_09081.mem_viSolSet_of_tendsto_subseq_toWeakSpace_rawAlgSeq`.
  - Theorem 4.4 (`YN_Weak-PseudoVI_012018__1_.tex:710-722`):
    `Papers.arxiv_2101_09081.existsUnique_tendsto_toWeakSpace_algSeq`,
    `Papers.arxiv_2101_09081.tendsto_toWeakSpace_algSeq`,
    `Papers.arxiv_2101_09081.tendsto_toWeakSpace_rawAlgSeq`.
  - Remark 4.5(b) (`YN_Weak-PseudoVI_012018__1_.tex:733-736`):
    `Papers.arxiv_2101_09081.isUniformContinuousOnBounded_of_continuousOn_of_properSpace`,
    `Papers.arxiv_2101_09081.tendsto_algSeq_of_finiteDimensional`.
  - Remark 4.5(c) (`YN_Weak-PseudoVI_012018__1_.tex:738-740`):
    `Papers.arxiv_2101_09081.tendsto_toWeakSpace_algSeq_of_pseudoMonotone_on`,
    `Papers.arxiv_2101_09081.tendsto_toWeakSpace_algSeq_of_pseudoMonotone`,
    `Papers.arxiv_2101_09081.tendsto_toWeakSpace_rawAlgSeq_of_pseudoMonotone`.
- Section 8 (Appendix, `YN_Weak-PseudoVI_012018__1_.tex:1366-1435`):
  - Lemma 8.1 (`YN_Weak-PseudoVI_012018__1_.tex:1370-1435`):
    `Papers.arxiv_2101_09081.mem_viSolSet_of_tendsto_subseq_toWeakSpace_of_pseudoMonotone_on`,
    `Papers.arxiv_2101_09081.mem_viSolSet_of_tendsto_subseq_toWeakSpace_of_pseudoMonotone`.

## Formalization notes

- **Statement discrepancy in Algorithm 1 Step 1 and Step 4 (`arXiv:2101.09081v1`,
  `YN_Weak-PseudoVI_012018__1_.tex:333, 344-351`)**:
  Initializing $x_0 = x_1 \in C$ and projecting onto $C \cap C_n$
  (`Papers.arxiv_2101_09081.algSeq`) keeps every iterate in $C$, coincides identically with
  `Papers.arxiv_2101_09081.rawAlgSeq` when $C = H$, and establishes every convergence result in
  Sections 4 and 8 (including a subset-only generalization of Lemma 8.1 via orthogonal projection
  onto $C.\mathrm{direction}$ in
  `Papers.arxiv_2101_09081.mem_viSolSet_of_tendsto_subseq_toWeakSpace_of_pseudoMonotone_on`;
  see `Papers.arxiv_2101_09081.Boundedness` for the Step 1 counterexample and Lemmas 4.1–4.2).
-/

public section

namespace Papers.arxiv_2101_09081

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Section 4: Monotone Weak Convergence and Finite-Dimensional Strong Convergence -/

section WeakConvergenceAndFiniteDim

private lemma subseq_proj_lower_tendsto_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    (hF_uc : IsUniformContinuousOnBounded (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hσ₂ : σ < 2) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {x₀ u : H} (hx₀ : x₀ ∈ C) (huC : u ∈ (C : Set H)) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    (∀ k,
      ⟪algW (C : Set H) F αSeq σ γ x₀ (φ k) - algZ (C : Set H) F αSeq σ γ x₀ (φ k),
        u - algZ (C : Set H) F αSeq σ γ x₀ (φ k)⟫_ℝ +
      ⟪F (algW (C : Set H) F αSeq σ γ x₀ (φ k)),
        algZ (C : Set H) F αSeq σ γ x₀ (φ k) - algW (C : Set H) F αSeq σ γ x₀ (φ k)⟫_ℝ ≤
      ⟪F (algW (C : Set H) F αSeq σ γ x₀ (φ k)),
        u - algW (C : Set H) F αSeq σ γ x₀ (φ k)⟫_ℝ) ∧
    Tendsto
      (fun k ↦
        ⟪algW (C : Set H) F αSeq σ γ x₀ (φ k) - algZ (C : Set H) F αSeq σ γ x₀ (φ k),
          u - algZ (C : Set H) F αSeq σ γ x₀ (φ k)⟫_ℝ +
        ⟪F (algW (C : Set H) F αSeq σ γ x₀ (φ k)),
          algZ (C : Set H) F αSeq σ γ x₀ (φ k) - algW (C : Set H) F αSeq σ γ x₀ (φ k)⟫_ℝ)
      atTop (𝓝 0) := by
  set w := algW (C : Set H) F αSeq σ γ x₀
  set z := algZ (C : Set H) F αSeq σ γ x₀
  have hlow : ∀ k, ⟪w (φ k) - z (φ k), u - z (φ k)⟫_ℝ + ⟪F (w (φ k)), z (φ k) - w (φ k)⟫_ℝ ≤
      ⟪F (w (φ k)), u - w (φ k)⟫_ℝ := by
    intro k
    have hproj : ⟪(w (φ k) - F (w (φ k))) - z (φ k), u - z (φ k)⟫_ℝ ≤ 0 := by
      dsimp only [z]
      rw [algZ_def]
      exact inner_sub_nearestPointProj_le_zero ⟨x₀, hx₀⟩ hC_closed C.convex _ huC
    have hsub : (w (φ k) - F (w (φ k))) - z (φ k) = (w (φ k) - z (φ k)) - F (w (φ k)) := by abel
    rw [hsub, inner_sub_left] at hproj
    have h1 : ⟪w (φ k) - z (φ k), u - z (φ k)⟫_ℝ ≤ ⟪F (w (φ k)), u - z (φ k)⟫_ℝ := by linarith
    have hsplit : u - z (φ k) = (u - w (φ k)) - (z (φ k) - w (φ k)) := by abel
    have h2 : ⟪F (w (φ k)), u - z (φ k)⟫_ℝ =
        ⟪F (w (φ k)), u - w (φ k)⟫_ℝ - ⟪F (w (φ k)), z (φ k) - w (φ k)⟫_ℝ := by
      rw [hsplit, inner_sub_right]
    linarith [h1, h2]
  have hwz_norm : Tendsto (fun k ↦ ‖w (φ k) - z (φ k)‖) atTop (𝓝 0) :=
    (tendsto_norm_algW_sub_algZ_of_pseudoMonotone hC_closed hF_pmon hF_uc hsol hparam hσ₂ hγ₀ hγ₁
      hx₀).comp hφ.tendsto_atTop
  obtain ⟨RF, hRF⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_image_algW_of_pseudoMonotone hC_closed hF_pmon hF_uc hsol hparam hγ₀.le hγ₁.le hx₀)
  obtain ⟨Rz, hRz⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_range_algZ_of_pseudoMonotone hC_closed hF_pmon hF_uc hsol hparam hγ₀.le hγ₁.le hx₀)
  have h_left_lim : Tendsto
      (fun k ↦ ⟪w (φ k) - z (φ k), u - z (φ k)⟫_ℝ + ⟪F (w (φ k)), z (φ k) - w (φ k)⟫_ℝ)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ‖w (φ k) - z (φ k)‖ * (‖u‖ + Rz)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hwz_norm.mul_const (‖u‖ + Rz)
    have h2 : Tendsto (fun k ↦ RF * ‖w (φ k) - z (φ k)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hwz_norm.const_mul RF
    have habs_lim : Tendsto
        (fun k ↦ ‖w (φ k) - z (φ k)‖ * (‖u‖ + Rz) + RF * ‖w (φ k) - z (φ k)‖) atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add h2
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) habs_lim)
    rw [Real.norm_eq_abs]
    have ha : |⟪w (φ k) - z (φ k), u - z (φ k)⟫_ℝ| ≤ ‖w (φ k) - z (φ k)‖ * (‖u‖ + Rz) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le u (z (φ k))).trans (add_le_add le_rfl (hRz _ (mem_range_self _))))
        (norm_nonneg _))
    have hb : |⟪F (w (φ k)), z (φ k) - w (φ k)⟫_ℝ| ≤ RF * ‖w (φ k) - z (φ k)‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_; rw [norm_sub_rev]
      exact mul_le_mul (hRF _ ⟨_, mem_range_self _, rfl⟩) le_rfl (norm_nonneg _)
        ((norm_nonneg _).trans (hRF _ ⟨_, mem_range_self 0, rfl⟩))
    exact (abs_add_le _ _).trans (add_le_add ha hb)
  exact ⟨hlow, h_left_lim⟩

private lemma tendsto_algW_subseq_toWeakSpace
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {x₀ p : H} (hx₀ : x₀ ∈ C) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ H (algSeq (C : Set H) F αSeq σ γ x₀ (φ k)))
      atTop (𝓝 (toWeakSpace ℝ H p))) :
    Tendsto (fun k ↦ toWeakSpace ℝ H (algW (C : Set H) F αSeq σ γ x₀ (φ k)))
      atTop (𝓝 (toWeakSpace ℝ H p)) := by
  have hnorm : Tendsto
      (fun k ↦ ‖algW (C : Set H) F αSeq σ γ x₀ (φ k) -
        algSeq (C : Set H) F αSeq σ γ x₀ (φ k)‖) atTop (𝓝 0) :=
    (tendsto_norm_algW_sub_algSeq_of_pseudoMonotone hC_closed hF_pmon hsol hparam hγ₀ hγ₁
      hx₀).comp hφ.tendsto_atTop
  have hwx : Tendsto
      (fun k ↦ toWeakSpace ℝ H (algW (C : Set H) F αSeq σ γ x₀ (φ k) -
        algSeq (C : Set H) F αSeq σ γ x₀ (φ k))) atTop (𝓝 0) :=
    (toWeakSpaceCLM ℝ H).continuous.tendsto 0 |>.comp (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm)
  simpa only [← map_add, add_sub_cancel, add_zero] using hlim.add hwx

section HilbertWeakMonotone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Weak cluster points of `algSeq` belong to `GameTheory.viSolSet (C : Set H) F` when `F` is
monotone and uniformly continuous on bounded subsets of `C`. -/
theorem mem_viSolSet_of_tendsto_subseq_toWeakSpace
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_mon : GameTheory.IsMonotoneOperatorOn (C : Set H) F)
    (hF_uc : IsUniformContinuousOnBounded (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hσ₂ : σ < 2) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {x₀ p : H} (hx₀ : x₀ ∈ C) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ H (algSeq (C : Set H) F αSeq σ γ x₀ (φ k)))
      atTop (𝓝 (toWeakSpace ℝ H p))) :
    p ∈ GameTheory.viSolSet (C : Set H) F := by
  set w := algW (C : Set H) F αSeq σ γ x₀
  set z := algZ (C : Set H) F αSeq σ γ x₀
  have hpC : p ∈ (C : Set H) := mem_of_tendsto_toWeakSpace_of_isClosed_convex hC_closed C.convex
    (fun k ↦ algSeq_mem hC_closed hγ₀.le hγ₁.le hx₀ (φ k)) hlim
  have hw_lim := tendsto_algW_subseq_toWeakSpace hC_closed hF_mon.isPseudoMonotoneOperatorOn hsol
    hparam hγ₀.le hγ₁.le hx₀ hφ hlim
  refine (mem_viSolSet_iff_minty C.convex hF_uc.continuousOn hF_mon hpC).mpr fun u huC ↦ ?_
  obtain ⟨hlow, h_left_lim⟩ := subseq_proj_lower_tendsto_zero hC_closed
    hF_mon.isPseudoMonotoneOperatorOn hF_uc hsol hparam hσ₂ hγ₀ hγ₁ hx₀ huC hφ
  have hineq : ∀ k, ⟪w (φ k) - z (φ k), u - z (φ k)⟫_ℝ + ⟪F (w (φ k)), z (φ k) - w (φ k)⟫_ℝ ≤
      ⟪F u, u - w (φ k)⟫_ℝ := fun k ↦ by
    have hmon := (GameTheory.isMonotoneOperatorOn_iff.mp hF_mon) u huC (w (φ k))
      (algW_mem hC_closed hγ₀.le hγ₁.le hx₀ (φ k))
    rw [inner_sub_left] at hmon
    linarith [hlow k]
  have h_right_lim : Tendsto (fun k ↦ ⟪F u, u - w (φ k)⟫_ℝ) atTop (𝓝 ⟪F u, u - p⟫_ℝ) := by
    have hinner : Tendsto (fun k ↦ ⟪F u, w (φ k)⟫_ℝ) atTop (𝓝 ⟪F u, p⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_lim) (innerSL ℝ (F u))
    have hlim' : Tendsto (fun k ↦ ⟪F u, u⟫_ℝ - ⟪F u, w (φ k)⟫_ℝ) atTop
        (𝓝 (⟪F u, u⟫_ℝ - ⟪F u, p⟫_ℝ)) := tendsto_const_nhds.sub hinner
    simpa only [inner_sub_right] using hlim'
  have hfin := le_of_tendsto_of_tendsto h_left_lim h_right_lim (Eventually.of_forall hineq)
  simpa only [inner_sub_right] using hfin

/-- Unconstrained ambient corollary: weak cluster points of `rawAlgSeq` belong to
`GameTheory.viSolSet univ F` for monotone `F` on `Set.univ`. -/
theorem mem_viSolSet_of_tendsto_subseq_toWeakSpace_rawAlgSeq
    {F : H → H} (hF_mon : GameTheory.IsMonotoneOperatorOn univ F)
    (hF_uc : IsUniformContinuousOnBounded univ F)
    (hsol : (GameTheory.viSolSet univ F).Nonempty)
    {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ)
    (hσ₂ : σ < 2) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (x₀ p : H) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ H (rawAlgSeq univ F αSeq σ γ x₀ (φ k)))
      atTop (𝓝 (toWeakSpace ℝ H p))) : p ∈ GameTheory.viSolSet univ F := by
  rw [← algSeq_univ_eq_rawAlgSeq] at hlim
  exact mem_viSolSet_of_tendsto_subseq_toWeakSpace (C := (⊤ : AffineSubspace ℝ H)) isClosed_univ
    hF_mon hF_uc hsol hparam hσ₂ hγ₀ hγ₁ (AffineSubspace.mem_top ℝ H x₀) hφ hlim

/-- Existence and uniqueness of the weak limit `p ∈ GameTheory.viSolSet (C : Set H) F` of `algSeq`
for monotone operators uniformly continuous on bounded subsets of `C`. -/
theorem existsUnique_tendsto_toWeakSpace_algSeq
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_mon : GameTheory.IsMonotoneOperatorOn (C : Set H) F)
    (hF_uc : IsUniformContinuousOnBounded (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hσ₂ : σ < 2) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    ∃! p : H, p ∈ GameTheory.viSolSet (C : Set H) F ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (algSeq (C : Set H) F αSeq σ γ x₀ n))
        atTop (𝓝 (toWeakSpace ℝ H p)) :=
  opial_existsUnique_weak_convergence hsol
    (fun z hz ↦ by
      obtain ⟨l, -, hl⟩ :=
        exists_tendsto_norm_algSeq_sub hC_closed hF_mon hparam hγ₀.le hγ₁.le hx₀ hz
      exact ⟨l, hl⟩)
    (fun φ hφ p hlim ↦ mem_viSolSet_of_tendsto_subseq_toWeakSpace hC_closed hF_mon hF_uc hsol
      hparam hσ₂ hγ₀ hγ₁ hx₀ hφ hlim)

/-- Weak convergence of `algSeq` to a point in `GameTheory.viSolSet (C : Set H) F` for monotone
operators uniformly continuous on bounded subsets of `C`. -/
theorem tendsto_toWeakSpace_algSeq
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_mon : GameTheory.IsMonotoneOperatorOn (C : Set H) F)
    (hF_uc : IsUniformContinuousOnBounded (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hσ₂ : σ < 2) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    ∃ p ∈ GameTheory.viSolSet (C : Set H) F,
      Tendsto (fun n ↦ toWeakSpace ℝ H (algSeq (C : Set H) F αSeq σ γ x₀ n))
        atTop (𝓝 (toWeakSpace ℝ H p)) := by
  obtain ⟨p, hp, -⟩ := existsUnique_tendsto_toWeakSpace_algSeq hC_closed hF_mon hF_uc hsol hparam
    hσ₂ hγ₀ hγ₁ hx₀
  exact ⟨p, hp⟩

/-- Unconstrained ambient corollary: weak convergence of `rawAlgSeq` to a point in
`GameTheory.viSolSet univ F` for monotone operators uniformly continuous on bounded subsets of
`H`. -/
theorem tendsto_toWeakSpace_rawAlgSeq
    {F : H → H} (hF_mon : GameTheory.IsMonotoneOperatorOn univ F)
    (hF_uc : IsUniformContinuousOnBounded univ F)
    (hsol : (GameTheory.viSolSet univ F).Nonempty)
    {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ)
    (hσ₂ : σ < 2) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (x₀ : H) :
    ∃ p ∈ GameTheory.viSolSet univ F,
      Tendsto (fun n ↦ toWeakSpace ℝ H (rawAlgSeq univ F αSeq σ γ x₀ n))
        atTop (𝓝 (toWeakSpace ℝ H p)) := by
  rw [← algSeq_univ_eq_rawAlgSeq]
  exact tendsto_toWeakSpace_algSeq (C := (⊤ : AffineSubspace ℝ H)) isClosed_univ hF_mon hF_uc hsol
    hparam hσ₂ hγ₀ hγ₁ (AffineSubspace.mem_top ℝ H x₀)

end HilbertWeakMonotone

section ProperAndFiniteDim

/-- In any proper normed space, a map continuous on a closed subset `C` is uniformly continuous on
every bounded subset of `C`. -/
theorem isUniformContinuousOnBounded_of_continuousOn_of_properSpace
    {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁] [ProperSpace H₁] [SeminormedAddCommGroup H₂]
    {C : Set H₁} (hC_closed : IsClosed C) {F : H₁ → H₂} (hF_cont : ContinuousOn F C) :
    IsUniformContinuousOnBounded C F := fun _ hBC hB_bdd ↦
  (hB_bdd.isCompact_closure.uniformContinuousOn_of_continuous
    (hF_cont.mono (hC_closed.closure_subset_iff.mpr hBC))).mono subset_closure

/-- Finite-dimensional strong convergence: in a finite-dimensional real inner product space, under
continuity of `F` on `C` (without an explicit uniform-continuity hypothesis), `algSeq` converges in
norm to a solution `p ∈ GameTheory.viSolSet (C : Set H) F`. -/
theorem tendsto_algSeq_of_finiteDimensional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_mon : GameTheory.IsMonotoneOperatorOn (C : Set H) F)
    (hF_cont : ContinuousOn F (C : Set H))
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty)
    {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ)
    (hσ₂ : σ < 2) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {x₀ : H} (hx₀ : x₀ ∈ C) :
    ∃ p ∈ GameTheory.viSolSet (C : Set H) F,
      Tendsto (algSeq (C : Set H) F αSeq σ γ x₀) atTop (𝓝 p) := by
  obtain ⟨p, hp, hweak⟩ := tendsto_toWeakSpace_algSeq hC_closed hF_mon
    (isUniformContinuousOnBounded_of_continuousOn_of_properSpace hC_closed hF_cont)
    hsol hparam hσ₂ hγ₀ hγ₁ hx₀
  refine ⟨p, hp, ?_⟩
  let b := stdOrthonormalBasis ℝ H
  have hcoord : ∀ i, Tendsto (fun n ↦ ⟪b i, algSeq (C : Set H) F αSeq σ γ x₀ n⟫_ℝ)
      atTop (𝓝 ⟪b i, p⟫_ℝ) :=
    fun i ↦ (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) (innerSL ℝ (b i))
  have hsum : Tendsto (fun n ↦ ∑ i, ⟪b i, algSeq (C : Set H) F αSeq σ γ x₀ n⟫_ℝ • b i)
      atTop (𝓝 (∑ i, ⟪b i, p⟫_ℝ • b i)) := by
    have hfin : ∀ s : Finset (Fin (Module.finrank ℝ H)),
        Tendsto (fun n ↦ ∑ i ∈ s, ⟪b i, algSeq (C : Set H) F αSeq σ γ x₀ n⟫_ℝ • b i)
          atTop (𝓝 (∑ i ∈ s, ⟪b i, p⟫_ℝ • b i)) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s his ih =>
        simp only [Finset.sum_insert his]; exact ((hcoord i).smul_const _).add ih
    exact hfin Finset.univ
  simpa only [b.sum_repr'] using hsum

end ProperAndFiniteDim

end WeakConvergenceAndFiniteDim

/-! ### Section 8 Appendix and Remark 4.5(c): Pseudo-Monotone Weak Convergence -/

section PseudoMonotoneWeakConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma norm_le_liminf_of_tendsto_toWeakSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : ℕ → E} {v : E}
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ E (u k)) atTop (𝓝 (toWeakSpace ℝ E v)))
    {r : ℝ} (hr : r < ‖v‖) : ∀ᶠ k in atTop, r ≤ ‖u k‖ := by
  rcases le_or_gt r 0 with hr0 | hr_pos
  · exact Eventually.of_forall fun k ↦ hr0.trans (norm_nonneg (u k))
  · have hv_ne : v ≠ 0 := norm_pos_iff.mp (hr_pos.trans hr)
    have hinner : Tendsto (fun k ↦ ⟪(‖v‖⁻¹ • v), u k⟫_ℝ) atTop (𝓝 ⟪(‖v‖⁻¹ • v), v⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) (innerSL ℝ (‖v‖⁻¹ • v))
    have heval : ⟪(‖v‖⁻¹ • v), v⟫_ℝ = ‖v‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne), one_mul]
    have hunit : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    refine ((heval ▸ hinner).eventually (le_mem_nhds hr)).mono fun k hk ↦ ?_
    exact hk.trans ((real_inner_le_norm _ _).trans_eq (by rw [hunit, one_mul]))

/-- Subset-generalized weak cluster-point solvability for pseudo-monotone operators: if `F` is
pseudo-monotone, uniformly continuous on bounded subsets of `C`, and sequentially weakly continuous
on `C`, then every weak cluster point of `algSeq` belongs to `GameTheory.viSolSet (C : Set H) F`.
-/
theorem mem_viSolSet_of_tendsto_subseq_toWeakSpace_of_pseudoMonotone_on
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    (hF_uc : IsUniformContinuousOnBounded (C : Set H) F)
    (hF_swc : IsSeqWeaklyContinuousOn (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hσ₂ : σ < 2) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {x₀ p : H} (hx₀ : x₀ ∈ C) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ H (algSeq (C : Set H) F αSeq σ γ x₀ (φ k)))
      atTop (𝓝 (toWeakSpace ℝ H p))) :
    p ∈ GameTheory.viSolSet (C : Set H) F := by
  set w := algW (C : Set H) F αSeq σ γ x₀
  have hpC : p ∈ (C : Set H) := mem_of_tendsto_toWeakSpace_of_isClosed_convex hC_closed C.convex
    (fun k ↦ algSeq_mem hC_closed hγ₀.le hγ₁.le hx₀ (φ k)) hlim
  let S : Submodule ℝ H := C.direction
  have hS_closed : IsClosed (S : Set H) := (AffineSubspace.isClosed_direction_iff C).mpr hC_closed
  have hS_comp : CompleteSpace S := hS_closed.completeSpace_coe
  let projS : H →L[ℝ] H := S.starProjection
  by_cases hd0 : projS (F p) = 0
  · refine mem_viSolSet_iff.mpr ⟨hpC, fun y hyC ↦ ?_⟩
    have horth := Submodule.starProjection_inner_eq_zero (F p) (y - p)
      (AffineSubspace.vsub_mem_direction hyC hpC)
    rw [hd0, sub_zero] at horth; exact horth.ge
  · have hw_lim := tendsto_algW_subseq_toWeakSpace hC_closed hF_pmon hsol hparam hγ₀.le hγ₁.le
      hx₀ hφ hlim
    have hw_mem : ∀ k, w (φ k) ∈ (C : Set H) := fun k ↦
      algW_mem hC_closed hγ₀.le hγ₁.le hx₀ (φ k)
    have hFw_lim := hF_swc hw_mem hpC hw_lim
    have hd_lim : Tendsto (fun k ↦ toWeakSpace ℝ H (projS (F (w (φ k))))) atTop
        (𝓝 (toWeakSpace ℝ H (projS (F p)))) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun g ↦
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hFw_lim) (g.comp projS)
    have hd_pos : 0 < ‖projS (F p)‖ := norm_pos_iff.mpr hd0
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
      (norm_le_liminf_of_tendsto_toWeakSpace hd_lim (half_lt_self hd_pos))
    obtain ⟨Rw, hRw⟩ := isBounded_iff_forall_norm_le.mp
      (isBounded_range_algW_of_pseudoMonotone hC_closed hF_pmon hsol hparam hγ₀.le hγ₁.le hx₀)
    refine (mem_viSolSet_iff_minty_of_pseudoMonotone C.convex hF_uc.continuousOn hF_pmon
      hpC).mpr fun u huC ↦ ?_
    obtain ⟨hlow, h_left_lim⟩ := subseq_proj_lower_tendsto_zero hC_closed hF_pmon hF_uc hsol hparam
      hσ₂ hγ₀ hγ₁ hx₀ huC hφ
    let εSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hex_idx : ∀ k M : ℕ, ∃ j ≥ max K₀ M, -εSeq k ≤ ⟪F (w (φ j)), u - w (φ j)⟫_ℝ := by
      intro k M
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_left_lim (εSeq k) Nat.one_div_pos_of_nat
      refine ⟨max (max K₀ M) N, le_max_left _ _, ?_⟩
      have hk_dist := hN (max (max K₀ M) N) (le_max_right _ _)
      rw [Real.dist_eq, sub_zero] at hk_dist
      exact (neg_le_of_abs_le hk_dist.le).trans (hlow _)
    let ψ : ℕ → ℕ :=
      Nat.rec (hex_idx 0 0).choose (fun k prev ↦ (hex_idx (k + 1) (prev + 1)).choose)
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le ((le_max_right K₀ _).trans (hex_idx (k + 1) (ψ k + 1)).choose_spec.1)
    have hψ_ge_K₀ : ∀ k, K₀ ≤ ψ k := fun k ↦ by
      cases k with
      | zero => exact (le_max_left K₀ 0).trans (hex_idx 0 0).choose_spec.1
      | succ k => exact (le_max_left K₀ _).trans (hex_idx (k + 1) (ψ k + 1)).choose_spec.1
    have hψ_ineq : ∀ k, -εSeq k ≤ ⟪F (w (φ (ψ k))), u - w (φ (ψ k))⟫_ℝ := fun k ↦ by
      cases k with
      | zero => exact (hex_idx 0 0).choose_spec.2
      | succ k => exact (hex_idx (k + 1) (ψ k + 1)).choose_spec.2
    let dSeq : ℕ → H := fun k ↦ projS (F (w (φ (ψ k))))
    have hd_mem : ∀ k, dSeq k ∈ S := fun k ↦ Submodule.starProjection_apply_mem S _
    have hd_norm_lb : ∀ k, ‖projS (F p)‖ / 2 ≤ ‖dSeq k‖ := fun k ↦ hK₀ (ψ k) (hψ_ge_K₀ k)
    have hd_ne : ∀ k, dSeq k ≠ 0 := fun k ↦
      norm_pos_iff.mp ((half_pos hd_pos).trans_le (hd_norm_lb k))
    let vSeq : ℕ → H := fun k ↦ (‖dSeq k‖ ^ 2)⁻¹ • dSeq k
    have hv_inner : ∀ k, ⟪F (w (φ (ψ k))), vSeq k⟫_ℝ = 1 := fun k ↦ by
      have hperp := Submodule.starProjection_inner_eq_zero (F (w (φ (ψ k)))) (dSeq k) (hd_mem k)
      have heq_in : ⟪F (w (φ (ψ k))), dSeq k⟫_ℝ = ⟪dSeq k, dSeq k⟫_ℝ := by
        rw [inner_sub_left] at hperp; linarith
      rw [real_inner_smul_right, heq_in, real_inner_self_eq_norm_sq,
        inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hd_ne k)))]
    let uPert : ℕ → H := fun k ↦ u + εSeq k • vSeq k
    have huPert_mem : ∀ k, uPert k ∈ (C : Set H) := fun k ↦ by
      have hdir : εSeq k • vSeq k ∈ S := S.smul_mem _ (S.smul_mem _ (hd_mem k))
      have hvadd : (εSeq k • vSeq k) +ᵥ u ∈ C :=
        (AffineSubspace.vadd_mem_iff_mem_direction (εSeq k • vSeq k) huC).mpr hdir
      change (εSeq k • vSeq k) + u ∈ C at hvadd; rwa [add_comm] at hvadd
    have hpmon_step : ∀ k, 0 ≤ ⟪F (uPert k), uPert k - w (φ (ψ k))⟫_ℝ := fun k ↦ by
      have hsplit : uPert k - w (φ (ψ k)) = (u - w (φ (ψ k))) + εSeq k • vSeq k := by
        dsimp only [uPert]; abel
      have hpre : 0 ≤ ⟪F (w (φ (ψ k))), uPert k - w (φ (ψ k))⟫_ℝ := by
        rw [hsplit, inner_add_right, real_inner_smul_right, hv_inner k, mul_one]
        linarith [hψ_ineq k]
      exact hF_pmon _ (hw_mem (ψ k)) _ (huPert_mem k) hpre
    have hpert_norm : Tendsto (fun k ↦ ‖εSeq k • vSeq k‖) atTop (𝓝 0) := by
      have hbound : ∀ k, ‖εSeq k • vSeq k‖ ≤ εSeq k * (‖projS (F p)‖ / 2)⁻¹ := fun k ↦ by
        have hv_norm : ‖vSeq k‖ = ‖dSeq k‖⁻¹ := by
          dsimp only [vSeq]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), sq, mul_inv,
            mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hd_ne k)), mul_one]
        rw [norm_smul, Real.norm_of_nonneg (Nat.one_div_pos_of_nat (n := k)).le, hv_norm]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (half_pos hd_pos) (hd_norm_lb k))
          (Nat.one_div_pos_of_nat (n := k)).le
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (by
        simpa only [zero_mul] using
          tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (‖projS (F p)‖ / 2)⁻¹)
    have huPert_lim : Tendsto uPert atTop (𝓝 u) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_zero_iff_norm_tendsto_zero.mpr hpert_norm)
    have hF_uPert : Tendsto (fun k ↦ F (uPert k)) atTop (𝓝 (F u)) :=
      (hF_uc.continuousOn u huC).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨huPert_lim, Eventually.of_forall huPert_mem⟩)
    have hdiff_weak :
        Tendsto (fun k ↦ toWeakSpace ℝ H (uPert k - w (φ (ψ k))))
          atTop (𝓝 (toWeakSpace ℝ H (u - p))) := by
      have huPert_weak :
          Tendsto (fun k ↦ toWeakSpace ℝ H (uPert k)) atTop (𝓝 (toWeakSpace ℝ H u)) :=
        (toWeakSpaceCLM ℝ H).continuous.tendsto u |>.comp huPert_lim
      have hw_sub_weak :
          Tendsto (fun k ↦ toWeakSpace ℝ H (w (φ (ψ k)))) atTop (𝓝 (toWeakSpace ℝ H p)) :=
        hw_lim.comp hψ_mono.tendsto_atTop
      simpa only [map_sub] using huPert_weak.sub hw_sub_weak
    have h_inner_u : Tendsto (fun k ↦ ⟪F u, uPert k - w (φ (ψ k))⟫_ℝ) atTop (𝓝 ⟪F u, u - p⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hdiff_weak) (innerSL ℝ (F u))
    have h_inner_err :
        Tendsto (fun k ↦ ⟪F (uPert k) - F u, uPert k - w (φ (ψ k))⟫_ℝ) atTop (𝓝 0) := by
      have hF_diff_norm : Tendsto (fun k ↦ ‖F (uPert k) - F u‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp
          (by simpa only [sub_self] using hF_uPert.sub (tendsto_const_nhds (x := F u)))
      have hub : ∀ k, ‖uPert k - w (φ (ψ k))‖ ≤ (‖u‖ + Rw) + ‖εSeq k • vSeq k‖ := fun k ↦ by
        have hrew : uPert k - w (φ (ψ k)) = (u - w (φ (ψ k))) + εSeq k • vSeq k := by
          dsimp only [uPert]; abel
        have hnw : ‖u - w (φ (ψ k))‖ ≤ ‖u‖ + Rw := (norm_sub_le u (w (φ (ψ k)))).trans
          (add_le_add le_rfl (hRw (w (φ (ψ k))) (mem_range_self _)))
        rw [hrew]; exact (norm_add_le _ _).trans (add_le_add hnw le_rfl)
      have hmul_lim :
          Tendsto (fun k ↦ ‖F (uPert k) - F u‖ * ((‖u‖ + Rw) + ‖εSeq k • vSeq k‖))
            atTop (𝓝 0) := by
        simpa only [add_zero, zero_mul] using hF_diff_norm.mul (tendsto_const_nhds.add hpert_norm)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hmul_lim)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hub k) (norm_nonneg _))
    have h_inner_total :
        Tendsto (fun k ↦ ⟪F (uPert k), uPert k - w (φ (ψ k))⟫_ℝ) atTop (𝓝 ⟪F u, u - p⟫_ℝ) := by
      have hsum' : Tendsto (fun k ↦ ⟪F (uPert k) - F u, uPert k - w (φ (ψ k))⟫_ℝ +
          ⟪F u, uPert k - w (φ (ψ k))⟫_ℝ) atTop (𝓝 ⟪F u, u - p⟫_ℝ) := by
        simpa only [zero_add] using h_inner_err.add h_inner_u
      refine hsum'.congr' (Eventually.of_forall fun k ↦ ?_); rw [inner_sub_left]; ring
    exact ge_of_tendsto' h_inner_total hpmon_step

/-- Literal Appendix weak cluster-point solvability for globally pseudo-monotone, uniformly
continuous, and sequentially weakly continuous operators `F` on `H`. -/
theorem mem_viSolSet_of_tendsto_subseq_toWeakSpace_of_pseudoMonotone
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn univ F) (hF_uc : UniformContinuous F)
    (hF_swc : IsSeqWeaklyContinuous F) (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty)
    {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ)
    (hσ₂ : σ < 2) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {x₀ p : H} (hx₀ : x₀ ∈ C)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ H (algSeq (C : Set H) F αSeq σ γ x₀ (φ k)))
      atTop (𝓝 (toWeakSpace ℝ H p))) :
    p ∈ GameTheory.viSolSet (C : Set H) F :=
  mem_viSolSet_of_tendsto_subseq_toWeakSpace_of_pseudoMonotone_on hC_closed
    (hF_pmon.mono (subset_univ _)) (fun _ _ _ ↦ hF_uc.uniformContinuousOn)
    (hF_swc.isSeqWeaklyContinuousOn (C : Set H)) hsol hparam hσ₂ hγ₀ hγ₁ hx₀ hφ hlim

/-- Subset-generalized weak convergence of `algSeq` to a point in
`GameTheory.viSolSet (C : Set H) F` for pseudo-monotone operators. -/
theorem tendsto_toWeakSpace_algSeq_of_pseudoMonotone_on
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F)
    (hF_uc : IsUniformContinuousOnBounded (C : Set H) F)
    (hF_swc : IsSeqWeaklyContinuousOn (C : Set H) F)
    (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hσ₂ : σ < 2) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    ∃ p ∈ GameTheory.viSolSet (C : Set H) F,
      Tendsto (fun n ↦ toWeakSpace ℝ H (algSeq (C : Set H) F αSeq σ γ x₀ n))
        atTop (𝓝 (toWeakSpace ℝ H p)) :=
  opial_weak_convergence hsol
    (fun z hz ↦ by
      obtain ⟨l, -, hl⟩ := exists_tendsto_norm_algSeq_sub_of_pseudoMonotone hC_closed hF_pmon
        hparam hγ₀.le hγ₁.le hx₀ hz
      exact ⟨l, hl⟩)
    (fun φ hφ p hlim ↦ mem_viSolSet_of_tendsto_subseq_toWeakSpace_of_pseudoMonotone_on hC_closed
      hF_pmon hF_uc hF_swc hsol hparam hσ₂ hγ₀ hγ₁ hx₀ hφ hlim)

/-- Weak convergence of `algSeq` to a point in `GameTheory.viSolSet (C : Set H) F` for globally
pseudo-monotone, uniformly continuous, and sequentially weakly continuous operators `F`. -/
theorem tendsto_toWeakSpace_algSeq_of_pseudoMonotone
    {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn univ F) (hF_uc : UniformContinuous F)
    (hF_swc : IsSeqWeaklyContinuous F) (hsol : (GameTheory.viSolSet (C : Set H) F).Nonempty)
    {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ} (hparam : IsAdmissibleParamSchedule αSeq α β δ σ)
    (hσ₂ : σ < 2) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {x₀ : H} (hx₀ : x₀ ∈ C) :
    ∃ p ∈ GameTheory.viSolSet (C : Set H) F,
      Tendsto (fun n ↦ toWeakSpace ℝ H (algSeq (C : Set H) F αSeq σ γ x₀ n))
        atTop (𝓝 (toWeakSpace ℝ H p)) :=
  tendsto_toWeakSpace_algSeq_of_pseudoMonotone_on hC_closed (hF_pmon.mono (subset_univ _))
    (fun _ _ _ ↦ hF_uc.uniformContinuousOn) (hF_swc.isSeqWeaklyContinuousOn (C : Set H))
    hsol hparam hσ₂ hγ₀ hγ₁ hx₀

/-- Unconstrained ambient corollary: weak convergence of `rawAlgSeq` to a point in
`GameTheory.viSolSet univ F` for globally pseudo-monotone, uniformly continuous, and sequentially
weakly continuous operators. -/
theorem tendsto_toWeakSpace_rawAlgSeq_of_pseudoMonotone
    {F : H → H} (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn univ F)
    (hF_uc : UniformContinuous F) (hF_swc : IsSeqWeaklyContinuous F)
    (hsol : (GameTheory.viSolSet univ F).Nonempty) {αSeq : ℕ → ℝ} {α β δ σ γ : ℝ}
    (hparam : IsAdmissibleParamSchedule αSeq α β δ σ) (hσ₂ : σ < 2) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (x₀ : H) :
    ∃ p ∈ GameTheory.viSolSet univ F,
      Tendsto (fun n ↦ toWeakSpace ℝ H (rawAlgSeq univ F αSeq σ γ x₀ n))
        atTop (𝓝 (toWeakSpace ℝ H p)) := by
  rw [← algSeq_univ_eq_rawAlgSeq]
  exact tendsto_toWeakSpace_algSeq_of_pseudoMonotone (C := (⊤ : AffineSubspace ℝ H)) isClosed_univ
    hF_pmon hF_uc hF_swc hsol hparam hσ₂ hγ₀ hγ₁ (AffineSubspace.mem_top ℝ H x₀)

end PseudoMonotoneWeakConvergence

end Papers.arxiv_2101_09081
