module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Dongyang Chen, Tomasz Kania, and Yingbin Ruan,
"Quantifying shrinking and boundedly complete bases",
arXiv:2104.06497 (v1), https://arxiv.org/abs/2104.06497.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2104_06497.BoundedCompletenessUnconditional
public import Papers.arxiv_2104_06497.PrimalDualModuli
public import Papers.arxiv_2104_06497.Shrinking

import PaperLib.Analysis.UnconditionalBasisRigidity.ReflexivityBasis
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Bases.Dual.BoundedlyComplete
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule

/-!
# Quantifications of Reflexivity (Section 5)

This module formalizes Section 5 (`\section{Quantifications of reflexivity}`) of Chen, Kania, and
Ruan, *Quantifying shrinking and boundedly complete bases* (`arXiv:2104.06497v1`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Unconditional reflexivity bounds for general Schauder bases (Theorem 5.1)**:
   for a real Banach space `X` with a Schauder basis `b` of basis constant `K`, we prove
   `bc₃(b) ≤ 2 K^2 wk_X(B_X)` and `sh(b) ≤ 4 K^3 wk_X(B_X)`.
2. **Conditional reflexivity bounds for boundedly complete and shrinking bases (Theorem 5.2)**:
   we prove `wck_X(B_X) ≤ (K + 1) d̂(B_{X*}, V)` when `b` is boundedly complete, and
   `wck_X(B_X) ≤ (K + 1)^2 bc₂(b)` when `b` is shrinking.
3. **Quantitative reflexivity and bidual non-separability for unconditional bases (Theorems
5.3–5.4)**:
   for an unconditional Schauder basis `b` of unconditional constant `K_u`, we prove the
   `c_0`- and `ℓ_1`-embedding chains when `X` contains no closed copy of `ℓ_1` or `c_0`, together
   with the unconditional bidual non-separability sandwich
   `wck_X(B_X) / (K_u^3 K (K + 1)^2) ≤ sep(B_{X**}) ≤ wk_X(B_X)`.

## Main declarations (in `Papers.«arxiv-2104.06497»`)

* `bcModulus3_le_two_mul_basisConstant_sq_mul_weakNoncompactness`
* `shrinkingModulus_le_four_mul_basisConstant_pow_three_mul_weakNoncompactness`
* `weakClusterNoncompactness_le_add_one_mul_directedHausdorffDist_of_isBoundedlyComplete`
* `weakClusterNoncompactness_le_add_one_sq_mul_bcModulus2_of_isShrinking`
* `weakClusterNoncompactness_isoEmbedMeasure_c0_bounds_of_no_lp_one`
* `weakClusterNoncompactness_isoEmbedMeasure_lp_one_bounds_of_no_c0`
* `nonseparability_bidual_bounds`

## Source correspondence

* `arXiv:2104.06497v1`, Section 5 (`\section{Quantifications of reflexivity}`, lines 686–813):
  - Theorem 5.1 (`\label{5.1}`):
    `bcModulus3_le_two_mul_basisConstant_sq_mul_weakNoncompactness`,
    `shrinkingModulus_le_four_mul_basisConstant_pow_three_mul_weakNoncompactness`.
  - Theorem 5.2 (`\label{5.4}`):
    `weakClusterNoncompactness_le_add_one_mul_directedHausdorffDist_of_isBoundedlyComplete`,
    `weakClusterNoncompactness_le_add_one_sq_mul_bcModulus2_of_isShrinking`.
  - Theorem 5.3 (`\label{5.5}`):
    `weakClusterNoncompactness_isoEmbedMeasure_c0_bounds_of_no_lp_one`,
    `weakClusterNoncompactness_isoEmbedMeasure_lp_one_bounds_of_no_c0`.
  - Theorem 5.4 (unlabelled theorem at `main.tex:798–803`, proof lines 804–813):
    `nonseparability_bidual_bounds`.
-/

public section

namespace Papers.arxiv_2104_06497

noncomputable section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal lp ZeroAtInfty

private lemma le_of_forall_pos_lt {a b : ℝ} (hb : 0 ≤ b) (h : ∀ c > 0, c < a → c ≤ b) :
    a ≤ b := by
  by_contra! hlt
  have hc0 : 0 < (b + a) / 2 := by linarith
  have hlt' : (b + a) / 2 < a := by linarith
  linarith [h ((b + a) / 2) hc0 hlt']

/-! ### Quantitative Reflexivity Bounds for General Schauder Bases (Theorems 5.1–5.2) -/

section ReflexivitySchauder

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  (b : SchauderBasis ℝ X)

/-- Unconditional weak-noncompactness upper bound on the third bounded-completeness modulus:
`bc₃(b) ≤ 2 K^2 wk_X(B_X)`. -/
theorem bcModulus3_le_two_mul_basisConstant_sq_mul_weakNoncompactness :
    bcModulus3 b ≤
      2 * basisConstant b ^ 2 * NormedSpace.weakNoncompactness ℝ X (Metric.closedBall 0 1) := by
  have hK : 0 < basisConstant b := basisConstant_pos b
  let J := NormedSpace.inclusionInDoubleDual ℝ X
  have hne : (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hbdd_haus : BddAbove ((fun Φ ↦ Metric.infDist Φ (Set.range J)) ''
      Metric.closedBall 0 1) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨Φ, hΦ, rfl⟩
    have h0 : (0 : StrongDual ℝ (StrongDual ℝ X)) ∈ Set.range J := ⟨0, map_zero J⟩
    exact ((Metric.infDist_le_dist_of_mem h0).trans_eq (dist_zero_right Φ)).trans
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hΦ)
  rw [bcModulus3_def, NormedSpace.weakNoncompactness_closedBall_zero_one_eq]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨Φ, hΦ, rfl⟩
  dsimp only
  have hΦ_norm : ‖Φ‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hΦ
  let u : ℕ → X := fun n ↦ ∑ i ∈ Finset.range n, Φ (b.coord i) • b i
  have hbdd_u : Bornology.IsBounded (Set.range u) := isBounded_iff_forall_norm_le.mpr
    ⟨basisConstant b, Set.forall_mem_range.mpr fun n ↦ (norm_sum_bidual_coord_smul_le b Φ n).trans
      ((mul_le_mul_of_nonneg_left hΦ_norm hK.le).trans_eq (mul_one _))⟩
  have hinf_le : Metric.infDist Φ (Set.range J) ≤
      Metric.directedHausdorffDist (Metric.closedBall 0 1) (Set.range J) := by
    rw [Metric.directedHausdorffDist_def]; exact le_csSup hbdd_haus ⟨Φ, hΦ, rfl⟩
  refine (le_of_forall_pos_lt (mul_nonneg (by positivity) Metric.infDist_nonneg)
    fun c hc0 hc_lt ↦ ?_).trans (mul_le_mul_of_nonneg_left hinf_le (by positivity))
  obtain ⟨k, hk_mono, hk_gt⟩ :=
    exists_strictMono_norm_sum_Ico_gt_of_lt_cauchyModulus hbdd_u hc0 hc_lt
  let w : ℕ → X := fun n ↦ ∑ i ∈ Finset.Ico (k (2 * n)) (k (2 * n + 1)), Φ (b.coord i) • b i
  have heval_gt (n : ℕ) : c / basisConstant b < ‖evalDualSpan b (w n)‖ :=
    ((div_lt_div_iff_of_pos_right hK).mpr (hk_gt n)).trans_le
      (div_basisConstant_mul_norm_le_evalDualSpan b (w n))
  choose fn hfn_lt hfn_gt using fun n ↦
    (evalDualSpan b (w n)).exists_lt_apply_of_lt_opNorm (heval_gt n)
  let gn : ℕ → StrongDual ℝ X := fun n ↦
    (fn n : StrongDual ℝ X).comp (b.proj (k (2 * n + 1)) - b.proj (k (2 * n)))
  have hgn_norm (n : ℕ) : ‖gn n‖ ≤ 2 * basisConstant b :=
    ((fn n : StrongDual ℝ X).opNorm_comp_le _).trans ((mul_le_mul
      (by simpa only [Submodule.norm_coe] using (hfn_lt n).le)
      ((norm_sub_le _ _).trans ((add_le_add (norm_proj_le_basisConstant b _)
        (norm_proj_le_basisConstant b _)).trans_eq (two_mul _).symm))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hΦgn (n : ℕ) : Φ (gn n) = (fn n : StrongDual ℝ X) (w n) := by
    have hle : k (2 * n) ≤ k (2 * n + 1) := (hk_mono (Nat.lt_succ_self (2 * n))).le
    have hgn_eq : gn n = ∑ i ∈ Finset.Ico (k (2 * n)) (k (2 * n + 1)),
        (fn n : StrongDual ℝ X) (b i) • b.coord i := by
      dsimp only [gn]
      rw [ContinuousLinearMap.comp_sub, b.comp_proj_eq_sum, b.comp_proj_eq_sum,
        ← Finset.sum_range_add_sum_Ico (fun i ↦ (fn n : StrongDual ℝ X) (b i) • b.coord i) hle,
        add_sub_cancel_left]
    rw [hgn_eq]; dsimp only [w]; simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hdist_low (x : X) : c / (2 * basisConstant b ^ 2) ≤ dist Φ (J x) := by
    have hstep_n (n : ℕ) :
        c / basisConstant b - ‖b.proj (k (2 * n + 1)) x - b.proj (k (2 * n)) x‖ ≤
          2 * basisConstant b * ‖Φ - J x‖ := by
      have h1 : c / basisConstant b ≤ |Φ (gn n)| := by
        simpa only [hΦgn n, evalDualSpan_apply, Real.norm_eq_abs] using (hfn_gt n).le
      have h2 : |gn n x| ≤ ‖b.proj (k (2 * n + 1)) x - b.proj (k (2 * n)) x‖ := by
        dsimp only [gn]
        rw [ContinuousLinearMap.comp_apply, _root_.sub_apply, ← Real.norm_eq_abs]
        exact ((fn n : StrongDual ℝ X).le_opNorm _).trans ((mul_le_mul_of_nonneg_right
          (by simpa only [Submodule.norm_coe] using (hfn_lt n).le) (norm_nonneg _)).trans_eq
          (one_mul _))
      have h3 : |Φ (gn n)| - |gn n x| ≤ 2 * basisConstant b * ‖Φ - J x‖ :=
        calc |Φ (gn n)| - |gn n x| ≤ |Φ (gn n) - gn n x| := abs_sub_abs_le_abs_sub _ _
          _ = ‖(Φ - J x) (gn n)‖ := by rw [_root_.sub_apply, NormedSpace.dual_def, Real.norm_eq_abs]
          _ ≤ ‖Φ - J x‖ * ‖gn n‖ := (Φ - J x).le_opNorm (gn n)
          _ ≤ 2 * basisConstant b * ‖Φ - J x‖ :=
              (mul_le_mul_of_nonneg_left (hgn_norm n) (norm_nonneg _)).trans_eq (mul_comm _ _)
      linarith
    have h_even : StrictMono (fun n : ℕ ↦ k (2 * n)) := hk_mono.comp fun _ _ hab ↦ by omega
    have h_odd : StrictMono (fun n : ℕ ↦ k (2 * n + 1)) := hk_mono.comp fun _ _ hab ↦ by omega
    have ht_odd : Tendsto (fun n ↦ b.proj (k (2 * n + 1)) x) atTop (𝓝 x) :=
      (b.tendsto_proj x).comp h_odd.tendsto_atTop
    have ht_even : Tendsto (fun n ↦ b.proj (k (2 * n)) x) atTop (𝓝 x) :=
      (b.tendsto_proj x).comp h_even.tendsto_atTop
    have htend : Tendsto
        (fun n ↦ c / basisConstant b - ‖b.proj (k (2 * n + 1)) x - b.proj (k (2 * n)) x‖) atTop
        (𝓝 (c / basisConstant b - 0)) :=
      tendsto_const_nhds.sub (by simpa only [sub_self, norm_zero] using (ht_odd.sub ht_even).norm)
    have hlim_le := le_of_tendsto' htend hstep_n
    rw [sub_zero, div_le_iff₀ hK] at hlim_le
    rw [dist_eq_norm, div_le_iff₀ (by positivity)]
    linarith [show 2 * basisConstant b * ‖Φ - J x‖ * basisConstant b =
      ‖Φ - J x‖ * (2 * basisConstant b ^ 2) by ring]
  have hinf_ge : c / (2 * basisConstant b ^ 2) ≤ Metric.infDist Φ (Set.range J) := by
    rw [Metric.le_infDist (Set.range_nonempty J)]; rintro _ ⟨x, rfl⟩; exact hdist_low x
  linarith [(div_le_iff₀ (by positivity)).mp hinf_ge]

/-- Unconditional weak-noncompactness upper bound on the shrinking modulus:
`sh(b) ≤ 4 K^3 wk_X(B_X)`. -/
theorem shrinkingModulus_le_four_mul_basisConstant_pow_three_mul_weakNoncompactness :
    shrinkingModulus b ≤
      4 * basisConstant b ^ 3 * NormedSpace.weakNoncompactness ℝ X (Metric.closedBall 0 1) := by
  have hK : 0 < basisConstant b := basisConstant_pos b
  have hwV_nn : 0 ≤ NormedSpace.weakNoncompactness ℝ (coordSpan b) (Metric.closedBall 0 1) :=
    NormedSpace.weakNoncompactness_nonneg
  have hsub : (((↑) : coordSpan b → StrongDual ℝ X) '' Metric.closedBall 0 1) ⊆
      Metric.closedBall (0 : StrongDual ℝ X) 1 := by
    rintro _ ⟨v, hv, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, Submodule.norm_coe] using hv
  have hgranero : NormedSpace.weakNoncompactness ℝ (coordSpan b) (Metric.closedBall 0 1) ≤
      2 * NormedSpace.weakNoncompactness ℝ X (Metric.closedBall 0 1) :=
    (NormedSpace.weakNoncompactness_le_two_mul_image_subtype Metric.isBounded_closedBall).trans
      ((mul_le_mul_of_nonneg_left
        (NormedSpace.weakNoncompactness_mono hsub Metric.isBounded_closedBall)
        zero_le_two).trans_eq (by rw [NormedSpace.weakNoncompactness_closedBall_strongDual_eq]))
  calc shrinkingModulus b
      ≤ basisConstant b * bcModulus2 b.dualBasis :=
        shrinkingModulus_le_basisConstant_mul_dualBasis_bcModulus2 b
    _ ≤ basisConstant b * bcModulus3 b.dualBasis :=
        mul_le_mul_of_nonneg_left (bcModulus2_le_bcModulus3 b.dualBasis) hK.le
    _ ≤ basisConstant b * (2 * basisConstant b.dualBasis ^ 2 *
          NormedSpace.weakNoncompactness ℝ (coordSpan b) (Metric.closedBall 0 1)) :=
        mul_le_mul_of_nonneg_left
          (bcModulus3_le_two_mul_basisConstant_sq_mul_weakNoncompactness b.dualBasis) hK.le
    _ ≤ basisConstant b * (2 * basisConstant b ^ 2 *
          NormedSpace.weakNoncompactness ℝ (coordSpan b) (Metric.closedBall 0 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (basisConstant_pos b.dualBasis).le
            (dualBasis_basisConstant_le b) 2)
          zero_le_two) hwV_nn) hK.le
    _ = 2 * basisConstant b ^ 3 *
          NormedSpace.weakNoncompactness ℝ (coordSpan b) (Metric.closedBall 0 1) := by ring
    _ ≤ 2 * basisConstant b ^ 3 *
          (2 * NormedSpace.weakNoncompactness ℝ X (Metric.closedBall 0 1)) :=
        mul_le_mul_of_nonneg_left hgranero (by positivity)
    _ = 4 * basisConstant b ^ 3 *
          NormedSpace.weakNoncompactness ℝ X (Metric.closedBall 0 1) := by ring

/-- Conditional weak-noncompactness upper bound for a boundedly complete Schauder basis:
`wck_X(B_X) ≤ (K + 1) d̂(B_{X*}, V)`. -/
theorem weakClusterNoncompactness_le_add_one_mul_directedHausdorffDist_of_isBoundedlyComplete
    {b : SchauderBasis ℝ X} (hb : b.IsBoundedlyComplete) :
    NormedSpace.weakClusterNoncompactness ℝ X (Metric.closedBall 0 1) ≤
      (basisConstant b + 1) *
        Metric.directedHausdorffDist (Metric.closedBall (0 : StrongDual ℝ X) 1)
          (coordSpan b : Set (StrongDual ℝ X)) := by
  have hK : 0 < basisConstant b := basisConstant_pos b
  have hK1 : 0 < basisConstant b + 1 := by positivity
  let J := NormedSpace.inclusionInDoubleDual ℝ X
  set D : ℝ := Metric.directedHausdorffDist (Metric.closedBall (0 : StrongDual ℝ X) 1)
    (coordSpan b : Set (StrongDual ℝ X))
  have hD_nn : 0 ≤ D := Metric.directedHausdorffDist_nonneg
  have hbdd_D : BddAbove ((fun f : StrongDual ℝ X ↦
      Metric.infDist f (coordSpan b : Set (StrongDual ℝ X))) '' Metric.closedBall 0 1) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    exact ((Metric.infDist_le_dist_of_mem (coordSpan b).zero_mem).trans_eq
      (dist_zero_right f)).trans (mem_closedBall_zero_iff.mp hf)
  rw [NormedSpace.weakClusterNoncompactness_def]
  refine csSup_le ⟨_, fun _ ↦ 0, fun _ ↦ Metric.mem_closedBall_self zero_le_one, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨Φ₀, hΦ₀⟩ :=
    NormedSpace.nonempty_weakStarClusterPtsBidual (𝕜 := ℝ) Metric.isBounded_closedBall hy
  have hΦ₀_norm : ‖Φ₀‖ ≤ 1 :=
    NormedSpace.norm_le_of_mem_weakStarClosureBidual (fun _ hz ↦ mem_closedBall_zero_iff.mp hz)
      (NormedSpace.weakStarClusterPtsBidual_subset_weakStarClosureBidual hy hΦ₀)
  have hpart_le (m : ℕ) : ‖∑ i ∈ Finset.range m, Φ₀ (b.coord i) • b i‖ ≤ basisConstant b :=
    (norm_sum_bidual_coord_smul_le b Φ₀ m).trans
      ((mul_le_mul_of_nonneg_left hΦ₀_norm hK.le).trans_eq (mul_one _))
  obtain ⟨x₀, hx₀_coord⟩ := b.isBoundedlyComplete_iff.mp hb (fun i ↦ Φ₀ (b.coord i))
    ⟨basisConstant b, Set.forall_mem_range.mpr hpart_le⟩
  have hx₀_norm : ‖x₀‖ ≤ basisConstant b :=
    le_of_tendsto' (b.tendsto_proj x₀).norm fun m ↦ by
      simpa only [b.proj_apply, hx₀_coord] using hpart_le m
  let Ψ : StrongDual ℝ (StrongDual ℝ X) := Φ₀ - J x₀
  have hΨ_norm_le : ‖Ψ‖ ≤ basisConstant b + 1 :=
    (norm_sub_le Φ₀ (J x₀)).trans
      ((add_le_add hΦ₀_norm (NormedSpace.double_dual_bound ℝ X x₀)).trans (by linarith))
  have hΨ_vanish : ∀ v ∈ coordSpan b, Ψ v = 0 := by
    have hle : coordSpan b ≤ LinearMap.ker Ψ.toLinearMap := by
      refine (Submodule.span ℝ (Set.range b.coord)).topologicalClosure_minimal
        (Submodule.span_le.mpr ?_) Ψ.isClosed_ker
      rintro _ ⟨i, rfl⟩
      change Φ₀ (b.coord i) - b.coord i x₀ = 0
      rw [hx₀_coord i, sub_self]
    exact fun v hv ↦ hle hv
  have hΨ_bound : ‖Ψ‖ ≤ (basisConstant b + 1) * D := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK1.le hD_nn) fun f ↦ ?_
    rcases eq_or_ne f 0 with rfl | hf0
    · simp
    · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      let f₁ : StrongDual ℝ X := (‖f‖)⁻¹ • f
      have hf₁_ball : f₁ ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hf_pos), inv_mul_cancel₀ hf_pos.ne']
      have hinf_f₁ : ‖Ψ f₁‖ / (basisConstant b + 1) ≤
          Metric.infDist f₁ (coordSpan b : Set (StrongDual ℝ X)) := by
        rw [Metric.le_infDist ⟨0, (coordSpan b).zero_mem⟩]
        intro v hv
        rw [div_le_iff₀ hK1, dist_eq_norm]
        calc ‖Ψ f₁‖ = ‖Ψ (f₁ - v)‖ := by rw [map_sub, hΨ_vanish v hv, sub_zero]
          _ ≤ ‖Ψ‖ * ‖f₁ - v‖ := Ψ.le_opNorm _
          _ ≤ (basisConstant b + 1) * ‖f₁ - v‖ :=
              mul_le_mul_of_nonneg_right hΨ_norm_le (norm_nonneg _)
          _ = ‖f₁ - v‖ * (basisConstant b + 1) := mul_comm _ _
      have hD_f₁ : ‖Ψ f₁‖ ≤ (basisConstant b + 1) * D := by
        have hle_D : Metric.infDist f₁ (coordSpan b : Set (StrongDual ℝ X)) ≤ D := by
          dsimp only [D]; rw [Metric.directedHausdorffDist_def]
          exact le_csSup hbdd_D ⟨f₁, hf₁_ball, rfl⟩
        linarith [(div_le_iff₀ hK1).mp (hinf_f₁.trans hle_D)]
      have hf_eq : f = ‖f‖ • f₁ := by
        simp only [f₁, smul_smul, mul_inv_cancel₀ hf_pos.ne', one_smul]
      calc ‖Ψ f‖ = ‖f‖ * ‖Ψ f₁‖ := by
            nth_rw 1 [hf_eq]; rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hf_pos]
        _ ≤ ‖f‖ * ((basisConstant b + 1) * D) := mul_le_mul_of_nonneg_left hD_f₁ hf_pos.le
        _ = (basisConstant b + 1) * D * ‖f‖ := mul_comm _ _
  calc Metric.infSetDist (NormedSpace.weakStarClusterPtsBidual ℝ y) (Set.range J)
      ≤ dist Φ₀ (J x₀) := Metric.infSetDist_le_dist_of_mem hΦ₀ ⟨x₀, rfl⟩
    _ = ‖Ψ‖ := dist_eq_norm Φ₀ (J x₀)
    _ ≤ (basisConstant b + 1) * D := hΨ_bound

private lemma isShrinking_dualBasis_basisConstant_le {b : SchauderBasis ℝ X}
    (hb : b.IsShrinking) :
    basisConstant hb.dualBasis ≤ basisConstant b := by
  rw [basisConstant_def, basisConstant_def, NNReal.coe_le_coe]
  refine ciSup_le fun n ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  have hproj : ‖hb.dualBasis.proj n‖ ≤ ‖b.proj n‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ by
      rw [hb.dualBasis_proj n f, mul_comm]; exact f.opNorm_comp_le (b.proj n)
  exact hproj.trans (b.norm_proj_le_nnNormProjBound n)

private lemma isShrinking_dualBasis_shrinkingModulus_le {b : SchauderBasis ℝ X}
    (hb : b.IsShrinking) :
    shrinkingModulus hb.dualBasis ≤ shrinkingModulus b.dualBasis := by
  have htop : coordSpan b = ⊤ := b.isShrinking_iff.mp hb
  let ι : coordSpan b →L[ℝ] StrongDual ℝ X := (coordSpan b).subtypeL
  let ρ : StrongDual ℝ X →L[ℝ] coordSpan b :=
    (ContinuousLinearMap.id ℝ (StrongDual ℝ X)).codRestrict (coordSpan b)
      (fun _ ↦ htop ▸ Submodule.mem_top)
  have hρ_coe (f : StrongDual ℝ X) : (ρ f : StrongDual ℝ X) = f := rfl
  have hρ_norm (f : StrongDual ℝ X) : ‖ρ f‖ = ‖f‖ := Submodule.norm_coe (ρ f)
  have hne : (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  rw [shrinkingModulus_def, shrinkingModulus_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨Φ, hΦ, rfl⟩
  let φ : StrongDual ℝ (coordSpan b) := Φ.comp ι
  have hφ_ball : φ ∈ Metric.closedBall (0 : StrongDual ℝ (coordSpan b)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hΦ ⊢
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, ContinuousLinearMap.comp_apply]
    exact (Φ.le_opNorm (ι v)).trans
      ((mul_le_mul hΦ (by rw [Submodule.subtypeL_apply, Submodule.norm_coe])
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hpre_span : ∀ ψ ∈ coordSpan b.dualBasis, ψ.comp ρ ∈ coordSpan hb.dualBasis := by
    let P : StrongDual ℝ (coordSpan b) →L[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
      ContinuousLinearMap.precomp ℝ ρ
    let M : Submodule ℝ (StrongDual ℝ (coordSpan b)) :=
      (coordSpan hb.dualBasis).comap P.toLinearMap
    have hclosed : IsClosed (M : Set (StrongDual ℝ (coordSpan b))) :=
      (Submodule.isClosed_topologicalClosure _).preimage P.continuous
    refine (Submodule.span ℝ (Set.range b.dualBasis.coord)).topologicalClosure_minimal
      (Submodule.span_le.mpr ?_) hclosed
    rintro _ ⟨i, rfl⟩
    have heq : (b.dualBasis.coord i).comp ρ = hb.dualBasis.coord i := by ext f; simp [hρ_coe]
    change (b.dualBasis.coord i).comp ρ ∈ coordSpan hb.dualBasis
    rw [heq]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))
  have hinf_le : Metric.infDist Φ (coordSpan hb.dualBasis : Set _) ≤
      Metric.infDist φ (coordSpan b.dualBasis : Set _) := by
    rw [Metric.le_infDist ⟨0, (coordSpan b.dualBasis).zero_mem⟩]
    intro ψ hψ
    refine (Metric.infDist_le_dist_of_mem (hpre_span ψ hψ)).trans ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    have heval : (Φ - ψ.comp ρ) f = (φ - ψ) (ρ f) := rfl
    rw [heval, ← hρ_norm f]
    exact (φ - ψ).le_opNorm (ρ f)
  dsimp only
  rw [limsup_tailDualNorm_eq_infDist hb.dualBasis]
  have hle := le_csSup (bddAbove_shrinkingModulus_set b.dualBasis) ⟨φ, hφ_ball, rfl⟩
  dsimp only at hle
  rw [limsup_tailDualNorm_eq_infDist b.dualBasis] at hle
  exact hinf_le.trans hle

/-- Conditional weak-noncompactness upper bound for a shrinking Schauder basis:
`wck_X(B_X) ≤ (K + 1)^2 bc₂(b)`. -/
theorem weakClusterNoncompactness_le_add_one_sq_mul_bcModulus2_of_isShrinking
    {b : SchauderBasis ℝ X} (hb : b.IsShrinking) :
    NormedSpace.weakClusterNoncompactness ℝ X (Metric.closedBall 0 1) ≤
      (basisConstant b + 1) ^ 2 * bcModulus2 b := by
  have hK_le : basisConstant hb.dualBasis ≤ basisConstant b :=
    isShrinking_dualBasis_basisConstant_le hb
  have hK'_nn : 0 ≤ basisConstant hb.dualBasis + 1 := by
    linarith [basisConstant_pos hb.dualBasis]
  calc NormedSpace.weakClusterNoncompactness ℝ X (Metric.closedBall 0 1)
      = NormedSpace.weakClusterNoncompactness ℝ (StrongDual ℝ X) (Metric.closedBall 0 1) :=
        (NormedSpace.weakClusterNoncompactness_closedBall_strongDual_eq ℝ X).symm
    _ ≤ (basisConstant hb.dualBasis + 1) *
          Metric.directedHausdorffDist
            (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1)
            (coordSpan hb.dualBasis : Set (StrongDual ℝ (StrongDual ℝ X))) :=
        weakClusterNoncompactness_le_add_one_mul_directedHausdorffDist_of_isBoundedlyComplete
          hb.isBoundedlyComplete_dualBasis
    _ ≤ (basisConstant hb.dualBasis + 1) *
          ((basisConstant hb.dualBasis + 1) * shrinkingModulus hb.dualBasis) :=
        mul_le_mul_of_nonneg_left
          (directedHausdorffDist_le_add_one_mul_shrinkingModulus hb.dualBasis) hK'_nn
    _ = (basisConstant hb.dualBasis + 1) ^ 2 * shrinkingModulus hb.dualBasis := by ring
    _ ≤ (basisConstant b + 1) ^ 2 * shrinkingModulus b.dualBasis :=
        mul_le_mul (pow_le_pow_left₀ hK'_nn (by linarith) 2)
          (isShrinking_dualBasis_shrinkingModulus_le hb)
          (shrinkingModulus_nonneg hb.dualBasis) (by positivity)
    _ ≤ (basisConstant b + 1) ^ 2 * bcModulus2 b :=
        mul_le_mul_of_nonneg_left (dualBasis_shrinkingModulus_le_bcModulus2 b) (by positivity)

end ReflexivitySchauder

/-! ### Quantitative Reflexivity Bounds for Unconditional Schauder Bases (Theorems 5.3–5.4) -/

section ReflexivityUnconditional

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  (b : UnconditionalSchauderBasis ℕ ℝ X)

/-- Quantitative `c_0`- and `ℓ_1`-embedding chain for a Banach space with an unconditional basis
`b` containing no closed subspace isomorphic to `ℓ_1`:
`wck_X(B_X) / (K_u^3 K (K + 1)^2) ≤ α_{c_0}(X) ≤ α_{ℓ_1}(X*) ≤ wck_X(B_X)`. -/
theorem weakClusterNoncompactness_isoEmbedMeasure_c0_bounds_of_no_lp_one
    (hl1 : ∀ M : Submodule ℝ X, IsClosed (M : Set X) → IsEmpty (M ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1)) :
    NormedSpace.weakClusterNoncompactness ℝ X (Metric.closedBall 0 1) /
        (b.unconditionalConstant ^ 3 * basisConstant b.toSchauderBasis *
          (basisConstant b.toSchauderBasis + 1) ^ 2) ≤ isoEmbedMeasure ℝ C₀(ℕ, ℝ) X ∧
    isoEmbedMeasure ℝ C₀(ℕ, ℝ) X ≤
      isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (StrongDual ℝ X) ∧
    isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (StrongDual ℝ X) ≤
      NormedSpace.weakClusterNoncompactness ℝ X (Metric.closedBall 0 1) := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 1) := nontrivial_lp_one_real
  have : TopologicalSpace.SeparableSpace X := b.separableSpace
  have hKu : 0 < b.unconditionalConstant := unconditionalConstant_pos b
  have hK : 0 < basisConstant b.toSchauderBasis := basisConstant_pos b.toSchauderBasis
  have hα0 : isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X = 0 :=
    isoEmbedMeasure_eq_zero_iff_forall_isClosed_isEmpty.mpr hl1
  have hsh0 : shrinkingModulus b.toSchauderBasis = 0 := by
    refine le_antisymm ?_ (shrinkingModulus_nonneg b.toSchauderBasis)
    simpa only [hα0, mul_zero] using
      shrinkingModulus_le_unconditionalConstant_mul_isoEmbedMeasure_lp_one b
  have hsh := (shrinkingModulus_eq_zero_iff b.toSchauderBasis).mp hsh0
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    calc NormedSpace.weakClusterNoncompactness ℝ X (Metric.closedBall 0 1)
        ≤ (basisConstant b.toSchauderBasis + 1) ^ 2 * bcModulus2 b.toSchauderBasis :=
          weakClusterNoncompactness_le_add_one_sq_mul_bcModulus2_of_isShrinking hsh
      _ ≤ (basisConstant b.toSchauderBasis + 1) ^ 2 *
            (basisConstant b.toSchauderBasis * bcModulus1 b.toSchauderBasis) :=
          mul_le_mul_of_nonneg_left ((bcModulus2_le_bcModulus3 b.toSchauderBasis).trans
            (bcModulus3_le_basisConstant_mul_bcModulus1 b.toSchauderBasis)) (by positivity)
      _ ≤ (basisConstant b.toSchauderBasis + 1) ^ 2 * (basisConstant b.toSchauderBasis *
            (b.unconditionalConstant ^ 3 * isoEmbedMeasure ℝ C₀(ℕ, ℝ) X)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (bcModulus1_le_unconditionalConstant_pow_three_mul_isoEmbedMeasure_c0 b) hK.le)
            (by positivity)
      _ = isoEmbedMeasure ℝ C₀(ℕ, ℝ) X *
            (b.unconditionalConstant ^ 3 * basisConstant b.toSchauderBasis *
              (basisConstant b.toSchauderBasis + 1) ^ 2) := by ring
  · exact isoEmbedMeasure_zeroAtInfty_eq_complEmbedMeasure.trans_le
      ((complEmbedMeasure_le_strongDual.trans
        complEmbedMeasure_strongDual_le_isoEmbedMeasure).trans_eq
        (isoEmbedMeasure_congr_left (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ)).symm)
  · exact isoEmbedMeasure_lp_one_le_weakClusterNoncompactness.trans_eq
      (NormedSpace.weakClusterNoncompactness_closedBall_strongDual_eq ℝ X)

/-- Quantitative `ℓ_1`-embedding bounds for a Banach space with an unconditional basis `b`
containing no closed subspace isomorphic to `c_0`:
`wck_X(B_X) / (K_u (K + 1)^2) ≤ α_{ℓ_1}(X) ≤ wck_X(B_X)`. -/
theorem weakClusterNoncompactness_isoEmbedMeasure_lp_one_bounds_of_no_c0
    (hc0 : ∀ M : Submodule ℝ X, IsClosed (M : Set X) → IsEmpty (M ≃L[ℝ] C₀(ℕ, ℝ))) :
    NormedSpace.weakClusterNoncompactness ℝ X (Metric.closedBall 0 1) /
        (b.unconditionalConstant * (basisConstant b.toSchauderBasis + 1) ^ 2) ≤
      isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X ∧
    isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X ≤
      NormedSpace.weakClusterNoncompactness ℝ X (Metric.closedBall 0 1) := by
  have : Nontrivial C₀(ℕ, ℝ) := nontrivial_c0_real
  have hKu : 0 < b.unconditionalConstant := unconditionalConstant_pos b
  have hK : 0 < basisConstant b.toSchauderBasis := basisConstant_pos b.toSchauderBasis
  have hα0 : isoEmbedMeasure ℝ C₀(ℕ, ℝ) X = 0 :=
    isoEmbedMeasure_eq_zero_iff_forall_isClosed_isEmpty.mpr hc0
  have hbc1_0 : bcModulus1 b.toSchauderBasis = 0 :=
    le_antisymm (by simpa only [hα0, mul_zero] using
      bcModulus1_le_unconditionalConstant_pow_three_mul_isoEmbedMeasure_c0 b)
      (bcModulus1_nonneg b.toSchauderBasis)
  have hbc := (bcModulus1_eq_zero_iff b.toSchauderBasis).mp hbc1_0
  have hwck_le :=
    weakClusterNoncompactness_le_add_one_mul_directedHausdorffDist_of_isBoundedlyComplete hbc
  refine ⟨?_, isoEmbedMeasure_lp_one_le_weakClusterNoncompactness⟩
  rw [div_le_iff₀ (by positivity)]
  calc NormedSpace.weakClusterNoncompactness ℝ X (Metric.closedBall 0 1)
      ≤ (basisConstant b.toSchauderBasis + 1) *
          Metric.directedHausdorffDist (Metric.closedBall (0 : StrongDual ℝ X) 1)
            (coordSpan b.toSchauderBasis : Set (StrongDual ℝ X)) := hwck_le
    _ ≤ (basisConstant b.toSchauderBasis + 1) *
          ((basisConstant b.toSchauderBasis + 1) * shrinkingModulus b.toSchauderBasis) :=
        mul_le_mul_of_nonneg_left
          (directedHausdorffDist_le_add_one_mul_shrinkingModulus b.toSchauderBasis) (by positivity)
    _ ≤ (basisConstant b.toSchauderBasis + 1) * ((basisConstant b.toSchauderBasis + 1) *
          (b.unconditionalConstant * isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (shrinkingModulus_le_unconditionalConstant_mul_isoEmbedMeasure_lp_one b) (by positivity))
          (by positivity)
    _ = isoEmbedMeasure ℝ (lp (fun _ : ℕ ↦ ℝ) 1) X *
          (b.unconditionalConstant * (basisConstant b.toSchauderBasis + 1) ^ 2) := by ring

/-- Unconditional bidual non-separability sandwich for a Banach space `X` with an unconditional
basis `b`: `wck_X(B_X) / (K_u^3 K (K + 1)^2) ≤ sep(B_{X**}) ≤ wk_X(B_X)`. -/
theorem nonseparability_bidual_bounds :
    NormedSpace.weakClusterNoncompactness ℝ X (Metric.closedBall 0 1) /
        (b.unconditionalConstant ^ 3 * basisConstant b.toSchauderBasis *
          (basisConstant b.toSchauderBasis + 1) ^ 2) ≤
      Metric.nonseparability (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1) ∧
    Metric.nonseparability (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1) ≤
      NormedSpace.weakNoncompactness ℝ X (Metric.closedBall 0 1) := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 1) := nontrivial_lp_one_real
  have : TopologicalSpace.SeparableSpace X := b.separableSpace
  refine ⟨?_, ?_⟩
  · rcases isoEmbedMeasure_lp_one_eq_zero_or_one (X := X) with h0 | h1
    · have hl1 := isoEmbedMeasure_eq_zero_iff_forall_isClosed_isEmpty.mp h0
      obtain ⟨hlow, hmid, -⟩ :=
        weakClusterNoncompactness_isoEmbedMeasure_c0_bounds_of_no_lp_one b hl1
      exact (hlow.trans hmid).trans
        (isoEmbedMeasure_lp_one_le_nonseparability_strongDual (X := StrongDual ℝ X))
    · have hsep1 : (1 : ℝ) ≤
          Metric.nonseparability (Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) 1) :=
        h1.symm.trans_le (isoEmbedMeasure_lp_one_le_nonseparability_strongDual.trans
          (Metric.nonseparability_closedBall_le_strongDual (𝕜 := ℝ) (E := StrongDual ℝ X)))
      have hK1 : 1 ≤ basisConstant b.toSchauderBasis := one_le_basisConstant b.toSchauderBasis
      have hden1 : 1 ≤ b.unconditionalConstant ^ 3 * basisConstant b.toSchauderBasis *
          (basisConstant b.toSchauderBasis + 1) ^ 2 :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_unconditionalConstant b)) hK1)
          (one_le_pow₀ (by linarith))
      have hdiv1 : NormedSpace.weakClusterNoncompactness ℝ X (Metric.closedBall 0 1) /
          (b.unconditionalConstant ^ 3 * basisConstant b.toSchauderBasis *
            (basisConstant b.toSchauderBasis + 1) ^ 2) ≤ 1 :=
        (div_le_one (by linarith)).mpr
          ((NormedSpace.weakClusterNoncompactness_closedBall_zero_one_le_one ℝ X).trans hden1)
      exact hdiv1.trans hsep1
  · rw [NormedSpace.weakNoncompactness_closedBall_zero_one_eq]
    have hsep_range :
        TopologicalSpace.IsSeparable (Set.range (NormedSpace.inclusionInDoubleDual ℝ X)) := by
      rw [← Set.image_univ]
      exact (TopologicalSpace.IsSeparable.of_separableSpace Set.univ).image
        (NormedSpace.inclusionInDoubleDual ℝ X).continuous
    exact Metric.nonseparability_le_directedHausdorffDist_of_isSeparable
      Metric.isBounded_closedBall hsep_range (Set.range_nonempty _)

end ReflexivityUnconditional

end

end Papers.arxiv_2104_06497
