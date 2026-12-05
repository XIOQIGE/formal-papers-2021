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

public import Papers.arxiv_2104_06497.BoundedCompleteness
public import Papers.arxiv_2104_06497.ShrinkingCore

/-!
# Primal–Dual Quantitative Duality (`sh` vs `bc₂`)

This module formalizes Theorems 4.5 and 4.6 in Section 4 of Chen, Kania, and Ruan,
*Quantifying shrinking and boundedly complete bases* (`arXiv:2104.06497v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Theorem 4.5 (`\label{4.5}`)**: for a real Banach space `X` with a Schauder basis `b` of
   basis constant `K`, we prove
   `sh(b*) ≤ bc₂(b) ≤ 2 K^2 sh(b*)`.
2. **Theorem 4.6 (`\label{4.6}`)**: for a real Banach space `X` with a Schauder basis `b` of
   basis constant `K`, we prove
   `bc₂(b*) / (2 K) ≤ sh(b) ≤ K bc₂(b*)`.

## Main declarations (in `Papers.«arxiv-2104.06497»`)

* `dualBasis_shrinkingModulus_le_bcModulus2`,
  `bcModulus2_le_two_mul_basisConstant_sq_mul_dualBasis_shrinkingModulus`,
  `dualBasis_shrinkingModulus_bcModulus2_bounds`.
* `div_two_mul_basisConstant_mul_dualBasis_bcModulus2_le_shrinkingModulus`,
  `shrinkingModulus_le_basisConstant_mul_dualBasis_bcModulus2`,
  `dualBasis_bcModulus2_shrinkingModulus_bounds`.

## Source correspondence

* `arXiv:2104.06497v1`, Section 4 (Theorems 4.5 and 4.6, lines 559–621):
  - `\label{4.5}`: `dualBasis_shrinkingModulus_le_bcModulus2`,
    `bcModulus2_le_two_mul_basisConstant_sq_mul_dualBasis_shrinkingModulus`,
    `dualBasis_shrinkingModulus_bcModulus2_bounds`.
  - `\label{4.6}`:
    `div_two_mul_basisConstant_mul_dualBasis_bcModulus2_le_shrinkingModulus`,
    `shrinkingModulus_le_basisConstant_mul_dualBasis_bcModulus2`,
    `dualBasis_bcModulus2_shrinkingModulus_bounds`.
-/

public section

namespace Papers.arxiv_2104_06497

noncomputable section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal

/-! ### Private Helpers on Tail Norms, Cauchy Moduli, and Dual Partial Sums -/

section PrivateHelpers

private lemma le_of_forall_pos_lt {a b : ℝ} (hb : 0 ≤ b) (h : ∀ c > 0, c < a → c ≤ b) : a ≤ b := by
  by_contra! hlt
  have hc0 : 0 < (b + a) / 2 := by linarith
  have hlt' : (b + a) / 2 < a := by linarith
  linarith [h ((b + a) / 2) hc0 hlt']

private lemma exists_Ico_gt_of_lt_cauchyModulus {E : Type*} [SeminormedAddCommGroup E]
    {v : ℕ → E} (hbdd : Bornology.IsBounded (Set.range fun n ↦ ∑ i ∈ Finset.range n, v i))
    {c : ℝ} (hc0 : 0 < c)
    (hlt : c < cauchyModulus (fun n ↦ ∑ i ∈ Finset.range n, v i)) (N : ℕ) :
    ∃ p ≥ N, ∃ q > p, c < ‖∑ i ∈ Finset.Ico p q, v i‖ := by
  obtain ⟨k, hk_mono, hk_gt⟩ :=
    exists_strictMono_norm_sum_Ico_gt_of_lt_cauchyModulus hbdd hc0 hlt
  exact ⟨k (2 * N), (Nat.le_mul_of_pos_left N zero_lt_two).trans (hk_mono.id_le (2 * N)),
    k (2 * N + 1), hk_mono (Nat.lt_succ_self (2 * N)), hk_gt N⟩

private lemma tendsto_tailDualNorm_limsup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : SchauderBasis ℝ E) (g : StrongDual ℝ E) :
    Tendsto (tailDualNorm b g) atTop (𝓝 (Filter.limsup (tailDualNorm b g) atTop)) := by
  rw [limsup_tailDualNorm_eq_infDist]
  exact tendsto_tailDualNorm_infDist_coordSpan b g

private lemma limsup_tailDualNorm_le_tailDualNorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b : SchauderBasis ℝ E) (g : StrongDual ℝ E) (N : ℕ) :
    Filter.limsup (tailDualNorm b g) atTop ≤ tailDualNorm b g N := by
  refine le_of_tendsto (tendsto_tailDualNorm_limsup b g) ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  exact tailDualNorm_antitone b g hm

private lemma exists_finite_block_of_lt_limsup_tailDualNorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b : SchauderBasis ℝ E) {g : StrongDual ℝ E} {c : ℝ}
    (hlt : c < Filter.limsup (tailDualNorm b g) atTop) (N : ℕ) :
    ∃ M > N, ∃ u : E, ‖u‖ ≤ 1 ∧ c < |g u| ∧
      ∑ i ∈ Finset.Ico N M, b.coord i u • b i = u := by
  have htail_gt : c < ‖g.comp (tailSpan b N).subtypeL‖ := by
    rw [← tailDualNorm_def]
    exact hlt.trans_le (limsup_tailDualNorm_le_tailDualNorm b g N)
  obtain ⟨⟨z0, hz2⟩, hz_lt, hz_gt⟩ :=
    (g.comp (tailSpan b N).subtypeL).exists_lt_apply_of_lt_opNorm htail_gt
  have hz0_lt : ‖z0‖ < 1 := hz_lt
  have hgz_gt : c < |g z0| := by
    simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Real.norm_eq_abs]
      using hz_gt
  rw [tailSpan_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hz2
  let δ : ℝ := min (1 - ‖z0‖) ((|g z0| - c) / (‖g‖ + 1))
  have hδ_pos : 0 < δ :=
    lt_min (sub_pos.mpr hz0_lt) (div_pos (sub_pos.mpr hgz_gt) (by positivity))
  obtain ⟨u, hu_span, huz⟩ := Metric.mem_closure_iff.mp hz2 δ hδ_pos
  have hu_norm : ‖u‖ ≤ 1 := by
    have hd : ‖u - z0‖ < 1 - ‖z0‖ := by
      rw [← dist_eq_norm, dist_comm]; exact huz.trans_le (min_le_left _ _)
    calc ‖u‖ = ‖z0 + (u - z0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖z0‖ + ‖u - z0‖ := norm_add_le _ _
      _ ≤ 1 := by linarith
  have hu_g : c < |g u| := by
    have hd : ‖z0 - u‖ < (|g z0| - c) / (‖g‖ + 1) := by
      rw [← dist_eq_norm]; exact huz.trans_le (min_le_right _ _)
    have hdiff : |g z0| - |g u| ≤ ‖g‖ * ‖z0 - u‖ :=
      (abs_sub_abs_le_abs_sub _ _).trans
        (by rw [← map_sub, ← Real.norm_eq_abs]; exact g.le_opNorm _)
    have h1 : ‖g‖ * ‖z0 - u‖ < (‖g‖ + 1) * ((|g z0| - c) / (‖g‖ + 1)) :=
      (mul_le_mul_of_nonneg_left hd.le (norm_nonneg g)).trans_lt
        (mul_lt_mul_of_pos_right (lt_add_one ‖g‖) (div_pos (sub_pos.mpr hgz_gt) (by positivity)))
    have hne : (‖g‖ + 1) ≠ 0 := by positivity
    have h2 : (‖g‖ + 1) * ((|g z0| - c) / (‖g‖ + 1)) = |g z0| - c := by field_simp [hne]
    linarith
  have hprojN : b.proj N u = 0 := by
    have hmem : u ∈ LinearMap.ker (b.proj N).toLinearMap :=
      Submodule.span_le.mpr (by
        rintro _ ⟨i, hi, rfl⟩; simp [b.proj_apply_basis_mem, not_lt.mpr (show N ≤ i from hi)])
        hu_span
    exact hmem
  have hprojM : ∀ w ∈ Submodule.span ℝ (b '' {i : ℕ | N ≤ i}),
      ∃ M > N, ∀ m ≥ M, b.proj m w = w := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨i, hi, rfl⟩
      have hNi : N ≤ i := hi
      exact ⟨i + 1, by omega, fun m hm ↦ by simp [b.proj_apply_basis_mem, show i < m by omega]⟩
    | zero => exact ⟨N + 1, Nat.lt_succ_self N, fun _ _ ↦ map_zero _⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨M₁, hM₁, hw₁⟩ := ih₁; obtain ⟨M₂, hM₂, hw₂⟩ := ih₂
      exact ⟨max M₁ M₂, lt_of_lt_of_le hM₁ (le_max_left M₁ M₂), fun m hm ↦ by
        rw [map_add, hw₁ m ((le_max_left _ _).trans hm), hw₂ m ((le_max_right _ _).trans hm)]⟩
    | smul r _ _ ih =>
      obtain ⟨M, hM, hw'⟩ := ih
      exact ⟨M, hM, fun m hm ↦ by rw [map_smul, hw' m hm]⟩
  obtain ⟨M, hMN, huM⟩ := hprojM u hu_span
  refine ⟨M, hMN, u, hu_norm, hu_g, ?_⟩
  have hdiff : b.proj M u - b.proj N u = ∑ i ∈ Finset.Ico N M, b.coord i u • b i := by
    rw [b.proj_apply, b.proj_apply,
      ← Finset.sum_range_add_sum_Ico (fun i ↦ b.coord i u • b i) hMN.le, add_sub_cancel_left]
  rw [← hdiff, huM M le_rfl, hprojN, sub_zero]

private lemma isBounded_sum_coordSpanDual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (b : SchauderBasis ℝ X) (φ : StrongDual ℝ (coordSpan b)) :
    Bornology.IsBounded (Set.range fun n ↦ ∑ i ∈ Finset.range n, φ (b.dualBasis i) • b i) := by
  obtain ⟨Φ, hΦ_ext, hΦ_norm⟩ := exists_extension_norm_eq (coordSpan b) φ
  have hterm (i : ℕ) : φ (b.dualBasis i) = Φ (b.coord i) := by
    rw [← hΦ_ext (b.dualBasis i), b.coe_dualBasis_apply i]
  refine isBounded_iff_forall_norm_le.mpr ⟨basisConstant b * ‖φ‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  simp_rw [hterm, ← hΦ_norm]
  exact norm_sum_bidual_coord_smul_le b Φ n

private lemma evalDualCoordSpanEquiv_basis_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (b : SchauderBasis ℝ X) (i : ℕ) :
    evalDualCoordSpanEquiv b (b i) = b.dualBasis.dualBasis i := by
  apply Subtype.ext
  rw [coe_evalDualCoordSpanEquiv_apply, evalDualSpan_basis_eq_dualBasis_coord,
    b.dualBasis.coe_dualBasis_apply]

end PrivateHelpers

/-! ### Theorems 4.5 and 4.6: Primal–Dual Quantitative Duality (`sh` vs `bc₂`) -/

section PrimalDualDuality

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  (b : SchauderBasis ℝ X)

/-- First inequality of primal–dual bounded-completeness duality (Theorem 4.5):
`shrinkingModulus b.dualBasis ≤ bcModulus2 b`. -/
theorem dualBasis_shrinkingModulus_le_bcModulus2 :
    shrinkingModulus b.dualBasis ≤ bcModulus2 b := by
  have hne : (Metric.closedBall (0 : StrongDual ℝ (coordSpan b)) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  rw [shrinkingModulus_def, bcModulus2_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨φ, hφ, rfl⟩
  dsimp only
  let u : ℕ → X := fun n ↦ ∑ i ∈ Finset.range n, φ (b.dualBasis i) • b i
  have hbdd : Bornology.IsBounded (Set.range u) := isBounded_sum_coordSpanDual b φ
  refine (le_of_forall_pos_lt (cauchyModulus_nonneg u) fun c _ hc_lt ↦ ?_).trans
    (le_csSup (bddAbove_bcModulus2_set b) ⟨φ, hφ, rfl⟩)
  refine le_cauchyModulus_of_forall hbdd fun N ↦ ?_
  obtain ⟨M, hMN, g, hg_norm, hg_gt, hg_exp⟩ :=
    exists_finite_block_of_lt_limsup_tailDualNorm b.dualBasis hc_lt N
  refine ⟨M, hMN.le, N, le_rfl, ?_⟩
  have hdiff : u M - u N = ∑ i ∈ Finset.Ico N M, φ (b.dualBasis i) • b i := by
    dsimp only [u]
    rw [← Finset.sum_range_add_sum_Ico (fun i ↦ φ (b.dualBasis i) • b i) hMN.le,
      add_sub_cancel_left]
  have hpair : (g : StrongDual ℝ X) (u M - u N) = φ g := by
    rw [hdiff, map_sum]
    calc ∑ i ∈ Finset.Ico N M, (g : StrongDual ℝ X) (φ (b.dualBasis i) • b i)
        = ∑ i ∈ Finset.Ico N M, b.dualBasis.coord i g * φ (b.dualBasis i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [map_smul, smul_eq_mul, mul_comm, b.dualBasis_coord_apply]
      _ = φ (∑ i ∈ Finset.Ico N M, b.dualBasis.coord i g • b.dualBasis i) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      _ = φ g := by rw [hg_exp]
  calc c ≤ |φ g| := hg_gt.le
    _ = ‖(g : StrongDual ℝ X) (u M - u N)‖ := by rw [hpair, Real.norm_eq_abs]
    _ ≤ ‖(g : StrongDual ℝ X)‖ * ‖u M - u N‖ := (g : StrongDual ℝ X).le_opNorm _
    _ ≤ 1 * ‖u M - u N‖ :=
        mul_le_mul_of_nonneg_right (by simpa only [Submodule.norm_coe] using hg_norm)
          (norm_nonneg _)
    _ = ‖u M - u N‖ := one_mul _

/-- Second inequality of primal–dual bounded-completeness duality (Theorem 4.5):
`bcModulus2 b ≤ 2 * basisConstant b ^ 2 * shrinkingModulus b.dualBasis`. -/
theorem bcModulus2_le_two_mul_basisConstant_sq_mul_dualBasis_shrinkingModulus :
    bcModulus2 b ≤ 2 * basisConstant b ^ 2 * shrinkingModulus b.dualBasis := by
  have hne : (Metric.closedBall (0 : StrongDual ℝ (coordSpan b)) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hK : 0 < basisConstant b := basisConstant_pos b
  rw [bcModulus2_def, shrinkingModulus_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨φ, hφ, rfl⟩
  dsimp only
  let u : ℕ → X := fun n ↦ ∑ i ∈ Finset.range n, φ (b.dualBasis i) • b i
  have hbdd : Bornology.IsBounded (Set.range u) := isBounded_sum_coordSpanDual b φ
  have hlim_le := le_csSup (bddAbove_shrinkingModulus_set b.dualBasis) ⟨φ, hφ, rfl⟩
  have hlim_nn : 0 ≤ Filter.limsup (tailDualNorm b.dualBasis φ) atTop := by
    rw [limsup_tailDualNorm_eq_infDist]; exact Metric.infDist_nonneg
  refine (le_of_forall_pos_lt (mul_nonneg (by positivity) hlim_nn) fun c hc0 hc_lt ↦ ?_).trans
    (mul_le_mul_of_nonneg_left hlim_le (by positivity))
  have htail_low (N : ℕ) : c / (2 * basisConstant b ^ 2) ≤ tailDualNorm b.dualBasis φ N := by
    obtain ⟨p, hpN, q, hpq, hw_gt⟩ := exists_Ico_gt_of_lt_cauchyModulus hbdd hc0 hc_lt N
    let w : X := ∑ i ∈ Finset.Ico p q, φ (b.dualBasis i) • b i
    have heval_gt : c / basisConstant b < ‖evalDualSpan b w‖ :=
      ((div_lt_div_iff_of_pos_right hK).mpr hw_gt).trans_le
        (div_basisConstant_mul_norm_le_evalDualSpan b w)
    obtain ⟨f, hf_lt, hfw_gt⟩ := (evalDualSpan b w).exists_lt_apply_of_lt_opNorm heval_gt
    let h : coordSpan b := b.dualBasis.proj q f - b.dualBasis.proj p f
    have hh_sum : h = ∑ i ∈ Finset.Ico p q, b.dualBasis.coord i f • b.dualBasis i := by
      dsimp only [h]
      rw [b.dualBasis.proj_apply, b.dualBasis.proj_apply,
        ← Finset.sum_range_add_sum_Ico (fun i ↦ b.dualBasis.coord i f • b.dualBasis i) hpq.le,
        add_sub_cancel_left]
    have hh_mem : h ∈ tailSpan b.dualBasis N := by
      rw [hh_sum, tailSpan_def]
      exact Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun i hi ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hpN.trans (Finset.mem_Ico.mp hi).1, rfl⟩))
    have hh_norm : ‖h‖ ≤ 2 * basisConstant b := by
      have hp_le (m : ℕ) : ‖b.dualBasis.proj m f‖ ≤ basisConstant b :=
        ((b.dualBasis.proj m).le_opNorm f).trans ((mul_le_mul
          ((norm_proj_le_basisConstant b.dualBasis m).trans (dualBasis_basisConstant_le b))
          hf_lt.le (norm_nonneg _) hK.le).trans_eq (mul_one _))
      exact (norm_sub_le _ _).trans ((add_le_add (hp_le q) (hp_le p)).trans_eq (two_mul _).symm)
    have hφh : φ h = evalDualSpan b w f := by
      rw [hh_sum, evalDualSpan_apply]
      dsimp only [w]
      simp only [map_sum, map_smul, smul_eq_mul, b.dualBasis_coord_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have h1 : c / basisConstant b ≤ tailDualNorm b.dualBasis φ N * (2 * basisConstant b) :=
      calc c / basisConstant b ≤ ‖evalDualSpan b w f‖ := hfw_gt.le
        _ = ‖(φ.comp (tailSpan b.dualBasis N).subtypeL) ⟨h, hh_mem⟩‖ := by
            rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hφh]
        _ ≤ tailDualNorm b.dualBasis φ N * ‖(⟨h, hh_mem⟩ : tailSpan b.dualBasis N)‖ := by
            rw [tailDualNorm_def]
            exact (φ.comp (tailSpan b.dualBasis N).subtypeL).le_opNorm _
        _ ≤ tailDualNorm b.dualBasis φ N * (2 * basisConstant b) :=
            mul_le_mul_of_nonneg_left hh_norm (tailDualNorm_nonneg b.dualBasis φ N)
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ hK).mp h1,
      show tailDualNorm b.dualBasis φ N * (2 * basisConstant b) * basisConstant b =
        tailDualNorm b.dualBasis φ N * (2 * basisConstant b ^ 2) by ring]
  have hlim_ge := ge_of_tendsto' (tendsto_tailDualNorm_limsup b.dualBasis φ) htail_low
  have := (div_le_iff₀ (by positivity)).mp hlim_ge
  linarith

/-- Two-sided primal–dual comparison between `shrinkingModulus b.dualBasis` and `bcModulus2 b`
(Theorem 4.5): `sh(b*) ≤ bc₂(b) ≤ 2 K^2 sh(b*)`. -/
theorem dualBasis_shrinkingModulus_bcModulus2_bounds :
    shrinkingModulus b.dualBasis ≤ bcModulus2 b ∧
      bcModulus2 b ≤ 2 * basisConstant b ^ 2 * shrinkingModulus b.dualBasis :=
  ⟨dualBasis_shrinkingModulus_le_bcModulus2 b,
    bcModulus2_le_two_mul_basisConstant_sq_mul_dualBasis_shrinkingModulus b⟩

/-- First inequality of dual bounded-completeness vs primal shrinking duality (Theorem 4.6):
`bcModulus2 b.dualBasis / (2 * basisConstant b) ≤ shrinkingModulus b`. -/
theorem div_two_mul_basisConstant_mul_dualBasis_bcModulus2_le_shrinkingModulus :
    bcModulus2 b.dualBasis / (2 * basisConstant b) ≤ shrinkingModulus b := by
  have hK : 0 < basisConstant b := basisConstant_pos b
  have h2K : 0 < 2 * basisConstant b := by positivity
  rw [div_le_iff₀ h2K, mul_comm _ (2 * basisConstant b), bcModulus2_def]
  have hne : (Metric.closedBall (0 : StrongDual ℝ (coordSpan b.dualBasis)) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  dsimp only
  have hf_norm : ‖f‖ ≤ 1 :=
    (mem_closedBall_zero_iff (E := StrongDual ℝ (coordSpan b.dualBasis))).mp hf
  let J : X →L[ℝ] coordSpan b.dualBasis := evalDualCoordSpanEquiv b
  let g : StrongDual ℝ X := f.comp J
  have hg_ball : g ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ContinuousLinearMap.comp_apply]
    have hJx : ‖J x‖ = ‖evalDualSpan b x‖ := by
      rw [← Submodule.norm_coe (J x)]
      exact congrArg norm (coe_evalDualCoordSpanEquiv_apply b x)
    calc ‖f (J x)‖ ≤ ‖f‖ * ‖J x‖ := f.le_opNorm (J x)
      _ ≤ 1 * ‖evalDualSpan b x‖ :=
          mul_le_mul hf_norm hJx.le (norm_nonneg _) zero_le_one
      _ ≤ ‖x‖ := by rw [one_mul]; exact norm_evalDualSpan_le b x
  have hg_basis (i : ℕ) : g (b i) = f (b.dualBasis.dualBasis i) := by
    change f (evalDualCoordSpanEquiv b (b i)) = f (b.dualBasis.dualBasis i)
    rw [evalDualCoordSpanEquiv_basis_eq b i]
  have hlim_le : Filter.limsup (tailDualNorm b g) atTop ≤ shrinkingModulus b := by
    rw [shrinkingModulus_def]
    exact le_csSup (bddAbove_shrinkingModulus_set b) ⟨g, hg_ball, rfl⟩
  let v : ℕ → coordSpan b :=
    fun n ↦ ∑ i ∈ Finset.range n, f (b.dualBasis.dualBasis i) • b.dualBasis i
  have hbdd : Bornology.IsBounded (Set.range v) := isBounded_sum_coordSpanDual b.dualBasis f
  have hlim_nn : 0 ≤ Filter.limsup (tailDualNorm b g) atTop := by
    rw [limsup_tailDualNorm_eq_infDist]; exact Metric.infDist_nonneg
  refine (le_of_forall_pos_lt (mul_nonneg h2K.le hlim_nn) fun c hc0 hc_lt ↦ ?_).trans
    (mul_le_mul_of_nonneg_left hlim_le h2K.le)
  have htail_low (N : ℕ) : c / (2 * basisConstant b) ≤ tailDualNorm b g N := by
    obtain ⟨p, hpN, q, hpq, hw_gt⟩ := exists_Ico_gt_of_lt_cauchyModulus hbdd hc0 hc_lt N
    let F : StrongDual ℝ X := ∑ i ∈ Finset.Ico p q, g (b i) • b.coord i
    have hF_norm : c < ‖F‖ := by
      have h1 : (∑ i ∈ Finset.Ico p q, f (b.dualBasis.dualBasis i) • b.dualBasis i) =
          ∑ i ∈ Finset.Ico p q, g (b i) • b.dualBasis i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hg_basis]
      have hcoe : (coordSpan b).subtypeL
          (∑ i ∈ Finset.Ico p q, g (b i) • b.dualBasis i) = F := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [map_smul, Submodule.subtypeL_apply, b.coe_dualBasis_apply]
      rw [h1, ← Submodule.norm_coe] at hw_gt
      exact hw_gt.trans_eq (congrArg norm hcoe)
    obtain ⟨y, hy_lt, hy_gt⟩ := F.exists_lt_apply_of_lt_opNorm hF_norm
    let z : X := b.proj q y - b.proj p y
    have hz_sum : z = ∑ i ∈ Finset.Ico p q, b.coord i y • b i := by
      dsimp only [z]
      rw [b.proj_apply, b.proj_apply,
        ← Finset.sum_range_add_sum_Ico (fun i ↦ b.coord i y • b i) hpq.le, add_sub_cancel_left]
    have hz_mem : z ∈ tailSpan b N := by
      rw [hz_sum, tailSpan_def]
      exact Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun i hi ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hpN.trans (Finset.mem_Ico.mp hi).1, rfl⟩))
    have hz_norm : ‖z‖ ≤ 2 * basisConstant b := by
      have hp_le (m : ℕ) : ‖b.proj m y‖ ≤ basisConstant b :=
        ((b.proj m).le_opNorm y).trans
          ((mul_le_mul (norm_proj_le_basisConstant b m) hy_lt.le (norm_nonneg _) hK.le).trans_eq
            (mul_one _))
      exact (norm_sub_le _ _).trans ((add_le_add (hp_le q) (hp_le p)).trans_eq (two_mul _).symm)
    have hgz : g z = F y := by
      rw [hz_sum]
      dsimp only [F]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    refine (div_le_iff₀ h2K).mpr ?_
    calc c ≤ ‖F y‖ := hy_gt.le
      _ = ‖(g.comp (tailSpan b N).subtypeL) ⟨z, hz_mem⟩‖ := by
          rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hgz]
      _ ≤ tailDualNorm b g N * ‖(⟨z, hz_mem⟩ : tailSpan b N)‖ := by
          rw [tailDualNorm_def]; exact (g.comp (tailSpan b N).subtypeL).le_opNorm _
      _ ≤ tailDualNorm b g N * (2 * basisConstant b) :=
          mul_le_mul_of_nonneg_left hz_norm (tailDualNorm_nonneg b g N)
  have hlim_ge := ge_of_tendsto' (tendsto_tailDualNorm_limsup b g) htail_low
  have := (div_le_iff₀ h2K).mp hlim_ge
  linarith

/-- Second inequality of dual bounded-completeness vs primal shrinking duality (Theorem 4.6):
`shrinkingModulus b ≤ basisConstant b * bcModulus2 b.dualBasis`. -/
theorem shrinkingModulus_le_basisConstant_mul_dualBasis_bcModulus2 :
    shrinkingModulus b ≤ basisConstant b * bcModulus2 b.dualBasis := by
  have hK : 0 < basisConstant b := basisConstant_pos b
  have hne : (Metric.closedBall (0 : StrongDual ℝ X) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  rw [shrinkingModulus_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨g, hg, rfl⟩
  dsimp only
  have hg_norm : ‖g‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hg
  let J_inv : coordSpan b.dualBasis →L[ℝ] X := (evalDualCoordSpanEquiv b).symm
  let g' : StrongDual ℝ X := (basisConstant b)⁻¹ • g
  have hg'_norm : ‖g'‖ ≤ (basisConstant b)⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hK)]
    exact (mul_le_mul_of_nonneg_left hg_norm (inv_nonneg.mpr hK.le)).trans_eq (mul_one _)
  let f' : StrongDual ℝ (coordSpan b.dualBasis) := g'.comp J_inv
  have hf'_ball : f' ∈ Metric.closedBall (0 : StrongDual ℝ (coordSpan b.dualBasis)) 1 := by
    rw [mem_closedBall_zero_iff (E := StrongDual ℝ (coordSpan b.dualBasis))]
    exact (g'.opNorm_comp_le J_inv).trans
      ((mul_le_mul hg'_norm (norm_evalDualCoordSpanEquiv_symm_le b) (norm_nonneg J_inv)
        (inv_nonneg.mpr hK.le)).trans_eq (inv_mul_cancel₀ hK.ne'))
  have hf'_basis (i : ℕ) :
      f' (b.dualBasis.dualBasis i) = (basisConstant b)⁻¹ * g (b i) := by
    change g' (J_inv (b.dualBasis.dualBasis i)) = _
    rw [← evalDualCoordSpanEquiv_basis_eq b i]
    change g' ((evalDualCoordSpanEquiv b).symm (evalDualCoordSpanEquiv b (b i))) = _
    rw [(evalDualCoordSpanEquiv b).symm_apply_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  let v' : ℕ → coordSpan b :=
    fun n ↦ ∑ i ∈ Finset.range n, f' (b.dualBasis.dualBasis i) • b.dualBasis i
  have hbdd : Bornology.IsBounded (Set.range v') := isBounded_sum_coordSpanDual b.dualBasis f'
  have hv'_le_bc2 : cauchyModulus v' ≤ bcModulus2 b.dualBasis := by
    rw [bcModulus2_def]
    exact le_csSup (bddAbove_bcModulus2_set b.dualBasis) ⟨f', hf'_ball, rfl⟩
  refine (le_of_forall_pos_lt (mul_nonneg hK.le (cauchyModulus_nonneg v'))
    fun c _ hc_lt ↦ ?_).trans (mul_le_mul_of_nonneg_left hv'_le_bc2 hK.le)
  have hc_div_le : c / basisConstant b ≤ cauchyModulus v' := by
    refine le_cauchyModulus_of_forall hbdd fun N ↦ ?_
    obtain ⟨M, hMN, u, hu_norm, hu_gt, hu_exp⟩ :=
      exists_finite_block_of_lt_limsup_tailDualNorm b hc_lt N
    refine ⟨M, hMN.le, N, le_rfl, ?_⟩
    have hdiff : ((v' M - v' N : coordSpan b) : StrongDual ℝ X) =
        ∑ i ∈ Finset.Ico N M, ((basisConstant b)⁻¹ * g (b i)) • b.coord i := by
      have h1 : v' M - v' N =
          ∑ i ∈ Finset.Ico N M, ((basisConstant b)⁻¹ * g (b i)) • b.dualBasis i := by
        dsimp only [v']
        rw [← Finset.sum_range_add_sum_Ico
          (fun i ↦ f' (b.dualBasis.dualBasis i) • b.dualBasis i) hMN.le, add_sub_cancel_left]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hf'_basis]
      change (coordSpan b).subtypeL (v' M - v' N) = _
      rw [h1, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, Submodule.subtypeL_apply, b.coe_dualBasis_apply]
    have hpair : ((v' M - v' N : coordSpan b) : StrongDual ℝ X) u =
        (basisConstant b)⁻¹ * g u := by
      nth_rw 2 [← hu_exp]
      rw [hdiff, FunLike.coe_sum, Finset.sum_apply, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [FunLike.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]; ring
    calc c / basisConstant b = (basisConstant b)⁻¹ * c := div_eq_inv_mul c (basisConstant b)
      _ ≤ (basisConstant b)⁻¹ * |g u| :=
          mul_le_mul_of_nonneg_left hu_gt.le (inv_nonneg.mpr hK.le)
      _ = ‖((v' M - v' N : coordSpan b) : StrongDual ℝ X) u‖ := by
          rw [hpair, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hK)]
      _ ≤ ‖((v' M - v' N : coordSpan b) : StrongDual ℝ X)‖ * ‖u‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖v' M - v' N‖ * 1 := mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)
      _ = ‖v' M - v' N‖ := mul_one _
  have := (div_le_iff₀ hK).mp hc_div_le
  linarith

/-- Two-sided primal–dual comparison between `bcModulus2 b.dualBasis` and `shrinkingModulus b`
(Theorem 4.6): `bc₂(b*) / (2 K) ≤ sh(b) ≤ K bc₂(b*)`. -/
theorem dualBasis_bcModulus2_shrinkingModulus_bounds :
    bcModulus2 b.dualBasis / (2 * basisConstant b) ≤ shrinkingModulus b ∧
      shrinkingModulus b ≤ basisConstant b * bcModulus2 b.dualBasis :=
  ⟨div_two_mul_basisConstant_mul_dualBasis_bcModulus2_le_shrinkingModulus b,
    shrinkingModulus_le_basisConstant_mul_dualBasis_bcModulus2 b⟩

end PrimalDualDuality

end

end Papers.arxiv_2104_06497
