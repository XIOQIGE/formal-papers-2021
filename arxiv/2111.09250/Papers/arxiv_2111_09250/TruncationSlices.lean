module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.IntersectionBounds
public import Papers.arxiv_2111_09250.WellConditionedL

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Left-Slice and Universal Pattern Frobenius Bounds (`psdness.tex` §6.7)

Pure Frobenius-norm slice building blocks for `augTVert`:

- `bernoulliAverage_le_sqrt_sq`: Jensen / Cauchy–Schwarz inequality `E[f] ≤ √(E[f^2])`.
- `matOpNorm_indepProjMatrix_le_one`: `‖π‖ ≤ 1`.
- `augTVert_zero_eq_zero`: `augTVert n d D_V C 0 k p ω = 0`.
- `leftSlice`, `sparseLeftSlice`, `leftSlice_eq_sparseLeftSlice`,
  `sparseLeftSlice_zero_eq_indepProj`, `sparseLeftSlice_frob_bound`.
- `properVertsList_le_chainVertexExcessSum`: telescoping excess inequality along valid chains.
- `intersection_any_pattern_frob_single`: uniform Frobenius bound for every collapsed pattern
  (both core and high-excess) with exponential decay `B_v^{-E_sum}`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### General Bernoulli Expectation & Projector Norm Helpers -/

/-- Nonnegativity of `bernoulliAverage` for nonnegative functions on `p ∈ [0, 1]`. -/
theorem bernoulliAverage_nonneg_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : (ι → Bool) → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ Cslib.BitString.bernoulliAverage p f := by
  unfold Cslib.BitString.bernoulliAverage Cslib.BitString.bernoulliWeight
  refine Finset.sum_nonneg fun ω _ ↦ mul_nonneg ?_ (hf ω)
  exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith

/-- Jensen / Cauchy–Schwarz inequality for `bernoulliAverage`: for `0 ≤ p ≤ 1` and `f ≥ 0`,
`bernoulliAverage p f ≤ √(bernoulliAverage p (fun ω ↦ (f ω)^2))`. -/
theorem bernoulliAverage_le_sqrt_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : (ι → Bool) → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    Cslib.BitString.bernoulliAverage p f ≤
      Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦ (f ω) ^ 2) := by
  set μ := Cslib.BitString.bernoulliAverage p f
  have hμ_nn : 0 ≤ μ := bernoulliAverage_nonneg_of_nonneg hp0 hp1 hf
  rw [Real.le_sqrt hμ_nn (bernoulliAverage_nonneg_of_nonneg hp0 hp1 fun _ ↦ sq_nonneg _)]
  have hvar : 0 ≤ Cslib.BitString.bernoulliAverage p fun ω ↦ (f ω - μ) ^ 2 :=
    bernoulliAverage_nonneg_of_nonneg hp0 hp1 fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (f ω - μ) ^ 2) =
      fun ω ↦ ((f ω) ^ 2 + (-2 * μ) * f ω) + μ ^ 2 := by
    funext ω; ring
  rw [hexp, Cslib.BitString.bernoulliAverage_add, Cslib.BitString.bernoulliAverage_add,
    Cslib.BitString.bernoulliAverage_const_mul, Cslib.BitString.bernoulliAverage_const] at hvar
  linarith

/-- Operator norm of `indepProjMatrix n d ω` is at most `1`. -/
theorem matOpNorm_indepProjMatrix_le_one (n d : ℕ) (ω : NonDiagEdge n → Bool) :
    matOpNorm (indepProjMatrix n d ω) ≤ 1 := by
  rw [matOpNorm_le_iff _ (by norm_num)]
  intro x
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  have hval : (Matrix.toEuclideanLin (indepProjMatrix n d ω) x) S =
      indSetIndicator (edgesInside S.1) ω * x S := by
    change ((indepProjMatrix n d ω) *ᵥ x.ofLp) S = _
    simp [indepProjMatrix_eq_diagonal, Matrix.mulVec_diagonal]
  rw [hval, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
  have hc_le : |indSetIndicator (edgesInside S.1) ω| ≤ 1 := by
    rw [indSetIndicator_eq_ite]; split_ifs <;> norm_num
  have hsq : |indSetIndicator (edgesInside S.1) ω| ^ 2 ≤ 1 := by
    nlinarith [abs_nonneg (indSetIndicator (edgesInside S.1) ω)]
  nlinarith [sq_nonneg |x S|]

/-! ### Vanishing of `augTVert 0` and Left-Ribbon Slices -/

/-- `augTVert` vanishes identically at depth `j = 0`. -/
theorem augTVert_zero_eq_zero (n d D_V C : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    augTVert n d D_V C 0 k p ω = 0 := by
  classical
  simp only [augTVert_eq]
  refine Finset.sum_eq_zero fun x₀ hx₀ ↦ ?_
  obtain ⟨hprod, _, _, hgt⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ x₀).mp hx₀
  obtain ⟨hLc, hL'm⟩ := Finset.mem_product.mp hprod
  obtain ⟨hLm, hcm⟩ := Finset.mem_product.mp hLc
  obtain ⟨hnil, _, _⟩ := mem_validMidIntChainsSk.mp hcm
  have hLV : x₀.1.1.V.card ≤ D_V :=
    (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hLm).1).1).2.2.2
  have hL'V : x₀.2.V.card ≤ D_V :=
    (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL'm).1).1).2.2.2
  rw [hnil] at hgt
  simp only [List.map_nil, properVertsWith_nil] at hgt
  omega

/-- Unconditioned left-ribbon slice of `validLeftMidSkeletons` with `|V| - |B| = r`. -/
@[expose] noncomputable def leftSlice (n d D_V r : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := by
  classical
  exact ∑ L₀ ∈ (validLeftMidSkeletons n d D_V).filter (fun L₀ ↦ L₀.V.card - L₀.B.card = r),
    (AugRibbon.mFactor p L₀ * ribbonCoeff k p L₀) • (augLeftOfMid L₀).subMatrix d p ω

/-- Sum formula for `leftSlice`. -/
theorem leftSlice_eq (n d D_V r : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    leftSlice n d D_V r k p ω =
      ∑ L₀ ∈ (validLeftMidSkeletons n d D_V).filter (fun L₀ ↦ L₀.V.card - L₀.B.card = r),
        (AugRibbon.mFactor p L₀ * ribbonCoeff k p L₀) • (augLeftOfMid L₀).subMatrix d p ω := by
  classical
  unfold leftSlice
  exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- Sparse conditioned left-ribbon slice of `augLeftSet` with `|V| - |B| = r`. -/
@[expose] noncomputable def sparseLeftSlice (n d D_V r : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := by
  classical
  exact ∑ U ∈ (augLeftSet n d D_V).filter (fun U ↦ U.IsSparse 9 ∧ U.V.card - U.B.card = r),
    leftCondWeight n d D_V k p U • U.subMatrix d p ω

/-- On any locally `7`-sparse graph `ω`, `leftSlice r = sparseLeftSlice r`. -/
theorem leftSlice_eq_sparseLeftSlice {n d D_V r : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ω : NonDiagEdge n → Bool} (hsparse : IsLocallySparse D_V 7 ω) :
    leftSlice n d D_V r k p ω = sparseLeftSlice n d D_V r k p ω := by
  classical
  unfold leftSlice sparseLeftSlice
  let 𝒮_r : Finset (AugRibbon n) := (augLeftSet n d D_V).filter fun R ↦ R.V.card - R.B.card = r
  have hLHS : ∑ L₀ ∈ (validLeftMidSkeletons n d D_V).filter (fun L₀ ↦ L₀.V.card - L₀.B.card = r),
        (AugRibbon.mFactor p L₀ * ribbonCoeff k p L₀) • (augLeftOfMid L₀).subMatrix d p ω =
      ∑ R ∈ 𝒮_r, stdWeight k p R • R.subMatrix d p ω := by
    refine Finset.sum_bij (fun L₀ _ ↦ augLeftOfMid L₀) ?_ ?_ ?_ ?_
    · intro L₀ hL₀
      obtain ⟨hLm, hr⟩ := Finset.mem_filter.mp hL₀
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hLm, hr⟩
    · intro L₁ _ L₂ _ hEq; exact congrArg AugRibbon.toRibbon hEq
    · intro R hR
      obtain ⟨hRm, hr⟩ := Finset.mem_filter.mp hR
      obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp hRm
      exact ⟨L₀, Finset.mem_filter.mpr ⟨hL₀, hr⟩, rfl⟩
    · intro L₀ _; rfl
  have hRHS : ∑ U ∈ (augLeftSet n d D_V).filter (fun U ↦ U.IsSparse 9 ∧ U.V.card - U.B.card = r),
        leftCondWeight n d D_V k p U • U.subMatrix d p ω =
      ∑ U ∈ 𝒮_r.filter (AugRibbon.IsSparse 9),
        leftCondWeight n d D_V k p U • U.subMatrix d p ω := by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext U; simp only [𝒮_r, Finset.mem_filter]; tauto
  rw [hLHS, hRHS]
  let vabs := 𝒮_r.image AugRibbon.vab
  rw [← Finset.sum_fiberwise_of_maps_to (s := 𝒮_r) (t := vabs) (g := AugRibbon.vab)
      (fun R hR ↦ Finset.mem_image_of_mem _ hR),
    ← Finset.sum_fiberwise_of_maps_to (s := 𝒮_r.filter (AugRibbon.IsSparse 9)) (t := vabs)
      (g := AugRibbon.vab) (fun U hU ↦ Finset.mem_image_of_mem _ (Finset.mem_filter.mp hU).1)]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  obtain ⟨R₀, hR₀, hvEq⟩ := Finset.mem_image.mp hv
  have hv_card : v.1.card - v.2.2.card = r := by
    rw [← hvEq]; exact (Finset.mem_filter.mp hR₀).2
  have hfib_eq : 𝒮_r.filter (fun R ↦ R.vab = v) =
      (augLeftSet n d D_V).filter fun R ↦ R.vab = v := by
    ext R; simp only [𝒮_r, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      have hV : R.V = v.1 := congrArg Prod.fst h2
      have hB : R.B = v.2.2 := congrArg (fun z ↦ z.2.2) h2
      rw [hV, hB]; exact hv_card
  have hfib_sp : (𝒮_r.filter (AugRibbon.IsSparse 9)).filter (fun U ↦ U.vab = v) =
      ((augLeftSet n d D_V).filter fun R ↦ R.vab = v).filter (AugRibbon.IsSparse 9) := by
    rw [← hfib_eq]; ext U; simp only [Finset.mem_filter]; tauto
  rw [hfib_eq, hfib_sp]
  have hcond := condition_family_eq (d := d) (s_base := 7) (s_res := 2) (Keep := KeepLeft)
    hp0 hp1 hsparse (stdWeight k p) (𝒮 := (augLeftSet n d D_V).filter fun R ↦ R.vab = v)
    fun R hR ↦ by
      obtain ⟨hRm, hRv⟩ := Finset.mem_filter.mp hR
      obtain ⟨hp, hV, hne, hres⟩ := augLeftSet_valid hRm
      exact ⟨hp, hV, hne, fun F hF ↦ ⟨(hres F hF).1, fun E' hE' hFE' ↦
        Finset.mem_filter.mpr ⟨(hres F hF).2 E' hE' hFE', hRv⟩⟩⟩
  rw [hcond]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  have hUv := (Finset.mem_filter.mp (Finset.mem_filter.mp hU).1).2
  congr 1
  exact condWeight_filter_vab 7 2 KeepLeft p (augLeftSet n d D_V) (stdWeight k p)
    (fun R hR ↦ (augLeftSet_valid hR).1) v hUv

/-- For `L₀ ∈ validLeftMidSkeletons`, `|V| - |B| = 0` iff `L₀.IsTrivial`. -/
private lemma left_sub_B_eq_zero_iff_isTrivial {n d D_V : ℕ} {L₀ : Ribbon n}
    (hL₀ : L₀ ∈ validLeftMidSkeletons n d D_V) :
    L₀.V.card - L₀.B.card = 0 ↔ L₀.IsTrivial := by
  classical
  obtain ⟨hL₀v, hL₀sk⟩ := Finset.mem_filter.mp hL₀
  have hL₀L := (Finset.mem_filter.mp hL₀v).2
  constructor
  · intro h0
    have hVle : L₀.V.card ≤ L₀.B.card := by omega
    have hVB : L₀.V = L₀.B := (Finset.eq_of_subset_of_card_le L₀.hB hVle).symm
    have hBmvs : IsMinVertexSep L₀.simpleGraph L₀.A L₀.B L₀.B := (hL₀L.2.1 L₀.B L₀.hB).mpr rfl
    have hBA : L₀.B.card ≤ L₀.A.card := by
      rw [hBmvs.2]; exact mvsCard_le_left L₀.simpleGraph L₀.A L₀.B
    have hVA : L₀.V = L₀.A := (Finset.eq_of_subset_of_card_le L₀.hA (hVB.symm ▸ hBA)).symm
    have hE0 : L₀.E = 0 := Multiset.eq_zero_of_forall_notMem fun e he ↦ by
      have he_mid : e ∈ L₀.midEdges := hL₀sk.2 ▸ Multiset.mem_toFinset.mpr he
      exact (Finset.mem_filter.mp he_mid).2.1 fun x hx ↦ hVA ▸ L₀.hE e he x hx
    exact ⟨hVA, hVB, hE0⟩
  · rintro ⟨_, hVB, _⟩; rw [hVB, Nat.sub_self]

/-- The `r = 0` sparse left slice equals `indepProjMatrix n d ω` whenever `d ≤ D_V`. -/
theorem sparseLeftSlice_zero_eq_indepProj {n d D_V : ℕ} (hd : d ≤ D_V) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) :
    sparseLeftSlice n d D_V 0 k p ω = indepProjMatrix n d ω := by
  classical
  unfold sparseLeftSlice
  have hfilt : (augLeftSet n d D_V).filter (fun U ↦ U.IsSparse 9 ∧ U.V.card - U.B.card = 0) =
      (augLeftSet n d D_V).filter fun U ↦ U.IsSparse 9 ∧ U.toRibbon.IsTrivial := by
    ext U; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hUm, hsp, h0⟩
      obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp hUm
      exact ⟨Finset.mem_image_of_mem _ hL₀, hsp, (left_sub_B_eq_zero_iff_isTrivial hL₀).mp h0⟩
    · rintro ⟨hUm, hsp, htr⟩
      obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp hUm
      exact ⟨Finset.mem_image_of_mem _ hL₀, hsp, (left_sub_B_eq_zero_iff_isTrivial hL₀).mpr htr⟩
  rw [hfilt]
  set 𝒮_triv := (augLeftSet n d D_V).filter fun U ↦ U.IsSparse 9 ∧ U.toRibbon.IsTrivial
  have hfib := Finset.sum_fiberwise_of_maps_to (s := 𝒮_triv) (t := Finset.range (d + 1))
    (g := fun R ↦ R.B.card) (fun R hR ↦ by
      obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hR).1
      have hBd := (mem_properRibbonsLe.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hL₀).1).1).2.2.1
      exact Finset.mem_range.mpr (by change L₀.B.card < d + 1; omega))
    (fun R ↦ leftCondWeight n d D_V k p R • R.subMatrix d p ω)
  rw [← hfib, indepProjMatrix_eq_sum_card]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfilt_j : 𝒮_triv.filter (fun R ↦ R.B.card = j) =
      (augLeftSet n d D_V).filter fun R ↦ R.IsSparse 9 ∧ R.toRibbon.IsTrivial ∧ R.B.card = j := by
    ext R; simp only [𝒮_triv, Finset.mem_filter]; tauto
  rw [hfilt_j]
  have hw1 : ∀ R ∈ (augLeftSet n d D_V).filter
        (fun R ↦ R.IsSparse 9 ∧ R.toRibbon.IsTrivial ∧ R.B.card = j),
      leftCondWeight n d D_V k p R • R.subMatrix d p ω = R.subMatrix d p ω := by
    intro R hR
    obtain ⟨hRm, _, ⟨hVA, hVB, hE0⟩, _⟩ := Finset.mem_filter.mp hR
    obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp hRm
    have hAd := (mem_properRibbonsLe.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp hL₀).1).1).2.1
    have hL₀eq : L₀ = trivialRibbon L₀.V := Ribbon.ext rfl hE0 hVA.symm hVB.symm
    rw [hL₀eq, leftCondWeight_trivial hd k p ⟨L₀.V, hVA.symm ▸ hAd⟩, one_smul]
  rw [Finset.sum_congr rfl hw1]
  exact (Finset.sum_congr (by ext R; simp) fun _ _ ↦ rfl).trans
    (sum_trivial_augLeft_eq_indepProjMatrixCard hd p ω)

/-- Pointwise Frobenius bound for ANY nontrivial `9`-sparse left ribbon with `|V| - |B| = r ≥ 1`
(covering both core and high-excess regimes uniformly). -/
private lemma left_any_frob_single {n d D_V C r : ℕ} {k p M_m B_v : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 4 ≤ C) (hr : 1 ≤ r)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hBv_ge1 : 1 ≤ B_v)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (h8_sqrt : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1)
    (hdecay : B_v * (80 ^ 2 * (M_m ^ 2 * 2 * Real.sqrt ((2 * d : ℕ) : ℝ) * cBase d C *
        (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)))) ≤ 1)
    {R : AugRibbon n} (hR : R ∈ augLeftSet n d D_V) (hRsp : R.IsSparse 9)
    (hrEq : R.V.card - R.B.card = r) :
    let α := AugShape.ofRibbon R
    let wR := leftCondWeight n d D_V k p R
    |wR| * Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
      Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ))) /
      (Fintype.card α.autGroup : ℝ) ≤
      (B_v ^ (-(r : ℝ)) * (B_v ^ ((d : ℝ) / 2) * (Real.sqrt 2 * (n : ℝ)) ^ d)) /
        cFunction d D_V C 10 α := by
  classical
  intro α wR
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hBc_ge1 : (1 : ℝ) ≤ cBase d C := cBase_ge_one hd hC
  have hBc_pos : (0 : ℝ) < cBase d C := by linarith
  obtain ⟨L₀, hL₀m, rfl⟩ := Finset.mem_image.mp hR
  obtain ⟨hL₀v, hL₀sk⟩ := Finset.mem_filter.mp hL₀m
  obtain ⟨hL₀p, hL₀L⟩ := Finset.mem_filter.mp hL₀v
  obtain ⟨_, hAd, hBd, _⟩ := mem_properRibbonsLe.mp hL₀p
  have hRperm : (augLeftOfMid L₀).IsPermissible := augLeftOfMid_isPermissible hL₀L hL₀sk
  have hα_perm : α.IsPermissibleShape d := ofRibbon_isPermissibleShape_of_left hL₀m
  have hα_disj := ofRibbon_disj_F_Q hRperm
  have hα_iso : α.isolatedVerts = ∅ := ofRibbon_isolatedVerts_empty hRperm
  have hα_sp10 : α.IsSparse 10 := by
    have hsp9 : α.IsSparse 9 := (ofRibbon_isSparse (s := 9) (augLeftOfMid L₀)).mpr hRsp
    simp only [AugShape.isSparse_iff] at hsp9 ⊢; omega
  have hnab_pos : 1 ≤ α.nonABVerts.card := by
    rw [ofRibbon_nonABVerts_card]
    have hVB_lt : (augLeftOfMid L₀).B.card < (augLeftOfMid L₀).V.card := by omega
    have hne : ((augLeftOfMid L₀).V \ (augLeftOfMid L₀).B).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h0
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h0); omega
    obtain ⟨x, hx⟩ := hne
    have hx' := Finset.mem_sdiff.mp hx
    exact Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx'.1, fun h ↦
      hx'.2 (Finset.mem_inter.mp h).2⟩⟩
  set r_ex : ℕ :=
    if C * d < α.nonABVerts.card ∧ α.nonABVerts.card + C * d < α.E.card
    then α.E.card - α.nonABVerts.card - C * d else 0
  have hc_pos : 0 < cFunction d D_V C 10 α := cFunction_pos hd hDV (by omega) α
  have hc_le : cFunction d D_V C 10 α ≤
      40 * (cBase d C) ^ α.vertexExcess * (8 * (D_V : ℝ)) ^ r_ex := by
    dsimp only [r_ex]
    split_ifs with hhi
    · exact cFunction_le_high (D_V := D_V) hd hC hα_perm hhi.1 hhi.2
    · rw [pow_zero, mul_one]
      have hcore : α.nonABVerts.card ≤ C * d ∨ α.E.card ≤ α.nonABVerts.card + C * d := by
        by_contra h; push Not at h; exact hhi ⟨h.1, h.2⟩
      exact cFunction_le_core hd hC hα_perm hα_sp10 hnab_pos hcore
  have hedge_lb : r_ex + α.v ≤ α.E.card + 2 * d := by
    dsimp only [r_ex]
    split_ifs with hhi
    · have hnab : α.nonABVerts.card = α.v - (α.U ∩ α.V).card := by
        simp only [AugShape.nonABVerts_eq]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hUV_le_v : (α.U ∩ α.V).card ≤ α.v := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (α.U ∩ α.V)
      have hUV_le_d : (α.U ∩ α.V).card ≤ d :=
        (Finset.card_le_card Finset.inter_subset_left).trans hα_perm.2.1
      have hdCd : d ≤ C * d := Nat.le_mul_of_pos_left d (by omega)
      omega
    · have hlb : (α.v : ℤ) - (α.U.card : ℤ) + (α.V.card : ℤ) - (α.U.card : ℤ) ≤
          (α.E.card : ℤ) - ((α.sepEdges α.U).card : ℤ) :=
        ofRibbon_left_edge_lb (R := augLeftOfMid L₀) hL₀L (T := α.U) (isVertexSep_left _ _ _)
      have hUd : α.U.card ≤ d := hα_perm.2.1
      omega
  have hw_ge_half : (1 / 2 : ℝ) ≤ α.vertexExcess := by
    have h1 : (1 : ℝ) ≤ (α.nonABVerts.card : ℝ) := by exact_mod_cast hnab_pos
    linarith [α.vertexExcess_ge.2]
  have hw_ge_r : (r : ℝ) - (d : ℝ) / 2 ≤ α.vertexExcess := by
    have hv_eq : α.v = (augLeftOfMid L₀).V.card := by
      have h := ofRibbon_map_univ (augLeftOfMid L₀)
      have hc := congrArg Finset.card h
      simpa [Finset.card_map, Fintype.card_fin] using hc
    have hV_eq : α.V.card = (augLeftOfMid L₀).B.card := ofRibbon_V_card (augLeftOfMid L₀)
    have hV_le_v : α.V.card ≤ α.v := by
      simpa [Fintype.card_fin] using Finset.card_le_univ α.V
    have hr_α : α.v - α.V.card = r := by omega
    have hUd : (α.U.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hα_perm.2.1
    have hrR : (r : ℝ) = (α.v : ℝ) - (α.V.card : ℝ) := by
      rw [← hr_α, Nat.cast_sub hV_le_v]
    simp only [AugShape.vertexExcess_eq]
    push_cast; linarith
  have hBv_ex : B_v ^ (-α.vertexExcess) ≤ B_v ^ (-(r : ℝ)) * B_v ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add (by linarith : 0 < B_v)]
    exact Real.rpow_le_rpow_of_exponent_le hBv_ge1 (by linarith)
  have hfrob := frobenius_permissible_decay (n := n) (d := d) (D_SoS := d)
    hn hd hp0 hp12 hk α hα_perm hα_disj.1 hα_iso
  have hstd_nn : 0 ≤ stdWeight k p (augLeftOfMid L₀) := by
    simp only [stdWeight_eq, AugRibbon.mFactor_eq, ribbonCoeff_eq]; positivity
  have hwR_le : |wR| ≤ 2 * stdWeight k p (augLeftOfMid L₀) := by
    have hdiff := leftCondWeight_sub_abs_le (k := k) hp0 hp12 h8 hR hRsp
    rw [abs_of_nonneg hstd_nn] at hdiff
    have h1 : |wR| - stdWeight k p (augLeftOfMid L₀) ≤ |wR - stdWeight k p (augLeftOfMid L₀)| := by
      simpa [abs_of_nonneg hstd_nn] using
        abs_sub_abs_le_abs_sub wR (stdWeight k p (augLeftOfMid L₀))
    nlinarith
  have hm_le : AugRibbon.mFactor p L₀ ≤ M_m ^ (2 * α.vertexExcess) := by
    have h1 := AugRibbon.mFactor_le (D_SoS := d) hp0.le hp1 L₀ hAd hBd
    have hnab : ((L₀.V \ (L₀.A ∩ L₀.B)).card : ℝ) ≤ 2 * α.vertexExcess := by
      have h2 : (L₀.V \ (L₀.A ∩ L₀.B)).card = α.nonABVerts.card := by
        rw [ofRibbon_nonABVerts_card]; rfl
      rw [h2]; linarith [α.vertexExcess_ge.2]
    exact h1.trans ((Real.rpow_le_rpow (by positivity) hMm (Nat.cast_nonneg _)).trans
      (Real.rpow_le_rpow_of_exponent_le hMm_ge1 hnab))
  have hcoeff_eq : ribbonCoeff k p L₀ =
      (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card := by
    simp only [ribbonCoeff_eq]; rw [ofRibbon_vertexExcess, ofRibbon_E_card]; rfl
  have hsqrt_pos : 0 < Real.sqrt (p / (1 - p)) := Real.sqrt_pos.mpr (div_pos hp0 h1p)
  have hsqrt_le_1 : Real.sqrt (p / (1 - p)) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one h1p]; linarith
  have hsqrt_le_2p : Real.sqrt (p / (1 - p)) ≤ Real.sqrt (2 * p) := by
    refine Real.sqrt_le_sqrt ?_; rw [div_le_iff₀ h1p]
    calc p = 2 * p * (1 / 2) := by ring
      _ ≤ 2 * p * (1 - p) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hEp_le : (Real.sqrt (p / (1 - p))) ^ ((α.E.card : ℤ) - (α.v : ℤ)) ≤
      (Real.sqrt (2 * p)) ^ r_ex * ((1 - p) / p) ^ d := by
    set m : ℕ := α.E.card + 2 * d - α.v
    have hm_ge : r_ex ≤ m := by omega
    have hz : ((α.E.card : ℤ) - (α.v : ℤ)) = (m : ℤ) - (2 * d : ℤ) := by omega
    rw [hz, zpow_sub₀ hsqrt_pos.ne', zpow_natCast,
      show (2 * d : ℤ) = ((2 * d : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, div_eq_mul_inv, ← inv_pow, ← Real.sqrt_inv, inv_div, pow_mul,
      Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_of_le_one hsqrt_pos.le hsqrt_le_1 hm_ge).trans
        (pow_le_pow_left₀ hsqrt_pos.le hsqrt_le_2p _)) (by positivity)
  have hUV_half : ((α.U.card + α.V.card : ℕ) : ℝ) / 2 ≤ (d : ℝ) := by
    have : α.U.card + α.V.card ≤ 2 * d := by have := hα_perm.2.1; have := hα_perm.2.2.1; omega
    have hR : ((α.U.card + α.V.card : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast this
    linarith
  have hnp_UV : (Real.sqrt ((n : ℝ) * p)) ^ (((α.U.card + α.V.card : ℕ) : ℝ) / 2) ≤
      (Real.sqrt ((n : ℝ) * p)) ^ d := by
    have hge1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * p) := Real.one_le_sqrt.mpr hnp_ge1
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hge1 hUV_half
  have hnp_1p : (Real.sqrt ((n : ℝ) * p)) ^ d * ((1 - p) / p) ^ d ≤ (n : ℝ) ^ d := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have h1 : (1 - p) / p ≤ 1 / p := div_le_div_of_nonneg_right (by linarith) hp0.le
    have h2 : Real.sqrt ((n : ℝ) * p) * (1 / p) ≤ (n : ℝ) := by
      rw [mul_one_div, div_le_iff₀ hp0]
      have hsq : (Real.sqrt ((n : ℝ) * p)) ^ 2 ≤ ((n : ℝ) * p) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; nlinarith
      exact le_of_sq_le_sq hsq (by positivity)
    exact (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans h2
  have h2_v : (Real.sqrt 2) ^ α.v ≤ (2 : ℝ) ^ α.vertexExcess * (Real.sqrt 2) ^ d := by
    have hv_eq : (α.v : ℝ) = α.vertexExcess + ((α.U.card + α.V.card : ℕ) : ℝ) / 2 := by
      simp only [AugShape.vertexExcess_eq]; ring
    have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    rw [← Real.rpow_natCast (Real.sqrt 2), hv_eq, Real.rpow_add (by positivity)]
    have h1 : (Real.sqrt 2) ^ α.vertexExcess ≤ (2 : ℝ) ^ α.vertexExcess :=
      Real.rpow_le_rpow (by positivity) (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
        (by linarith)
    have h2 : (Real.sqrt 2) ^ (((α.U.card + α.V.card : ℕ) : ℝ) / 2) ≤ (Real.sqrt 2) ^ d := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hsq2_ge1 hUV_half
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hint_le : (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ (Finset.univ \ (α.U ∪ α.V)).card ≤
      (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ α.vertexExcess := by
    have hge1 : (1 : ℝ) ≤ Real.sqrt ((2 * d : ℕ) : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ 2 * d by omega))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hge1 (card_interior_le_vertexExcess α)
  have haut_pos : (0 : ℝ) < (Fintype.card α.autGroup : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨(1 : α.autGroup)⟩)
  rw [le_div_iff₀ hc_pos]
  have h8_pow : (8 * (D_V : ℝ)) ^ r_ex * (Real.sqrt (2 * p)) ^ r_ex ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) h8_sqrt
  have h80_pow : (80 : ℝ) ≤ ((80 : ℝ) ^ 2) ^ α.vertexExcess := by
    calc (80 : ℝ) = ((80 : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ ((80 : ℝ) ^ 2) ^ α.vertexExcess :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hw_ge_half
  have hcomb_w : B_v ^ α.vertexExcess * ((80 : ℝ) ^ 2) ^ α.vertexExcess *
        M_m ^ (2 * α.vertexExcess) * (2 : ℝ) ^ α.vertexExcess *
        (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ α.vertexExcess * (cBase d C) ^ α.vertexExcess *
        (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess ≤ 1 := by
    have hMm2 : M_m ^ (2 * α.vertexExcess) = (M_m ^ 2) ^ α.vertexExcess := by
      rw [← Real.rpow_natCast M_m 2, ← Real.rpow_mul (by positivity)]; simp only [Nat.cast_ofNat]
    rw [hMm2, ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_one (by positivity) ?_ (by linarith)
    linarith
  set S_tr : ℝ := Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
    Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ)))
  have hfrob_step : |wR| * S_tr / (Fintype.card α.autGroup : ℝ) ≤
      2 * M_m ^ (2 * α.vertexExcess) *
        ((k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess *
          (Real.sqrt ((n : ℝ) * p)) ^ (((α.U.card + α.V.card : ℕ) : ℝ) / 2) *
          (Real.sqrt (p / (1 - p))) ^ ((α.E.card : ℤ) - (α.v : ℤ)) *
          (Real.sqrt 2) ^ α.v *
          (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ (Finset.univ \ (α.U ∪ α.V)).card) := by
    calc |wR| * S_tr / (Fintype.card α.autGroup : ℝ)
        ≤ (2 * stdWeight k p (augLeftOfMid L₀)) * S_tr / (Fintype.card α.autGroup : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hwR_le (Real.sqrt_nonneg _))
            haut_pos.le
      _ = 2 * AugRibbon.mFactor p L₀ *
            (((k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card) *
              S_tr / (Fintype.card α.autGroup : ℝ)) := by
          simp only [stdWeight_eq]; rw [show (augLeftOfMid L₀).toRibbon = L₀ from rfl,
            hcoeff_eq]; ring
      _ ≤ 2 * M_m ^ (2 * α.vertexExcess) * _ := by
          have hm_nn : 0 ≤ AugRibbon.mFactor p L₀ := by simp only [AugRibbon.mFactor_eq]; positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hm_le (by norm_num)) hfrob
            (by positivity) (by positivity)
  have hBv_cancel : B_v ^ (-α.vertexExcess) * B_v ^ α.vertexExcess = 1 := by
    rw [← Real.rpow_add (by linarith : 0 < B_v), neg_add_cancel, Real.rpow_zero]
  calc |wR| * S_tr / (Fintype.card α.autGroup : ℝ) * cFunction d D_V C 10 α
      ≤ (2 * M_m ^ (2 * α.vertexExcess) *
          ((k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess *
            (Real.sqrt ((n : ℝ) * p)) ^ (((α.U.card + α.V.card : ℕ) : ℝ) / 2) *
            (Real.sqrt (p / (1 - p))) ^ ((α.E.card : ℤ) - (α.v : ℤ)) *
            (Real.sqrt 2) ^ α.v *
            (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ (Finset.univ \ (α.U ∪ α.V)).card)) *
        (40 * (cBase d C) ^ α.vertexExcess * (8 * (D_V : ℝ)) ^ r_ex) :=
        mul_le_mul hfrob_step hc_le hc_pos.le (by positivity)
    _ ≤ (2 * M_m ^ (2 * α.vertexExcess) *
          ((k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess *
            (Real.sqrt ((n : ℝ) * p)) ^ d *
            ((Real.sqrt (2 * p)) ^ r_ex * ((1 - p) / p) ^ d) *
            ((2 : ℝ) ^ α.vertexExcess * (Real.sqrt 2) ^ d) *
            (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ α.vertexExcess)) *
        (40 * (cBase d C) ^ α.vertexExcess * (8 * (D_V : ℝ)) ^ r_ex) := by gcongr
    _ = ((80 : ℝ) * M_m ^ (2 * α.vertexExcess) * (2 : ℝ) ^ α.vertexExcess *
          (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ α.vertexExcess * (cBase d C) ^ α.vertexExcess *
          (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess) *
        ((8 * (D_V : ℝ)) ^ r_ex * (Real.sqrt (2 * p)) ^ r_ex) *
        ((Real.sqrt 2) ^ d * ((Real.sqrt ((n : ℝ) * p)) ^ d * ((1 - p) / p) ^ d)) := by ring
    _ ≤ (((80 : ℝ) ^ 2) ^ α.vertexExcess * M_m ^ (2 * α.vertexExcess) *
          (2 : ℝ) ^ α.vertexExcess * (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ α.vertexExcess *
          (cBase d C) ^ α.vertexExcess *
          (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess) *
        ((8 * (D_V : ℝ)) ^ r_ex * (Real.sqrt (2 * p)) ^ r_ex) *
        ((Real.sqrt 2) ^ d * (n : ℝ) ^ d) := by gcongr
    _ = B_v ^ (-α.vertexExcess) *
        (B_v ^ α.vertexExcess * ((80 : ℝ) ^ 2) ^ α.vertexExcess * M_m ^ (2 * α.vertexExcess) *
          (2 : ℝ) ^ α.vertexExcess * (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ α.vertexExcess *
          (cBase d C) ^ α.vertexExcess *
          (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess) *
        ((8 * (D_V : ℝ)) ^ r_ex * (Real.sqrt (2 * p)) ^ r_ex) *
        (Real.sqrt 2 * (n : ℝ)) ^ d := by
        rw [mul_pow (Real.sqrt 2) (n : ℝ) d]
        calc _ = (B_v ^ (-α.vertexExcess) * B_v ^ α.vertexExcess) *
            (((80 : ℝ) ^ 2) ^ α.vertexExcess * M_m ^ (2 * α.vertexExcess) *
              (2 : ℝ) ^ α.vertexExcess * (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ α.vertexExcess *
              (cBase d C) ^ α.vertexExcess *
              (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess) *
            ((8 * (D_V : ℝ)) ^ r_ex * (Real.sqrt (2 * p)) ^ r_ex) *
            ((Real.sqrt 2) ^ d * (n : ℝ) ^ d) := by rw [hBv_cancel, one_mul]
          _ = _ := by ring
    _ ≤ (B_v ^ (-(r : ℝ)) * B_v ^ ((d : ℝ) / 2)) * 1 * 1 * (Real.sqrt 2 * (n : ℝ)) ^ d := by
        have h1 : B_v ^ (-α.vertexExcess) *
              (B_v ^ α.vertexExcess * ((80 : ℝ) ^ 2) ^ α.vertexExcess *
                M_m ^ (2 * α.vertexExcess) * (2 : ℝ) ^ α.vertexExcess *
                (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ α.vertexExcess * (cBase d C) ^ α.vertexExcess *
                (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess) ≤
            (B_v ^ (-(r : ℝ)) * B_v ^ ((d : ℝ) / 2)) * 1 :=
          mul_le_mul hBv_ex hcomb_w (by positivity) (by positivity)
        have h2 := mul_le_mul h1 h8_pow (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = B_v ^ (-(r : ℝ)) * (B_v ^ ((d : ℝ) / 2) * (Real.sqrt 2 * (n : ℝ)) ^ d) := by ring

/-- **Frobenius bound for `sparseLeftSlice r` (`1 ≤ r ≤ D_V`)**:
`√(E[tr(L_r L_rᵀ)]) ≤ (1 / 10) * B_v^{-r} * (B_v^{d/2} * (√2 * n)^d)`. -/
theorem sparseLeftSlice_frob_bound {n d D_V C r : ℕ} {k p M_m B_v : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 4 ≤ C) (hr : 1 ≤ r)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hBv_ge1 : 1 ≤ B_v)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (h8_sqrt : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1)
    (hdecay : B_v * (80 ^ 2 * (M_m ^ 2 * 2 * Real.sqrt ((2 * d : ℕ) : ℝ) * cBase d C *
        (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)))) ≤ 1) :
    Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
      Matrix.trace (sparseLeftSlice n d D_V r k p ω * (sparseLeftSlice n d D_V r k p ω)ᵀ)) ≤
      (1 / 10 : ℝ) * (B_v ^ (-(r : ℝ)) * (B_v ^ ((d : ℝ) / 2) * (Real.sqrt 2 * (n : ℝ)) ^ d)) := by
  classical
  have hp1 : p < 1 := by linarith
  let 𝒮_r : Finset (AugRibbon n) :=
    (augLeftSet n d D_V).filter fun U ↦ U.IsSparse 9 ∧ U.V.card - U.B.card = r
  have h𝒮_inv : ∀ (σ : Equiv.Perm (Fin n)) (R : AugRibbon n), R.mapPerm σ ∈ 𝒮_r ↔ R ∈ 𝒮_r := by
    intro σ R
    have hsp : (R.mapPerm σ).IsSparse 9 ↔ R.IsSparse 9 := by
      simp only [AugRibbon.isSparse_iff, AugRibbon.mapPerm_nonABEdges, AugRibbon.mapPerm_nonABVerts,
        Finset.card_map]
    have hcard : (R.mapPerm σ).V.card - (R.mapPerm σ).B.card = R.V.card - R.B.card := by
      simp
    simp only [𝒮_r, Finset.mem_filter, mem_augLeftSet_mapPerm σ, hsp, hcard]
  let orbits := 𝒮_r.image fun R ↦ (AugShape.ofRibbon R).ribbons n
  have horb_ne : ∀ O : {x // x ∈ orbits}, O.1.Nonempty := fun O ↦ by
    obtain ⟨R, _, hEq⟩ := Finset.mem_image.mp O.2
    exact ⟨R, hEq ▸ AugShape.mem_ofRibbon_ribbons R⟩
  let rep : {x // x ∈ orbits} → AugRibbon n := fun O ↦ AugShape.orbitRep O.1 (horb_ne O)
  let shp : {x // x ∈ orbits} → AugShape := fun O ↦ AugShape.ofRibbon (rep O)
  let wt : {x // x ∈ orbits} → ℝ := fun O ↦
    leftCondWeight n d D_V k p (rep O) / (Fintype.card (shp O).autGroup : ℝ)
  have hrep_mem : ∀ O : {x // x ∈ orbits}, rep O ∈ 𝒮_r := fun O ↦ by
    obtain ⟨R₁, hR₁, hEq⟩ := Finset.mem_image.mp O.2
    have hmem : rep O ∈ (AugShape.ofRibbon R₁).ribbons n := hEq ▸ AugShape.orbitRep_mem (horb_ne O)
    have h1 := AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₁) (AugShape.canonEmbed R₁)
    rw [AugShape.ofRibbon_embed R₁] at h1
    rw [h1] at hmem
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hmem
    exact hσ ▸ (h𝒮_inv σ R₁).mpr hR₁
  have horb_eq : ∀ O : {x // x ∈ orbits}, (shp O).ribbons n = O.1 := fun O ↦ by
    obtain ⟨R₁, _, hEq⟩ := Finset.mem_image.mp O.2
    have hmem : rep O ∈ (AugShape.ofRibbon R₁).ribbons n := hEq ▸ AugShape.orbitRep_mem (horb_ne O)
    have h1 := AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₁) (AugShape.canonEmbed R₁)
    rw [AugShape.ofRibbon_embed R₁] at h1
    rw [h1] at hmem
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hmem
    exact ((AugShape.ofRibbon_ribbons_eq_iff R₁ (rep O)).mpr ⟨σ, hσ⟩).symm.trans hEq
  have hshp_noniso : ∀ O₁ O₂ : {x // x ∈ orbits}, (shp O₁).IsIso (shp O₂) → O₁ = O₂ := by
    intro O₁ O₂ hiso; by_contra hne
    have hneVal : (shp O₁).ribbons n ≠ (shp O₂).ribbons n := by
      rw [horb_eq O₁, horb_eq O₂]; exact fun h ↦ hne (Subtype.ext h)
    exact ofRibbon_noniso_of_orbit_ne hneVal hiso
  have hshp_inj : Function.Injective shp := fun O₁ O₂ hEq ↦
    hshp_noniso O₁ O₂ (hEq ▸ ⟨AugShape.Iso.refl _⟩)
  have hshp_perm : ∀ O : {x // x ∈ orbits}, (shp O).IsPermissibleShape d := fun O ↦ by
    obtain ⟨L₀, hL₀, hEq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hrep_mem O)).1
    simpa only [shp, ← hEq] using ofRibbon_isPermissibleShape_of_left hL₀
  have hshp_nt : ∀ O : {x // x ∈ orbits},
      1 ≤ (shp O).nonABVerts.card ∧ (shp O).nonABVerts.card ≤ D_V := fun O ↦ by
    obtain ⟨hRm, _, hrEq⟩ := Finset.mem_filter.mp (hrep_mem O)
    obtain ⟨L₀, hL₀, hEq⟩ := Finset.mem_image.mp hRm
    have hVle := (mem_properRibbonsLe.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp hL₀).1).1).2.2.2
    refine ⟨?_, ?_⟩
    · rw [ofRibbon_nonABVerts_card]
      have hne : ((rep O).V \ (rep O).B).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro h0
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h0); omega
      obtain ⟨x, hx⟩ := hne
      exact Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hx).1, fun h ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp h).2⟩⟩
    · rw [ofRibbon_nonABVerts_card]
      have hle : (rep O).nonABVerts.card ≤ (rep O).V.card := Finset.card_le_card Finset.sdiff_subset
      have hVeq : (rep O).V = L₀.V := by rw [← hEq]; rfl
      rw [hVeq] at hle; exact hle.trans hVle
  have hcollapse : ∀ ω : NonDiagEdge n → Bool,
      sparseLeftSlice n d D_V r k p ω =
        ∑ O ∈ orbits.attach, wt O • (shp O).subGraphMatrix n d p ω := fun ω ↦ by
    unfold sparseLeftSlice
    change ∑ R ∈ 𝒮_r, leftCondWeight n d D_V k p R • R.subMatrix d p ω = _
    have hfib := Finset.sum_fiberwise_of_maps_to (s := 𝒮_r) (t := orbits)
      (g := fun R ↦ (AugShape.ofRibbon R).ribbons n) (fun R hR ↦ Finset.mem_image_of_mem _ hR)
      (fun R ↦ leftCondWeight n d D_V k p R • R.subMatrix d p ω)
    rw [← hfib, ← Finset.sum_attach orbits]
    refine Finset.sum_congr rfl fun O _ ↦ ?_
    have hfilt :
        𝒮_r.filter (fun R ↦ (AugShape.ofRibbon R).ribbons n = O.1) = (shp O).ribbons n := by
      ext R; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨_, hEq⟩; rw [horb_eq O, ← hEq]; exact AugShape.mem_ofRibbon_ribbons R
      · intro hR
        rw [AugShape.ribbons_eq_perm_orbit (shp O) (AugShape.canonEmbed (rep O)),
          AugShape.ofRibbon_embed (rep O)] at hR
        obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR
        refine ⟨(h𝒮_inv σ (rep O)).mpr (hrep_mem O), ?_⟩
        exact ((AugShape.ofRibbon_ribbons_eq_iff (rep O) _).mpr ⟨σ, rfl⟩).symm.trans (horb_eq O)
    rw [hfilt]
    have hconst : ∀ R ∈ (shp O).ribbons n,
        leftCondWeight n d D_V k p R • R.subMatrix d p ω =
          leftCondWeight n d D_V k p (rep O) • R.subMatrix d p ω := fun R hR ↦ by
      rw [AugShape.ribbons_eq_perm_orbit (shp O) (AugShape.canonEmbed (rep O)),
        AugShape.ofRibbon_embed (rep O)] at hR
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR
      rw [leftCondWeight_mapPerm]
    rw [Finset.sum_congr rfl hconst, ← Finset.smul_sum,
      (shp O).subGraphMatrix_eq_card_aut_smul_sum_ribbons n d p ω, smul_smul]
    have haut_ne : (Fintype.card (shp O).autGroup : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
    dsimp only [wt]; rw [div_mul_cancel₀ _ haut_ne]
  have hsum_inv_c : ∑ O ∈ orbits.attach, (cFunction d D_V C 10 (shp O))⁻¹ ≤ 1 / 10 := by
    have hinj : Set.InjOn shp (orbits.attach : Set {x // x ∈ orbits}) := fun _ _ _ _ h ↦ hshp_inj h
    rw [← Finset.sum_image (f := fun α ↦ (cFunction d D_V C 10 α)⁻¹) hinj]
    exact sum_inv_cFunction_le hd hDV hC (by omega) (orbits.attach.image shp)
      (fun α hα ↦ by obtain ⟨O, _, rfl⟩ := Finset.mem_image.mp hα; exact hshp_perm O)
      (fun α hα β hβ hi ↦ by
        obtain ⟨O₁, _, rfl⟩ := Finset.mem_image.mp hα
        obtain ⟨O₂, _, rfl⟩ := Finset.mem_image.mp hβ
        exact congrArg shp (hshp_noniso O₁ O₂ hi))
      (fun α hα ↦ by obtain ⟨O, _, rfl⟩ := Finset.mem_image.mp hα; exact hshp_nt O)
  have hfrob2 := frobenius_trick_second_part (Ω := NonDiagEdge n → Bool)
    (w := fun ω ↦ Cslib.BitString.bernoulliWeight p ω)
    (fun ω ↦ by
      unfold Cslib.BitString.bernoulliWeight
      exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith)
    orbits.attach (fun O ω ↦ wt O • (shp O).subGraphMatrix n d p ω)
  have htr_eq : Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (sparseLeftSlice n d D_V r k p ω * (sparseLeftSlice n d D_V r k p ω)ᵀ)) =
      ∑ ω : NonDiagEdge n → Bool, Cslib.BitString.bernoulliWeight p ω *
        Matrix.trace ((∑ O ∈ orbits.attach, wt O • (shp O).subGraphMatrix n d p ω) *
          (∑ O ∈ orbits.attach, wt O • (shp O).subGraphMatrix n d p ω)ᵀ) := by
    unfold Cslib.BitString.bernoulliAverage
    refine Finset.sum_congr rfl fun ω _ ↦ by dsimp only; rw [hcollapse ω]
  rw [htr_eq]
  have hsum_le : ∑ O ∈ orbits.attach, Real.sqrt (∑ ω : NonDiagEdge n → Bool,
        Cslib.BitString.bernoulliWeight p ω *
          Matrix.trace ((wt O • (shp O).subGraphMatrix n d p ω) *
            (wt O • (shp O).subGraphMatrix n d p ω)ᵀ)) ≤
      (1 / 10 : ℝ) * (B_v ^ (-(r : ℝ)) * (B_v ^ ((d : ℝ) / 2) * (Real.sqrt 2 * (n : ℝ)) ^ d)) := by
    set B := B_v ^ (-(r : ℝ)) * (B_v ^ ((d : ℝ) / 2) * (Real.sqrt 2 * (n : ℝ)) ^ d)
    have hterm : ∀ O ∈ orbits.attach, Real.sqrt (∑ ω : NonDiagEdge n → Bool,
          Cslib.BitString.bernoulliWeight p ω *
            Matrix.trace ((wt O • (shp O).subGraphMatrix n d p ω) *
              (wt O • (shp O).subGraphMatrix n d p ω)ᵀ)) ≤
        B * (cFunction d D_V C 10 (shp O))⁻¹ := fun O _ ↦ by
      have havg : ∑ ω : NonDiagEdge n → Bool, Cslib.BitString.bernoulliWeight p ω *
            Matrix.trace ((wt O • (shp O).subGraphMatrix n d p ω) *
              (wt O • (shp O).subGraphMatrix n d p ω)ᵀ) =
          (wt O) ^ 2 * Cslib.BitString.bernoulliAverage p (fun ω ↦
            Matrix.trace ((shp O).subGraphMatrix n d p ω *
              ((shp O).subGraphMatrix n d p ω)ᵀ)) := by
        unfold Cslib.BitString.bernoulliAverage
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
        simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.trace_smul, smul_eq_mul, sq]; ring
      rw [havg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
      have haut_pos : (0 : ℝ) < (Fintype.card (shp O).autGroup : ℝ) :=
        Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
      have hwt_abs : |wt O| = |leftCondWeight n d D_V k p (rep O)| /
          (Fintype.card (shp O).autGroup : ℝ) := by
        dsimp only [wt]; rw [abs_div, abs_of_pos haut_pos]
      rw [hwt_abs, div_mul_eq_mul_div, ← div_eq_mul_inv]
      obtain ⟨hRm, hsp, hrEq⟩ := Finset.mem_filter.mp (hrep_mem O)
      exact left_any_frob_single hn hd hDV hC hr hp0 hp12 hnp_ge1 hk hBv_ge1 h8 hMm_ge1 hMm
        h8_sqrt hdecay hRm hsp hrEq
    calc _ ≤ ∑ O ∈ orbits.attach, B * (cFunction d D_V C 10 (shp O))⁻¹ :=
          Finset.sum_le_sum hterm
      _ = B * ∑ O ∈ orbits.attach, (cFunction d D_V C 10 (shp O))⁻¹ := by rw [Finset.mul_sum]
      _ ≤ B * (1 / 10) := mul_le_mul_of_nonneg_left hsum_inv_c (by positivity)
      _ = (1 / 10 : ℝ) * B := mul_comm _ _
  refine Real.sqrt_le_iff.mpr ⟨by positivity, hfrob2.trans ?_⟩
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hsum_le 2

/-! ### Telescoping Excess Bound and Universal Chain Pattern Frobenius Bound -/

/-- Exact telescoping inequality: on any valid mid-skeleton chain `(ps, T₀)`, both
`properVertsList (ps.map Prod.fst)` and `properVertsList (ps.map Prod.snd)` are at most
`chainVertexExcessSum ps T₀ + d`. -/
theorem properVertsList_le_chainVertexExcessSum {n d D_V C : ℕ} :
    ∀ {j : ℕ} {ps : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n},
      IsValidMidIntChainSk n d D_V C j ps T₀ →
      ((properVertsList (ps.map Prod.fst) : ℕ) : ℝ) ≤ chainVertexExcessSum ps T₀ + (d : ℝ) ∧
      ((properVertsList (ps.map Prod.snd) : ℕ) : ℝ) ≤ chainVertexExcessSum ps T₀ + (d : ℝ) := by
  classical
  have haux : ∀ {j : ℕ} {ps : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n},
      IsValidMidIntChainSk n d D_V C j ps T₀ →
      0 ≤ chainVertexExcessSum ps T₀ ∧
      (ps ≠ [] →
        ((properVertsList (ps.map Prod.fst) : ℕ) : ℝ) -
          (((chainRibbon ps T₀).A.card + T₀.A.card : ℕ) : ℝ) / 2 ≤ chainVertexExcessSum ps T₀ ∧
        ((properVertsList (ps.map Prod.snd) : ℕ) : ℝ) -
          (((chainRibbon ps T₀).B.card + T₀.B.card : ℕ) : ℝ) / 2 ≤ chainVertexExcessSum ps T₀) ∧
      (chainRibbon ps T₀).A.card ≤ d ∧ (chainRibbon ps T₀).B.card ≤ d ∧
      T₀.A.card ≤ d ∧ T₀.B.card ≤ d := by
    intro j
    induction j with
    | zero =>
      intro ps T₀ hval
      obtain ⟨rfl, hT₀, _⟩ := hval
      have hTp := mem_properRibbonsLe.mp (Finset.mem_filter.mp hT₀).1
      have hA : T₀.A.card ≤ T₀.V.card := Finset.card_le_card T₀.hA
      have hB : T₀.B.card ≤ T₀.V.card := Finset.card_le_card T₀.hB
      have h0 : 0 ≤ chainVertexExcessSum [] T₀ := by
        simp only [chainVertexExcessSum_nil]
        have : ((T₀.A.card + T₀.B.card : ℕ) : ℝ) ≤ 2 * (T₀.V.card : ℝ) := by
          exact_mod_cast (show T₀.A.card + T₀.B.card ≤ 2 * T₀.V.card by omega)
        linarith
      exact ⟨h0, fun h ↦ (h rfl).elim, hTp.2.1, hTp.2.2.1, hTp.2.1, hTp.2.2.1⟩
    | succ j ih =>
      intro ps T₀ hval
      obtain ⟨G₀, G'₀, rest, rfl, hrest, hG₀, hG'₀, hmid, _, _, _, _⟩ := hval
      obtain ⟨hrest0, hrest_ne, _, _, hTAd, hTBd⟩ := ih hrest
      have hGAd : G₀.A.card ≤ d :=
        (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hG₀).1).1).2.1
      have hG'Ad : G'₀.A.card ≤ d :=
        (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hG'₀).1).1).2.1
      have hG_nn : 0 ≤ (G₀.V.card : ℝ) - ((G₀.A.card + G₀.B.card : ℕ) : ℝ) / 2 := by
        have h1 : G₀.A.card ≤ G₀.V.card := Finset.card_le_card G₀.hA
        have h2 : G₀.B.card ≤ G₀.V.card := Finset.card_le_card G₀.hB
        have : ((G₀.A.card + G₀.B.card : ℕ) : ℝ) ≤ 2 * (G₀.V.card : ℝ) := by
          exact_mod_cast (show G₀.A.card + G₀.B.card ≤ 2 * G₀.V.card by omega)
        linarith
      have hG'_nn : 0 ≤ (G'₀.V.card : ℝ) - ((G'₀.A.card + G'₀.B.card : ℕ) : ℝ) / 2 := by
        have h1 : G'₀.A.card ≤ G'₀.V.card := Finset.card_le_card G'₀.hA
        have h2 : G'₀.B.card ≤ G'₀.V.card := Finset.card_le_card G'₀.hB
        have : ((G'₀.A.card + G'₀.B.card : ℕ) : ℝ) ≤ 2 * (G'₀.V.card : ℝ) := by
          exact_mod_cast (show G'₀.A.card + G'₀.B.card ≤ 2 * G'₀.V.card by omega)
        linarith
      have hGB : G₀.B.card ≤ G₀.V.card := Finset.card_le_card G₀.hB
      have hG'B : G'₀.B.card ≤ G'₀.V.card := Finset.card_le_card G'₀.hB
      refine ⟨by simp only [chainVertexExcessSum_cons]; linarith,
        fun _ ↦ ?_, hGAd, hG'Ad, hTAd, hTBd⟩
      cases rest with
      | nil =>
        have hGB_eq : G₀.B.card = T₀.A.card := congrArg Finset.card hmid.2.2.1
        have hG'B_eq : G'₀.B.card = T₀.B.card := congrArg Finset.card hmid.2.2.2.1.symm
        simp only [chainVertexExcessSum_nil] at hrest0
        rw [hGB_eq] at hG_nn
        rw [hG'B_eq] at hG'_nn
        simp only [List.map_cons, List.map_nil, properVertsList_cons,
          properVertsWith_nil,
          chainRibbon_cons_A, chainRibbon_cons_B,
          chainVertexExcessSum_nil, chainVertexExcessSum_cons, hGB_eq, hG'B_eq]
        constructor <;> linarith
      | cons q rs =>
        obtain ⟨hr1, hr2⟩ := hrest_ne (List.cons_ne_nil q rs)
        have hGB_eq : G₀.B.card = (chainRibbon (q :: rs) T₀).A.card :=
          congrArg Finset.card hmid.2.2.1
        have hG'B_eq : G'₀.B.card = (chainRibbon (q :: rs) T₀).B.card :=
          congrArg Finset.card hmid.2.2.2.1.symm
        have hp1 : ((properVertsList (((G₀, G'₀) :: q :: rs).map Prod.fst) : ℕ) : ℝ) =
            ((G₀.V.card : ℝ) - (G₀.B.card : ℝ)) +
              ((properVertsList ((q :: rs).map Prod.fst) : ℕ) : ℝ) := by
          simp only [List.map_cons, properVertsList_cons,
            properVertsWith_cons, Nat.cast_add,
            Nat.cast_sub hGB]
        have hp2 : ((properVertsList (((G₀, G'₀) :: q :: rs).map Prod.snd) : ℕ) : ℝ) =
            ((G'₀.V.card : ℝ) - (G'₀.B.card : ℝ)) +
              ((properVertsList ((q :: rs).map Prod.snd) : ℕ) : ℝ) := by
          simp only [List.map_cons, properVertsList_cons,
            properVertsWith_cons, Nat.cast_add,
            Nat.cast_sub hG'B]
        rw [hp1, hp2]
        have hstep_eq : chainVertexExcessSum ((G₀, G'₀) :: q :: rs) T₀ =
            ((G₀.V.card : ℝ) - ((G₀.A.card + G₀.B.card : ℕ) : ℝ) / 2) +
              chainVertexExcessSum (q :: rs) T₀ +
              ((G'₀.V.card : ℝ) - ((G'₀.A.card + G'₀.B.card : ℕ) : ℝ) / 2) := rfl
        rw [hstep_eq]
        simp only [chainRibbon_cons_A,
          chainRibbon_cons_B]
        rw [← hGB_eq] at hr1
        rw [← hG'B_eq] at hr2
        push_cast at hr1 hr2 hG_nn hG'_nn ⊢
        constructor <;> linarith
  intro j ps T₀ hval
  obtain ⟨h0, hne, hA, hB, hTA, hTB⟩ := haux hval
  cases ps with
  | nil =>
    simp only [List.map_nil, properVertsList_nil, Nat.cast_zero]
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    exact ⟨by linarith, by linarith⟩
  | cons q rs =>
    obtain ⟨h1, h2⟩ := hne (List.cons_ne_nil q rs)
    have hAd : (((chainRibbon (q :: rs) T₀).A.card + T₀.A.card : ℕ) : ℝ) / 2 ≤ (d : ℝ) := by
      have : ((chainRibbon (q :: rs) T₀).A.card + T₀.A.card : ℕ) ≤ 2 * d := by omega
      have hR : (((chainRibbon (q :: rs) T₀).A.card + T₀.A.card : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by
        exact_mod_cast this
      linarith
    have hBd : (((chainRibbon (q :: rs) T₀).B.card + T₀.B.card : ℕ) : ℝ) / 2 ≤ (d : ℝ) := by
      have : ((chainRibbon (q :: rs) T₀).B.card + T₀.B.card : ℕ) ≤ 2 * d := by omega
      have hR : (((chainRibbon (q :: rs) T₀).B.card + T₀.B.card : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by
        exact_mod_cast this
      linarith
    exact ⟨by linarith, by linarith⟩

/-- Helper: algebraic product inequality for the universal pattern Frobenius bound (with `B_v`). -/
private lemma any_pattern_algebra {d D_V j k_i : ℕ} {M_m B_c B_v K_dec E_sum w_τ : ℝ}
    (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hj : 1 ≤ j)
    (hMm : 1 ≤ M_m) (hBc : 1 ≤ B_c) (hBv : 1 ≤ B_v) (hK_nn : 0 ≤ K_dec)
    (hEw : E_sum = w_τ + (k_i : ℝ)) (hw_nn : 0 ≤ w_τ)
    (hE_half : (j : ℝ) / 2 ≤ E_sum)
    (hdecay : B_v * (2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * B_c * (3 * (D_V : ℝ)) * K_dec) ≤ 1) :
    B_v ^ E_sum *
      ((3 * (d : ℝ)) ^ (2 * j + 1) * ((40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum) *
        (2 : ℝ) ^ (k_i + 1) * (4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k_i) *
      ((2 : ℝ) ^ (2 * j + 1) * M_m ^ (2 * E_sum)) *
      ((2 : ℝ) ^ (21 * E_sum) * ((d : ℝ) ^ (2 * E_sum)) *
        (((3 * D_V : ℕ) : ℝ)) ^ w_τ * K_dec ^ E_sum) ≤ 1 := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hE_ge_half : (1 / 2 : ℝ) ≤ E_sum := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hE_nn : 0 ≤ E_sum := by linarith
  have h2j1_le : ((2 * j + 1 : ℕ) : ℝ) ≤ 6 * E_sum := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    push_cast; linarith
  have hki_le : (k_i : ℝ) ≤ E_sum := by linarith
  have h240_pow : (3 * (d : ℝ)) ^ (2 * j + 1) * (40 : ℝ) ^ (2 * j + 1) * (2 : ℝ) ^ (2 * j + 1) ≤
      ((240 * (d : ℝ)) ^ 6) ^ E_sum := by
    rw [← mul_pow, ← mul_pow, show 3 * (d : ℝ) * 40 * 2 = 240 * (d : ℝ) by ring,
      ← Real.rpow_natCast, ← Real.rpow_natCast (240 * (d : ℝ)) 6,
      ← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have h2k_pow : (2 : ℝ) ^ k_i * (4 * (d : ℝ)) ^ E_sum ≤ (8 * (d : ℝ)) ^ E_sum := by
    have h1 : (2 : ℝ) ^ k_i ≤ (2 : ℝ) ^ E_sum := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hki_le
    calc (2 : ℝ) ^ k_i * (4 * (d : ℝ)) ^ E_sum
        ≤ (2 : ℝ) ^ E_sum * (4 * (d : ℝ)) ^ E_sum := by gcongr
      _ = (8 * (d : ℝ)) ^ E_sum := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
  have h2_pow : (2 : ℝ) ≤ (4 : ℝ) ^ E_sum := by
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (4 : ℝ) ^ E_sum := Real.rpow_le_rpow_of_exponent_le (by norm_num) hE_ge_half
  have h3DV_comb : (((3 * D_V : ℕ) : ℝ)) ^ k_i * (((3 * D_V : ℕ) : ℝ)) ^ w_τ =
      (3 * (D_V : ℝ)) ^ E_sum := by
    have h3pos : (0 : ℝ) < ((3 * D_V : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 3 * D_V by omega)
    rw [← Real.rpow_natCast, ← Real.rpow_add h3pos, hEw, add_comm]; push_cast; rfl
  have hconst_le : (4 : ℝ) * ((240 * (d : ℝ)) ^ 6) * (8 * (d : ℝ)) *
        (2 : ℝ) ^ 21 * (d : ℝ) ^ 2 ≤ 2 ^ 90 * (d : ℝ) ^ 11 := by
    have hcoef : (4 : ℝ) * 240 ^ 6 * 8 * 2 ^ 21 ≤ 2 ^ 90 := by norm_num
    have hre : (4 : ℝ) * ((240 * (d : ℝ)) ^ 6) * (8 * (d : ℝ)) *
          (2 : ℝ) ^ 21 * (d : ℝ) ^ 2 =
        ((4 : ℝ) * 240 ^ 6 * 8 * 2 ^ 21) * (d : ℝ) ^ 9 := by ring
    have hd911 : (d : ℝ) ^ 9 ≤ (d : ℝ) ^ 11 := pow_le_pow_right₀ hd_ge1 (by omega)
    rw [hre]; exact mul_le_mul hcoef hd911 (by positivity) (by positivity)
  have hre : B_v ^ E_sum *
        ((3 * (d : ℝ)) ^ (2 * j + 1) * ((40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum) *
          (2 : ℝ) ^ (k_i + 1) * (4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k_i) *
        ((2 : ℝ) ^ (2 * j + 1) * M_m ^ (2 * E_sum)) *
        ((2 : ℝ) ^ (21 * E_sum) * ((d : ℝ) ^ (2 * E_sum)) *
          (((3 * D_V : ℕ) : ℝ)) ^ w_τ * K_dec ^ E_sum) =
      (2 : ℝ) *
        ((3 * (d : ℝ)) ^ (2 * j + 1) * (40 : ℝ) ^ (2 * j + 1) * (2 : ℝ) ^ (2 * j + 1)) *
        ((2 : ℝ) ^ k_i * (4 * (d : ℝ)) ^ E_sum) *
        ((((3 * D_V : ℕ) : ℝ)) ^ k_i * (((3 * D_V : ℕ) : ℝ)) ^ w_τ) *
        B_v ^ E_sum * B_c ^ E_sum * M_m ^ (2 * E_sum) * (2 : ℝ) ^ (21 * E_sum) *
        (d : ℝ) ^ (2 * E_sum) * K_dec ^ E_sum := by
    rw [pow_succ (2 : ℝ) k_i]; ring
  rw [hre, h3DV_comb]
  have hM2 : M_m ^ (2 * E_sum) = (M_m ^ 2) ^ E_sum := by
    rw [← Real.rpow_natCast M_m 2, ← Real.rpow_mul (by positivity)]; push_cast; rfl
  have h221 : (2 : ℝ) ^ (21 * E_sum) = ((2 : ℝ) ^ 21) ^ E_sum := by
    rw [← Real.rpow_natCast (2 : ℝ) 21, ← Real.rpow_mul (by positivity)]; push_cast; rfl
  have hd2 : (d : ℝ) ^ (2 * E_sum) = ((d : ℝ) ^ 2) ^ E_sum := by
    rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul (by positivity)]; push_cast; rfl
  rw [hM2, h221, hd2]
  calc _ ≤ (4 : ℝ) ^ E_sum * (((240 * (d : ℝ)) ^ 6) ^ E_sum) *
          ((8 * (d : ℝ)) ^ E_sum) * (3 * (D_V : ℝ)) ^ E_sum *
          B_v ^ E_sum * B_c ^ E_sum * (M_m ^ 2) ^ E_sum * ((2 : ℝ) ^ 21) ^ E_sum *
          ((d : ℝ) ^ 2) ^ E_sum * K_dec ^ E_sum := by gcongr
    _ = (B_v * (((4 : ℝ) * ((240 * (d : ℝ)) ^ 6) * (8 * (d : ℝ)) *
            (2 : ℝ) ^ 21 * (d : ℝ) ^ 2) *
          M_m ^ 2 * B_c * (3 * (D_V : ℝ)) * K_dec)) ^ E_sum := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ (B_v * (2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * B_c * (3 * (D_V : ℝ)) * K_dec)) ^ E_sum := by
        refine Real.rpow_le_rpow (by positivity) ?_ hE_nn
        gcongr
    _ ≤ 1 := Real.rpow_le_one (by positivity) hdecay hE_nn

/-- Pure scalar assembly for universal pattern Frobenius bounds. -/
private lemma any_frob_assemble {BvE patD w_abs S_tr mult_r W_r twoE_r fac_r dv_r pn_r pE_r
    patD_hi dv_ex d2E W_hi two21E kn_E np_E δ_d p_ex : ℝ}
    (hBvE : 0 ≤ BvE) (hpatD : 0 ≤ patD) (hmult : 0 ≤ mult_r) (hW : 0 ≤ W_r)
    (htwoE : 0 ≤ twoE_r) (hdv : 0 ≤ dv_r) (hpn : 0 ≤ pn_r)
    (hpE : 0 ≤ pE_r) (hpatD_hi : 0 ≤ patD_hi) (hdv_ex : 0 ≤ dv_ex) (hd2E : 0 ≤ d2E)
    (hW_hi : 0 ≤ W_hi) (htwo21 : 0 ≤ two21E) (hkn : 0 ≤ kn_E)
    (hδ_d : 0 ≤ δ_d) (hp_ex : 0 ≤ p_ex)
    (hw_eq : w_abs = mult_r * W_r)
    (hS_le : S_tr ≤ twoE_r * fac_r * dv_r * pn_r)
    (hmult_fac : mult_r * fac_r ≤ d2E)
    (hW_le : W_r ≤ W_hi * kn_E * pE_r)
    (h2E_le : twoE_r ≤ two21E)
    (hpn_le : pE_r * pn_r ≤ np_E * δ_d * p_ex)
    (hden_le : patD ≤ patD_hi * dv_ex)
    (halg : BvE * patD_hi * W_hi * (two21E * d2E * dv_r * (kn_E * np_E)) ≤ 1)
    (hcancel : dv_ex * p_ex ≤ 1) :
    BvE * patD * (w_abs * S_tr) ≤ δ_d := by
  calc BvE * patD * (w_abs * S_tr)
      ≤ BvE * patD * ((mult_r * W_r) * (twoE_r * fac_r * dv_r * pn_r)) := by
        rw [hw_eq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hS_le (mul_nonneg hmult hW)) (mul_nonneg hBvE hpatD)
    _ = BvE * patD * (mult_r * fac_r) * W_r * twoE_r * dv_r * pn_r := by ring
    _ ≤ BvE * patD * d2E * (W_hi * kn_E * pE_r) * two21E * dv_r * pn_r := by
        have h1 : BvE * patD * (mult_r * fac_r) ≤ BvE * patD * d2E :=
          mul_le_mul_of_nonneg_left hmult_fac (mul_nonneg hBvE hpatD)
        have h2 : BvE * patD * (mult_r * fac_r) * W_r ≤
            BvE * patD * d2E * (W_hi * kn_E * pE_r) :=
          mul_le_mul h1 hW_le hW (by positivity)
        have h3 : BvE * patD * (mult_r * fac_r) * W_r * twoE_r ≤
            BvE * patD * d2E * (W_hi * kn_E * pE_r) * two21E :=
          mul_le_mul h2 h2E_le htwoE (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hdv) hpn
    _ = BvE * patD * W_hi * (two21E * d2E * dv_r) * kn_E * (pE_r * pn_r) := by ring
    _ ≤ BvE * (patD_hi * dv_ex) * W_hi * (two21E * d2E * dv_r) * kn_E *
          (np_E * δ_d * p_ex) := by
        have h1 : BvE * patD * W_hi * (two21E * d2E * dv_r) * kn_E ≤
            BvE * (patD_hi * dv_ex) * W_hi * (two21E * d2E * dv_r) * kn_E := by gcongr
        exact mul_le_mul h1 hpn_le (mul_nonneg hpE hpn) (by positivity)
    _ = (BvE * patD_hi * W_hi * (two21E * d2E * dv_r * (kn_E * np_E))) *
          (dv_ex * p_ex) * δ_d := by ring
    _ ≤ 1 * 1 * δ_d :=
        mul_le_mul_of_nonneg_right (mul_le_mul halg hcancel (by positivity) (by norm_num)) hδ_d
    _ = δ_d := by ring

/-- Pure scalar `p`/`n` power cancellation for `intersection_any_pattern_frob_single`
(avoids `whnf` on shape terms). -/
private lemma any_pn_bound {n d e_tot s_card drop_card vI r_ex : ℕ} {p E_sum : ℝ}
    (hn : 1 ≤ n) (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hedge_lb : vI + r_ex ≤ s_card + 2 * drop_card + d)
    (hvI_le : (vI : ℝ) ≤ E_sum + (d : ℝ)) :
    (Real.sqrt (p / (1 - p))) ^ e_tot *
        ((Real.sqrt ((1 - p) / p)) ^
          ((e_tot : ℤ) - (s_card : ℤ) - 2 * (drop_card : ℤ)) *
          (Real.sqrt (n : ℝ)) ^ vI) ≤
      (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (Real.sqrt (2 * (n : ℝ))) ^ d *
        (Real.sqrt (2 * p)) ^ r_ex := by
  have h1p : 0 < 1 - p := by linarith
  have hsqrt_pos : 0 < Real.sqrt (p / (1 - p)) := Real.sqrt_pos.mpr (div_pos hp0 h1p)
  have hsqrt_inv : Real.sqrt ((1 - p) / p) = (Real.sqrt (p / (1 - p)))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  have hsqrt_le_1 : Real.sqrt (p / (1 - p)) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one h1p]; linarith
  have hsqrt_le_2p : Real.sqrt (p / (1 - p)) ≤ Real.sqrt (2 * p) := by
    refine Real.sqrt_le_sqrt ?_; rw [div_le_iff₀ h1p]
    calc p = 2 * p * (1 / 2) := by ring
      _ ≤ 2 * p * (1 - p) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2np_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p) := by
    have : (1 : ℝ) ≤ 2 * (n : ℝ) * p := by linarith
    exact Real.one_le_sqrt.mpr this
  have h1 : (Real.sqrt (p / (1 - p))) ^ e_tot *
        ((Real.sqrt ((1 - p) / p)) ^ ((e_tot : ℤ) - (s_card : ℤ) - 2 * (drop_card : ℤ))) =
      (Real.sqrt (p / (1 - p))) ^ (s_card + 2 * drop_card) := by
    rw [hsqrt_inv, _root_.inv_zpow', ← zpow_natCast, ← zpow_add₀ hsqrt_pos.ne',
      show ((e_tot : ℤ) + -((e_tot : ℤ) - (s_card : ℤ) - 2 * (drop_card : ℤ))) =
        ((s_card + 2 * drop_card : ℕ) : ℤ) by omega, zpow_natCast]
  have h2 : (Real.sqrt (p / (1 - p))) ^ (s_card + 2 * drop_card) ≤
      (Real.sqrt (2 * p)) ^ (vI + r_ex) * (Real.sqrt ((1 - p) / p)) ^ d := by
    have hle' : (Real.sqrt (p / (1 - p))) ^ (s_card + 2 * drop_card + d) ≤
        (Real.sqrt (2 * p)) ^ (vI + r_ex) :=
      (pow_le_pow_of_le_one hsqrt_pos.le hsqrt_le_1 hedge_lb).trans
        (pow_le_pow_left₀ hsqrt_pos.le hsqrt_le_2p _)
    rw [hsqrt_inv, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hsqrt_pos d), ← pow_add]
    exact hle'
  have h3 : (Real.sqrt (2 * p)) ^ vI * (Real.sqrt (n : ℝ)) ^ vI ≤
      (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ d := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [← mul_pow, ← Real.sqrt_mul (by positivity),
      show 2 * p * (n : ℝ) = 2 * (n : ℝ) * p by ring,
      ← Real.rpow_natCast, ← Real.rpow_natCast _ d,
      ← Real.rpow_add (Real.sqrt_pos.mpr (by positivity))]
    exact Real.rpow_le_rpow_of_exponent_le h2np_ge1 hvI_le
  have h4 : (Real.sqrt (2 * (n : ℝ) * p)) ^ d * (Real.sqrt ((1 - p) / p)) ^ d ≤
      (Real.sqrt (2 * (n : ℝ))) ^ d := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ d
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have : 2 * (n : ℝ) * p * ((1 - p) / p) = 2 * (n : ℝ) * (1 - p) := by field_simp [hp0.ne']
    rw [this]; nlinarith
  calc (Real.sqrt (p / (1 - p))) ^ e_tot *
        ((Real.sqrt ((1 - p) / p)) ^ ((e_tot : ℤ) - (s_card : ℤ) - 2 * (drop_card : ℤ)) *
          (Real.sqrt (n : ℝ)) ^ vI)
      = (Real.sqrt (p / (1 - p))) ^ (s_card + 2 * drop_card) * (Real.sqrt (n : ℝ)) ^ vI := by
        rw [← mul_assoc, h1]
    _ ≤ ((Real.sqrt (2 * p)) ^ (vI + r_ex) * (Real.sqrt ((1 - p) / p)) ^ d) *
          (Real.sqrt (n : ℝ)) ^ vI := by gcongr
    _ = ((Real.sqrt (2 * p)) ^ vI * (Real.sqrt (n : ℝ)) ^ vI) *
          (Real.sqrt ((1 - p) / p)) ^ d * (Real.sqrt (2 * p)) ^ r_ex := by
        rw [pow_add]; ring
    _ ≤ ((Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ d) *
          (Real.sqrt ((1 - p) / p)) ^ d * (Real.sqrt (2 * p)) ^ r_ex := by gcongr
    _ = (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum *
          ((Real.sqrt (2 * (n : ℝ) * p)) ^ d * (Real.sqrt ((1 - p) / p)) ^ d) *
          (Real.sqrt (2 * p)) ^ r_ex := by ring
    _ ≤ _ := by gcongr

/-- Helper: product monotonicity on `ℝ` for nonnegative factors. -/
private lemma prod_le_prod_nn {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Helper: `x ^ z = (√x ^ z) ^ 2` for `0 ≤ x` and `z : ℤ`. -/
private lemma zpow_eq_sqrt_sq {x : ℝ} (hx : 0 ≤ x) (z : ℤ) :
    x ^ z = ((Real.sqrt x) ^ z) ^ 2 := by
  rw [← zpow_natCast _ 2, ← _root_.zpow_mul, mul_comm z ((2 : ℕ) : ℤ), _root_.zpow_mul,
    zpow_natCast, Real.sq_sqrt hx]

/-- **Universal single-pattern Frobenius bound**: for EVERY depth-`j` (`j ≥ 1`) collapsed pattern
`(O, orb)` (core and high-excess alike),
`|w| * √(E[tr(M_τ M_τᵀ)]) ≤ B_v^{-E_sum} * (√(2 n))^d * (patDenom O orb)⁻¹`. -/
theorem intersection_any_pattern_frob_single {n d D_V C j : ℕ} {k p M_m B_v : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 4 ≤ C) (hj : 1 ≤ j)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hBv_ge1 : 1 ≤ B_v)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (h8_sqrt : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1)
    (hdecay : B_v * (2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * cBase d (C + 1) *
        (3 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1)
    (O : {O // O ∈ chainFactorOrbits n d D_V C j})
    (orb : {orb // orb ∈ chainPermOrbits O}) :
    let x₀ := chainPermOrbitRep orb
    let P := chainPermOrbitPattern orb
    let E_sum := chainVertexExcessSum x₀.1.1 x₀.1.2
    let w := ((chainPermOrbitMult orb : ℝ) * chainCondWeight n d D_V C k p x₀.1.1 x₀.1.2 x₀.2) /
      (Fintype.card P.toAugShape.autGroup : ℝ)
    |w| * Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
      Matrix.trace (P.toAugShape.subGraphMatrix n d p ω *
        (P.toAugShape.subGraphMatrix n d p ω)ᵀ))) ≤
      B_v ^ (-E_sum) * (Real.sqrt (2 * (n : ℝ))) ^ d * (patDenom O orb)⁻¹ := by
  classical
  intro x₀ P E_sum w
  let α := chainFactorShape O
  let τ := P.toAugShape
  set ψ := chainPermOrbitEmbed orb
  set R := (augChainOfSk x₀.1.1 x₀.2).toRibbon
  set B_c := cBase d (C + 1)
  set j_mid : Fin (2 * j + 1) := ⟨j, by omega⟩
  set r_ex : ℕ :=
    if (C + 1) * d < (α j_mid).nonABVerts.card ∧
      (α j_mid).nonABVerts.card + (C + 1) * d < (α j_mid).E.card
    then (α j_mid).E.card - (α j_mid).nonABVerts.card - (C + 1) * d else 0
  have hBc_ge1 : (1 : ℝ) ≤ B_c := cBase_ge_one hd (by omega)
  have hp1 : p < 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hprops := chainFactorShape_props O orb
  have hE_eq : ∑ i : Fin (2 * j + 1), (α i).vertexExcess = E_sum := hprops.2.2.2.2
  have hx₀v := (chainPermOrbitRep_props orb).2.1
  obtain ⟨hval, _, hU, _⟩ := mem_validChainItems.mp hx₀v
  have hlen₀ := isValidMidIntChainSk_length hval
  have hR_eq : τ.embed ψ = augChainOfSk x₀.1.1 x₀.2 := chainPermOrbitEmbed_spec orb
  have hRv_eq : R.V.card = τ.v := by
    have : R.V = Finset.univ.map ψ := by
      change (augChainOfSk x₀.1.1 x₀.2).V = _; rw [← hR_eq]; rfl
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hRA_eq : R.A.card = τ.U.card := by
    have : R.A = τ.U.map ψ := by
      change (augChainOfSk x₀.1.1 x₀.2).A = _; rw [← hR_eq]; rfl
    rw [this, Finset.card_map]
  have hU_τ : τ.U.card ≤ d := by
    change ((α 0).U.map (P.augFactorEmbed 0)).card ≤ d
    rw [Finset.card_map]; exact (hprops.1 0).1.2.1
  have hv_τ : τ.v ≤ 3 * D_V :=
    (AugIntersectionPattern.card_parts_le_gluedVerts P).trans hprops.2.2.2.1
  have hden_pos : 0 < patDenom O orb := patDenom_pos hd hDV (by omega) O orb
  have haut_pos : (0 : ℝ) < (Fintype.card τ.autGroup : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  -- Step 1: Bound `patDenom O orb` with `(8 * D_V) ^ r_ex`:
  have hCprod_le : ∏ i : Fin (2 * j + 1), cFunction d D_V (C + 1) 10 (α i) ≤
      (40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum * (8 * (D_V : ℝ)) ^ r_ex := by
    have hfac : ∀ i : Fin (2 * j + 1),
        cFunction d D_V (C + 1) 10 (α i) ≤
          (40 * B_c ^ (α i).vertexExcess) *
            if i = j_mid then (8 * (D_V : ℝ)) ^ r_ex else 1 := fun i ↦ by
      by_cases hij : i = j_mid
      · subst hij; rw [ite_eq_left rfl]; dsimp only [r_ex]
        split_ifs with hhi
        · exact cFunction_le_high hd (by omega) (hprops.1 j_mid).1 hhi.1 hhi.2
        · rw [pow_zero, mul_one]
          have hcore : (α j_mid).nonABVerts.card ≤ (C + 1) * d ∨
              (α j_mid).E.card ≤ (α j_mid).nonABVerts.card + (C + 1) * d := by
            by_contra h; push Not at h; exact hhi ⟨h.1, h.2⟩
          exact cFunction_le_core_or_triv hd (by omega)
            (hprops.1 j_mid).1 (hprops.1 j_mid).2.1 hcore
      · rw [ite_eq_right hij, mul_one]
        exact cFunction_le_core_or_triv hd (by omega) (hprops.1 i).1 (hprops.1 i).2.1
          (Or.inr (hprops.2.1 i (fun h ↦ hij (Fin.ext h))).2)
    calc ∏ i : Fin (2 * j + 1), cFunction d D_V (C + 1) 10 (α i)
        ≤ ∏ i : Fin (2 * j + 1), ((40 * B_c ^ (α i).vertexExcess) *
            if i = j_mid then (8 * (D_V : ℝ)) ^ r_ex else 1) :=
          prod_le_prod_nn Finset.univ
            (fun i _ ↦ (cFunction_pos hd hDV (by omega) _).le) fun i _ ↦ hfac i
      _ = (∏ i : Fin (2 * j + 1), (40 * B_c ^ (α i).vertexExcess)) *
            (∏ i : Fin (2 * j + 1), if i = j_mid then (8 * (D_V : ℝ)) ^ r_ex else 1) :=
          Finset.prod_mul_distrib
      _ = (40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum * (8 * (D_V : ℝ)) ^ r_ex := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.rpow_sum_of_pos (by linarith : 0 < B_c), hE_eq, Finset.prod_ite_eq']
          simp
  have hden_le : patDenom O orb ≤
      ((3 * (d : ℝ)) ^ (2 * j + 1) * ((40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum) *
        (2 : ℝ) ^ (P.numIntersections + 1) * (4 * (d : ℝ)) ^ E_sum *
        (((3 * D_V : ℕ) : ℝ)) ^ P.numIntersections) * (8 * (D_V : ℝ)) ^ r_ex := by
    simp only [patDenom_eq]; rw [hE_eq]
    calc _ ≤ (3 * (d : ℝ)) ^ (2 * j + 1) *
            ((40 : ℝ) ^ (2 * j + 1) * B_c ^ E_sum * (8 * (D_V : ℝ)) ^ r_ex) *
            (2 : ℝ) ^ (P.numIntersections + 1) * (4 * (d : ℝ)) ^ E_sum *
            (((3 * D_V : ℕ) : ℝ)) ^ P.numIntersections := by gcongr
      _ = _ := by ring
  -- Step 2: Apply `improper_frobenius_trick_first_part` and take `√`:
  have hfrob := improper_frobenius_trick_first_part (n := n) (d := d) hp0 hp12 τ
  dsimp only at hfrob
  obtain ⟨S, hS, hSmax⟩ := Finset.exists_mem_eq_sup' τ.activeLinSet_nonempty fun S ↦
    (((1 - p) / p) ^ ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ))) *
      (n : ℝ) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card)
  have hfrob_S : Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ)) ≤
      (4 : ℝ) ^ (τ.E.card - τ.edgeSupport.card) *
        ((τ.U ∩ τ.V).card.factorial : ℝ) * (τ.v : ℝ) ^ (τ.v - (τ.U ∩ τ.V).card) *
        ((((1 - p) / p) ^ ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ))) *
          (n : ℝ) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card)) :=
    hfrob.trans (mul_le_mul_of_nonneg_left
      (Finset.sup'_le _ _ fun S' hS' ↦
        (Finset.le_sup' (f := fun S' ↦
          (((1 - p) / p) ^ ((τ.E.card : ℤ) - (S'.card : ℤ) -
            2 * ((τ.edgeSupport \ S').card : ℤ))) *
            (n : ℝ) ^ (τ.v + (τ.withSimpleEdges S').isolatedVerts.card))
          (show S' ∈ τ.activeLinSet from by simpa [AugShape.mem_activeLinSet] using hS')).trans_eq
          hSmax) (by positivity))
  have hsqrt_frob : Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ))) ≤
      (2 : ℝ) ^ (τ.E.card - τ.edgeSupport.card) *
        Real.sqrt ((τ.U ∩ τ.V).card.factorial : ℝ) *
        (((3 * D_V : ℕ) : ℝ)) ^ τ.vertexExcess *
        ((Real.sqrt ((1 - p) / p)) ^
          ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ)) *
          (Real.sqrt (n : ℝ)) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card)) := by
    have h4 : (4 : ℝ) ^ (τ.E.card - τ.edgeSupport.card) =
        ((2 : ℝ) ^ (τ.E.card - τ.edgeSupport.card)) ^ 2 := by
      rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
    have hv_pow : (τ.v : ℝ) ^ (τ.v - (τ.U ∩ τ.V).card) ≤
        ((((3 * D_V : ℕ) : ℝ)) ^ τ.vertexExcess) ^ 2 := by
      have hnab_eq : τ.v - (τ.U ∩ τ.V).card = τ.nonABVerts.card := by
        simp [AugShape.nonABVerts_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      have hnab_le : (τ.nonABVerts.card : ℝ) ≤ 2 * τ.vertexExcess := by
        linarith [τ.vertexExcess_ge.2]
      have h3ge1 : (1 : ℝ) ≤ ((3 * D_V : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ 3 * D_V by omega)
      calc (τ.v : ℝ) ^ (τ.v - (τ.U ∩ τ.V).card)
          ≤ (((3 * D_V : ℕ) : ℝ)) ^ τ.nonABVerts.card := by
            rw [hnab_eq]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hv_τ) _
        _ ≤ (((3 * D_V : ℕ) : ℝ)) ^ (2 * τ.vertexExcess) := by
            rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h3ge1 hnab_le
        _ = ((((3 * D_V : ℕ) : ℝ)) ^ τ.vertexExcess) ^ 2 := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    have h1p_sq := zpow_eq_sqrt_sq (x := (1 - p) / p) (by positivity)
      ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ))
    have hn_sq : (n : ℝ) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card) =
        ((Real.sqrt (n : ℝ)) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card)) ^ 2 := by
      rw [← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt hn_pos.le]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hfrob_S.trans ?_⟩
    rw [h4, h1p_sq, hn_sq]
    calc _ ≤ ((2 : ℝ) ^ (τ.E.card - τ.edgeSupport.card)) ^ 2 *
            (Real.sqrt ((τ.U ∩ τ.V).card.factorial : ℝ)) ^ 2 *
            ((((3 * D_V : ℕ) : ℝ)) ^ τ.vertexExcess) ^ 2 *
            (((Real.sqrt ((1 - p) / p)) ^
              ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ))) ^ 2 *
              ((Real.sqrt (n : ℝ)) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card)) ^ 2) := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _)]; gcongr
      _ = _ := by ring
  -- Step 3: Uniform edge lower bound `τ.v + |I_S| + r_ex ≤ |S| + 2|E_u \ S| + d`:
  obtain ⟨hElin_sub, hsdiff_card, hdrop, hiso_card, _⟩ := transport_activeLin O orb hS
  set E_lin := S.map (mapNonDiagEdgeEmb ψ)
  have hconn := aug_chain_connected hval hU
  have hsdiff_τ : (R.edgeSupport \ E_lin).card = (τ.edgeSupport \ S).card := hsdiff_card
  have hiso_τ : (τ.withSimpleEdges S).isolatedVerts.card = (isolatedVertsOfEdgeSet R E_lin).card :=
    hiso_card
  have hedge_lb : τ.v + (τ.withSimpleEdges S).isolatedVerts.card + r_ex ≤
      S.card + 2 * (τ.edgeSupport \ S).card + d := by
    dsimp only [r_ex]
    split_ifs with hhi
    · have hU_sub_E : x₀.2.toRibbon.edgeSupport ⊆ R.edgeSupport := by
        have hU_fac : chainFactor x₀ hlen₀ j_mid = x₀.2 :=
          (chainFactorList_roles x₀.1.1 x₀.2 j
            (by rw [chainFactorList_length, hlen₀]; omega)).1 hlen₀.symm
        have hE_all := (augChainOfSk_fields_eq_chainFactor hx₀v hlen₀).2.2.2.1
        intro e he
        simp only [Ribbon.edgeSupport_eq, AugRibbon.toRibbon_E,
          Multiset.mem_toFinset] at he ⊢
        change e ∈ (augChainOfSk x₀.1.1 x₀.2).E; rw [hE_all]
        have hmem : ∀ (s : Finset (Fin (2 * j + 1))) (i : Fin (2 * j + 1)), i ∈ s →
            ∀ (f : Fin (2 * j + 1) → Multiset (NonDiagEdge n)), e ∈ f i → e ∈ ∑ k ∈ s, f k := by
          intro s i hi f hfi; induction s using Finset.induction_on with
          | empty => exact (Finset.notMem_empty _ hi).elim
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Multiset.mem_add]
            rcases Finset.mem_insert.mp hi with rfl | his
            · exact Or.inl hfi
            · exact Or.inr (ih his)
        exact hmem Finset.univ j_mid (Finset.mem_univ _) _ (hU_fac.symm ▸ he)
      have hex_ch := excess_charging_lin R hconn (V₀ := x₀.2.V) (E₀ := x₀.2.toRibbon.edgeSupport)
        hU_sub_E (fun e he v hv ↦ x₀.2.hE e (Multiset.mem_toFinset.mp he) v hv) hElin_sub
      have hφ_mid : (α j_mid).embed (chainPermOrbitFactorEmbeds orb j_mid) = x₀.2 := by
        rw [chainPermOrbitFactorEmbeds_spec orb j_mid]
        exact (chainFactorList_roles x₀.1.1 x₀.2 j
          (by rw [chainFactorList_length, hlen₀]; omega)).1 hlen₀.symm
      have hUE_card : x₀.2.toRibbon.edgeSupport.card = (α j_mid).E.card := by
        have h1 : x₀.2.E.card = (α j_mid).E.card := by rw [← hφ_mid]; exact Multiset.card_map ..
        have hUp := (mem_permMiddleOfMidSet_props (isValidMidIntChainSk_pieces hval).1 hU).1
        rw [← h1]; exact Multiset.toFinset_card_of_nodup (Ribbon.isProper_iff.mp hUp)
      have hUV_le : x₀.2.V.card ≤ (α j_mid).nonABVerts.card + d := by
        have h1 : x₀.2.V.card = (α j_mid).v := by
          rw [← hφ_mid]
          change (Finset.univ.map (chainPermOrbitFactorEmbeds orb j_mid)).card = (α j_mid).v
          simp [Finset.card_map, Fintype.card_fin]; rfl
        have h2 : (α j_mid).nonABVerts.card + ((α j_mid).U ∩ (α j_mid).V).card = (α j_mid).v := by
          have := Finset.card_sdiff_add_card_eq_card
            (Finset.subset_univ ((α j_mid).U ∩ (α j_mid).V))
          simpa [AugShape.nonABVerts_eq, Fintype.card_fin] using this
        have h3 : ((α j_mid).U ∩ (α j_mid).V).card ≤ d :=
          (Finset.card_le_card Finset.inter_subset_left).trans (hprops.1 j_mid).1.2.1
        omega
      rw [hRv_eq, ← hiso_τ, hUE_card, Finset.card_map, hsdiff_τ, hRA_eq] at hex_ch
      have h2d : 2 * d ≤ (C + 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    · have hex_ch := excess_charging_lin R hconn (V₀ := ∅) (E₀ := ∅)
        (Finset.empty_subset _) (fun _ h ↦ (Finset.notMem_empty _ h).elim) hElin_sub
      rw [hRv_eq, ← hiso_τ, Finset.card_map, hsdiff_τ, hRA_eq] at hex_ch
      simp only [Finset.card_empty] at hex_ch
      omega
  have hvI_le : ((τ.v + (τ.withSimpleEdges S).isolatedVerts.card : ℕ) : ℝ) ≤ E_sum + (d : ℝ) := by
    have htr := aug_chain_tradeoff_lin_nat hval hU hElin_sub hdrop
    have hEx_eq := chainVertexExcessSum_eq hval
    have hbd_mono := validMidIntChainSk_bd_mono hval
    have hs_le : mvsCard (graphOfEdgeSet E_lin) R.A R.B ≤ d :=
      (mvsCard_le_left _ _ _).trans (hRA_eq.symm ▸ hU_τ)
    have htr_R : ((τ.v + (τ.withSimpleEdges S).isolatedVerts.card +
          chainPairBdSum x₀.1.1 + x₀.1.2.A.card : ℕ) : ℝ) ≤
        ((x₀.1.2.V.card + chainPairVertSum x₀.1.1 + d : ℕ) : ℝ) := by
      rw [← hRv_eq, hiso_τ]
      exact_mod_cast (htr.trans (Nat.add_le_add_left hs_le _))
    have h1 : (x₀.1.2.A.card : ℝ) ≤ ((chainRibbon x₀.1.1 x₀.1.2).A.card : ℝ) := by
      exact_mod_cast hbd_mono.2.1
    have h2 : (x₀.1.2.A.card : ℝ) ≤ ((chainRibbon x₀.1.1 x₀.1.2).B.card : ℝ) := by
      exact_mod_cast hbd_mono.2.2
    dsimp only [E_sum]; rw [hEx_eq]; push_cast at htr_R ⊢; linarith
  -- Step 4: Pure scalar `p`/`n` power cancellation and assembly:
  have hpn_bound := any_pn_bound (e_tot := τ.E.card) (s_card := S.card)
    (drop_card := (τ.edgeSupport \ S).card) (vI := τ.v + (τ.withSimpleEdges S).isolatedVerts.card)
    (r_ex := r_ex) hn hp0 hp12 hnp_ge1 hedge_lb hvI_le
  have hEw : E_sum = τ.vertexExcess + (P.numIntersections : ℝ) := by
    rw [← hE_eq]
    exact AugIntersectionPattern.sum_excess_eq_toAugShape_add_intersections hprops.2.2.1 P
  have hmult_fac := chainPermOrbitMult_sqrt_fac_le hd O orb
  have hW_le := chainCondWeight_prod_bound hn hj hp0 hp12 hk h8 hMm_ge1 hMm O orb
  have h2E_le : (2 : ℝ) ^ (τ.E.card - τ.edgeSupport.card) ≤ (2 : ℝ) ^ (21 * E_sum) := by
    have h1 : ((τ.E.card - τ.edgeSupport.card : ℕ) : ℝ) ≤ (τ.E.card : ℝ) :=
      Nat.cast_le.mpr (Nat.sub_le ..)
    have h2 := pattern_E_card_le O orb; rw [hE_eq] at h2
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (h1.trans h2)
  have hw_abs : |w| = ((chainPermOrbitMult orb : ℝ) / (Fintype.card τ.autGroup : ℝ)) *
      |chainCondWeight n d D_V C k p x₀.1.1 x₀.1.2 x₀.2| := by
    dsimp only [w]
    rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg haut_pos.le]; ring
  have h8DV_cancel : (8 * (D_V : ℝ)) ^ r_ex * (Real.sqrt (2 * p)) ^ r_ex ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) h8_sqrt
  have hkn : (k / (n : ℝ)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum =
      (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ^ E_sum := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
  have hw_nn : 0 ≤ τ.vertexExcess :=
    le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) τ.vertexExcess_ge.2
  have halg := any_pattern_algebra hd hDV hj hMm_ge1 hBc_ge1 hBv_ge1 (by positivity)
    hEw hw_nn (chainVertexExcessSum_ge_half_depth hval) hdecay
  rw [← hkn] at halg
  have htarget : B_v ^ E_sum * patDenom O orb *
      (|w| * Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ)))) ≤
      (Real.sqrt (2 * (n : ℝ))) ^ d :=
    any_frob_assemble (by positivity) hden_pos.le (by positivity) (abs_nonneg _)
      (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (mul_nonneg (zpow_nonneg (Real.sqrt_nonneg _) _) (pow_nonneg (Real.sqrt_nonneg _) _))
      (pow_nonneg (Real.sqrt_nonneg _) _)
      (by positivity) (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (by positivity) (by positivity) (Real.rpow_nonneg (by positivity) _)
      (by positivity) (by positivity)
      hw_abs hsqrt_frob hmult_fac hW_le h2E_le hpn_bound hden_le halg h8DV_cancel
  have hBv_pos : 0 < B_v ^ E_sum := Real.rpow_pos_of_pos (by linarith) E_sum
  have hinv_eq : (B_v ^ E_sum)⁻¹ = B_v ^ (-E_sum) := (Real.rpow_neg (by linarith) E_sum).symm
  calc |w| * Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ)))
      = (B_v ^ E_sum * patDenom O orb)⁻¹ *
          (B_v ^ E_sum * patDenom O orb * (|w| * Real.sqrt (Cslib.BitString.bernoulliAverage p
            fun ω ↦ Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ)))) := by
        field_simp [hBv_pos.ne', hden_pos.ne']
    _ ≤ (B_v ^ E_sum * patDenom O orb)⁻¹ * (Real.sqrt (2 * (n : ℝ))) ^ d :=
        mul_le_mul_of_nonneg_left htarget (by positivity)
    _ = B_v ^ (-E_sum) * (Real.sqrt (2 * (n : ℝ))) ^ d * (patDenom O orb)⁻¹ := by
        rw [_root_.mul_inv_rev, hinv_eq]; ring

end Papers.arxiv_2111_09250
