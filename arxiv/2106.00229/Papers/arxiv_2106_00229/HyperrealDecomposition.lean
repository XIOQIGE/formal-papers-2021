module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Bottazzi, Mikhail G. Katz,
   "Infinitesimals via Cauchy sequences: Refining the classical equivalence", arXiv:2106.00229
   (v1), https://arxiv.org/abs/2106.00229, DOI: https://doi.org/10.1515/math-2021-0048. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00229.InfinitesimalDifferentiation
public import Papers.arxiv_2106_00229.InfinitesimalIntegration
public import Papers.arxiv_2106_00229.PPointIsomorphism

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hyperreal Decomposition $D_U \sqcup I_U^{-1} = \mathbb{R}^{\mathbb{N}}/U$ and Selective
Ultrafilters

Formalization of Corollary 3.3, Benci–Di Nasso selective ultrafilter characterizations, and P-point
calculus shadow bridges for Bottazzi–Katz (`arXiv:2106.00229`).
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2106_00229

open Filter Ultrafilter MeasureTheory
open scoped Topology

/-! ### 1. Disjoint Decomposition $D_U \sqcup I_U^{-1} =
  \mathbb{R}^{\mathbb{N}} / U$ (Corollary 3.3) -/

/-- The embedded image of $D_U$ inside the hyperreal field `Filter.Germ (U : Filter ℕ) ℝ`. -/
def embeddedCauchySubring (U : Ultrafilter ℕ) : Set (Filter.Germ (U : Filter ℕ) ℝ) :=
  Set.range (toGermRingHom U)

/-- Definitional unfolding of `embeddedCauchySubring`. -/
theorem embeddedCauchySubring_def (U : Ultrafilter ℕ) :
    embeddedCauchySubring U = Set.range (toGermRingHom U) := rfl

/-- Membership in `embeddedCauchySubring U` via `Set.range (toGermRingHom U)`. -/
@[simp]
theorem mem_embeddedCauchySubring_iff {U : Ultrafilter ℕ} {z : Filter.Germ (U : Filter ℕ) ℝ} :
    z ∈ embeddedCauchySubring U ↔ ∃ x : CauchyUltrafilterQuot U, toGermRingHom U x = z :=
  Iff.rfl

/-- The set $I_U^{-1} \subseteq \mathbb{R}^{\mathbb{N}} / U$ of multiplicative inverses of nonzero
infinitesimals from `infinitesimalIdeal U`. -/
def invNonzeroInfinitesimals (U : Ultrafilter ℕ) : Set (Filter.Germ (U : Filter ℕ) ℝ) :=
  {z : Filter.Germ (U : Filter ℕ) ℝ |
    ∃ x ∈ infinitesimalIdeal U, x ≠ 0 ∧ (toGermRingHom U x)⁻¹ = z}

/-- Definitional unfolding of `invNonzeroInfinitesimals`. -/
theorem invNonzeroInfinitesimals_def (U : Ultrafilter ℕ) :
    invNonzeroInfinitesimals U =
      {z : Filter.Germ (U : Filter ℕ) ℝ |
        ∃ x ∈ infinitesimalIdeal U, x ≠ 0 ∧ (toGermRingHom U x)⁻¹ = z} := rfl

/-- Membership characterization for `invNonzeroInfinitesimals U`. -/
@[simp]
theorem mem_invNonzeroInfinitesimals_iff {U : Ultrafilter ℕ} {z : Filter.Germ (U : Filter ℕ) ℝ} :
    z ∈ invNonzeroInfinitesimals U ↔
      ∃ x ∈ infinitesimalIdeal U, x ≠ 0 ∧ (toGermRingHom U x)⁻¹ = z := Iff.rfl

/-- `embeddedCauchySubring U` and `invNonzeroInfinitesimals U` are disjoint for every `U`. -/
theorem disjoint_embeddedCauchySubring_invNonzeroInfinitesimals (U : Ultrafilter ℕ) :
    Disjoint (embeddedCauchySubring U) (invNonzeroInfinitesimals U) :=
  Set.disjoint_right.mpr fun _ ⟨_, hx, hx0, h⟩ ↦
    h ▸ inv_toGermRingHom_notMem_range_of_mem_infinitesimalIdeal hx hx0

private lemma embeddedCauchySubring_union_invNonzeroInfinitesimals_eq_univ_iff_surjective
    (U : Ultrafilter ℕ) :
    embeddedCauchySubring U ∪ invNonzeroInfinitesimals U = Set.univ ↔
      Function.Surjective (toFiniteHyperreal U) := by
  rw [surjective_toFiniteHyperreal_iff]
  refine ⟨fun huniv z hz ↦ ?_, fun hsurj ↦ Set.eq_univ_of_forall fun z ↦ ?_⟩
  · rcases huniv ▸ Set.mem_univ z with hzD | ⟨x, hx, hx0, rfl⟩
    · exact hzD
    · exact ((archimedeanClassMk_inv_neg_of_mem_infinitesimalIdeal hx hx0).not_ge hz).elim
  · rcases le_or_gt 0 (ArchimedeanClass.mk z) with hz_fin | hz_inf
    · exact Or.inl (hsurj z hz_fin)
    · have hz0 : z ≠ 0 := by
        rintro rfl; rw [ArchimedeanClass.mk_zero] at hz_inf; exact not_top_lt hz_inf
      have hinv_pos : 0 < ArchimedeanClass.mk z⁻¹ := by
        by_contra! hle
        have hlt : ArchimedeanClass.mk (z * z⁻¹) < 0 := by
          rw [ArchimedeanClass.mk_mul]
          exact (add_le_add_right hle _).trans_lt (by simpa only [add_zero] using hz_inf)
        rw [mul_inv_cancel₀ hz0, ArchimedeanClass.mk_one] at hlt; exact lt_irrefl _ hlt
      obtain ⟨x, hx⟩ := hsurj z⁻¹ hinv_pos.le
      refine Or.inr ⟨x, mem_infinitesimalIdeal_iff.mpr (hx.symm ▸ hinv_pos),
        fun hx0 ↦ inv_ne_zero hz0 (hx ▸ toGermRingHom_eq_zero_iff.mpr hx0), ?_⟩
      rw [hx, inv_inv]

/-- For a P-point `U`, `Filter.Germ (U : Filter ℕ) ℝ` decomposes as
`embeddedCauchySubring U ∪ invNonzeroInfinitesimals U` (Corollary 3.3). -/
theorem embeddedCauchySubring_union_invNonzeroInfinitesimals_of_isPPoint {U : Ultrafilter ℕ}
    (hU : U.IsPPoint) :
    embeddedCauchySubring U ∪ invNonzeroInfinitesimals U = Set.univ :=
  (embeddedCauchySubring_union_invNonzeroInfinitesimals_eq_univ_iff_surjective U).mpr
    (surjective_toFiniteHyperreal_of_isPPoint hU)

/-- Sharp converse for free ultrafilters: `Filter.Germ (U : Filter ℕ) ℝ` decomposes as
`embeddedCauchySubring U ∪ invNonzeroInfinitesimals U` iff `U` is a P-point. -/
theorem embeddedCauchySubring_union_invNonzeroInfinitesimals_eq_univ_iff
    {U : Ultrafilter ℕ} (hU : U.IsFree) :
    embeddedCauchySubring U ∪ invNonzeroInfinitesimals U = Set.univ ↔ U.IsPPoint :=
  (embeddedCauchySubring_union_invNonzeroInfinitesimals_eq_univ_iff_surjective U).trans
    (isPPoint_iff_surjective_toFiniteHyperreal hU).symm

/-- For any free ultrafilter `U`, `(toGermRingHom U (cauchyQuotMk U invSuccRealCauchy))⁻¹` lies in
`invNonzeroInfinitesimals U`. -/
theorem inv_toGermRingHom_invSucc_mem_invNonzeroInfinitesimals {U : Ultrafilter ℕ}
    (hU : U.IsFree) :
    (toGermRingHom U (cauchyQuotMk U invSuccRealCauchy))⁻¹ ∈ invNonzeroInfinitesimals U :=
  mem_invNonzeroInfinitesimals_iff.mpr
    ⟨cauchyQuotMk U invSuccRealCauchy, mem_infinitesimalIdeal_invSucc hU,
      ne_zero_cauchyQuotMk_invSucc U, rfl⟩

/-! ### 2. Infinite-Sequence Representatives of $I_U^{-1}$ -/

/-- Every element of `invNonzeroInfinitesimals U` for a free ultrafilter `U` is represented by a
sequence `w : ℕ → ℝ` with `|w n| → ∞` along `Filter.atTop`. -/
theorem exists_tendsto_abs_atTop_of_mem_invNonzeroInfinitesimals {U : Ultrafilter ℕ}
    (hU : U.IsFree) {z : Filter.Germ (U : Filter ℕ) ℝ} (hz : z ∈ invNonzeroInfinitesimals U) :
    ∃ w : ℕ → ℝ, Filter.Tendsto (fun n : ℕ ↦ |w n|) Filter.atTop Filter.atTop ∧
      (w : Filter.Germ (U : Filter ℕ) ℝ) = z := by
  classical
  obtain ⟨x, hx, hx0, rfl⟩ := mem_invNonzeroInfinitesimals_iff.mp hz
  obtain ⟨u, hu0, rfl⟩ := (mem_infinitesimalIdeal_iff_exists_null_seq hU).mp hx
  have hneU : {n : ℕ | (u : ℕ → ℝ) n ≠ 0} ∈ U :=
    U.compl_mem_iff_notMem.mpr (cauchyQuotMk_eq_zero_iff.not.mp hx0)
  let w : ℕ → ℝ := fun n ↦ if (u : ℕ → ℝ) n = 0 then (n : ℝ) + 1 else ((u : ℕ → ℝ) n)⁻¹
  refine ⟨w, Filter.tendsto_atTop.mpr fun B ↦ ?_, ?_⟩
  · let M : ℝ := max B 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have hM_ge : B ≤ M := le_max_left B 1
    have hu_small : ∀ᶠ n : ℕ in Filter.atTop, |(u : ℕ → ℝ) n| < M⁻¹ := by
      simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hu0 M⁻¹ (inv_pos.mpr hM_pos)
    obtain ⟨N, hN⟩ := exists_nat_gt M
    have hn_large : ∀ᶠ n : ℕ in Filter.atTop, M ≤ (n : ℝ) + 1 :=
      Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith⟩
    filter_upwards [hu_small, hn_large] with n hus hnl
    dsimp only [w]; split_ifs with hun0
    · rw [abs_of_pos (by positivity)]; exact hM_ge.trans hnl
    · rw [abs_inv]; exact hM_ge.trans (le_of_lt ((lt_inv_comm₀ hM_pos (abs_pos.mpr hun0)).mpr hus))
  · symm; refine inv_eq_of_mul_eq_one_right ?_
    rw [toGermRingHom_cauchyQuotMk, ← Filter.Germ.coe_mul]
    refine Filter.Germ.coe_eq.mpr (Filter.mem_of_superset hneU fun n hn ↦ ?_)
    change (u : ℕ → ℝ) n * w n = 1; simp only [w, ite_eq_right hn, mul_inv_cancel₀ hn]

/-- Positive version: every strictly positive element of `invNonzeroInfinitesimals U` for a free
ultrafilter `U` is represented by a sequence `w : ℕ → ℝ` tending to `+∞` along `Filter.atTop`. -/
theorem exists_tendsto_atTop_of_mem_invNonzeroInfinitesimals_of_pos {U : Ultrafilter ℕ}
    (hU : U.IsFree) {z : Filter.Germ (U : Filter ℕ) ℝ} (hz : z ∈ invNonzeroInfinitesimals U)
    (hpos : 0 < z) :
    ∃ w : ℕ → ℝ, Filter.Tendsto w Filter.atTop Filter.atTop ∧
      (w : Filter.Germ (U : Filter ℕ) ℝ) = z := by
  obtain ⟨w₀, hw₀, rfl⟩ := exists_tendsto_abs_atTop_of_mem_invNonzeroInfinitesimals hU hz
  exact ⟨fun n ↦ |w₀ n|, hw₀, Filter.Germ.coe_eq.mpr
    (Filter.mem_of_superset (Filter.Germ.coe_lt.mp hpos) fun _ hn ↦ abs_of_pos hn)⟩

/-- Along any free ultrafilter `U`, a sequence `w : ℕ → ℝ` with `|w n| → ∞` represents an
infinite hyperreal (`ArchimedeanClass.mk (w : Filter.Germ (U : Filter ℕ) ℝ) < 0`). -/
theorem archimedeanClassMk_neg_of_tendsto_abs_atTop {U : Ultrafilter ℕ} (hU : U.IsFree)
    {w : ℕ → ℝ} (hw : Filter.Tendsto (fun n : ℕ ↦ |w n|) Filter.atTop Filter.atTop) :
    ArchimedeanClass.mk (w : Filter.Germ (U : Filter ℕ) ℝ) < 0 := by
  by_contra! hnonneg
  obtain ⟨C, hC⟩ := (PaperLib.Ultrafilter.mem_nearstandard_real_iff_exists_abs_le U).mp
    ((mem_nearstandard_real_iff_archimedeanClassMk_nonneg U _).mpr hnonneg)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hC
  obtain ⟨n, ⟨hnlo, hnhi⟩, hnge⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    (Filter.inter_mem (Filter.Germ.coe_le.mp hlo) (Filter.Germ.coe_le.mp hhi))
    (hU.eventually_ge_of_tendsto_atTop hw (C + 1)))
  change C + 1 ≤ |w n| at hnge
  have habs_le : |w n| ≤ C := abs_le.mpr ⟨hnlo, hnhi⟩; linarith

/-! ### 3. Benci–Di Nasso Selective Ultrafilter Characterizations -/

private lemma infinite_of_isFree_of_mem {U : Ultrafilter ℕ} (hU : U.IsFree) {Y : Set ℕ}
    (hY : Y ∈ U) : Y.Infinite :=
  fun hfin ↦ (isFree_iff_notMem_of_finite U).mp hU Y hfin hY

private lemma exists_partition_index {I : ℕ → Set ℕ} (hI : Filter.IsFiniteNatPartition I) :
    ∃ g : ℕ → ℕ, (∀ x : ℕ, x ∈ I (g x)) ∧ (∀ {x n : ℕ}, x ∈ I n → g x = n) := by
  classical
  obtain ⟨_, hdisj, hcov⟩ := Filter.isFiniteNatPartition_iff.mp hI
  have hex : ∀ x : ℕ, ∃ n : ℕ, x ∈ I n := fun x ↦ Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
  exact ⟨fun x ↦ Nat.find (hex x), fun x ↦ Nat.find_spec (hex x),
    fun hxn ↦ by_contra fun hne ↦ Set.disjoint_left.mp (hdisj hne) (Nat.find_spec (hex _)) hxn⟩

private lemma isFiniteNatPartition_Ico_of_zero {c : ℕ → ℕ} (hc0 : c 0 = 0) (hc : StrictMono c) :
    Filter.IsFiniteNatPartition (fun k : ℕ ↦ Set.Ico (c k) (c (k + 1))) := by
  have hdisj_lt : ∀ k₁ k₂ : ℕ, k₁ < k₂ →
      Disjoint (Set.Ico (c k₁) (c (k₁ + 1))) (Set.Ico (c k₂) (c (k₂ + 1))) :=
    fun _ _ hlt ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      not_lt_of_ge ((hc.monotone (Nat.succ_le_of_lt hlt)).trans hx₂.1) hx₁.2
  refine Filter.isFiniteNatPartition_iff.mpr ⟨fun _ ↦ Set.finite_Ico _ _,
    fun k₁ k₂ hne ↦ (lt_or_gt_of_ne hne).elim (hdisj_lt k₁ k₂) fun h ↦ (hdisj_lt k₂ k₁ h).symm,
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_⟩
  classical
  have hex : ∃ m : ℕ, x < c (m + 1) := ⟨x, lt_of_lt_of_le (Nat.lt_succ_self x) (hc.id_le (x + 1))⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases eq_or_ne (Nat.find hex) 0 with hm | hm
  · simp [hm, hc0]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hm
    simpa only [hd] using not_lt.mp (Nat.find_min hex (by omega) : ¬ x < c (d + 1))

private lemma exists_strictAntiOn_of_isSelective_pos_null {U : Ultrafilter ℕ} (hU : U.IsSelective)
    {f₁ : ℕ → ℝ} (hf₁_pos : ∀ n : ℕ, 0 < f₁ n)
    (hf₁_zero : Filter.Tendsto f₁ Filter.atTop (nhds 0)) :
    ∃ Y ∈ U, StrictAntiOn f₁ Y := by
  classical
  have hex_x : ∀ x : ℕ, ∃ N : ℕ, ∀ y : ℕ, N ≤ y → f₁ y < f₁ x := fun x ↦ by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hf₁_zero _ (hf₁_pos x))
    exact ⟨N, fun y hy ↦ by
      have hd := hN y hy; rwa [Real.dist_eq, sub_zero, abs_of_pos (hf₁_pos y)] at hd⟩
  let nextBound : ℕ → ℕ := fun K ↦ (Finset.range K).sup fun x ↦ Nat.find (hex_x x)
  have hnextBound : ∀ {K x y : ℕ}, x < K → nextBound K ≤ y → f₁ y < f₁ x := fun {K x y} hxK hy ↦
    have hspec : ∀ z : ℕ, Nat.find (hex_x x) ≤ z → f₁ z < f₁ x := Nat.find_spec (hex_x x)
    hspec y ((Finset.le_sup (Finset.mem_range.mpr hxK)).trans hy)
  let b : ℕ → ℕ := fun m ↦ Nat.rec 0 (fun _ bm ↦ max (bm + 1) (nextBound bm)) m
  have hb_strict : StrictMono b := strictMono_nat_of_lt_succ fun m ↦
    lt_of_lt_of_le (Nat.lt_succ_self (b m)) (le_max_left _ _)
  let c : ℕ → ℕ := fun r ↦ b (2 * r)
  have hc_strict : StrictMono c := fun r₁ r₂ hr ↦ hb_strict (show 2 * r₁ < 2 * r₂ by omega)
  obtain ⟨S, hSU, hcard⟩ := (isQPoint_iff_forall_finite_partition_selector.mp hU.isQPoint).2 _
    (isFiniteNatPartition_Ico_of_zero (c := c) rfl hc_strict)
  let J : ℕ → Set ℕ := fun m ↦ Set.Ico (b m) (b (m + 1))
  have hJ_cov : (⋃ m : ℕ, J m) = Set.univ :=
    (Filter.isFiniteNatPartition_iff.mp (isFiniteNatPartition_Ico_of_zero rfl hb_strict)).2.2
  let E : ℕ → Set ℕ := fun p ↦ ⋃ r : ℕ, J (2 * r + p)
  have hS_sub : S ⊆ (S ∩ E 0) ∪ (S ∩ E 1) := fun x hxS ↦ by
    obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp (hJ_cov ▸ Set.mem_univ x)
    rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
    · exact Or.inl ⟨hxS, Set.mem_iUnion.mpr ⟨r, by simpa only [add_zero] using hxm⟩⟩
    · exact Or.inr ⟨hxS, Set.mem_iUnion.mpr ⟨r, hxm⟩⟩
  have hanti_p : ∀ p : ℕ, p ≤ 1 → StrictAntiOn f₁ (S ∩ E p) := by
    intro p hp x ⟨hxS, hxE⟩ y ⟨hyS, hyE⟩ hxy
    obtain ⟨r₁, hxr₁⟩ := Set.mem_iUnion.mp hxE
    obtain ⟨r₂, hyr₂⟩ := Set.mem_iUnion.mp hyE
    have hr_le : r₁ ≤ r₂ := by
      by_contra! hgt
      exact not_lt_of_ge ((hb_strict.monotone (show 2 * r₂ + p + 1 ≤ 2 * r₁ + p by omega)).trans
        hxr₁.1) (hxy.trans hyr₂.2)
    have hr_ne : r₁ ≠ r₂ := by
      rintro rfl
      have hsub : J (2 * r₁ + p) ⊆ Set.Ico (c r₁) (c (r₁ + 1)) := fun z hz ↦
        ⟨(hb_strict.monotone (show 2 * r₁ ≤ 2 * r₁ + p by omega)).trans hz.1,
          hz.2.trans_le (hb_strict.monotone (show 2 * r₁ + p + 1 ≤ 2 * (r₁ + 1) by omega))⟩
      exact hxy.ne ((Set.ncard_le_one_iff ((Set.finite_Ico _ _).subset Set.inter_subset_right)).mp
        (hcard r₁) ⟨hxS, hsub hxr₁⟩ ⟨hyS, hsub hyr₂⟩)
    exact hnextBound hxr₁.2 ((le_max_right _ _).trans
      ((hb_strict.monotone (show 2 * r₁ + p + 2 ≤ 2 * r₂ + p by omega)).trans hyr₂.1))
  rcases U.union_mem_iff.mp (Filter.mem_of_superset hSU hS_sub) with h0U | h1U
  · exact ⟨S ∩ E 0, h0U, hanti_p 0 (by omega)⟩
  · exact ⟨S ∩ E 1, h1U, hanti_p 1 le_rfl⟩

private lemma exists_strictAnti_tendsto_zero_eqOn {Y : Set ℕ} (hY : Y.Infinite) {f₁ : ℕ → ℝ}
    (hf₁_pos : ∀ n : ℕ, 0 < f₁ n) (hf₁_zero : Filter.Tendsto f₁ Filter.atTop (nhds 0))
    (hf₁_anti : StrictAntiOn f₁ Y) :
    ∃ u : ℕ → ℝ, StrictAnti u ∧ Filter.Tendsto u Filter.atTop (nhds 0) ∧
      ∀ x ∈ Y, u x = f₁ x := by
  classical
  have hex_nxt : ∀ m : ℕ, ∃ z : ℕ, m ≤ z ∧ z ∈ Y := fun m ↦
    let ⟨z, hzY, hzm⟩ := (hY.sdiff (Set.finite_lt_nat m)).nonempty; ⟨z, not_lt.mp hzm, hzY⟩
  let nxt : ℕ → ℕ := fun m ↦ Nat.find (hex_nxt m)
  have hnxt_ge : ∀ m : ℕ, m ≤ nxt m := fun m ↦ (Nat.find_spec (hex_nxt m)).1
  have hnxt_mem : ∀ m : ℕ, nxt m ∈ Y := fun m ↦ (Nat.find_spec (hex_nxt m)).2
  have hnxt_le : ∀ {m z : ℕ}, z ∈ Y → m ≤ z → nxt m ≤ z :=
    fun {m _} hzY hmz ↦ Nat.find_min' (hex_nxt m) ⟨hmz, hzY⟩
  have hnxt_of_mem : ∀ {x : ℕ}, x ∈ Y → nxt x = x :=
    fun hxY ↦ le_antisymm (hnxt_le hxY le_rfl) (hnxt_ge _)
  have hnxt_of_notMem : ∀ {m : ℕ}, m ∉ Y → nxt (m + 1) = nxt m := fun {m} hmY ↦
    le_antisymm (hnxt_le (hnxt_mem m) (Nat.succ_le_of_lt
        (lt_of_le_of_ne (hnxt_ge m) fun heq ↦ hmY (heq ▸ hnxt_mem m))))
      (hnxt_le (hnxt_mem (m + 1)) ((Nat.le_succ m).trans (hnxt_ge (m + 1))))
  let y₀ : ℕ := nxt 0
  have hex_prv : ∀ {i : ℕ}, y₀ ≤ i → ∃ k : ℕ, i - k ∈ Y := fun {i} hi ↦
    ⟨i - y₀, (Nat.sub_sub_self hi).symm ▸ hnxt_mem 0⟩
  let prv : ℕ → ℕ := fun i ↦ if hi : y₀ ≤ i then i - Nat.find (hex_prv hi) else y₀
  have hprv_mem : ∀ {i : ℕ}, y₀ ≤ i → prv i ∈ Y := fun hi ↦ by
    simp only [prv, dite_eq_left hi]; exact Nat.find_spec (hex_prv hi)
  have hprv_le : ∀ {i : ℕ}, y₀ ≤ i → prv i ≤ i := fun hi ↦ by
    simp only [prv, dite_eq_left hi]; exact Nat.sub_le _ _
  have hprv_ge : ∀ {i z : ℕ}, y₀ ≤ i → z ∈ Y → z ≤ i → z ≤ prv i := fun {i z} hi hzY hzi ↦ by
    have hfind : Nat.find (hex_prv hi) ≤ i - z :=
      Nat.find_min' (hex_prv hi) ((Nat.sub_sub_self hzi).symm ▸ hzY)
    simp only [prv, dite_eq_left hi]; omega
  have hprv_of_mem : ∀ {x : ℕ}, x ∈ Y → prv x = x := fun {x} hxY ↦
    have hx0 : y₀ ≤ x := hnxt_le hxY (Nat.zero_le x)
    le_antisymm (hprv_le hx0) (hprv_ge hx0 hxY le_rfl)
  let u : ℕ → ℝ := fun i ↦
    if i < y₀ then f₁ y₀ + ((y₀ : ℝ) - (i : ℝ))
    else f₁ (nxt (i + 1)) + (f₁ (prv i) - f₁ (nxt (i + 1))) * ((i - prv i : ℕ) + 1 : ℝ)⁻¹
  have hu_on_Y : ∀ x ∈ Y, u x = f₁ x := fun x hxY ↦ by
    have hnot_lt : ¬ x < y₀ := not_lt_of_ge (hnxt_le hxY (Nat.zero_le x))
    simp only [u, ite_eq_right hnot_lt, hprv_of_mem hxY, Nat.sub_self, Nat.cast_zero, zero_add,
      inv_one, mul_one, add_sub_cancel]
  have hu_strict : StrictAnti u := strictAnti_nat_of_succ_lt fun i ↦ by
    by_cases hi1 : i + 1 < y₀
    · simp only [u, ite_eq_left hi1, ite_eq_left (Nat.lt_of_succ_lt hi1), Nat.cast_add,
        Nat.cast_one]; linarith
    · by_cases hi0 : i < y₀
      · have hieq : i + 1 = y₀ := by omega
        have hi_cast : (i : ℝ) + 1 = (y₀ : ℝ) := by exact_mod_cast hieq
        have h_left : u (i + 1) = f₁ y₀ := hieq ▸ hu_on_Y y₀ (hnxt_mem 0)
        rw [h_left]; simp only [u, ite_eq_left hi0]; linarith
      · have hy0_i : y₀ ≤ i := not_lt.mp hi0
        have hy0_i1 : y₀ ≤ i + 1 := Nat.le_succ_of_le hy0_i
        have hdf_pos : 0 < f₁ (prv i) - f₁ (nxt (i + 1)) := sub_pos.mpr
          (hf₁_anti (hprv_mem hy0_i) (hnxt_mem (i + 1))
            (lt_of_le_of_lt (hprv_le hy0_i) (Nat.lt_of_succ_le (hnxt_ge (i + 1)))))
        by_cases hi1Y : i + 1 ∈ Y
        · rw [hu_on_Y (i + 1) hi1Y]; simp only [u, ite_eq_right hi0, hnxt_of_mem hi1Y]
          have hdf_pos' : 0 < f₁ (prv i) - f₁ (i + 1) := hnxt_of_mem hi1Y ▸ hdf_pos
          have : 0 < (f₁ (prv i) - f₁ (i + 1)) * ((i - prv i : ℕ) + 1 : ℝ)⁻¹ :=
            mul_pos hdf_pos' (by positivity)
          linarith
        · have hne_i1 : prv (i + 1) ≠ i + 1 := fun h ↦ hi1Y (h ▸ hprv_mem hy0_i1)
          have hprv_eq : prv (i + 1) = prv i := le_antisymm
            (hprv_ge hy0_i (hprv_mem hy0_i1)
              (Nat.le_of_lt_succ (lt_of_le_of_ne (hprv_le hy0_i1) hne_i1)))
            (hprv_ge hy0_i1 (hprv_mem hy0_i) (Nat.le_succ_of_le (hprv_le hy0_i)))
          simp only [u, ite_eq_right hi1, ite_eq_right hi0, hprv_eq, hnxt_of_notMem hi1Y]
          have hsub_lt : ((i - prv i : ℕ) : ℝ) < ((i + 1 - prv i : ℕ) : ℝ) := by
            have := hprv_le hy0_i; exact_mod_cast (show i - prv i < i + 1 - prv i by omega)
          have hinv_lt : ((i + 1 - prv i : ℕ) + 1 : ℝ)⁻¹ < ((i - prv i : ℕ) + 1 : ℝ)⁻¹ :=
            (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith)
          have := mul_lt_mul_of_pos_left hinv_lt hdf_pos; linarith
  have hu_pos : ∀ i : ℕ, 0 < u i := fun i ↦ by
    have hle := hu_strict.antitone (hnxt_ge i)
    rw [hu_on_Y (nxt i) (hnxt_mem i)] at hle; exact (hf₁_pos _).trans_le hle
  have hu_zero : Filter.Tendsto u Filter.atTop (nhds 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hf₁_zero ε hε)
    obtain ⟨x₀, hx₀Y, hx₀N⟩ := (hY.sdiff (Set.finite_lt_nat N)).nonempty
    have hfx₀ : f₁ x₀ < ε := by
      have hd := hN x₀ (not_lt.mp hx₀N); rwa [Real.dist_eq, sub_zero, abs_of_pos (hf₁_pos x₀)] at hd
    refine Filter.eventually_atTop.mpr ⟨x₀, fun i hi ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hu_pos i)]
    exact (hu_strict.antitone hi).trans_lt ((hu_on_Y x₀ hx₀Y).trans_lt hfx₀)
  exact ⟨u, hu_strict, hu_zero, hu_on_Y⟩

/-- Benci–Di Nasso characterization of selective ultrafilters via positive infinitesimals: for a
free ultrafilter `U` on `ℕ`, `U` is selective iff every strictly positive infinitesimal in
`Filter.Germ (U : Filter ℕ) ℝ` is represented by a strictly decreasing real null sequence. -/
theorem isSelective_iff_forall_pos_infinitesimal_exists_strictAnti_tendsto_zero
    {U : Ultrafilter ℕ} (hU : U.IsFree) :
    U.IsSelective ↔
      ∀ ε : Filter.Germ (U : Filter ℕ) ℝ, 0 < ε → 0 < ArchimedeanClass.mk ε →
        ∃ u : ℕ → ℝ, StrictAnti u ∧ Filter.Tendsto u Filter.atTop (nhds 0) ∧
          (u : Filter.Germ (U : Filter ℕ) ℝ) = ε := by
  refine ⟨fun hsel ε hε_pos hε_inf ↦ ?_, fun hanti ↦ ?_⟩
  · classical
    obtain ⟨f₀, hf₀_zero, rfl⟩ :=
      ((isPPoint_iff_cleave_hypothesis hU).mp hsel.isPPoint) ε hε_inf
    have hposU : {n : ℕ | 0 < f₀ n} ∈ U := Filter.Germ.coe_lt.mp hε_pos
    let f₁ : ℕ → ℝ := fun n ↦ if 0 < f₀ n then f₀ n else ((n : ℝ) + 1)⁻¹
    have hf₁_pos : ∀ n : ℕ, 0 < f₁ n := fun n ↦ by
      dsimp only [f₁]
      split_ifs with h
      · exact h
      · positivity
    have hf₁_zero : Filter.Tendsto f₁ Filter.atTop (nhds 0) := by
      refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
      have h₀ : ∀ᶠ n : ℕ in Filter.atTop, dist (f₀ n) 0 < δ :=
        Metric.tendsto_nhds.mp hf₀_zero δ hδ
      have h₁ : ∀ᶠ n : ℕ in Filter.atTop, dist ((invSuccRealCauchy : ℕ → ℝ) n) 0 < δ :=
        Metric.tendsto_nhds.mp tendsto_invSuccRealCauchy δ hδ
      filter_upwards [h₀, h₁] with n hn₀ hn₁
      dsimp only [f₁]
      split_ifs
      · exact hn₀
      · simpa only [invSuccRealCauchy_coe_apply] using hn₁
    obtain ⟨Y, hYU, hY_anti⟩ := exists_strictAntiOn_of_isSelective_pos_null hsel hf₁_pos hf₁_zero
    obtain ⟨u, hu_strict, hu_zero, hu_eqY⟩ := exists_strictAnti_tendsto_zero_eqOn
      (infinite_of_isFree_of_mem hU hYU) hf₁_pos hf₁_zero hY_anti
    refine ⟨u, hu_strict, hu_zero, Filter.Germ.coe_eq.mpr ?_⟩
    refine Filter.mem_of_superset (Filter.inter_mem hYU hposU) fun n ⟨hnY, hn0⟩ ↦ ?_
    change u n = f₀ n
    rw [hu_eqY n hnY]
    exact ite_eq_left hn0
  · rw [isSelective_iff_isPPoint_and_isQPoint]
    refine ⟨(isPPoint_iff_cleave_hypothesis hU).mpr fun ε hε ↦ ?_,
      isQPoint_iff_forall_finite_partition_selector.mpr ⟨(isFree_iff U).mp hU, fun I hI ↦ ?_⟩⟩
    · rcases lt_trichotomy 0 ε with hpos | rfl | hneg
      · obtain ⟨u, -, hu0, hu_eq⟩ := hanti ε hpos hε; exact ⟨u, hu0, hu_eq⟩
      · exact ⟨fun _ ↦ 0, tendsto_const_nhds, rfl⟩
      · have hneg_inf : 0 < ArchimedeanClass.mk (-ε) := by rwa [ArchimedeanClass.mk_neg]
        obtain ⟨u, -, hu0, hu_eq⟩ := hanti (-ε) (neg_pos.mpr hneg) hneg_inf
        refine ⟨fun n ↦ -u n, by simpa only [neg_zero] using hu0.neg, ?_⟩
        change -(u : Filter.Germ (U : Filter ℕ) ℝ) = ε; rw [hu_eq, neg_neg]
    · obtain ⟨hfin, _, _⟩ := Filter.isFiniteNatPartition_iff.mp hI
      obtain ⟨g, hg_mem, hg_eq⟩ := exists_partition_index hI
      let f : ℕ → ℝ := fun x ↦ ((g x : ℝ) + 1)⁻¹
      have hf_pos : 0 < (f : Filter.Germ (U : Filter ℕ) ℝ) :=
        Filter.Germ.coe_lt.mpr (Filter.Eventually.of_forall fun x ↦ by dsimp only [f]; positivity)
      have hf_tendstoU : Filter.Tendsto f (U : Filter ℕ) (nhds 0) := by
        refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
        refine Filter.mem_of_superset ((isFree_iff_compl_mem_of_finite U).mp hU _
          ((Finset.range N).finite_toSet.biUnion fun k _ ↦ hfin k)) fun x hx ↦ ?_
        have hgN : N ≤ g x := by
          by_contra! hlt; exact hx (Set.mem_biUnion (Finset.mem_range.mpr hlt) (hg_mem x))
        have hgt : δ⁻¹ < (g x : ℝ) + 1 :=
          hN.trans_le ((Nat.cast_le.mpr hgN).trans (le_add_of_nonneg_right zero_le_one))
        change dist (f x) 0 < δ
        rw [Real.dist_eq, sub_zero, abs_of_pos (by dsimp only [f]; positivity)]
        exact (inv_lt_comm₀ (by positivity) hδ).mpr hgt
      have hf_inf : 0 < ArchimedeanClass.mk (f : Filter.Germ (U : Filter ℕ) ℝ) :=
        (mem_monadSet_zero_iff_archimedeanClassMk_pos U _).mp
          ((coe_mem_monadSet_iff_tendsto_nhds U f).mpr hf_tendstoU)
      obtain ⟨u, hu_anti, -, hu_eq⟩ := hanti _ hf_pos hf_inf
      refine ⟨{x : ℕ | u x = f x}, Filter.Germ.coe_eq.mp hu_eq, fun n ↦
        (Set.ncard_le_one_iff ((hfin n).subset Set.inter_subset_right)).mpr ?_⟩
      rintro a b ⟨haX, haI⟩ ⟨hbX, hbI⟩
      have hfab : f a = f b := by simp only [f, hg_eq haI, hg_eq hbI]
      exact hu_anti.injective (haX.trans (hfab.trans hbX.symm))

private lemma cauchySeq_restrict_of_monotoneOn {Y : Set ℕ} (hY : Y.Nonempty) {f : ℕ → ℝ}
    (hf_bdd : Bornology.IsBounded (Set.range f)) (hmono : MonotoneOn f Y) :
    CauchySeq (fun k : Y ↦ f k) := by
  obtain ⟨y₀, hy₀⟩ := hY
  have : Nonempty Y := ⟨⟨y₀, hy₀⟩⟩
  have hbdd_above : BddAbove (f '' Y) := hf_bdd.bddAbove.mono (Set.image_subset_range f Y)
  have himg_ne : (f '' Y).Nonempty := ⟨f y₀, y₀, hy₀, rfl⟩
  let s : ℝ := sSup (f '' Y)
  refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
  obtain ⟨_, ⟨y₁, hy₁Y, rfl⟩, hv⟩ := exists_lt_of_lt_csSup himg_ne (sub_lt_self s (half_pos hε))
  refine ⟨⟨y₁, hy₁Y⟩, fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
  have hk₁_lo : s - ε / 2 < f k₁ := hv.trans_le (hmono hy₁Y k₁.2 hk₁)
  have hk₁_hi : f k₁ ≤ s := le_csSup hbdd_above ⟨k₁.1, k₁.2, rfl⟩
  have hk₂_lo : s - ε / 2 < f k₂ := hv.trans_le (hmono hy₁Y k₂.2 hk₂)
  have hk₂_hi : f k₂ ≤ s := le_csSup hbdd_above ⟨k₂.1, k₂.2, rfl⟩
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma isQPoint_of_forall_isBounded_exists_monotoneOn_or_antitoneOn {U : Ultrafilter ℕ}
    (hU : U.IsFree)
    (hmono : ∀ f : ℕ → ℝ, Bornology.IsBounded (Set.range f) →
      ∃ Y ∈ U, MonotoneOn f Y ∨ AntitoneOn f Y) :
    U.IsQPoint := by
  refine isQPoint_iff_forall_finite_partition_selector.mpr ⟨(isFree_iff U).mp hU, fun I hI ↦ ?_⟩
  obtain ⟨hfin, _, _⟩ := Filter.isFiniteNatPartition_iff.mp hI
  obtain ⟨g, hg_mem, hg_eq⟩ := exists_partition_index hI
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have ha_strict : StrictAnti a := fun m n hmn ↦
    (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.succ_lt_succ hmn)
  let d : ℕ → ℝ := fun n ↦ (a n - a (n + 1)) / 2
  have hd_pos : ∀ n : ℕ, 0 < d n := fun n ↦ half_pos (sub_pos.mpr (ha_strict (Nat.lt_succ_self n)))
  let f : ℕ → ℝ := fun x ↦ a (g x) - d (g x) * ((x : ℝ) + 1)⁻¹
  have hf_bounds : ∀ x : ℕ, a (g x + 1) < f x ∧ f x < a (g x) := fun x ↦ by
    have hx_inv_le1 : ((x : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) x])
    have hmul_pos : 0 < d (g x) * ((x : ℝ) + 1)⁻¹ := mul_pos (hd_pos (g x)) (by positivity)
    have hmul_le : d (g x) * ((x : ℝ) + 1)⁻¹ ≤ d (g x) :=
      (mul_le_mul_of_nonneg_left hx_inv_le1 (hd_pos (g x)).le).trans_eq (mul_one _)
    have han_lt : a (g x + 1) < a (g x) := ha_strict (Nat.lt_succ_self (g x))
    exact ⟨by dsimp only [f, d] at *; linarith, by dsimp only [f]; linarith⟩
  have hf_bdd : Bornology.IsBounded (Set.range f) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [Real.norm_eq_abs, abs_of_pos ((by dsimp only [a]; positivity : 0 < a (g x + 1)).trans
      (hf_bounds x).1)]
    exact (hf_bounds x).2.le.trans
      (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (g x)]))
  obtain ⟨Y, hYU, hY_mono | hY_anti⟩ := hmono f hf_bdd
  · exfalso
    obtain ⟨x₀, hx₀Y⟩ := Filter.nonempty_of_mem hYU
    let F : Set ℕ := (⋃ k ∈ Finset.range (g x₀ + 1), I k) ∪ Set.Iic x₀
    have hF_fin : F.Finite :=
      ((Finset.range (g x₀ + 1)).finite_toSet.biUnion fun k _ ↦ hfin k).union
        (Set.finite_le_nat x₀)
    obtain ⟨z, hzY, hznotF⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem hYU ((isFree_iff_compl_mem_of_finite U).mp hU F hF_fin))
    have hxz : x₀ < z := not_le.mp fun hzx ↦ hznotF (Or.inr hzx)
    have hgz : g x₀ + 1 ≤ g z := by
      by_contra! hlt
      exact hznotF (Or.inl (Set.mem_biUnion (Finset.mem_range.mpr hlt) (hg_mem z)))
    exact not_le_of_gt
      ((hf_bounds z).2.trans_le ((ha_strict.antitone hgz).trans (hf_bounds x₀).1.le))
      (hY_mono hx₀Y hzY hxz.le)
  · refine ⟨Y, hYU, fun n ↦
      (Set.ncard_le_one_iff ((hfin n).subset Set.inter_subset_right)).mpr ?_⟩
    have hstrict_block : ∀ {u v : ℕ}, u ∈ Y ∩ I n → v ∈ Y ∩ I n → u < v → False := by
      rintro u v ⟨huY, huI⟩ ⟨hvY, hvI⟩ huv
      have hinv_lt : ((v : ℝ) + 1)⁻¹ < ((u : ℝ) + 1)⁻¹ :=
        (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.succ_lt_succ huv)
      have := mul_lt_mul_of_pos_left hinv_lt (hd_pos n)
      have hfu_lt_fv : f u < f v := by dsimp only [f]; rw [hg_eq huI, hg_eq hvI]; linarith
      exact not_le_of_gt hfu_lt_fv (hY_anti huY hvY huv.le)
    intro u v hu hv; by_contra hne
    exact (lt_or_gt_of_ne hne).elim (hstrict_block hu hv) (hstrict_block hv hu)

/-- Benci–Di Nasso monotone/antitone characterization of selective ultrafilters: for a free
ultrafilter `U` on `ℕ`, `U` is selective iff every bounded real sequence becomes monotone or
antitone on some `Y ∈ U`. -/
theorem isSelective_iff_forall_isBounded_exists_monotoneOn_or_antitoneOn_of_isFree
    {U : Ultrafilter ℕ} (hU : U.IsFree) :
    U.IsSelective ↔
      ∀ f : ℕ → ℝ, Bornology.IsBounded (Set.range f) →
        ∃ Y ∈ U, MonotoneOn f Y ∨ AntitoneOn f Y := by
  refine ⟨fun hsel f hf_bdd ↦ ?_, fun hmono ↦ ?_⟩
  · let L : ℝ := (U : Filter ℕ).limUnder f
    have hlim : Filter.Tendsto f (U : Filter ℕ) (nhds L) := hf_bdd.tendsto_limUnder_ultrafilter U
    by_cases heqU : {i : ℕ | f i = L} ∈ U
    · exact ⟨{i : ℕ | f i = L}, heqU, Or.inl fun a ha b hb _ ↦ le_of_eq (ha.trans hb.symm)⟩
    · have hneU : {i : ℕ | L < f i} ∪ {i : ℕ | f i < L} ∈ U :=
        Filter.mem_of_superset (U.compl_mem_iff_notMem.mpr heqU) fun _ hi ↦
          (lt_or_gt_of_ne hi).symm
      have helper : ∀ {h : ℕ → ℝ}, Filter.Tendsto h (U : Filter ℕ) (nhds 0) →
          {i : ℕ | 0 < h i} ∈ U → ∃ Y ∈ U, AntitoneOn h Y := fun {h} hh0 hh_pos ↦ by
        have hh_inf := (mem_monadSet_zero_iff_archimedeanClassMk_pos U _).mp
          ((coe_mem_monadSet_iff_tendsto_nhds U _).mpr hh0)
        obtain ⟨u, hu_anti, -, hu_eq⟩ :=
          ((isSelective_iff_forall_pos_infinitesimal_exists_strictAnti_tendsto_zero hU).mp hsel)
            (h : Filter.Germ (U : Filter ℕ) ℝ) (Filter.Germ.coe_lt.mpr hh_pos) hh_inf
        exact ⟨{i : ℕ | u i = h i}, Filter.Germ.coe_eq.mp hu_eq,
          fun a ha b hb hab ↦ ha ▸ hb ▸ hu_anti.antitone hab⟩
      rcases U.union_mem_iff.mp hneU with hgtU | hltU
      · obtain ⟨Y, hYU, hantiY⟩ := helper
          (by simpa only [sub_self] using hlim.sub (tendsto_const_nhds (x := L)))
          (Filter.mem_of_superset hgtU fun _ hi ↦ sub_pos.mpr hi)
        exact ⟨Y, hYU, Or.inr fun a ha b hb hab ↦ (sub_le_sub_iff_right L).mp (hantiY ha hb hab)⟩
      · obtain ⟨Y, hYU, hantiY⟩ := helper
          (by simpa only [sub_self] using (tendsto_const_nhds (x := L)).sub hlim)
          (Filter.mem_of_superset hltU fun _ hi ↦ sub_pos.mpr hi)
        exact ⟨Y, hYU, Or.inl fun a ha b hb hab ↦ (sub_le_sub_iff_left L).mp (hantiY ha hb hab)⟩
  · rw [isSelective_iff_isPPoint_and_isQPoint]
    refine ⟨(isPPoint_iff_forall_isBounded_exists_cauchySeq_restrict U).mpr ⟨hU, fun f hf ↦ ?_⟩,
      isQPoint_of_forall_isBounded_exists_monotoneOn_or_antitoneOn hU hmono⟩
    obtain ⟨Y, hYU, hY_mono | hY_anti⟩ := hmono f hf
    · exact ⟨Y, hYU, cauchySeq_restrict_of_monotoneOn (Filter.nonempty_of_mem hYU) hf hY_mono⟩
    · obtain ⟨y₀, hy₀⟩ := Filter.nonempty_of_mem hYU
      have : Nonempty Y := ⟨⟨y₀, hy₀⟩⟩
      have hneg_bdd : Bornology.IsBounded (Set.range (-f)) := by
        obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hf
        refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
        rintro _ ⟨i, rfl⟩; simpa only [Pi.neg_apply, norm_neg] using hC (f i) ⟨i, rfl⟩
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
        (cauchySeq_restrict_of_monotoneOn ⟨y₀, hy₀⟩ hneg_bdd
          fun _ ha _ hb hab ↦ neg_le_neg (hY_anti ha hb hab))
      have hC_pos : Filter.Tendsto (fun k : Y ↦ f k) Filter.atTop (nhds (-L)) := by
        simpa only [Pi.neg_apply, neg_neg] using hL.neg
      exact ⟨Y, hYU, hC_pos.cauchySeq⟩

/-- Unconditional selective ultrafilter characterization via monotone/antitone restrictions of
bounded real sequences. -/
theorem isSelective_iff_forall_isBounded_exists_monotoneOn_or_antitoneOn (U : Ultrafilter ℕ) :
    U.IsSelective ↔ U.IsFree ∧
      ∀ f : ℕ → ℝ, Bornology.IsBounded (Set.range f) →
        ∃ Y ∈ U, MonotoneOn f Y ∨ AntitoneOn f Y :=
  ⟨fun hU ↦ ⟨hU.isFree,
      (isSelective_iff_forall_isBounded_exists_monotoneOn_or_antitoneOn_of_isFree hU.isFree).mp hU⟩,
    fun ⟨hfree, hmono⟩ ↦
      (isSelective_iff_forall_isBounded_exists_monotoneOn_or_antitoneOn_of_isFree hfree).mpr hmono⟩

/-! ### 4. P-Point Calculus Shadow Bridges -/

/-- For a P-point `U` and `ContinuousOn f (Set.Icc 0 1)`, every `z ∈ U.starSet (Set.Icc 0 1)` lifts
to a `[0, 1]`-valued Cauchy sequence `u` whose composition `compContinuousOnUnitCauchy`
represents `Filter.Germ.map f z`. -/
theorem map_eq_toGermRingHom_compContinuousOnUnitCauchy_of_isPPoint {U : Ultrafilter ℕ}
    (hU : U.IsPPoint) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {z : Filter.Germ (U : Filter ℕ) ℝ} (hz : z ∈ U.starSet (Set.Icc 0 1)) :
    ∃ (u : realCauchySubring) (hu : ∀ n : ℕ, (u : ℕ → ℝ) n ∈ Set.Icc 0 1),
      toGermRingHom U (cauchyQuotMk U u) = z ∧
      Filter.Germ.map f z =
        toGermRingHom U (cauchyQuotMk U (compContinuousOnUnitCauchy f hf u hu)) := by
  obtain ⟨u, hu, rfl⟩ := exists_mem_realCauchySubring_mem_Icc_of_mem_starSet hU zero_le_one hz
  exact ⟨u, hu, rfl, (toGermRingHom_cauchyQuotMk_compContinuousOnUnitCauchy U f hf u hu).symm⟩

/-- P-point differentiation bridge: for a P-point `U`, `HasDerivWithinAt f f' (Set.Icc 0 1) x`, and
any nonzero infinitesimal `ε` with `x + ε ∈ [0, 1]^*`, `hyperrealDiffQuotient U f x ε` lifts to
`q : CauchyUltrafilterQuot U` with `shadowRingHom U hU.isFree q = f'`. -/
theorem shadowRingHom_hyperrealDiffQuotient_eq_of_isPPoint {U : Ultrafilter ℕ}
    (hU : U.IsPPoint) {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivWithinAt f f' (Set.Icc 0 1) x)
    {ε : Filter.Germ (U : Filter ℕ) ℝ} (hε_inf : 0 < ArchimedeanClass.mk ε) (hε_ne : ε ≠ 0)
    (hxε : (x : Filter.Germ (U : Filter ℕ) ℝ) + ε ∈ U.starSet (Set.Icc 0 1)) :
    ∃ q : CauchyUltrafilterQuot U,
      toGermRingHom U q = hyperrealDiffQuotient U f x ε ∧
      shadowRingHom U hU.isFree q = f' := by
  have hfin := archimedeanClassMk_hyperrealDiffQuotient_nonneg_of_hasDerivWithinAt
    U hf hε_inf hε_ne hxε
  obtain ⟨q, hq⟩ := surjective_toFiniteHyperreal_iff.mp
    (surjective_toFiniteHyperreal_of_isPPoint hU) _ hfin
  refine ⟨q, hq, ?_⟩
  rw [← stdPart_toGermRingHom_eq_shadowRingHom U hU.isFree q, hq,
    stdPart_hyperrealDiffQuotient_eq_of_hasDerivWithinAt U hf hε_inf hε_ne hxε]

/-- P-point integration bridge: for a P-point `U`, `ContinuousOn f (Set.Icc 0 1)`, and any infinite
hypernatural `μ`, `hyperfiniteRightRiemannSum U f μ` lifts to `s : CauchyUltrafilterQuot U`
with `shadowRingHom U hU.isFree s = ∫ x in (0 : ℝ)..1, f x`. -/
theorem shadowRingHom_hyperfiniteRightRiemannSum_eq_of_isPPoint {U : Ultrafilter ℕ}
    (hU : U.IsPPoint) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {μ : Filter.Germ (U : Filter ℕ) ℕ} (hμ : IsInfiniteHypernat U μ) :
    ∃ s : CauchyUltrafilterQuot U,
      toGermRingHom U s = hyperfiniteRightRiemannSum U f μ ∧
      shadowRingHom U hU.isFree s = ∫ x in (0 : ℝ)..1, f x := by
  have hfin := archimedeanClassMk_hyperfiniteRightRiemannSum_nonneg U hf hμ
  obtain ⟨s, hs⟩ := surjective_toFiniteHyperreal_iff.mp
    (surjective_toFiniteHyperreal_of_isPPoint hU) _ hfin
  refine ⟨s, hs, ?_⟩
  rw [← stdPart_toGermRingHom_eq_shadowRingHom U hU.isFree s, hs,
    stdPart_hyperfiniteRightRiemannSum_eq_intervalIntegral U hf hμ]

/-! ### 5. Joint Intended-Domain Witnesses -/

/-- Joint intended-domain witness under `Cardinal.ContinuumHypothesis` for P-point decomposition
and an infinite element in `invNonzeroInfinitesimals U`. -/
theorem exists_ppoint_hyperreal_decomposition_of_continuumHypothesis
    (hCH : Cardinal.ContinuumHypothesis) :
    ∃ U : Ultrafilter ℕ,
      U.IsPPoint ∧
      Function.Surjective (toFiniteHyperreal U) ∧
      embeddedCauchySubring U ∪ invNonzeroInfinitesimals U = Set.univ ∧
      Disjoint (embeddedCauchySubring U) (invNonzeroInfinitesimals U) ∧
      (toGermRingHom U (cauchyQuotMk U invSuccRealCauchy))⁻¹ ∈ invNonzeroInfinitesimals U := by
  obtain ⟨U, hU⟩ := exists_isPPoint_of_continuumHypothesis hCH
  exact ⟨U, hU, surjective_toFiniteHyperreal_of_isPPoint hU,
    embeddedCauchySubring_union_invNonzeroInfinitesimals_of_isPPoint hU,
    disjoint_embeddedCauchySubring_invNonzeroInfinitesimals U,
    inv_toGermRingHom_invSucc_mem_invNonzeroInfinitesimals hU.isFree⟩

/-- Joint intended-domain witness on `[0, 1]` over `U = Filter.hyperfilter ℕ` for `f t = t ^ 2`,
`x = 1 / 2`, `ε = [((n + 1)⁻¹) / 2]`, and `μ = [n + 1]`. -/
theorem hyperfilter_sq_unitIcc_calculus_witness :
    let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
    let f : ℝ → ℝ := fun t ↦ t ^ 2
    let ε : Filter.Germ (U : Filter ℕ) ℝ :=
      ((fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ / 2) : Filter.Germ (U : Filter ℕ) ℝ)
    let μ : Filter.Germ (U : Filter ℕ) ℕ :=
      ((fun n : ℕ ↦ n + 1) : Filter.Germ (U : Filter ℕ) ℕ)
    (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      ContinuousOn f (Set.Icc 0 1) ∧
      HasDerivWithinAt f 1 (Set.Icc 0 1) (1 / 2) ∧
      IntervalIntegrable f volume 0 1 ∧
      (0 < ArchimedeanClass.mk ε ∧ ε ≠ 0 ∧
        ((1 / 2 : ℝ) : Filter.Germ (U : Filter ℕ) ℝ) + ε ∈ U.starSet (Set.Icc 0 1)) ∧
      ArchimedeanClass.stdPart (hyperrealDiffQuotient U f (1 / 2) ε) = 1 ∧
      IsInfiniteHypernat U μ ∧
      ArchimedeanClass.stdPart (hyperfiniteRightRiemannSum U f μ) = 1 / 3 := by
  intro U f ε μ
  have hU : U.IsFree := isFree_hyperfilter ℕ
  have hx : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := (continuous_pow 2).continuousOn
  have hf_deriv : HasDerivWithinAt f 1 (Set.Icc 0 1) (1 / 2) := by
    have hd : HasDerivAt f ((2 : ℕ) * (1 / 2 : ℝ) ^ (2 - 1)) (1 / 2) := hasDerivAt_pow 2 (1 / 2)
    norm_num at hd; exact hd.hasDerivWithinAt
  have hf_int : IntervalIntegrable f volume 0 1 := hf_cont.intervalIntegrable_of_Icc zero_le_one
  have hε_tendsto : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ / 2) (U : Filter ℕ) (nhds 0) :=
    ((by simpa only [zero_div] using tendsto_invSuccRealCauchy.div_const (2 : ℝ) :
      Filter.Tendsto (fun n : ℕ ↦ (invSuccRealCauchy : ℕ →
        ℝ) n / 2) Filter.atTop (nhds 0))).mono_left
      hU.le_atTop
  have hε_inf : 0 < ArchimedeanClass.mk ε :=
    (mem_monadSet_zero_iff_archimedeanClassMk_pos U ε).mp
      ((coe_mem_monadSet_iff_tendsto_nhds U _).mpr hε_tendsto)
  have hε_pos : 0 < ε := Filter.Germ.coe_lt.mpr (Filter.Eventually.of_forall fun n ↦ by
    change (0 : ℝ) < ((n : ℝ) + 1)⁻¹ / 2; positivity)
  have hxε : ((1 / 2 : ℝ) : Filter.Germ (U : Filter ℕ) ℝ) + ε ∈ U.starSet (Set.Icc 0 1) := by
    change ((fun _ : ℕ ↦ (1 / 2 : ℝ)) : Filter.Germ (U : Filter ℕ) ℝ) +
      ((fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ / 2) : Filter.Germ (U : Filter ℕ) ℝ) ∈ U.starSet (Set.Icc 0 1)
    rw [← Filter.Germ.coe_add, coe_mem_starSet]
    refine Filter.Eventually.of_forall fun n ↦ ?_
    have hinv_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by simp only [Pi.add_apply]; linarith, by simp only [Pi.add_apply]; linarith⟩
  have hdiff_std : ArchimedeanClass.stdPart (hyperrealDiffQuotient U f (1 / 2) ε) = 1 :=
    stdPart_hyperrealDiffQuotient_eq_of_hasDerivWithinAt U hf_deriv hε_inf hε_pos.ne' hxε
  have hμ_inf : IsInfiniteHypernat U μ :=
    isInfiniteHypernat_of_tendsto_atTop hU
      (Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b, fun _ hn ↦ by omega⟩)
  have hint_eq : ∫ t in (0 : ℝ)..1, f t = 1 / 3 := by
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ (1 / 3 : ℝ) * s ^ 3) (f t) t := by
      intro t _
      have hd : HasDerivAt (fun s : ℝ ↦ (1 / 3 : ℝ) * s ^ 3)
          ((1 / 3 : ℝ) * ((3 : ℕ) * t ^ (3 - 1))) t :=
        (hasDerivAt_pow 3 t).const_mul (1 / 3 : ℝ)
      convert hd using 1
      change t ^ 2 = (1 / 3 : ℝ) * (↑(3 : ℕ) * t ^ (3 - 1))
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hf_int]; norm_num
  have hsum_std : ArchimedeanClass.stdPart (hyperfiniteRightRiemannSum U f μ) = 1 / 3 := by
    rw [stdPart_hyperfiniteRightRiemannSum_eq_intervalIntegral U hf_cont hμ_inf, hint_eq]
  exact ⟨hx, hf_cont, hf_deriv, hf_int, ⟨hε_inf, hε_pos.ne', hxε⟩, hdiff_std, hμ_inf, hsum_std⟩

end Papers.arxiv_2106_00229

end
