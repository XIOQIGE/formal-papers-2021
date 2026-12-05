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

public import PaperLib.Order.Filter.RapidUltrafilter
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2106_00229.InfinitesimalIdeal
public import Papers.arxiv_2106_00229.PeanoFine

/-!
# P-Point Ultrafilters, Choquet–Cutland Isomorphism, and Cleave's Hypothesis

Formalization of Section 3 (``) of Bottazzi–Katz (`arXiv:2106.00229`):
1. Countable-partition P-point characterizations (`isPPoint_iff_partition`,
   `isPPoint_iff_partition_nonempty`, Definition 3.1) and Rudin's $\mathrm{CH}$ existence
   (`exists_isSelective_of_continuumHypothesis`, `exists_isPPoint_of_continuumHypothesis`).
2. Choquet's bounded-sequence Cauchy-restriction characterization
   (`isPPoint_iff_forall_isBounded_exists_cauchySeq_restrict`,
   `isPPoint_iff_forall_isBounded_exists_mem_realCauchySubring_eventuallyEq`) and compact-interval
   lifting (`exists_mem_realCauchySubring_mem_Icc_of_mem_starSet`).
3. Theorem 3.2 (``), valuation-ring obstruction
   (`valuationRing_cauchyUltrafilterQuot_iff_isPPoint`), Cutland et al.'s equivalence with Cleave's
   hypothesis (`isPPoint_iff_cleave_hypothesis`), and the 7-way `List.TFAE` (`isPPoint_tfae`).
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2106_00229

open Filter Ultrafilter
open scoped Topology

/-! ### 1. Countable-Partition P-Points (Definition 3.1) and CH Existence -/

/-- Countable-partition characterization of P-point ultrafilters on `ℕ` (Definition 3.1): `U` is a
P-point iff `U` is free and every partition `(C n)` of `ℕ` into `U`-negligible sets admits `A ∈ U`
meeting each `C n` in a finite set. -/
theorem isPPoint_iff_partition (U : Ultrafilter ℕ) :
    U.IsPPoint ↔ U.IsFree ∧ ∀ C : ℕ → Set ℕ, Pairwise (Function.onFun Disjoint C) →
      (⋃ n : ℕ, C n) = Set.univ → (∀ n : ℕ, C n ∉ U) →
      ∃ A ∈ U, ∀ n : ℕ, (A ∩ C n).Finite := by
  refine ⟨fun hU ↦ ⟨hU.isFree, fun C _ _ hnot ↦ ?_⟩,
    fun ⟨hfree, hpart⟩ ↦ isPPoint_iff.mpr ⟨(isFree_iff U).mp hfree, fun g ↦ ?_⟩⟩
  · obtain ⟨A, hAU, hfin⟩ := (isPPoint_iff_pseudointersection.mp hU).2
      (fun n ↦ (C n)ᶜ) (fun n ↦ U.compl_mem_iff_notMem.mpr (hnot n))
    exact ⟨A, hAU, fun n ↦ (hfin n).subset fun x ⟨hxA, hxC⟩ ↦ ⟨hxA, not_not.mpr hxC⟩⟩
  · by_cases hex : ∃ n : ℕ, g ⁻¹' {n} ∈ U
    · obtain ⟨n, hnU⟩ := hex
      exact Or.inl (Filter.isBoundedMod_iff.mpr
        ⟨n, Filter.mem_of_superset hnU fun x hx ↦ le_of_eq hx⟩)
    · push Not at hex
      have hdisj : Pairwise (Function.onFun Disjoint (fun n : ℕ ↦ g ⁻¹' {n})) :=
        fun m n hmn ↦ Set.disjoint_left.mpr fun x hxm hxn ↦ hmn (hxm.symm.trans hxn)
      have hcov : (⋃ n : ℕ, g ⁻¹' {n}) = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨g x, rfl⟩
      obtain ⟨A, hAU, hfin⟩ := hpart (fun n ↦ g ⁻¹' {n}) hdisj hcov hex
      exact Or.inr (Filter.isAlmostInjMod_iff.mpr ⟨A, hAU, hfin⟩)

/-- Countable-partition characterization of P-point ultrafilters on `ℕ` with nonempty cells. -/
theorem isPPoint_iff_partition_nonempty (U : Ultrafilter ℕ) :
    U.IsPPoint ↔ U.IsFree ∧ ∀ C : ℕ → Set ℕ,
      (∀ n : ℕ, (C n).Nonempty) → Pairwise (Function.onFun Disjoint C) →
      (⋃ n : ℕ, C n) = Set.univ → (∀ n : ℕ, C n ∉ U) →
      ∃ A ∈ U, ∀ n : ℕ, (A ∩ C n).Finite := by
  rw [isPPoint_iff_partition]
  refine and_congr_right fun _ ↦
    ⟨fun h C _ hdisj hcov hnot ↦ h C hdisj hcov hnot, fun hne C hdisj hcov hnot ↦ ?_⟩
  classical
  let S : Set ℕ := {n : ℕ | (C n).Nonempty}
  have hS_inf : S.Infinite := by
    intro hfin
    have hex : ∀ s : Finset ℕ, (⋃ n ∈ s, C n) ∈ U → ∃ n ∈ s, C n ∈ U := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s _ ih =>
        rw [Finset.set_biUnion_insert, Ultrafilter.union_mem_iff]
        rintro (ha | hs)
        · exact ⟨a, Finset.mem_insert_self a s, ha⟩
        · obtain ⟨n, hns, hnU⟩ := ih hs
          exact ⟨n, Finset.mem_insert_of_mem hns, hnU⟩
    have huniv : (⋃ n ∈ hfin.toFinset, C n) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
      exact Set.mem_biUnion (hfin.mem_toFinset.mpr ⟨x, hxn⟩) hxn
    obtain ⟨n, -, hnU⟩ := hex hfin.toFinset (huniv ▸ Filter.univ_mem)
    exact hnot n hnU
  let C' : ℕ → Set ℕ := fun k ↦ C (Nat.nth (· ∈ S) k)
  obtain ⟨A, hAU, hAfin⟩ := hne C' (fun k ↦ Nat.nth_mem_of_infinite hS_inf k)
    (fun m n hmn ↦ hdisj ((Nat.nth_injective hS_inf).ne hmn))
    (Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
      refine Set.mem_iUnion.mpr ⟨Nat.count (· ∈ S) n, ?_⟩
      change x ∈ C (Nat.nth (· ∈ S) (Nat.count (· ∈ S) n))
      rwa [Nat.nth_count (show n ∈ S from ⟨x, hxn⟩)])
    (fun k ↦ hnot (Nat.nth (· ∈ S) k))
  refine ⟨A, hAU, fun n ↦ ?_⟩
  by_cases hnS : n ∈ S
  · exact (congrArg C (Nat.nth_count hnS) : C' (Nat.count (· ∈ S) n) = C n) ▸
      hAfin (Nat.count (· ∈ S) n)
  · simp [Set.not_nonempty_iff_eq_empty.mp hnS]

/-- Under `Cardinal.ContinuumHypothesis`, there exists a selective ultrafilter on `ℕ`. -/
theorem exists_isSelective_of_continuumHypothesis (hCH : Cardinal.ContinuumHypothesis) :
    ∃ U : Ultrafilter ℕ, U.IsSelective :=
  exists_isSelective_of_continuum_eq_aleph_one
    (Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.mp hCH)

/-- Under `Cardinal.ContinuumHypothesis`, there exists a P-point ultrafilter on `ℕ` (Rudin 1956). -/
theorem exists_isPPoint_of_continuumHypothesis (hCH : Cardinal.ContinuumHypothesis) :
    ∃ U : Ultrafilter ℕ, U.IsPPoint :=
  exists_isPPoint_of_continuum_eq_aleph_one
    (Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.mp hCH)

/-! ### 2. Choquet's Bounded-Sequence Characterization and Compact-Interval Lifting -/

private lemma infinite_of_isFree_of_mem {U : Ultrafilter ℕ} (hU : U.IsFree) {Y : Set ℕ}
    (hY : Y ∈ U) : Y.Infinite :=
  fun hfin ↦ (isFree_iff_notMem_of_finite U).mp hU Y hfin hY

private lemma tendsto_subtype_val_atTop_of_infinite {Y : Set ℕ} (hY : Y.Infinite) :
    Filter.Tendsto (Subtype.val : Y → ℕ) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun b ↦ ?_
  obtain ⟨y, hyY, hyb⟩ := (hY.sdiff (Set.finite_lt_nat b)).nonempty
  have : Nonempty Y := ⟨⟨y, hyY⟩⟩
  exact Filter.eventually_atTop.mpr ⟨⟨y, hyY⟩, fun k hk ↦ (not_lt.mp hyb).trans hk⟩

/-- For a P-point `U`, every bounded sequence `f : ℕ → ℝ` agrees `U`-a.e. with a sequence in
`realCauchySubring`. -/
theorem exists_mem_realCauchySubring_eventuallyEq_of_isPPoint {U : Ultrafilter ℕ} (hU : U.IsPPoint)
    {f : ℕ → ℝ} (hf : Bornology.IsBounded (Set.range f)) :
    ∃ u : realCauchySubring, {i : ℕ | f i = (u : ℕ → ℝ) i} ∈ U := by
  classical
  let L : ℝ := (U : Filter ℕ).limUnder f
  have hlim : Filter.Tendsto f (U : Filter ℕ) (nhds L) := hf.tendsto_limUnder_ultrafilter U
  let X : ℕ → Set ℕ := fun n ↦ {i : ℕ | dist (f i) L < ((n : ℝ) + 1)⁻¹}
  obtain ⟨Y, hYU, hYfin⟩ := (isPPoint_iff_pseudointersection.mp hU).2 X
    (fun n ↦ hlim (Metric.ball_mem_nhds L (by positivity)))
  let g : ℕ → ℝ := fun i ↦ if i ∈ Y then f i else L
  have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds L) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
    have hn_inv : ((n : ℝ) + 1)⁻¹ < ε :=
      (inv_lt_comm₀ (by positivity) hε).mpr (hn.trans (lt_add_one (n : ℝ)))
    rw [← Nat.cofinite_eq_atTop]
    have hcof : (Y \ X n)ᶜ ∈ Filter.cofinite :=
      Filter.mem_cofinite.mpr (by simpa only [compl_compl] using hYfin n)
    filter_upwards [hcof] with i hi
    by_cases hiY : i ∈ Y
    · have hiX : i ∈ X n := not_not.mp fun hnotX ↦ hi ⟨hiY, hnotX⟩
      simpa only [g, hiY, ↓reduceIte] using lt_trans hiX hn_inv
    · simpa only [g, hiY, ↓reduceIte, dist_self] using hε
  refine ⟨⟨g, hg_tendsto.cauchySeq⟩, Filter.mem_of_superset hYU fun i hiY ↦ ?_⟩
  change f i = if i ∈ Y then f i else L
  simp only [hiY, ↓reduceIte]

/-- Characterization of P-points via global Cauchy extensions of bounded real sequences. -/
theorem isPPoint_iff_forall_isBounded_exists_mem_realCauchySubring_eventuallyEq
    (U : Ultrafilter ℕ) :
    U.IsPPoint ↔ U.IsFree ∧
      ∀ f : ℕ → ℝ, Bornology.IsBounded (Set.range f) →
        ∃ u : realCauchySubring, {i : ℕ | f i = (u : ℕ → ℝ) i} ∈ U := by
  refine ⟨fun hU ↦ ⟨hU.isFree, fun _ hf ↦
    exists_mem_realCauchySubring_eventuallyEq_of_isPPoint hU hf⟩, fun ⟨hfree, hbd⟩ ↦ ?_⟩
  rw [isPPoint_iff_pseudointersection]
  refine ⟨(isFree_iff U).mp hfree, fun A hAU ↦ ?_⟩
  classical
  let B : ℕ → Set ℕ := fun n ↦ ⋂ k ≤ n, A k
  have hBU : ∀ n : ℕ, B n ∈ U := fun n ↦
    (Filter.biInter_mem (Set.finite_le_nat n)).mpr fun k _ ↦ hAU k
  have hB_anti : Antitone B := fun m n hmn _ hx ↦
    Set.mem_iInter₂.mpr fun k hk ↦ Set.mem_iInter₂.mp hx k (hk.trans hmn)
  let f : ℕ → ℝ := fun i ↦ if h : ∃ n : ℕ, i ∉ B n then ((Nat.find h : ℝ) + 1)⁻¹ else 0
  have hf_bdd : Bornology.IsBounded (Set.range f) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    dsimp only [f]
    split_ifs with h
    · rw [abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.find h)])
    · simp
  obtain ⟨u, huU⟩ := hbd f hf_bdd
  let Y : Set ℕ := {i : ℕ | f i = (u : ℕ → ℝ) i}
  refine ⟨Y, huU, fun n ↦ ?_⟩
  have hYB_fin : (Y \ B n).Finite := by
    by_contra hinf
    replace hinf : (Y \ B n).Infinite := hinf
    let δ : ℝ := ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹
    have hδ : 0 < δ := sub_pos.mpr
      ((inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith))
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp u.2 δ hδ
    obtain ⟨i₁, ⟨hi₁Y, hi₁notB⟩, hi₁N⟩ := (hinf.sdiff (Set.finite_lt_nat N)).nonempty
    have hYBn_inf : (Y ∩ B n).Infinite :=
      infinite_of_isFree_of_mem hfree (Filter.inter_mem huU (hBU n))
    obtain ⟨i₂, ⟨hi₂Y, hi₂B⟩, hi₂N⟩ := (hYBn_inf.sdiff (Set.finite_lt_nat N)).nonempty
    have hfi₁ : ((n : ℝ) + 1)⁻¹ ≤ f i₁ := by
      have hex : ∃ m : ℕ, i₁ ∉ B m := ⟨n, hi₁notB⟩
      have hle_r : (Nat.find hex : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (Nat.find_min' hex hi₁notB)
      simpa only [f, dite_eq_left hex] using
        (inv_le_inv₀ (by positivity) (by positivity)).mpr hle_r
    have hfi₂ : f i₂ ≤ ((n : ℝ) + 2)⁻¹ := by
      dsimp only [f]
      split_ifs with hex
      · have hgt : n < Nat.find hex := by
          by_contra! hle
          exact Nat.find_spec hex (hB_anti hle hi₂B)
        have hge_r : (n : ℝ) + 2 ≤ (Nat.find hex : ℝ) + 1 := by
          have : n + 2 ≤ Nat.find hex + 1 := by omega
          exact_mod_cast this
        exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hge_r
      · positivity
    have hdist : dist ((u : ℕ → ℝ) i₁) ((u : ℕ → ℝ) i₂) < δ :=
      hN i₁ (not_lt.mp hi₁N) i₂ (not_lt.mp hi₂N)
    rw [← hi₁Y, ← hi₂Y, Real.dist_eq] at hdist
    exact lt_irrefl δ (((by linarith : δ ≤ f i₁ - f i₂).trans (le_abs_self _)).trans_lt hdist)
  exact hYB_fin.subset fun i ⟨hiY, hinotA⟩ ↦
    ⟨hiY, fun hiB ↦ hinotA (Set.mem_iInter₂.mp hiB n le_rfl)⟩

/-- Choquet's bounded-sequence characterization of P-points: `U` is a P-point iff `U` is free and
every bounded real sequence becomes Cauchy when restricted to some `Y ∈ U`. -/
theorem isPPoint_iff_forall_isBounded_exists_cauchySeq_restrict (U : Ultrafilter ℕ) :
    U.IsPPoint ↔ U.IsFree ∧
      ∀ f : ℕ → ℝ, Bornology.IsBounded (Set.range f) →
        ∃ Y ∈ U, CauchySeq (fun k : Y ↦ f k) := by
  rw [isPPoint_iff_forall_isBounded_exists_mem_realCauchySubring_eventuallyEq]
  refine and_congr_right fun hfree ↦
    forall₂_congr fun f _ ↦ ⟨fun ⟨u, huU⟩ ↦ ?_, fun ⟨Y, hYU, hC⟩ ↦ ?_⟩
  · let Y : Set ℕ := {i : ℕ | f i = (u : ℕ → ℝ) i}
    have hY_inf : Y.Infinite := infinite_of_isFree_of_mem hfree huU
    have : Nonempty Y := hY_inf.nonempty.to_subtype
    have hcomp := (tendsto_cauchyLimRingHom u).comp (tendsto_subtype_val_atTop_of_infinite hY_inf)
    exact ⟨Y, huU,
      (show (fun k : Y ↦ f k) = fun k : Y ↦ (u : ℕ → ℝ) k from funext fun k ↦ k.2) ▸
        hcomp.cauchySeq⟩
  · classical
    have : Nonempty Y := (Filter.nonempty_of_mem hYU).to_subtype
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hC
    let g : ℕ → ℝ := fun i ↦ if i ∈ Y then f i else L
    have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds L) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hL ε hε)
      refine Filter.eventually_atTop.mpr ⟨N.1, fun i hi ↦ ?_⟩
      by_cases hiY : i ∈ Y
      · simpa only [g, hiY, ↓reduceIte] using hN ⟨i, hiY⟩ hi
      · simpa only [g, hiY, ↓reduceIte, dist_self] using hε
    refine ⟨⟨g, hg_tendsto.cauchySeq⟩, Filter.mem_of_superset hYU fun i hiY ↦ ?_⟩
    change f i = if i ∈ Y then f i else L; simp only [hiY, ↓reduceIte]

/-- For a P-point `U` and `a ≤ b`, every element of `U.starSet (Set.Icc a b)` is represented by a
Cauchy sequence taking all values in `Set.Icc a b`. -/
theorem exists_mem_realCauchySubring_mem_Icc_of_mem_starSet {U : Ultrafilter ℕ}
    (hU : U.IsPPoint) {a b : ℝ} (hab : a ≤ b) {z : Filter.Germ (U : Filter ℕ) ℝ}
    (hz : z ∈ U.starSet (Set.Icc a b)) :
    ∃ u : realCauchySubring,
      (∀ n : ℕ, (u : ℕ → ℝ) n ∈ Set.Icc a b) ∧ toGermRingHom U (cauchyQuotMk U u) = z := by
  induction z using Filter.Germ.inductionOn with | h f
  have hfU : {n : ℕ | f n ∈ Set.Icc a b} ∈ U := (U.coe_mem_starSet f).mp hz
  let clamp : ℝ → ℝ := fun x ↦ max a (min b x)
  have hclamp_mem : ∀ x : ℝ, clamp x ∈ Set.Icc a b :=
    fun x ↦ ⟨le_max_left a _, max_le hab (min_le_left b x)⟩
  have hclamp_id : ∀ {x : ℝ}, x ∈ Set.Icc a b → clamp x = x :=
    fun ⟨hax, hxb⟩ ↦ (congr_arg (max a) (min_eq_right hxb)).trans (max_eq_right hax)
  obtain ⟨u₀, hu₀U⟩ := exists_mem_realCauchySubring_eventuallyEq_of_isPPoint hU
    ((Metric.isBounded_Icc a b).subset (by rintro _ ⟨n, rfl⟩; exact hclamp_mem (f n)))
  let u : realCauchySubring := ⟨clamp ∘ (u₀ : ℕ → ℝ),
    (((continuous_const.max (continuous_const.min continuous_id)).tendsto _).comp
      (tendsto_cauchyLimRingHom u₀)).cauchySeq⟩
  refine ⟨u, fun n ↦ hclamp_mem ((u₀ : ℕ → ℝ) n), ?_⟩
  rw [toGermRingHom_cauchyQuotMk]
  refine Filter.Germ.coe_eq.mpr (Filter.mem_of_superset (Filter.inter_mem hfU hu₀U) ?_)
  rintro n ⟨hfn, hgun⟩
  change clamp ((u₀ : ℕ → ℝ) n) = f n
  rw [← hgun, hclamp_id hfn, hclamp_id hfn]

/-! ### 3. Theorem 3.2 (``), Valuation-Ring Obstruction, and Cleave's Hypothesis -/

/-- If `U` is a P-point ultrafilter on `ℕ`, `toFiniteHyperreal U` is surjective. -/
theorem surjective_toFiniteHyperreal_of_isPPoint {U : Ultrafilter ℕ} (hU : U.IsPPoint) :
    Function.Surjective (toFiniteHyperreal U) := by
  refine surjective_toFiniteHyperreal_iff.mpr fun z hz ↦ ?_
  obtain ⟨C, hC⟩ := (PaperLib.Ultrafilter.mem_nearstandard_real_iff_exists_abs_le U).mp
    ((mem_nearstandard_real_iff_archimedeanClassMk_nonneg U z).mpr hz)
  let M : ℝ := max C 0
  have hz_Icc : z ∈ U.starSet (Set.Icc (-M) M) := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hC.trans (Filter.Germ.const_le (le_max_left C 0)))
    induction z using Filter.Germ.inductionOn with | h f
    rw [U.coe_mem_starSet]
    exact (Filter.Germ.coe_le.mp hlo).and (Filter.Germ.coe_le.mp hhi)
  obtain ⟨u, -, hu⟩ := exists_mem_realCauchySubring_mem_Icc_of_mem_starSet
    hU (by linarith [le_max_right C 0] : -M ≤ M) hz_Icc
  exact ⟨cauchyQuotMk U u, hu⟩

/-- Canonical ordered-ring isomorphism `CauchyUltrafilterQuot U ≃+*o FiniteElement` for a P-point
ultrafilter `U` (Theorem 3.2). -/
def cauchyQuotOrderRingIsoFiniteHyperreal {U : Ultrafilter ℕ} (hU : U.IsPPoint) :
    CauchyUltrafilterQuot U ≃+*o
      ArchimedeanClass.FiniteElement (Filter.Germ (U : Filter ℕ) ℝ) where
  toRingEquiv := RingEquiv.ofBijective (toFiniteHyperreal U).toRingHom
    ⟨toFiniteHyperreal_injective U, surjective_toFiniteHyperreal_of_isPPoint hU⟩
  map_le_map_iff' := toFiniteHyperreal_le_iff

/-- Definitional unfolding of `cauchyQuotOrderRingIsoFiniteHyperreal`. -/
theorem cauchyQuotOrderRingIsoFiniteHyperreal_def {U : Ultrafilter ℕ} (hU : U.IsPPoint)
    (x : CauchyUltrafilterQuot U) :
    cauchyQuotOrderRingIsoFiniteHyperreal hU x = toFiniteHyperreal U x := rfl

/-- Coercing `cauchyQuotOrderRingIsoFiniteHyperreal hU x` to `Filter.Germ (U : Filter ℕ) ℝ`
recovers `toGermRingHom U x`. -/
@[simp] theorem val_cauchyQuotOrderRingIsoFiniteHyperreal {U : Ultrafilter ℕ} (hU : U.IsPPoint)
    (x : CauchyUltrafilterQuot U) :
    (cauchyQuotOrderRingIsoFiniteHyperreal hU x).1 = toGermRingHom U x := rfl

/-- Under `cauchyQuotOrderRingIsoFiniteHyperreal hU`, `ArchimedeanClass.stdPart` corresponds to
`shadowRingHom U hU.isFree`. -/
theorem stdPart_cauchyQuotOrderRingIsoFiniteHyperreal {U : Ultrafilter ℕ} (hU : U.IsPPoint)
    (x : CauchyUltrafilterQuot U) :
    ArchimedeanClass.stdPart (cauchyQuotOrderRingIsoFiniteHyperreal hU x).1 =
      shadowRingHom U hU.isFree x :=
  stdPart_toGermRingHom_eq_shadowRingHom U hU.isFree x

/-- Under `cauchyQuotOrderRingIsoFiniteHyperreal hU`, `Ultrafilter.st` corresponds to
`shadowRingHom U hU.isFree`. -/
theorem st_cauchyQuotOrderRingIsoFiniteHyperreal {U : Ultrafilter ℕ} (hU : U.IsPPoint)
    (x : CauchyUltrafilterQuot U) :
    U.st (cauchyQuotOrderRingIsoFiniteHyperreal hU x).1 = shadowRingHom U hU.isFree x :=
  st_toGermRingHom_eq_shadowRingHom U hU.isFree x

private lemma valuationRing_of_ringEquiv {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [ValuationRing B] (e : A ≃+* B) : ValuationRing A where
  cond' a b := by
    obtain ⟨d, hd | hd⟩ := ValuationRing.cond (e a) (e b)
    · exact ⟨e.symm d, Or.inl (e.injective (by rw [map_mul, e.apply_symm_apply, hd]))⟩
    · exact ⟨e.symm d, Or.inr (e.injective (by rw [map_mul, e.apply_symm_apply, hd]))⟩

/-- For every P-point ultrafilter `U` on `ℕ`, `CauchyUltrafilterQuot U` is a valuation ring. -/
theorem valuationRing_cauchyUltrafilterQuot_of_isPPoint {U : Ultrafilter ℕ} (hU : U.IsPPoint) :
    ValuationRing (CauchyUltrafilterQuot U) :=
  valuationRing_of_ringEquiv (cauchyQuotOrderRingIsoFiniteHyperreal hU).toRingEquiv

private lemma isPPoint_of_isFree_of_valuationRing {U : Ultrafilter ℕ} (hU : U.IsFree)
    (hVal : ValuationRing (CauchyUltrafilterQuot U)) : U.IsPPoint := by
  by_contra hnotP
  have hnot_all : ¬ ∀ f : ℕ → ℝ, Bornology.IsBounded (Set.range f) →
      ∃ u : realCauchySubring, {i : ℕ | f i = (u : ℕ → ℝ) i} ∈ U :=
    fun hall ↦ hnotP
      ((isPPoint_iff_forall_isBounded_exists_mem_realCauchySubring_eventuallyEq U).mpr
        ⟨hU, hall⟩)
  push Not at hnot_all
  obtain ⟨f, hf_bdd, hf_no⟩ := hnot_all
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hf_bdd
  let B : ℝ := max C 1
  have hf_abs : ∀ i : ℕ, |f i| ≤ B := fun i ↦ by
    have hi : ‖f i‖ ≤ C := hC (f i) ⟨i, rfl⟩
    rw [Real.norm_eq_abs] at hi
    exact hi.trans (le_max_left C 1)
  let g : ℕ → ℝ := fun i ↦ (f i + 3 * B) / (2 * B)
  have hg_bounds : ∀ i : ℕ, 1 ≤ g i ∧ g i ≤ 2 := fun i ↦ by
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hf_abs i)
    exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith),
      (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  have hg_no : ∀ w : realCauchySubring, {i : ℕ | g i = (w : ℕ → ℝ) i} ∉ U := by
    intro w hwU
    refine hf_no (constRealCauchyRingHom (2 * B) * w - constRealCauchyRingHom (3 * B))
      (Filter.mem_of_superset hwU fun i hgi ↦ ?_)
    change f i = 2 * B * (w : ℕ → ℝ) i - 3 * B
    rw [← hgi]
    have hB : B ≠ 0 := by positivity
    dsimp only [g]
    field_simp [hB]
    ring
  have hu_tendsto : Filter.Tendsto (fun i : ℕ ↦ g i * ((i : ℝ) + 1)⁻¹)
      Filter.atTop (nhds 0) := by
    have htop : Filter.Tendsto (fun i : ℕ ↦ 2 * (invSuccRealCauchy : ℕ → ℝ) i)
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul tendsto_invSuccRealCauchy
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun i ↦ ?_) (fun i ↦ ?_)
    · have hg1 : 0 ≤ g i := le_trans zero_le_one (hg_bounds i).1
      positivity
    · rw [invSuccRealCauchy_coe_apply]
      exact mul_le_mul_of_nonneg_right (hg_bounds i).2 (by positivity)
  let u : realCauchySubring := ⟨fun i ↦ g i * ((i : ℝ) + 1)⁻¹, hu_tendsto.cauchySeq⟩
  obtain ⟨c, hvc | huc⟩ :=
    @ValuationRing.cond _ _ hVal.toPreValuationRing (cauchyQuotMk U invSuccRealCauchy)
      (cauchyQuotMk U u)
  · obtain ⟨w, rfl⟩ := cauchyQuotMk_surjective U c
    rw [← map_mul, cauchyQuotMk_eq_iff] at hvc
    refine hg_no w (Filter.mem_of_superset hvc fun i hi ↦ ?_)
    have hinv_ne : ((i : ℝ) + 1)⁻¹ ≠ 0 := by positivity
    have hmul : ((i : ℝ) + 1)⁻¹ * (w : ℕ → ℝ) i = g i * ((i : ℝ) + 1)⁻¹ := hi
    exact (mul_right_cancel₀ hinv_ne (by linarith : (w : ℕ → ℝ) i * ((i : ℝ) + 1)⁻¹ =
      g i * ((i : ℝ) + 1)⁻¹)).symm
  · obtain ⟨w, rfl⟩ := cauchyQuotMk_surjective U c
    rw [← map_mul, cauchyQuotMk_eq_iff] at huc
    have hgw1 : {i : ℕ | g i * (w : ℕ → ℝ) i = 1} ∈ U := by
      refine Filter.mem_of_superset huc fun i hi ↦ ?_
      change (g i * ((i : ℝ) + 1)⁻¹) * (w : ℕ → ℝ) i = ((i : ℝ) + 1)⁻¹ at hi
      have hinv_ne : ((i : ℝ) + 1)⁻¹ ≠ 0 := by positivity
      exact mul_right_cancel₀ hinv_ne
        (by linarith : (g i * (w : ℕ → ℝ) i) * ((i : ℝ) + 1)⁻¹ = 1 * ((i : ℝ) + 1)⁻¹)
    have hw_ge_half : {i : ℕ | (2⁻¹ : ℝ) ≤ (w : ℕ → ℝ) i} ∈ U := by
      refine Filter.mem_of_superset hgw1 fun i hi ↦ ?_
      change g i * (w : ℕ → ℝ) i = 1 at hi
      have hw_pos : 0 < (w : ℕ → ℝ) i :=
        pos_of_mul_pos_right (hi.symm ▸ zero_lt_one) (lt_of_lt_of_le zero_lt_one (hg_bounds i).1).le
      have hle2 : g i * (w : ℕ → ℝ) i ≤ 2 * (w : ℕ → ℝ) i :=
        mul_le_mul_of_nonneg_right (hg_bounds i).2 hw_pos.le
      change (2⁻¹ : ℝ) ≤ (w : ℕ → ℝ) i
      linarith
    let w_trunc : ℕ → ℝ := fun i ↦ max ((w : ℕ → ℝ) i) (4⁻¹ : ℝ)
    have hmax_ne : max (cauchyLimRingHom w) (4⁻¹ : ℝ) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (by positivity) (le_max_right _ _))
    let w_inv : realCauchySubring :=
      ⟨fun i ↦ (w_trunc i)⁻¹, (((tendsto_cauchyLimRingHom w).max tendsto_const_nhds).inv₀
        hmax_ne).cauchySeq⟩
    refine hg_no w_inv (Filter.mem_of_superset (Filter.inter_mem hgw1 hw_ge_half) ?_)
    rintro i ⟨hgiw, hw_half⟩
    change g i * (w : ℕ → ℝ) i = 1 at hgiw
    change (2⁻¹ : ℝ) ≤ (w : ℕ → ℝ) i at hw_half
    change g i = (w_trunc i)⁻¹
    dsimp only [w_trunc]
    rw [max_eq_left (le_trans (by norm_num : (4⁻¹ : ℝ) ≤ 2⁻¹) hw_half)]
    exact eq_inv_of_mul_eq_one_left hgiw

/-- Sharp valuation-ring criterion for free ultrafilters: `CauchyUltrafilterQuot U` is a valuation
ring iff `U` is a P-point. -/
theorem valuationRing_cauchyUltrafilterQuot_iff_isPPoint {U : Ultrafilter ℕ} (hU : U.IsFree) :
    ValuationRing (CauchyUltrafilterQuot U) ↔ U.IsPPoint :=
  ⟨isPPoint_of_isFree_of_valuationRing hU, valuationRing_cauchyUltrafilterQuot_of_isPPoint⟩

/-- For a free ultrafilter `U`, `U` is a P-point iff `toFiniteHyperreal U` is surjective. -/
theorem isPPoint_iff_surjective_toFiniteHyperreal {U : Ultrafilter ℕ} (hU : U.IsFree) :
    U.IsPPoint ↔ Function.Surjective (toFiniteHyperreal U) :=
  ⟨surjective_toFiniteHyperreal_of_isPPoint, fun hsurj ↦
    (valuationRing_cauchyUltrafilterQuot_iff_isPPoint hU).mp (valuationRing_of_ringEquiv
      (RingEquiv.ofBijective (toFiniteHyperreal U).toRingHom ⟨toFiniteHyperreal_injective U,
        hsurj⟩))⟩

/-- If a free ultrafilter `U` is not a P-point, `toFiniteHyperreal U` is not surjective. -/
theorem not_surjective_toFiniteHyperreal_of_not_isPPoint {U : Ultrafilter ℕ} (hU : U.IsFree)
    (hnotP : ¬ U.IsPPoint) : ¬ Function.Surjective (toFiniteHyperreal U) :=
  fun hsurj ↦ hnotP ((isPPoint_iff_surjective_toFiniteHyperreal hU).mpr hsurj)

/-- Unconditional P-point isomorphism theorem intertwining `ArchimedeanClass.stdPart` with
`cauchyLimRingHom`. -/
theorem isPPoint_iff_exists_ringEquiv_finiteHyperreal_stdPart (U : Ultrafilter ℕ) :
    U.IsPPoint ↔
      ∃ e : CauchyUltrafilterQuot U ≃+*
        ArchimedeanClass.FiniteElement (Filter.Germ (U : Filter ℕ) ℝ),
        ∀ u : realCauchySubring,
          ArchimedeanClass.stdPart (e (cauchyQuotMk U u)).1 = cauchyLimRingHom u := by
  refine ⟨fun hU ↦ ⟨(cauchyQuotOrderRingIsoFiniteHyperreal hU).toRingEquiv, fun u ↦ ?_⟩,
    fun ⟨e, he⟩ ↦ ?_⟩
  · change ArchimedeanClass.stdPart (toGermRingHom U (cauchyQuotMk U u)) = cauchyLimRingHom u
    rw [stdPart_toGermRingHom_eq_shadowRingHom U hU.isFree, shadowRingHom_cauchyQuotMk]
  · have hfree : U.IsFree := (forall_cauchyUltrafilter_lim_eq_iff_isFree U).mp fun u v huv ↦ by
      rw [← he u, ← he v, huv]
    exact (valuationRing_cauchyUltrafilterQuot_iff_isPPoint hfree).mp (valuationRing_of_ringEquiv e)

/-- Shadow-intertwining P-point isomorphism theorem (Theorem 3.2, ring-isomorphism form). -/
theorem isPPoint_iff_exists_ringEquiv_finiteHyperreal_shadow {U : Ultrafilter ℕ}
    (hU : U.IsFree) :
    U.IsPPoint ↔
      ∃ e : CauchyUltrafilterQuot U ≃+*
        ArchimedeanClass.FiniteElement (Filter.Germ (U : Filter ℕ) ℝ),
        ∀ x : CauchyUltrafilterQuot U,
          ArchimedeanClass.stdPart (e x).1 = shadowRingHom U hU x := by
  refine ⟨fun hP ↦ ⟨(cauchyQuotOrderRingIsoFiniteHyperreal hP).toRingEquiv,
      stdPart_cauchyQuotOrderRingIsoFiniteHyperreal hP⟩,
    fun ⟨e, he⟩ ↦ (isPPoint_iff_exists_ringEquiv_finiteHyperreal_stdPart U).mpr ⟨e, fun u ↦ ?_⟩⟩
  simpa only [shadowRingHom_cauchyQuotMk] using he (cauchyQuotMk U u)

/-- Ordered-ring isomorphism form of Theorem 3.2 intertwining `ArchimedeanClass.stdPart` with
`shadowRingHom U hU`. -/
theorem isPPoint_iff_exists_orderRingEquiv_finiteHyperreal_shadow {U : Ultrafilter ℕ}
    (hU : U.IsFree) :
    U.IsPPoint ↔
      ∃ e : CauchyUltrafilterQuot U ≃+*o
        ArchimedeanClass.FiniteElement (Filter.Germ (U : Filter ℕ) ℝ),
        ∀ x : CauchyUltrafilterQuot U,
          ArchimedeanClass.stdPart (e x).1 = shadowRingHom U hU x :=
  ⟨fun hP ↦ ⟨cauchyQuotOrderRingIsoFiniteHyperreal hP,
      stdPart_cauchyQuotOrderRingIsoFiniteHyperreal hP⟩,
    fun ⟨e, he⟩ ↦ (isPPoint_iff_exists_ringEquiv_finiteHyperreal_shadow hU).mpr
      ⟨e.toRingEquiv, he⟩⟩

/-- Pure algebraic form of Theorem 3.2: for free `U`, `U` is a P-point iff
`CauchyUltrafilterQuot U` is ring-isomorphic to the ring of finite hyperreals. -/
theorem isPPoint_iff_nonempty_ringEquiv_finiteHyperreal {U : Ultrafilter ℕ} (hU : U.IsFree) :
    U.IsPPoint ↔
      Nonempty (CauchyUltrafilterQuot U ≃+*
        ArchimedeanClass.FiniteElement (Filter.Germ (U : Filter ℕ) ℝ)) :=
  ⟨fun hP ↦ ⟨(cauchyQuotOrderRingIsoFiniteHyperreal hP).toRingEquiv⟩,
    fun ⟨e⟩ ↦ (valuationRing_cauchyUltrafilterQuot_iff_isPPoint hU).mp
      (valuationRing_of_ringEquiv e)⟩

/-- Unconditional $\mathrm{ZFC}$ witness: there exists a free non-P-point `U` for which
`toFiniteHyperreal U` is not surjective and `CauchyUltrafilterQuot U` is not ring-isomorphic to
the finite hyperreals. -/
theorem exists_isFree_and_not_isPPoint_and_not_surjective_toFiniteHyperreal :
    ∃ U : Ultrafilter ℕ,
      U.IsFree ∧ ¬ U.IsPPoint ∧ ¬ Function.Surjective (toFiniteHyperreal U) ∧
      IsEmpty (CauchyUltrafilterQuot U ≃+*
        ArchimedeanClass.FiniteElement (Filter.Germ (U : Filter ℕ) ℝ)) := by
  obtain ⟨U, hU, hnotP⟩ := exists_isFree_and_not_isPPoint
  exact ⟨U, hU, hnotP, not_surjective_toFiniteHyperreal_of_not_isPPoint hU hnotP,
    ⟨fun e ↦ hnotP ((valuationRing_cauchyUltrafilterQuot_iff_isPPoint hU).mp
      (valuationRing_of_ringEquiv e))⟩⟩

/-- Cutland et al.'s characterization of Cleave's hypothesis: for a free ultrafilter `U` on `ℕ`,
`U` is a P-point iff every hyperreal infinitesimal is represented by a null sequence. -/
theorem isPPoint_iff_cleave_hypothesis {U : Ultrafilter ℕ} (hU : U.IsFree) :
    U.IsPPoint ↔
      ∀ ε : Filter.Germ (U : Filter ℕ) ℝ, 0 < ArchimedeanClass.mk ε →
        ∃ u : ℕ → ℝ, Filter.Tendsto u Filter.atTop (nhds 0) ∧
          (u : Filter.Germ (U : Filter ℕ) ℝ) = ε := by
  refine ⟨fun hP ε hε ↦ ?_, fun hCleave ↦ ?_⟩
  · obtain ⟨x, hx⟩ :=
      surjective_toFiniteHyperreal_iff.mp (surjective_toFiniteHyperreal_of_isPPoint hP) ε hε.le
    obtain ⟨u, hu0, rfl⟩ := (mem_infinitesimalIdeal_iff_exists_null_seq hU).mp
      (mem_infinitesimalIdeal_iff.mpr (hx.symm ▸ hε))
    exact ⟨u, hu0, hx⟩
  · refine (isPPoint_iff_surjective_toFiniteHyperreal hU).mpr
      (surjective_toFiniteHyperreal_iff.mpr fun z hz ↦ ?_)
    let r : ℝ := ArchimedeanClass.stdPart z
    obtain ⟨u, hu0, hu_eq⟩ := hCleave (z - germConstOrderRingHom U r)
      (ArchimedeanClass.mk_sub_stdPart_pos (germConstOrderRingHom U) hz)
    refine ⟨cauchyQuotMk U (⟨u, hu0.cauchySeq⟩ + constRealCauchyRingHom r), ?_⟩
    rw [map_add, map_add, toGermRingHom_cauchyQuotMk, hu_eq, ← constCauchyQuotOrderRingHom_apply,
      toGermRingHom_const, germConstOrderRingHom_apply, sub_add_cancel]

/-- Principal-ultrafilter sharpness for Cleave's hypothesis at `pure 0`. -/
theorem cleave_hypothesis_pure_zero_and_not_isPPoint :
    (∀ ε : Filter.Germ ((pure 0 : Ultrafilter ℕ) : Filter ℕ) ℝ,
      0 < ArchimedeanClass.mk ε →
        ∃ u : ℕ → ℝ, Filter.Tendsto u Filter.atTop (nhds 0) ∧
          (u : Filter.Germ ((pure 0 : Ultrafilter ℕ) : Filter ℕ) ℝ) = ε) ∧
      ¬ (pure 0 : Ultrafilter ℕ).IsPPoint := by
  refine ⟨fun ε hε ↦ ?_, not_isPPoint_pure 0⟩
  induction ε using Filter.Germ.inductionOn with | h f
  have hf_const : (f : Filter.Germ ((pure 0 : Ultrafilter ℕ) : Filter ℕ) ℝ) =
      germConstOrderRingHom (pure 0) (f 0) := Filter.Germ.coe_eq.mpr rfl
  have hf0 : f 0 = 0 := by
    by_contra hne
    exact lt_irrefl _ (hf_const ▸
      ArchimedeanClass.mk_map_of_archimedean' (germConstOrderRingHom (pure 0)) hne ▸ hε)
  refine ⟨fun _ ↦ 0, tendsto_const_nhds, ?_⟩
  rw [hf_const, hf0, map_zero]; rfl

/-- Seven-way equivalence (`List.TFAE`) uniting the combinatorial, analytic, valuation-theoretic,
and nonstandard characterizations of P-points for a free ultrafilter `U` on `ℕ`. -/
theorem isPPoint_tfae {U : Ultrafilter ℕ} (hU : U.IsFree) :
    List.TFAE
      [ U.IsPPoint,
        ∀ C : ℕ → Set ℕ, Pairwise (Function.onFun Disjoint C) →
          (⋃ n : ℕ, C n) = Set.univ → (∀ n : ℕ, C n ∉ U) →
          ∃ A ∈ U, ∀ n : ℕ, (A ∩ C n).Finite,
        ∀ f : ℕ → ℝ, Bornology.IsBounded (Set.range f) →
          ∃ Y ∈ U, CauchySeq (fun k : Y ↦ f k),
        Function.Surjective (toFiniteHyperreal U),
        ∃ e : CauchyUltrafilterQuot U ≃+*
          ArchimedeanClass.FiniteElement (Filter.Germ (U : Filter ℕ) ℝ),
          ∀ x : CauchyUltrafilterQuot U,
            ArchimedeanClass.stdPart (e x).1 = shadowRingHom U hU x,
        ValuationRing (CauchyUltrafilterQuot U),
        ∀ ε : Filter.Germ (U : Filter ℕ) ℝ, 0 < ArchimedeanClass.mk ε →
          ∃ u : ℕ → ℝ, Filter.Tendsto u Filter.atTop (nhds 0) ∧
            (u : Filter.Germ (U : Filter ℕ) ℝ) = ε ] := by
  tfae_have 1 ↔ 2 := by rw [isPPoint_iff_partition]; exact and_iff_right hU
  tfae_have 1 ↔ 3 := by
    rw [isPPoint_iff_forall_isBounded_exists_cauchySeq_restrict]; exact and_iff_right hU
  tfae_have 1 ↔ 4 := isPPoint_iff_surjective_toFiniteHyperreal hU
  tfae_have 1 ↔ 5 := isPPoint_iff_exists_ringEquiv_finiteHyperreal_shadow hU
  tfae_have 1 ↔ 6 := (valuationRing_cauchyUltrafilterQuot_iff_isPPoint hU).symm
  tfae_have 1 ↔ 7 := isPPoint_iff_cleave_hypothesis hU
  tfae_finish

end Papers.arxiv_2106_00229

end
