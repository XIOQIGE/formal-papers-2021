module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Belov, Aleksei Kulikov, Yurii
   Lyubarskii, "Irregular Gabor frames of Cauchy kernels", arXiv:2104.01121,
   https://arxiv.org/abs/2104.01121, DOI: https://doi.org/10.1016/j.acha.2021.11.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PaleyWienerConvex

/-!
# Locally Finite Frequency Sets, Orthogonal Frequency Partitions, and Band-Shift Neumann Operators

For an irregular frequency set $M \subset \mathbb{R}$, this module formalizes the local finiteness
and maximal-gap conditions governing irregular Cauchy-kernel Gabor frames on $L^2(\mathbb{R})$,
the associated orthogonal Paley–Wiener decomposition along consecutive frequency intervals
$[\mu_k, \mu_{k+1}]$, and the invertible Neumann operator on $\ell^2(\mathbb{Z})$ coupling
adjacent frequency bands.

## Main declarations
- Locally finite frequency sets and maximal gap (`Papers.arxiv_2104_01121`):
  `IsLocallyFiniteFreqSet`, `maxGap`, `exists_unitIcc_ncard_le_iff_iSup_enatCard_lt_top`,
  `exists_unitIcc_ncard_le_iff_finset_card_le`,
  `isLocallyFiniteFreqSet_iff_relDense_and_unitCount`, `IsLocallyFiniteFreqSet.maxGap_eq_ciSup`,
  `IsLocallyFiniteFreqSet.gap_le_maxGap`, `IsLocallyFiniteFreqSet.maxGap_pos`,
  `IsLocallyFiniteFreqSet.exists_gap_gt`, `isLocallyFiniteFreqSet_neg_iff`, `maxGap_neg`,
  `one_lt_sub_shift_of_unitIcc_ncard_le`, and concrete lattice / irregular / punctured witnesses.
- Orthogonal frequency partition (`Papers.arxiv_2104_01121`):
  `hasSum_norm_paleyWienerProj_Icc_sq`, `hasSum_paleyWienerProj_Icc`.
- Weighted shift Neumann operator on $\ell^2(\mathbb{Z})$ (`Papers.arxiv_2104_01121`):
  `cauchyBandShiftCLM`, `opNorm_cauchyBandShiftCLM_le`, `opNorm_cauchyBandShiftCLM_pow_le`,
  `cauchyBandMatrixEquiv`, `summable_cauchyBandMatrix_series`, `cauchyBandMatrixEquiv_apply`,
  `quarter_mul_norm_sq_le_cauchyBandMatrixEquiv`, `norm_cauchyBandMatrixEquiv_sq_le`,
  `opNorm_cauchyBandMatrixEquiv_pos`, `summable_exp_neg_four_pi_re_sub`,
  `tsum_exp_neg_four_pi_re_sub_mem_Icc`.

## Source correspondence
From `main.tex` (`arXiv:2104.01121v2`):
- ``, `` (Definition 3): `IsLocallyFiniteFreqSet`, `maxGap`,
  `exists_unitIcc_ncard_le_iff_iSup_enatCard_lt_top`, `exists_unitIcc_ncard_le_iff_finset_card_le`,
  `isLocallyFiniteFreqSet_iff_relDense_and_unitCount`, `IsLocallyFiniteFreqSet.maxGap_eq_ciSup`.
- ``, ``: `hasSum_norm_paleyWienerProj_Icc_sq`, `hasSum_paleyWienerProj_Icc`.
- ``, ``: `cauchyBandShiftCLM`, `cauchyBandMatrixEquiv`,
  `cauchyBandMatrixEquiv_apply`, `quarter_mul_norm_sq_le_cauchyBandMatrixEquiv`,
  `norm_cauchyBandMatrixEquiv_sq_le`, `tsum_exp_neg_four_pi_re_sub_mem_Icc`.

## Formalization Notes
None.
-/

public section
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal FourierTransform InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2104_01121

/-! ### 1. Locally Finite Frequency Sets and Maximal Gap -/

/-- A subset `M ⊆ ℝ` is a locally finite frequency set if `M` admits a strictly increasing
bi-infinite enumeration `μ : ℤ → ℝ` with bounded consecutive gaps `μ (n + 1) - μ n` and uniformly
bounded unit-interval point counts `#(M ∩ [x, x + 1])`. -/
def IsLocallyFiniteFreqSet (M : Set ℝ) : Prop :=
  (∃ μ : ℤ → ℝ, StrictMono μ ∧ Set.range μ = M ∧
    BddAbove (Set.range fun n : ℤ ↦ μ (n + 1) - μ n)) ∧
  (∃ K : ℕ, ∀ x : ℝ, (M ∩ Set.Icc x (x + 1)).Finite ∧ (M ∩ Set.Icc x (x + 1)).ncard ≤ K)
theorem isLocallyFiniteFreqSet_def (M : Set ℝ) : IsLocallyFiniteFreqSet M =
    ((∃ μ : ℤ → ℝ, StrictMono μ ∧ Set.range μ = M ∧
      BddAbove (Set.range fun n : ℤ ↦ μ (n + 1) - μ n)) ∧
    (∃ K : ℕ, ∀ x : ℝ, (M ∩ Set.Icc x (x + 1)).Finite ∧ (M ∩ Set.Icc x (x + 1)).ncard ≤ K)) := by
  unfold IsLocallyFiniteFreqSet; rfl
@[simp, grind =] theorem isLocallyFiniteFreqSet_iff {M : Set ℝ} : IsLocallyFiniteFreqSet M ↔
    (∃ μ : ℤ → ℝ, StrictMono μ ∧ Set.range μ = M ∧
      BddAbove (Set.range fun n : ℤ ↦ μ (n + 1) - μ n)) ∧
    (∃ K : ℕ, ∀ x : ℝ, (M ∩ Set.Icc x (x + 1)).Finite ∧ (M ∩ Set.Icc x (x + 1)).ncard ≤ K) := by
  unfold IsLocallyFiniteFreqSet; rfl
/-- Maximal open-interval gap `β(M) = sup {b - a : a ≤ b, M ∩ (a, b) = ∅}` of a set `M ⊆ ℝ`. -/
def maxGap (M : Set ℝ) : ℝ :=
  sSup {d : ℝ | ∃ a b : ℝ, a ≤ b ∧ d = b - a ∧ Disjoint M (Set.Ioo a b)}
theorem maxGap_def (M : Set ℝ) :
    maxGap M = sSup {d : ℝ | ∃ a b : ℝ, a ≤ b ∧ d = b - a ∧ Disjoint M (Set.Ioo a b)} := by
  unfold maxGap; rfl
/-- Equivalence between a uniform `ncard` bound on unit intervals `M ∩ [x, x + 1]` and finiteness
of the extended-natural supremum `⨆ x : ℝ, ENat.card ↥(M ∩ [x, x + 1]) < ⊤`. -/
theorem exists_unitIcc_ncard_le_iff_iSup_enatCard_lt_top {M : Set ℝ} :
    (∃ K : ℕ, ∀ x : ℝ, (M ∩ Set.Icc x (x + 1)).Finite ∧ (M ∩ Set.Icc x (x + 1)).ncard ≤ K) ↔
      (⨆ x : ℝ, ENat.card ↥(M ∩ Set.Icc x (x + 1))) < ⊤ := by
  refine ⟨fun ⟨K, hK⟩ ↦ lt_of_le_of_lt (iSup_le fun x ↦ ?_) (WithTop.coe_lt_top K), fun hlt ↦ ?_⟩
  · rw [ENat.card_coe_set_eq, ← (hK x).1.cast_ncard_eq]; exact Nat.cast_le.mpr (hK x).2
  · obtain ⟨K, hK⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    refine ⟨K, fun x ↦ ?_⟩
    have hx : (M ∩ Set.Icc x (x + 1)).encard ≤ (K : ℕ∞) := by
      rw [← ENat.card_coe_set_eq, hK]
      exact le_iSup (fun y : ℝ ↦ ENat.card ↥(M ∩ Set.Icc y (y + 1))) x
    have hfin := Set.encard_lt_top_iff.mp (hx.trans_lt (WithTop.coe_lt_top K))
    exact ⟨hfin, Nat.cast_le.mp (hfin.cast_ncard_eq.trans_le hx)⟩
/-- Equivalence between a uniform `ncard` bound on unit intervals `M ∩ [x, x + 1]` and a uniform
cardinality bound on all finite subsets `F ⊆ M ∩ [x, x + 1]`. -/
theorem exists_unitIcc_ncard_le_iff_finset_card_le {M : Set ℝ} :
    (∃ K : ℕ, ∀ x : ℝ, (M ∩ Set.Icc x (x + 1)).Finite ∧ (M ∩ Set.Icc x (x + 1)).ncard ≤ K) ↔
      (∃ K : ℕ, ∀ (x : ℝ) (F : Finset ℝ), (F : Set ℝ) ⊆ M ∩ Set.Icc x (x + 1) → F.card ≤ K) := by
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨K, fun x F hF ↦ ?_⟩, fun ⟨K, hK⟩ ↦ ⟨K, fun x ↦ ?_⟩⟩
  · rw [← Set.ncard_coe_finset]; exact (Set.ncard_le_ncard hF (hK x).1).trans (hK x).2
  · have hfin : (M ∩ Set.Icc x (x + 1)).Finite := by
      by_contra hinf; obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (K + 1)
      have hle := hK x F hFsub; omega
    refine ⟨hfin, ?_⟩; rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
    exact hK x hfin.toFinset (by rw [hfin.coe_toFinset])
/-- Every locally finite frequency set satisfies `⨆ x : ℝ, ENat.card ↥(M ∩ [x, x + 1]) < ⊤`. -/
theorem IsLocallyFiniteFreqSet.iSup_enatCard_unitIcc_lt_top {M : Set ℝ}
    (hM : IsLocallyFiniteFreqSet M) : (⨆ x : ℝ, ENat.card ↥(M ∩ Set.Icc x (x + 1))) < ⊤ :=
  exists_unitIcc_ncard_le_iff_iSup_enatCard_lt_top.mp hM.2
/-- If every unit interval `[x, x + 1]` meets `M` in a finite set, then every bounded closed
interval `[a, b]` meets `M` in a finite set. -/
theorem finite_inter_Icc_of_forall_unitIcc_finite {M : Set ℝ}
    (hfin : ∀ x : ℝ, (M ∩ Set.Icc x (x + 1)).Finite) (a b : ℝ) : (M ∩ Set.Icc a b).Finite := by
  by_cases hab : a ≤ b
  · let N : ℕ := ⌊b - a⌋₊ + 1
    refine ((Finset.range N).finite_toSet.biUnion fun i _ ↦ hfin (a + (i : ℝ))).subset ?_
    rintro y ⟨hyM, hay, hyb⟩
    exact Set.mem_iUnion₂.mpr ⟨⌊y - a⌋₊,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (sub_le_sub_right hyb a))), hyM,
      by linarith [Nat.floor_le (sub_nonneg.mpr hay)], by linarith [Nat.lt_floor_add_one (y - a)]⟩
  · rw [Set.Icc_eq_empty hab, Set.inter_empty]; exact Set.finite_empty
/-- Every bounded closed interval `[a, b]` meets a locally finite frequency set in a finite set. -/
theorem IsLocallyFiniteFreqSet.finite_inter_Icc {M : Set ℝ} (hM : IsLocallyFiniteFreqSet M)
    (a b : ℝ) : (M ∩ Set.Icc a b).Finite :=
  let ⟨_, hK⟩ := hM.2; finite_inter_Icc_of_forall_unitIcc_finite (fun x ↦ (hK x).1) a b
/-- Any strictly increasing sequence `μ : ℤ → ℝ` whose range meets every unit interval in a finite
set tends to `+∞` at `+∞`. -/
theorem tendsto_atTop_of_strictMono_unitIcc_finite {M : Set ℝ} {μ : ℤ → ℝ} (hμ : StrictMono μ)
    (hrange : Set.range μ = M) (hfin : ∀ x : ℝ, (M ∩ Set.Icc x (x + 1)).Finite) :
    Tendsto μ atTop atTop := by
  rw [hμ.monotone.tendsto_atTop_atTop_iff]; intro b; by_contra! hlt
  have hmem : ∀ n : ℕ, μ (n : ℤ) ∈ M ∩ Set.Icc (μ 0) b := fun n ↦
    ⟨hrange ▸ ⟨n, rfl⟩, hμ.monotone (Int.natCast_nonneg n), (hlt n).le⟩
  exact Set.infinite_of_injective_forall_mem (hμ.injective.comp Int.ofNat_injective) hmem
    (finite_inter_Icc_of_forall_unitIcc_finite hfin (μ 0) b)
/-- Any strictly increasing sequence `μ : ℤ → ℝ` whose range meets every unit interval in a finite
set tends to `-∞` at `-∞`. -/
theorem tendsto_atBot_of_strictMono_unitIcc_finite {M : Set ℝ} {μ : ℤ → ℝ} (hμ : StrictMono μ)
    (hrange : Set.range μ = M) (hfin : ∀ x : ℝ, (M ∩ Set.Icc x (x + 1)).Finite) :
    Tendsto μ atBot atBot := by
  rw [hμ.monotone.tendsto_atBot_atBot_iff]; intro a; by_contra! hgt
  have hinj : Function.Injective (fun n : ℕ ↦ μ (-(n : ℤ))) := fun m n hmn ↦
    Int.ofNat.inj (neg_injective (hμ.injective hmn))
  have hmem : ∀ n : ℕ, μ (-(n : ℤ)) ∈ M ∩ Set.Icc a (μ 0) := fun n ↦
    ⟨hrange ▸ ⟨-(n : ℤ), rfl⟩, (hgt (-(n : ℤ))).le,
      hμ.monotone (neg_nonpos.mpr (Int.natCast_nonneg n))⟩
  exact Set.infinite_of_injective_forall_mem hinj hmem
    (finite_inter_Icc_of_forall_unitIcc_finite hfin a (μ 0))
/-- Any strictly increasing enumeration `μ : ℤ → ℝ` of a locally finite frequency set tends to `+∞`
at `+∞`. -/
theorem IsLocallyFiniteFreqSet.tendsto_atTop {M : Set ℝ} (hM : IsLocallyFiniteFreqSet M)
    {μ : ℤ → ℝ} (hμ : StrictMono μ) (hrange : Set.range μ = M) : Tendsto μ atTop atTop :=
  let ⟨_, hK⟩ := hM.2; tendsto_atTop_of_strictMono_unitIcc_finite hμ hrange fun x ↦ (hK x).1
/-- Any strictly increasing enumeration `μ : ℤ → ℝ` of a locally finite frequency set tends to `-∞`
at `-∞`. -/
theorem IsLocallyFiniteFreqSet.tendsto_atBot {M : Set ℝ} (hM : IsLocallyFiniteFreqSet M)
    {μ : ℤ → ℝ} (hμ : StrictMono μ) (hrange : Set.range μ = M) : Tendsto μ atBot atBot :=
  let ⟨_, hK⟩ := hM.2; tendsto_atBot_of_strictMono_unitIcc_finite hμ hrange fun x ↦ (hK x).1
/-- Consecutive half-open intervals `[μ k, μ (k + 1))` of a strictly increasing `μ : ℤ → ℝ` are
pairwise disjoint. -/
theorem pairwise_disjoint_Ico_of_strictMono {μ : ℤ → ℝ} (hμ : StrictMono μ) :
    Pairwise (Function.onFun Disjoint fun k : ℤ ↦ Set.Ico (μ k) (μ (k + 1))) := by
  intro j k hjk; rw [Function.onFun, Set.disjoint_left]; rintro x ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact not_lt_of_ge (hk1.trans' (hμ.monotone (Int.add_one_le_iff.mpr hlt))) hj2
  · exact not_lt_of_ge (hj1.trans' (hμ.monotone (Int.add_one_le_iff.mpr hgt))) hk2
/-- If `μ : ℤ → ℝ` is unbounded above and below, the intervals `[μ k, μ (k + 1))` cover `ℝ`. -/
theorem iUnion_Ico_eq_univ_of_tendsto {μ : ℤ → ℝ}
    (htop : Tendsto μ atTop atTop) (hbot : Tendsto μ atBot atBot) :
    (⋃ k : ℤ, Set.Ico (μ k) (μ (k + 1))) = Set.univ := by
  classical
  ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨m₀, hm₀⟩ := tendsto_atBot_atBot.mp hbot x
  have hm₀_le : μ m₀ ≤ x := hm₀ m₀ le_rfl
  obtain ⟨m₁, hm₁⟩ := tendsto_atTop_atTop.mp htop (x + 1)
  let m₂ : ℤ := max m₁ (m₀ + 1); let N : ℕ := (m₂ - m₀).toNat
  have hx_lt : x < μ m₂ := by linarith [hm₁ m₂ (le_max_left _ _)]
  have hm₀_lt : m₀ < m₂ := lt_of_lt_of_le (by omega) (le_max_right _ _)
  have hN_eq : m₀ + (N : ℤ) = m₂ := by omega
  have hex : ∃ i : ℕ, x < μ (m₀ + (i : ℤ)) := ⟨N, hN_eq.symm ▸ hx_lt⟩
  let i₀ : ℕ := Nat.find hex; have hi₀_spec : x < μ (m₀ + (i₀ : ℤ)) := Nat.find_spec hex
  have hi₀_ne : i₀ ≠ 0 := fun h0 ↦ by
    rw [h0, Nat.cast_zero, add_zero] at hi₀_spec; exact not_lt_of_ge hm₀_le hi₀_spec
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi₀_ne
  have hj_lt : j < Nat.find hex := by change j < i₀; omega
  refine Set.mem_iUnion.mpr ⟨m₀ + (j : ℤ), not_lt.mp (Nat.find_min hex hj_lt), ?_⟩
  simpa [hj, add_assoc] using hi₀_spec
/-- Consecutive half-open intervals `[μ k, μ (k + 1))` of any strictly increasing sequence whose
range meets every unit interval in a finite set cover `ℝ`. -/
theorem iUnion_Ico_eq_univ_of_strictMono_unitIcc_finite {M : Set ℝ} {μ : ℤ → ℝ}
    (hμ : StrictMono μ) (hrange : Set.range μ = M)
    (hfin : ∀ x : ℝ, (M ∩ Set.Icc x (x + 1)).Finite) :
    (⋃ k : ℤ, Set.Ico (μ k) (μ (k + 1))) = Set.univ :=
  iUnion_Ico_eq_univ_of_tendsto (tendsto_atTop_of_strictMono_unitIcc_finite hμ hrange hfin)
    (tendsto_atBot_of_strictMono_unitIcc_finite hμ hrange hfin)
/-- Consecutive half-open intervals `[μ k, μ (k + 1))` of any strictly increasing enumeration of a
locally finite frequency set cover `ℝ`. -/
theorem IsLocallyFiniteFreqSet.iUnion_Ico_eq_univ {M : Set ℝ} (hM : IsLocallyFiniteFreqSet M)
    {μ : ℤ → ℝ} (hμ : StrictMono μ) (hrange : Set.range μ = M) :
    (⋃ k : ℤ, Set.Ico (μ k) (μ (k + 1))) = Set.univ :=
  iUnion_Ico_eq_univ_of_tendsto (hM.tendsto_atTop hμ hrange) (hM.tendsto_atBot hμ hrange)
/-- Pigeonhole separation: if `μ : ℤ → ℝ` is strictly increasing with range `M` and every unit
interval `[x, x + 1]` contains at most `K` points of `M`, then `1 < μ (n + (K + 1)) - μ n`. -/
theorem one_lt_sub_shift_of_unitIcc_ncard_le {M : Set ℝ} {μ : ℤ → ℝ} {K : ℕ} (hμ : StrictMono μ)
    (hrange : Set.range μ = M)
    (hK : ∀ x : ℝ, (M ∩ Set.Icc x (x + 1)).Finite ∧ (M ∩ Set.Icc x (x + 1)).ncard ≤ K) (n : ℤ) :
    1 < μ (n + ((K + 1 : ℕ) : ℤ)) - μ n := by
  by_contra hle; push Not at hle
  let F : Finset ℝ := (Finset.range (K + 2)).image (fun i : ℕ ↦ μ (n + (i : ℤ)))
  have hinj : Function.Injective (fun i : ℕ ↦ μ (n + (i : ℤ))) := fun i j hij ↦
    Int.ofNat.inj (add_left_cancel (hμ.injective hij))
  have hcard : F.card = K + 2 := by rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hsub : (F : Set ℝ) ⊆ M ∩ Set.Icc (μ n) (μ n + 1) := by
    intro y hy; rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi; have hi_le : n + (i : ℤ) ≤ n + ((K + 1 : ℕ) : ℤ) := by omega
    exact ⟨hrange ▸ ⟨n + (i : ℤ), rfl⟩, hμ.monotone (by omega), by linarith [hμ.monotone hi_le]⟩
  have hncard : F.card ≤ K := by
    rw [← Set.ncard_coe_finset]; exact (Set.ncard_le_ncard hsub (hK (μ n)).1).trans (hK (μ n)).2
  omega
/-- Every strictly increasing enumeration `μ` of a locally finite frequency set admits a positive
integer step `N ≥ 1` such that `1 ≤ μ (n + N) - μ n` uniformly for all `n : ℤ`. -/
theorem IsLocallyFiniteFreqSet.exists_nat_sep_ge_one {M : Set ℝ} (hM : IsLocallyFiniteFreqSet M)
    {μ : ℤ → ℝ} (hμ : StrictMono μ) (hrange : Set.range μ = M) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℤ, 1 ≤ μ (n + (N : ℤ)) - μ n :=
  let ⟨K, hK⟩ := hM.2
  ⟨K + 1, Nat.le_add_left 1 K, fun n ↦ (one_lt_sub_shift_of_unitIcc_ncard_le hμ hrange hK n).le⟩

/-! ### 2. Intrinsic Relative-Density Characterization and Gap Formulas -/

private def nextAboveAux (S : Set ℝ) (L : ℝ) (hrel : ∀ x : ℝ, (S ∩ Set.Ioo x (x + L)).Nonempty)
    (hfin : ∀ u v : ℝ, (S ∩ Set.Icc u v).Finite) (x : ℝ) : ℝ :=
  have hfin' : (S ∩ Set.Ioc x (x + L)).Finite :=
    (hfin x (x + L)).subset (Set.inter_subset_inter_right S Set.Ioc_subset_Icc_self)
  hfin'.toFinset.min' ((hfin'.toFinset_nonempty).mpr
    ((hrel x).mono (Set.inter_subset_inter_right S Set.Ioo_subset_Ioc_self)))
private lemma nextAboveAux_spec {S : Set ℝ} {L : ℝ}
    (hrel : ∀ x : ℝ, (S ∩ Set.Ioo x (x + L)).Nonempty)
    (hfin : ∀ u v : ℝ, (S ∩ Set.Icc u v).Finite) (x : ℝ) :
    nextAboveAux S L hrel hfin x ∈ S ∧ x < nextAboveAux S L hrel hfin x ∧
      nextAboveAux S L hrel hfin x ≤ x + L ∧
      ∀ y ∈ S, x < y → nextAboveAux S L hrel hfin x ≤ y := by
  have hfin' : (S ∩ Set.Ioc x (x + L)).Finite :=
    (hfin x (x + L)).subset (Set.inter_subset_inter_right S Set.Ioc_subset_Icc_self)
  have hne := (hfin'.toFinset_nonempty).mpr
    ((hrel x).mono (Set.inter_subset_inter_right S Set.Ioo_subset_Ioc_self))
  have hmem : nextAboveAux S L hrel hfin x ∈ S ∩ Set.Ioc x (x + L) :=
    hfin'.mem_toFinset.mp (Finset.min'_mem _ hne)
  refine ⟨hmem.1, hmem.2.1, hmem.2.2, fun y hyS hxy ↦ ?_⟩
  by_cases hyL : y ≤ x + L
  · exact Finset.min'_le _ y (hfin'.mem_toFinset.mpr ⟨hyS, hxy, hyL⟩)
  · linarith [hmem.2.2]
private def enumIoiAux (S : Set ℝ) (a L : ℝ) (hrel : ∀ x : ℝ, (S ∩ Set.Ioo x (x + L)).Nonempty)
    (hfin : ∀ u v : ℝ, (S ∩ Set.Icc u v).Finite) : ℕ → ℝ
  | 0 => nextAboveAux S L hrel hfin a
  | n + 1 => nextAboveAux S L hrel hfin (enumIoiAux S a L hrel hfin n)
private lemma enumIoiAux_spec {S : Set ℝ} {a L : ℝ}
    (hrel : ∀ x : ℝ, (S ∩ Set.Ioo x (x + L)).Nonempty)
    (hfin : ∀ u v : ℝ, (S ∩ Set.Icc u v).Finite) :
    a < enumIoiAux S a L hrel hfin 0 ∧ enumIoiAux S a L hrel hfin 0 ≤ a + L ∧
      (∀ n : ℕ, enumIoiAux S a L hrel hfin n < enumIoiAux S a L hrel hfin (n + 1) ∧
        enumIoiAux S a L hrel hfin (n + 1) ≤ enumIoiAux S a L hrel hfin n + L) ∧
      Set.range (enumIoiAux S a L hrel hfin) = S ∩ Set.Ioi a := by
  set f := enumIoiAux S a L hrel hfin
  have h0 : f 0 ∈ S ∧ a < f 0 ∧ f 0 ≤ a + L ∧ ∀ y ∈ S, a < y → f 0 ≤ y :=
    nextAboveAux_spec hrel hfin a
  have hs : ∀ n : ℕ, f (n + 1) ∈ S ∧ f n < f (n + 1) ∧ f (n + 1) ≤ f n + L ∧
      ∀ y ∈ S, f n < y → f (n + 1) ≤ y := fun n ↦ nextAboveAux_spec hrel hfin (f n)
  have hsm : StrictMono f := strictMono_nat_of_lt_succ fun n ↦ (hs n).2.1
  refine ⟨h0.2.1, h0.2.2.1, fun n ↦ ⟨(hs n).2.1, (hs n).2.2.1⟩, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨n, rfl⟩; cases n with
    | zero => exact ⟨h0.1, h0.2.1⟩
    | succ m => exact ⟨(hs m).1, h0.2.1.trans (hsm (Nat.succ_pos m))⟩
  · rintro y ⟨hyS, hya⟩; by_contra hnot
    have hlt_all : ∀ n : ℕ, f n < y := by
      intro n; induction n with
      | zero => exact lt_of_le_of_ne (h0.2.2.2 y hyS hya) fun h ↦ hnot ⟨0, h⟩
      | succ m ih => exact lt_of_le_of_ne ((hs m).2.2.2 y hyS ih) fun h ↦ hnot ⟨m + 1, h⟩
    have hmem_all : ∀ n : ℕ, f n ∈ S ∩ Set.Icc a y := fun n ↦
      ⟨(by cases n with | zero => exact h0.1 | succ m => exact (hs m).1),
        h0.2.1.le.trans (hsm.monotone (Nat.zero_le n)), (hlt_all n).le⟩
    exact Set.infinite_of_injective_forall_mem hsm.injective hmem_all (hfin a y)
/-- Intrinsic characterization of locally finite frequency sets: `M ⊆ ℝ` is locally finite if and
only if `M` is relatively dense (`∃ L > 0, ∀ x, (M ∩ (x, x + L)).Nonempty`) and has uniformly
bounded unit-interval point counts. -/
theorem isLocallyFiniteFreqSet_iff_relDense_and_unitCount {M : Set ℝ} :
    IsLocallyFiniteFreqSet M ↔
      (∃ L : ℝ, 0 < L ∧ ∀ x : ℝ, (M ∩ Set.Ioo x (x + L)).Nonempty) ∧
      (∃ K : ℕ, ∀ x : ℝ, (M ∩ Set.Icc x (x + 1)).Finite ∧ (M ∩ Set.Icc x (x + 1)).ncard ≤ K) := by
  constructor
  · intro hM; rcases hM.1 with ⟨μ, hμ, hrange, B, hB⟩
    have hB_pos : 0 < B := (sub_pos.mpr (hμ (by omega : (0 : ℤ) < 1))).trans_le (hB ⟨0, rfl⟩)
    refine ⟨⟨B + 1, by linarith, fun x ↦ ?_⟩, hM.2⟩; have hcov := hM.iUnion_Ico_eq_univ hμ hrange
    obtain ⟨k, _, hk2⟩ : ∃ k : ℤ, x ∈ Set.Ico (μ k) (μ (k + 1)) :=
      Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
    exact ⟨μ (k + 1), hrange ▸ ⟨k + 1, rfl⟩, hk2, by linarith [hB ⟨k, rfl⟩]⟩
  · rintro ⟨⟨L, hL, hrel⟩, hunit⟩; refine ⟨?_, hunit⟩; obtain ⟨_, hK⟩ := hunit
    have hfin := finite_inter_Icc_of_forall_unitIcc_finite (fun x ↦ (hK x).1)
    have hrel_neg : ∀ x : ℝ, ((-M) ∩ Set.Ioo x (x + L)).Nonempty := fun x ↦
      let ⟨w, hwM, hw1, hw2⟩ := hrel (-(x + L))
      ⟨-w, Set.neg_mem_neg.mpr hwM, by linarith, by linarith⟩
    have hfin_neg : ∀ u v : ℝ, ((-M) ∩ Set.Icc u v).Finite := fun u v ↦
      ((hfin (-v) (-u)).image Neg.neg).subset fun y ⟨hyM, hyu, hyv⟩ ↦
        ⟨-y, ⟨Set.mem_neg.mp hyM, by linarith, by linarith⟩, neg_neg y⟩
    classical
    let a₀ : ℝ := if (0 : ℝ) ∈ M then nextAboveAux M L hrel hfin 0 / 2 else 0
    have ha₀_notMem : a₀ ∉ M := by
      dsimp only [a₀]; split_ifs with h0M
      · intro hmem; have hz := nextAboveAux_spec hrel hfin 0
        linarith [hz.2.1, hz.2.2.2 _ hmem (by linarith [hz.2.1])]
      · exact h0M
    let fp := enumIoiAux M a₀ L hrel hfin; let fm := enumIoiAux (-M) (-a₀) L hrel_neg hfin_neg
    have hfp := enumIoiAux_spec (a := a₀) hrel hfin
    have hfm := enumIoiAux_spec (a := -a₀) hrel_neg hfin_neg
    let μ : ℤ → ℝ := fun k ↦ Int.casesOn k fp (fun n ↦ -fm n)
    have hμ_pos : ∀ n : ℕ, μ (n : ℤ) = fp n := fun _ ↦ rfl
    have hμ_neg : ∀ n : ℕ, μ (Int.negSucc n) = -fm n := fun _ ↦ rfl
    have hstep : ∀ k : ℤ, μ k < μ (k + 1) ∧ μ (k + 1) - μ k ≤ 2 * L := fun k ↦ by
      cases k with
      | ofNat n =>
        change μ (n : ℤ) < μ ((n : ℤ) + 1) ∧ μ ((n : ℤ) + 1) - μ (n : ℤ) ≤ 2 * L
        rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, hμ_pos, hμ_pos]
        exact ⟨(hfp.2.2.1 n).1, by linarith [(hfp.2.2.1 n).2]⟩
      | negSucc n => cases n with
        | zero =>
          rw [show Int.negSucc 0 + 1 = ((0 : ℕ) : ℤ) from rfl, hμ_pos, hμ_neg]
          exact ⟨by linarith [hfm.1, hfp.1], by linarith [hfm.2.1, hfp.2.1]⟩
        | succ m =>
          rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m from rfl, hμ_neg, hμ_neg]
          exact ⟨by linarith [(hfm.2.2.1 m).1], by linarith [(hfm.2.2.1 m).2]⟩
    refine ⟨μ, strictMono_int_of_lt_succ (fun k ↦ (hstep k).1), ?_,
      ⟨2 * L, by rintro _ ⟨k, rfl⟩; exact (hstep k).2⟩⟩
    ext y; constructor
    · rintro ⟨k, rfl⟩; cases k with
      | ofNat n => exact (show fp n ∈ M ∩ Set.Ioi a₀ from hfp.2.2.2 ▸ ⟨n, rfl⟩).1
      | negSucc n =>
        exact Set.mem_neg.mp (show fm n ∈ (-M) ∩ Set.Ioi (-a₀) from hfm.2.2.2 ▸ ⟨n, rfl⟩).1
    · intro hyM; rcases lt_trichotomy y a₀ with hlt | rfl | hgt
      · obtain ⟨n, hn⟩ : -y ∈ Set.range fm :=
          hfm.2.2.2.symm ▸ ⟨Set.neg_mem_neg.mpr hyM, neg_lt_neg hlt⟩
        exact ⟨Int.negSucc n, by change -fm n = y; linarith⟩
      · exact False.elim (ha₀_notMem hyM)
      · obtain ⟨n, hn⟩ : y ∈ Set.range fp := hfp.2.2.2.symm ▸ ⟨hyM, hgt⟩; exact ⟨(n : ℤ), hn⟩
/-- Intrinsic characterization of `IsLocallyFiniteFreqSet` using finite-subset cardinality bounds
on unit intervals. -/
theorem isLocallyFiniteFreqSet_iff_relDense_and_finset_card_le {M : Set ℝ} :
    IsLocallyFiniteFreqSet M ↔
      (∃ L : ℝ, 0 < L ∧ ∀ x : ℝ, (M ∩ Set.Ioo x (x + L)).Nonempty) ∧
      (∃ K : ℕ, ∀ (x : ℝ) (F : Finset ℝ), (F : Set ℝ) ⊆ M ∩ Set.Icc x (x + 1) → F.card ≤ K) := by
  rw [isLocallyFiniteFreqSet_iff_relDense_and_unitCount, exists_unitIcc_ncard_le_iff_finset_card_le]

private lemma gap_mem_gapSet_of_strictMono {M : Set ℝ} {μ : ℤ → ℝ} (hμ : StrictMono μ)
    (hrange : Set.range μ = M) (n : ℤ) :
    μ (n + 1) - μ n ∈ {d : ℝ | ∃ a b : ℝ, a ≤ b ∧ d = b - a ∧ Disjoint M (Set.Ioo a b)} := by
  refine ⟨μ n, μ (n + 1), (hμ (by omega : n < n + 1)).le, rfl, Set.disjoint_left.mpr ?_⟩
  rintro y hyM ⟨h1, h2⟩; rcases hrange ▸ hyM with ⟨m, rfl⟩
  have hm1 : n < m := hμ.lt_iff_lt.mp h1; have hm2 : m < n + 1 := hμ.lt_iff_lt.mp h2; omega
private lemma bddAbove_gapSet {M : Set ℝ} (hM : IsLocallyFiniteFreqSet M) :
    BddAbove {d : ℝ | ∃ a b : ℝ, a ≤ b ∧ d = b - a ∧ Disjoint M (Set.Ioo a b)} := by
  obtain ⟨⟨L, hL, hrel⟩, -⟩ := isLocallyFiniteFreqSet_iff_relDense_and_unitCount.mp hM
  refine ⟨L, ?_⟩; rintro d ⟨a, b, _, rfl, hdisj⟩; by_contra hgt
  obtain ⟨y, hyM, hya, hyb⟩ := hrel a
  exact Set.disjoint_left.mp hdisj hyM ⟨hya, by linarith⟩
/-- For any strictly increasing enumeration `μ` of a locally finite frequency set `M`, the sequence
of consecutive gaps `μ (n + 1) - μ n` is bounded above. -/
theorem IsLocallyFiniteFreqSet.bddAbove_range_gap {M : Set ℝ} (hM : IsLocallyFiniteFreqSet M)
    {μ : ℤ → ℝ} (hμ : StrictMono μ) (hrange : Set.range μ = M) :
    BddAbove (Set.range fun n : ℤ ↦ μ (n + 1) - μ n) :=
  (bddAbove_gapSet hM).mono (by rintro _ ⟨n, rfl⟩; exact gap_mem_gapSet_of_strictMono hμ hrange n)
/-- For any strictly increasing enumeration `μ : ℤ → ℝ` of a locally finite frequency set `M`,
`maxGap M` equals the supremum `⨆ n : ℤ, (μ (n + 1) - μ n)` of consecutive gaps. -/
theorem IsLocallyFiniteFreqSet.maxGap_eq_ciSup {M : Set ℝ} (hM : IsLocallyFiniteFreqSet M)
    {μ : ℤ → ℝ} (hμ : StrictMono μ) (hrange : Set.range μ = M) :
    maxGap M = ⨆ n : ℤ, (μ (n + 1) - μ n) := by
  rw [maxGap_def]
  have hbdd_gap := hM.bddAbove_range_gap hμ hrange
  have hne_set : {d : ℝ | ∃ a b : ℝ, a ≤ b ∧ d = b - a ∧ Disjoint M (Set.Ioo a b)}.Nonempty :=
    ⟨0, 0, 0, le_rfl, (sub_self 0).symm, by simp⟩
  refine le_antisymm (csSup_le hne_set ?_)
    (ciSup_le fun n ↦ le_csSup (bddAbove_gapSet hM) (gap_mem_gapSet_of_strictMono hμ hrange n))
  rintro d ⟨a, b, hab, rfl, hdisj⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [sub_self]; exact (sub_nonneg.mpr (hμ.monotone (by omega))).trans (le_ciSup hbdd_gap 0)
  · have hcov := hM.iUnion_Ico_eq_univ hμ hrange
    obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, a ∈ Set.Ico (μ k) (μ (k + 1)) :=
      Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ a)
    have hb_le : b ≤ μ (k + 1) := by
      by_contra hblt; push Not at hblt
      exact Set.disjoint_left.mp hdisj (hrange ▸ ⟨k + 1, rfl⟩) ⟨hk2, hblt⟩
    exact (by linarith : b - a ≤ μ (k + 1) - μ k).trans (le_ciSup hbdd_gap k)
/-- Every consecutive gap `μ (n + 1) - μ n` of a strictly increasing enumeration of a locally
finite frequency set `M` is bounded above by `maxGap M`. -/
theorem IsLocallyFiniteFreqSet.gap_le_maxGap {M : Set ℝ} (hM : IsLocallyFiniteFreqSet M)
    {μ : ℤ → ℝ} (hμ : StrictMono μ) (hrange : Set.range μ = M) (n : ℤ) :
    μ (n + 1) - μ n ≤ maxGap M :=
  le_csSup (bddAbove_gapSet hM) (gap_mem_gapSet_of_strictMono hμ hrange n)
/-- The maximal gap of a locally finite frequency set is strictly positive. -/
theorem IsLocallyFiniteFreqSet.maxGap_pos {M : Set ℝ} (hM : IsLocallyFiniteFreqSet M) :
    0 < maxGap M := by
  rcases hM.1 with ⟨μ, hμ, hrange, _⟩
  exact (sub_pos.mpr (hμ (by omega : (0 : ℤ) < 1))).trans_le (hM.gap_le_maxGap hμ hrange 0)
/-- For every `ε > 0` and any strictly increasing enumeration `μ` of a locally finite frequency
set `M`, some consecutive gap `μ (n + 1) - μ n` exceeds `maxGap M - ε`. -/
theorem IsLocallyFiniteFreqSet.exists_gap_gt {M : Set ℝ} (hM : IsLocallyFiniteFreqSet M)
    {ε : ℝ} (hε : 0 < ε) {μ : ℤ → ℝ} (hμ : StrictMono μ) (hrange : Set.range μ = M) :
    ∃ n : ℤ, maxGap M - ε < μ (n + 1) - μ n :=
  exists_lt_of_lt_ciSup (by rw [← hM.maxGap_eq_ciSup hμ hrange]; linarith)

/-! ### 3. Reflection Symmetry and Concrete Frequency-Set Witnesses -/

/-- Negation preserves the maximal gap of any subset of `ℝ`. -/
@[simp] theorem maxGap_neg (M : Set ℝ) : maxGap (-M) = maxGap M := by
  have haux : ∀ S : Set ℝ,
      {d : ℝ | ∃ a b : ℝ, a ≤ b ∧ d = b - a ∧ Disjoint (-S) (Set.Ioo a b)} ⊆
        {d : ℝ | ∃ a b : ℝ, a ≤ b ∧ d = b - a ∧ Disjoint S (Set.Ioo a b)} := by
    rintro S d ⟨a, b, hab, rfl, hdisj⟩
    refine ⟨-b, -a, neg_le_neg hab, by ring, Set.disjoint_left.mpr fun y hyS ⟨h1, h2⟩ ↦ ?_⟩
    exact Set.disjoint_left.mp hdisj (Set.neg_mem_neg.mpr hyS) ⟨by linarith, by linarith⟩
  rw [maxGap_def, maxGap_def]
  exact congrArg sSup (Set.Subset.antisymm (haux M) (by simpa [neg_neg] using haux (-M)))
/-- A set `-M` is a locally finite frequency set if and only if `M` is. -/
theorem isLocallyFiniteFreqSet_neg_iff {M : Set ℝ} :
    IsLocallyFiniteFreqSet (-M) ↔ IsLocallyFiniteFreqSet M := by
  have haux : ∀ S : Set ℝ, IsLocallyFiniteFreqSet S → IsLocallyFiniteFreqSet (-S) := by
    rintro S ⟨⟨μ, hμ, hrange, B, hB⟩, ⟨K, hK⟩⟩
    refine ⟨⟨fun n : ℤ ↦ -μ (-n), fun m n hmn ↦ neg_lt_neg (hμ (neg_lt_neg hmn)), ?_,
        B, ?_⟩, ⟨K, fun x ↦ ?_⟩⟩
    · ext y; simp only [Set.mem_range, Set.mem_neg, ← hrange]
      exact ⟨fun ⟨n, hn⟩ ↦ ⟨-n, by linarith⟩,
        fun ⟨n, hn⟩ ↦ ⟨-n, by simpa using congrArg Neg.neg hn⟩⟩
    · rintro _ ⟨n, rfl⟩; dsimp only
      have h1 : -(n + 1) = -n - 1 := by omega
      have h2 : -n - 1 + 1 = -n := by omega
      have h3 : -μ (-(n + 1)) - -μ (-n) = μ (-n - 1 + 1) - μ (-n - 1) := by rw [h1, h2]; ring
      rw [h3]; exact hB ⟨-n - 1, rfl⟩
    · have himg : Neg.neg '' (S ∩ Set.Icc (-(x + 1)) (-(x + 1) + 1)) =
          (-S) ∩ Set.Icc x (x + 1) := by
        ext y; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_Icc, Set.mem_neg]
        exact ⟨fun ⟨z, ⟨hzS, hz1, hz2⟩, hzy⟩ ↦ ⟨by rw [← hzy]; simpa using hzS,
            by linarith, by linarith⟩,
          fun ⟨hyS, hy1, hy2⟩ ↦ ⟨-y, ⟨hyS, by linarith, by linarith⟩, neg_neg y⟩⟩
      rw [← himg]
      exact ⟨(hK (-(x + 1))).1.image Neg.neg,
        (Set.ncard_image_of_injective _ neg_injective).trans_le (hK (-(x + 1))).2⟩
  exact ⟨fun h ↦ by simpa [neg_neg] using haux (-M) h, haux M⟩
/-- Any bi-infinite sequence `μ : ℤ → ℝ` whose consecutive steps satisfy `0 < c ≤ μ (n + 1) - μ n`
and `μ (n + 1) - μ n ≤ B` has range forming a locally finite frequency set. -/
theorem isLocallyFiniteFreqSet_range_of_step_bounds {μ : ℤ → ℝ} {c B : ℝ} (hc : 0 < c)
    (hlo : ∀ n : ℤ, c ≤ μ (n + 1) - μ n) (hhi : ∀ n : ℤ, μ (n + 1) - μ n ≤ B) :
    IsLocallyFiniteFreqSet (Set.range μ) := by
  classical
  have hμ : StrictMono μ := strictMono_int_of_lt_succ fun n ↦ sub_pos.mp (hc.trans_le (hlo n))
  have htelescope : ∀ (m : ℤ) (d : ℕ), c * (d : ℝ) ≤ μ (m + (d : ℤ)) - μ m := fun m d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      have heq : m + ((d + 1 : ℕ) : ℤ) = m + (d : ℤ) + 1 := by omega
      rw [heq, Nat.cast_add, Nat.cast_one]; linarith [hlo (m + (d : ℤ))]
  refine ⟨⟨μ, hμ, rfl, B, by rintro _ ⟨n, rfl⟩; exact hhi n⟩, ?_⟩
  rw [exists_unitIcc_ncard_le_iff_finset_card_le]
  refine ⟨⌊1 / c⌋₊ + 1, fun x F hF ↦ ?_⟩
  by_cases hFne : F.Nonempty
  · let g : ℝ → ℤ := fun y ↦ if hy : y ∈ Set.range μ then hy.choose else 0
    have hg_spec : ∀ y ∈ F, μ (g y) = y := fun y hy ↦ by
      have hyr : y ∈ Set.range μ := (hF hy).1
      simp only [g, hyr, ↓reduceDIte]; exact hyr.choose_spec
    have hg_inj : Set.InjOn g F := fun y₁ hy₁ y₂ hy₂ hgy ↦ by
      rw [← hg_spec y₁ hy₁, ← hg_spec y₂ hy₂, hgy]
    let I : Finset ℤ := F.image g
    have hIne : I.Nonempty := F.image_nonempty.mpr hFne
    let m₀ : ℤ := I.min' hIne; let m₁ : ℤ := I.max' hIne
    have hm₀_le : m₀ ≤ m₁ := Finset.min'_le I m₁ (Finset.max'_mem I hIne)
    let d : ℕ := (m₁ - m₀).toNat
    have hm₁_eq : m₀ + (d : ℤ) = m₁ := by omega
    have hcard_le : F.card ≤ d + 1 := by
      rw [← Finset.card_image_of_injOn hg_inj]
      have hsubI : I ⊆ Finset.Icc m₀ m₁ := fun k hk ↦
        Finset.mem_Icc.mpr ⟨Finset.min'_le I k hk, Finset.le_max' I k hk⟩
      refine (Finset.card_le_card hsubI).trans ?_; rw [Int.card_Icc]; omega
    obtain ⟨y₀, hy₀F, hy₀g⟩ := Finset.mem_image.mp (Finset.min'_mem I hIne)
    obtain ⟨y₁, hy₁F, hy₁g⟩ := Finset.mem_image.mp (Finset.max'_mem I hIne)
    change g y₀ = m₀ at hy₀g; change g y₁ = m₁ at hy₁g
    have hμ₀ : μ m₀ ∈ Set.Icc x (x + 1) := by rw [← hy₀g, hg_spec y₀ hy₀F]; exact (hF hy₀F).2
    have hμ₁ : μ m₁ ∈ Set.Icc x (x + 1) := by rw [← hy₁g, hg_spec y₁ hy₁F]; exact (hF hy₁F).2
    have ht := htelescope m₀ d; rw [hm₁_eq] at ht
    have hd_le : d ≤ ⌊1 / c⌋₊ := Nat.le_floor ((le_div_iff₀' hc).mpr (by linarith [hμ₀.1, hμ₁.2]))
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hFne, Finset.card_empty]; omega
/-- For every `β > 0`, the regular lattice `β ℤ = {β * n | n : ℤ}` is a locally finite frequency
set. -/
theorem isLocallyFiniteFreqSet_range_mul_int {β : ℝ} (hβ : 0 < β) :
    IsLocallyFiniteFreqSet (Set.range fun n : ℤ ↦ β * (n : ℝ)) :=
  isLocallyFiniteFreqSet_range_of_step_bounds hβ
    (fun _ ↦ by push_cast; linarith) (fun _ ↦ by push_cast; linarith)
/-- For every `β > 0`, the maximal gap of the regular lattice `β ℤ` equals `β`. -/
theorem maxGap_range_mul_int {β : ℝ} (hβ : 0 < β) :
    maxGap (Set.range fun n : ℤ ↦ β * (n : ℝ)) = β := by
  have hM := isLocallyFiniteFreqSet_range_mul_int hβ
  have hμ : StrictMono (fun n : ℤ ↦ β * (n : ℝ)) := fun m n hmn ↦
    mul_lt_mul_of_pos_left (Int.cast_lt.mpr hmn) hβ
  rw [hM.maxGap_eq_ciSup hμ rfl]
  have hconst : (fun n : ℤ ↦ β * ((n + 1 : ℤ) : ℝ) - β * (n : ℝ)) = fun _ : ℤ ↦ β := by
    ext n; push_cast; ring
  rw [hconst, ciSup_const]
/-- The integer lattice `ℤ ⊆ ℝ` is a locally finite frequency set. -/
theorem isLocallyFiniteFreqSet_range_int :
    IsLocallyFiniteFreqSet (Set.range (Int.cast : ℤ → ℝ)) := by
  simpa only [one_mul] using isLocallyFiniteFreqSet_range_mul_int one_pos
/-- The maximal gap of the integer lattice `ℤ ⊆ ℝ` equals `1`. -/
theorem maxGap_range_int : maxGap (Set.range (Int.cast : ℤ → ℝ)) = 1 := by
  simpa only [one_mul] using maxGap_range_mul_int one_pos
/-- The irregular sinusoidally perturbed frequency set `{n + (1 / 4) * sin n | n : ℤ}` is locally
finite. -/
theorem isLocallyFiniteFreqSet_range_add_quarter_sin :
    IsLocallyFiniteFreqSet (Set.range fun n : ℤ ↦ (n : ℝ) + (1 / 4 : ℝ) * Real.sin (n : ℝ)) :=
  isLocallyFiniteFreqSet_range_of_step_bounds (c := 1 / 2) (B := 3 / 2) (by norm_num)
    (fun n ↦ by push_cast; linarith [Real.neg_one_le_sin ((n : ℝ) + 1), Real.sin_le_one (n : ℝ)])
    (fun n ↦ by push_cast; linarith [Real.sin_le_one ((n : ℝ) + 1), Real.neg_one_le_sin (n : ℝ)])
/-- The irregular frequency set `{n + (1 / 4) * sin n | n : ℤ}` has maximal gap at most `3 / 2`. -/
theorem maxGap_range_add_quarter_sin_le :
    maxGap (Set.range fun n : ℤ ↦ (n : ℝ) + (1 / 4 : ℝ) * Real.sin (n : ℝ)) ≤ 3 / 2 := by
  let μ : ℤ → ℝ := fun n ↦ (n : ℝ) + (1 / 4 : ℝ) * Real.sin (n : ℝ)
  have hstep : ∀ n : ℤ, 1 / 2 ≤ μ (n + 1) - μ n ∧ μ (n + 1) - μ n ≤ 3 / 2 := fun n ↦ by
    dsimp [μ]; push_cast
    exact ⟨by linarith [Real.neg_one_le_sin ((n : ℝ) + 1), Real.sin_le_one (n : ℝ)],
      by linarith [Real.sin_le_one ((n : ℝ) + 1), Real.neg_one_le_sin (n : ℝ)]⟩
  have hμ : StrictMono μ := strictMono_int_of_lt_succ fun n ↦ by linarith [(hstep n).1]
  rw [isLocallyFiniteFreqSet_range_add_quarter_sin.maxGap_eq_ciSup hμ rfl]
  exact ciSup_le fun n ↦ (hstep n).2

private def puncturedHalfIntEnum (n : ℤ) : ℝ :=
  if n < 0 then (n : ℝ) / 2 else ((n + 2 : ℤ) : ℝ) / 2
private lemma puncturedHalfIntEnum_step (n : ℤ) :
    1 / 2 ≤ puncturedHalfIntEnum (n + 1) - puncturedHalfIntEnum n ∧
      puncturedHalfIntEnum (n + 1) - puncturedHalfIntEnum n ≤ 3 / 2 := by
  unfold puncturedHalfIntEnum
  by_cases hn1 : n + 1 < 0
  · have hn : n < 0 := by omega
    simp only [hn1, hn, ↓reduceIte]; push_cast; constructor <;> linarith
  · by_cases hn : n < 0
    · have heq : n = -1 := by omega
      subst heq; norm_num
    · simp only [hn1, hn, ↓reduceIte]; push_cast; constructor <;> linarith
private lemma range_puncturedHalfIntEnum :
    Set.range puncturedHalfIntEnum =
      (Set.range fun k : ℤ ↦ (k : ℝ) / 2) \ {0, (1 / 2 : ℝ)} := by
  ext y; simp only [Set.mem_range, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, rfl⟩; unfold puncturedHalfIntEnum; split_ifs with hn
    · refine ⟨⟨n, rfl⟩, ?_⟩
      have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      push Not; constructor <;> linarith
    · refine ⟨⟨n + 2, rfl⟩, ?_⟩
      have hn' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 0 ≤ n)
      push_cast; push Not; constructor <;> linarith
  · rintro ⟨⟨k, rfl⟩, hne⟩; push Not at hne
    have hk0 : k ≠ 0 := by rintro rfl; norm_num at hne
    have hk1 : k ≠ 1 := by rintro rfl; norm_num at hne
    by_cases hk : k < 0
    · exact ⟨k, by simp [puncturedHalfIntEnum, hk]⟩
    · have hnotlt : ¬ (k - 2 < 0) := not_lt.mpr (by omega)
      refine ⟨k - 2, ?_⟩; simp only [puncturedHalfIntEnum, hnotlt, ↓reduceIte]
      congr 1; exact_mod_cast (by omega : k - 2 + 2 = k)
/-- The half-integer lattice punctured at `{0, 1 / 2}` is a locally finite frequency set. -/
theorem isLocallyFiniteFreqSet_halfInt_diff_zero_half :
    IsLocallyFiniteFreqSet ((Set.range fun k : ℤ ↦ (k : ℝ) / 2) \ {0, (1 / 2 : ℝ)}) := by
  rw [← range_puncturedHalfIntEnum]
  exact isLocallyFiniteFreqSet_range_of_step_bounds (c := 1 / 2) (B := 3 / 2) (by norm_num)
    (fun n ↦ (puncturedHalfIntEnum_step n).1) (fun n ↦ (puncturedHalfIntEnum_step n).2)
/-- The half-integer lattice punctured at `{0, 1 / 2}` has maximal gap `3 / 2`. -/
theorem maxGap_halfInt_diff_zero_half :
    maxGap ((Set.range fun k : ℤ ↦ (k : ℝ) / 2) \ {0, (1 / 2 : ℝ)}) = 3 / 2 := by
  have hM := isLocallyFiniteFreqSet_halfInt_diff_zero_half
  have hμ : StrictMono puncturedHalfIntEnum :=
    strictMono_int_of_lt_succ fun n ↦ by linarith [(puncturedHalfIntEnum_step n).1]
  rw [hM.maxGap_eq_ciSup hμ range_puncturedHalfIntEnum]
  refine le_antisymm (ciSup_le fun n ↦ (puncturedHalfIntEnum_step n).2) ?_
  have hat : puncturedHalfIntEnum (-1 + 1) - puncturedHalfIntEnum (-1) = 3 / 2 := by
    norm_num [puncturedHalfIntEnum]
  exact hat ▸ le_ciSup (hM.bddAbove_range_gap hμ range_puncturedHalfIntEnum) (-1)

/-! ### 4. Orthogonal Frequency Partition Along `[μ k, μ (k + 1)]` -/

private lemma norm_sq_eq_integral_norm_sq_lp (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖u‖ ^ 2 = ∫ ξ, ‖(u : ℝ → ℂ) ξ‖ ^ 2 ∂volume := by
  apply Complex.ofReal_injective; rw [← integral_complex_ofReal]
  calc ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
    _ = ∫ ξ, ⟪(u : ℝ → ℂ) ξ, (u : ℝ → ℂ) ξ⟫_ℂ ∂volume := L2.inner_def u u
    _ = ∫ ξ, ((‖(u : ℝ → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) ∂volume := by
        congr 1; ext ξ; simp [inner_self_eq_norm_sq_to_K]
private lemma coeFn_fourier_paleyWienerProj_Icc_eq_Ico {a b : ℝ}
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(Lp.fourierTransformₗᵢ ℝ ℂ (Lp.paleyWienerProj (Set.Icc a b) f)) =ᵐ[volume]
      (Set.Ico a b).indicator ⇑(Lp.fourierTransformₗᵢ ℝ ℂ f) := by
  rw [Lp.paleyWienerProj_congr_set Ico_ae_eq_Icc.symm]
  exact Lp.coeFn_fourier_paleyWienerProj measurableSet_Ico f
/-- Parseval norm identity along a frequency partition: for a strictly increasing sequence
`μ : ℤ → ℝ` tending to `±∞` and any `f ∈ L²(ℝ, ℂ)`, the squared norms of the orthogonal
projections `P_{[μ k, μ (k + 1)]} f` sum to `‖f‖ ^ 2`. -/
theorem hasSum_norm_paleyWienerProj_Icc_sq {μ : ℤ → ℝ} (hμ : StrictMono μ)
    (htop : Tendsto μ atTop atTop) (hbot : Tendsto μ atBot atBot)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun k : ℤ ↦ ‖Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f‖ ^ 2) (‖f‖ ^ 2) := by
  set F : Lp ℂ 2 volume := Lp.fourierTransformₗᵢ ℝ ℂ f
  let I : ℤ → Set ℝ := fun k ↦ Set.Ico (μ k) (μ (k + 1))
  have hF_int : Integrable (fun ξ : ℝ ↦ ‖(F : ℝ → ℂ) ξ‖ ^ 2) volume :=
    (Lp.memLp F).integrable_norm_pow two_ne_zero
  have hterm : ∀ k : ℤ, ‖Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f‖ ^ 2 =
      ∫ ξ in I k, ‖(F : ℝ → ℂ) ξ‖ ^ 2 ∂volume := fun k ↦ by
    rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map, norm_sq_eq_integral_norm_sq_lp]
    have hae : (fun ξ : ℝ ↦
        ‖(Lp.fourierTransformₗᵢ ℝ ℂ (Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f) :
          ℝ → ℂ) ξ‖ ^ 2) =ᵐ[volume] (I k).indicator (fun ξ : ℝ ↦ ‖(F : ℝ → ℂ) ξ‖ ^ 2) := by
      filter_upwards [coeFn_fourier_paleyWienerProj_Icc_eq_Ico f] with ξ hξ
      rw [hξ]; change ‖(I k).indicator ⇑F ξ‖ ^ 2 = (I k).indicator (fun ξ ↦ ‖(F : ℝ → ℂ) ξ‖ ^ 2) ξ
      by_cases hm : ξ ∈ I k
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, norm_zero, zero_pow two_ne_zero]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ico]
  have hsum_int := hasSum_integral_iUnion (s := I) (fun _ ↦ measurableSet_Ico)
    (pairwise_disjoint_Ico_of_strictMono hμ) hF_int.integrableOn
  rw [iUnion_Ico_eq_univ_of_tendsto htop hbot, Measure.restrict_univ,
    ← norm_sq_eq_integral_norm_sq_lp F, (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map] at hsum_int
  simpa only [hterm] using hsum_int
/-- Orthogonal `L²` expansion along a frequency partition: for a strictly increasing sequence
`μ : ℤ → ℝ` tending to `±∞` and any `f ∈ L²(ℝ, ℂ)`, the orthogonal projections
`P_{[μ k, μ (k + 1)]} f` sum unconditionally to `f` in `L²(ℝ, ℂ)`. -/
theorem hasSum_paleyWienerProj_Icc {μ : ℤ → ℝ} (hμ : StrictMono μ)
    (htop : Tendsto μ atTop atTop) (hbot : Tendsto μ atBot atBot)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun k : ℤ ↦ Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f) f := by
  classical
  set F : Lp ℂ 2 volume := Lp.fourierTransformₗᵢ ℝ ℂ f
  let I : ℤ → Set ℝ := fun k ↦ Set.Ico (μ k) (μ (k + 1))
  let fk : ℤ → Lp ℂ 2 volume := fun k ↦ Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f
  let Fk : ℤ → Lp ℂ 2 volume := fun k ↦ Lp.fourierTransformₗᵢ ℝ ℂ (fk k)
  have hpw := pairwise_disjoint_Ico_of_strictMono hμ
  have hF_int : Integrable (fun ξ : ℝ ↦ ‖(F : ℝ → ℂ) ξ‖ ^ 2) volume :=
    (Lp.memLp F).integrable_norm_pow two_ne_zero
  have hsum_ae : ∀ s : Finset ℤ, ⇑(∑ k ∈ s, Fk k) =ᵐ[volume] (⋃ k ∈ s, I k).indicator ⇑F := by
    intro s; induction s using Finset.cons_induction with
    | empty =>
      rw [Finset.sum_empty]; filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ h0
      rw [h0]; simp
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      have hdisj : Disjoint (I a) (⋃ k ∈ s, I k) :=
        Set.disjoint_iUnion₂_right.mpr fun k hk ↦ hpw (ne_of_mem_of_not_mem hk ha).symm
      filter_upwards [Lp.coeFn_add (Fk a) (∑ k ∈ s, Fk k),
        coeFn_fourier_paleyWienerProj_Icc_eq_Ico (a := μ a) (b := μ (a + 1)) f, ih] with
        ξ hadd ha_eq hs_eq
      change ⇑(Fk a) ξ = (I a).indicator ⇑F ξ at ha_eq
      rw [hadd, Pi.add_apply, ha_eq, hs_eq, show (⋃ k ∈ Finset.cons a s ha, I k) =
        I a ∪ ⋃ k ∈ s, I k by ext; simp]
      exact (congrFun (Set.indicator_union_of_disjoint hdisj ⇑F) ξ).symm
  have hrem_sq : ∀ s : Finset ℤ, ‖(∑ k ∈ s, fk k) - f‖ ^ 2 = ‖f‖ ^ 2 - ∑ k ∈ s, ‖fk k‖ ^ 2 := by
    intro s
    have hmeasU : MeasurableSet (⋃ k ∈ s, I k) :=
      s.measurableSet_biUnion fun _ _ ↦ measurableSet_Ico
    rw [show ‖(∑ k ∈ s, fk k) - f‖ = ‖(∑ k ∈ s, Fk k) - F‖ by
        rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map, map_sub, map_sum],
      norm_sq_eq_integral_norm_sq_lp]
    have hae_rem : (fun ξ : ℝ ↦ ‖(((∑ k ∈ s, Fk k) - F : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2) =ᵐ[volume]
        (⋃ k ∈ s, I k)ᶜ.indicator (fun ξ : ℝ ↦ ‖(F : ℝ → ℂ) ξ‖ ^ 2) := by
      filter_upwards [Lp.coeFn_sub (∑ k ∈ s, Fk k) F, hsum_ae s] with ξ hsub hs
      rw [hsub, Pi.sub_apply, hs]; by_cases hm : ξ ∈ ⋃ k ∈ s, I k
      · rw [Set.indicator_of_mem hm, sub_self, norm_zero, zero_pow two_ne_zero,
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm)]
      · rw [Set.indicator_of_notMem hm, zero_sub, norm_neg, Set.indicator_of_mem (Set.mem_compl hm)]
    rw [integral_congr_ae hae_rem, integral_indicator hmeasU.compl]
    have hcompl := integral_add_compl hmeasU hF_int
    have hbiU : ∫ ξ in ⋃ k ∈ s, I k, ‖(F : ℝ → ℂ) ξ‖ ^ 2 ∂volume = ∑ k ∈ s, ‖fk k‖ ^ 2 := by
      rw [integral_biUnion_finset s (fun _ _ ↦ measurableSet_Ico) (hpw.set_pairwise ↑s)
        (fun _ _ ↦ hF_int.integrableOn)]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map (fk k), norm_sq_eq_integral_norm_sq_lp]
      have hae_k : (fun ξ : ℝ ↦ ‖(Fk k : ℝ → ℂ) ξ‖ ^ 2) =ᵐ[volume]
          (I k).indicator (fun ξ : ℝ ↦ ‖(F : ℝ → ℂ) ξ‖ ^ 2) := by
        filter_upwards [coeFn_fourier_paleyWienerProj_Icc_eq_Ico (a := μ k) (b := μ (k + 1)) f]
          with ξ hξ
        change ⇑(Fk k) ξ = (I k).indicator ⇑F ξ at hξ; rw [hξ]; by_cases hm : ξ ∈ I k
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, norm_zero,
            zero_pow two_ne_zero]
      rw [integral_congr_ae hae_k, integral_indicator measurableSet_Ico]
    have htot : ∫ ξ, ‖(F : ℝ → ℂ) ξ‖ ^ 2 ∂volume = ‖f‖ ^ 2 := by
      rw [← norm_sq_eq_integral_norm_sq_lp F, (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map]
    linarith
  have hlim_sq : Tendsto (fun s : Finset ℤ ↦ ‖(∑ k ∈ s, fk k) - f‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hrem_sq]
    have hsq_lim : Tendsto (fun s : Finset ℤ ↦ ∑ k ∈ s, ‖fk k‖ ^ 2) atTop (𝓝 (‖f‖ ^ 2)) := by
      simpa only [HasSum, SummationFilter.unconditional_filter] using
        hasSum_norm_paleyWienerProj_Icc_sq hμ htop hbot f
    rw [← sub_self (‖f‖ ^ 2)]; exact (tendsto_const_nhds (x := ‖f‖ ^ 2)).sub hsq_lim
  have hlim_norm : Tendsto (fun s : Finset ℤ ↦ ‖(∑ k ∈ s, fk k) - f‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hlim_sq
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hlim_norm

/-! ### 5. Weighted Shift Neumann Operator on `ℓ²(ℤ)` -/

private lemma norm_exp_neg_two_pi_mul (w : ℂ) (d : ℝ) :
    ‖Complex.exp (-2 * Real.pi * w * (d : ℂ))‖ = Real.exp (-2 * Real.pi * w.re * d) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]
private lemma hasSum_norm_sq_lp_int (x : lp (fun _ : ℤ ↦ ℂ) 2) :
    HasSum (fun n : ℤ ↦ ‖x n‖ ^ 2) (‖x‖ ^ 2) := by
  simpa [Real.rpow_two] using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
private lemma memℓp_and_norm_le_of_weighted_shift (a : ℤ → ℂ) (k : ℤ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ n : ℤ, ‖a n‖ ≤ c) (x : lp (fun _ : ℤ ↦ ℂ) 2) :
    ∃ hmem : Memℓp (fun n : ℤ ↦ a n * x (n + k)) 2,
      ‖(⟨fun n : ℤ ↦ a n * x (n + k), hmem⟩ : lp (fun _ : ℤ ↦ ℂ) 2)‖ ≤ c * ‖x‖ := by
  have hx_shift := (Equiv.addRight k).hasSum_iff.mpr (hasSum_norm_sq_lp_int x)
  have hdom : HasSum (fun n : ℤ ↦ c ^ 2 * ‖x (n + k)‖ ^ 2) ((c * ‖x‖) ^ 2) := by
    simpa [mul_pow] using hx_shift.mul_left (c ^ 2)
  have hle : ∀ n : ℤ, ‖a n * x (n + k)‖ ^ 2 ≤ c ^ 2 * ‖x (n + k)‖ ^ 2 := fun n ↦ by
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha n) 2) (sq_nonneg _)
  have hmem : Memℓp (fun n : ℤ ↦ a n * x (n + k)) 2 := memℓp_gen (by
    simpa [Real.rpow_two] using Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle hdom.summable)
  refine ⟨hmem, le_of_sq_le_sq ?_ (mul_nonneg hc (norm_nonneg x))⟩
  set y : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨fun n : ℤ ↦ a n * x (n + k), hmem⟩
  rw [← (hasSum_norm_sq_lp_int y).tsum_eq, ← hdom.tsum_eq]
  exact (hasSum_norm_sq_lp_int y).summable.tsum_le_tsum hle hdom.summable
private lemma shift_weight_norm_le_one {w : ℂ} (hw : 0 < w.re) {μ : ℤ → ℝ} (hμ : StrictMono μ)
    (n : ℤ) : ‖Complex.exp (-2 * Real.pi * w * ((μ (n + 1) - μ n : ℝ) : ℂ))‖ ≤ 1 := by
  rw [norm_exp_neg_two_pi_mul, Real.exp_le_one_iff]
  have hgap : 0 < μ (n + 1) - μ n := sub_pos.mpr (hμ (by omega : n < n + 1))
  have hpos : 0 < 2 * Real.pi * w.re * (μ (n + 1) - μ n) := by positivity
  linarith
/-- Contractive weighted left-shift operator `S : ℓ²(ℤ) →L[ℂ] ℓ²(ℤ)` with entries
`(S x) n = exp (-2π w (μ (n + 1) - μ n)) * x (n + 1)` for `0 < w.re` and strictly increasing
`μ : ℤ → ℝ`. -/
def cauchyBandShiftCLM (w : ℂ) (hw : 0 < w.re) (μ : ℤ → ℝ) (hμ : StrictMono μ) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        let h := memℓp_and_norm_le_of_weighted_shift
          (fun n : ℤ ↦ Complex.exp (-2 * Real.pi * w * ((μ (n + 1) - μ n : ℝ) : ℂ))) 1 zero_le_one
          (shift_weight_norm_le_one hw hμ) x
        ⟨fun n : ℤ ↦ Complex.exp (-2 * Real.pi * w * ((μ (n + 1) - μ n : ℝ) : ℂ)) * x (n + 1), h.1⟩
      map_add' := fun x y ↦ lp.ext <| funext fun n ↦ by
        change Complex.exp (-2 * Real.pi * w * ((μ (n + 1) - μ n : ℝ) : ℂ)) * (x + y) (n + 1) =
          Complex.exp (-2 * Real.pi * w * ((μ (n + 1) - μ n : ℝ) : ℂ)) * x (n + 1) +
            Complex.exp (-2 * Real.pi * w * ((μ (n + 1) - μ n : ℝ) : ℂ)) * y (n + 1)
        rw [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c x ↦ lp.ext <| funext fun n ↦ by
        change Complex.exp (-2 * Real.pi * w * ((μ (n + 1) - μ n : ℝ) : ℂ)) * (c • x) (n + 1) =
          c * (Complex.exp (-2 * Real.pi * w * ((μ (n + 1) - μ n : ℝ) : ℂ)) * x (n + 1))
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
    1 (fun x ↦ (memℓp_and_norm_le_of_weighted_shift
      (fun n : ℤ ↦ Complex.exp (-2 * Real.pi * w * ((μ (n + 1) - μ n : ℝ) : ℂ))) 1 zero_le_one
      (shift_weight_norm_le_one hw hμ) x).2)
theorem cauchyBandShiftCLM_def (w : ℂ) (hw : 0 < w.re) (μ : ℤ → ℝ) (hμ : StrictMono μ)
    (x : lp (fun _ : ℤ ↦ ℂ) 2) : (cauchyBandShiftCLM w hw μ hμ x : ℤ → ℂ) =
      fun n : ℤ ↦ Complex.exp (-2 * Real.pi * w * ((μ (n + 1) - μ n : ℝ) : ℂ)) * x (n + 1) := by
  unfold cauchyBandShiftCLM; rfl
@[simp, grind =] theorem cauchyBandShiftCLM_apply (w : ℂ) (hw : 0 < w.re) (μ : ℤ → ℝ)
    (hμ : StrictMono μ) (x : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) : cauchyBandShiftCLM w hw μ hμ x n =
      Complex.exp (-2 * Real.pi * w * ((μ (n + 1) - μ n : ℝ) : ℂ)) * x (n + 1) := by
  unfold cauchyBandShiftCLM; rfl
/-- The weighted shift `cauchyBandShiftCLM w hw μ hμ` is a contraction on `ℓ²(ℤ)`. -/
theorem opNorm_cauchyBandShiftCLM_le (w : ℂ) (hw : 0 < w.re) (μ : ℤ → ℝ) (hμ : StrictMono μ) :
    ‖cauchyBandShiftCLM w hw μ hμ‖ ≤ 1 := by
  unfold cauchyBandShiftCLM; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
/-- Telescoping coordinate formula for the `j`-th iterate of `cauchyBandShiftCLM`. -/
@[simp, grind =] theorem cauchyBandShiftCLM_pow_apply (w : ℂ) (hw : 0 < w.re) (μ : ℤ → ℝ)
    (hμ : StrictMono μ) (j : ℕ) (x : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    ((cauchyBandShiftCLM w hw μ hμ ^ j) x) n =
      Complex.exp (-2 * Real.pi * w * ((μ (n + (j : ℤ)) - μ n : ℝ) : ℂ)) * x (n + (j : ℤ)) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, cauchyBandShiftCLM_apply, ih (n + 1),
      show n + 1 + (j : ℤ) = n + ((j + 1 : ℕ) : ℤ) by omega, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
/-- If `1 ≤ μ (n + N) - μ n` for all `n : ℤ`, then the `N`-th iterate of `cauchyBandShiftCLM`
satisfies `‖S ^ N‖ ≤ exp (-2π w.re)`. -/
theorem opNorm_cauchyBandShiftCLM_pow_le (w : ℂ) (hw : 0 < w.re) (μ : ℤ → ℝ) (hμ : StrictMono μ)
    {N : ℕ} (hN : ∀ n : ℤ, 1 ≤ μ (n + (N : ℤ)) - μ n) :
    ‖(cauchyBandShiftCLM w hw μ hμ) ^ N‖ ≤ Real.exp (-2 * Real.pi * w.re) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun x ↦ ?_
  have h := memℓp_and_norm_le_of_weighted_shift
    (fun n : ℤ ↦ Complex.exp (-2 * Real.pi * w * ((μ (n + (N : ℤ)) - μ n : ℝ) : ℂ))) (N : ℤ)
    (Real.exp_nonneg (-2 * Real.pi * w.re))
    (fun n ↦ by rw [norm_exp_neg_two_pi_mul, Real.exp_le_exp]
                have hcoef : 0 ≤ 2 * Real.pi * w.re := by positivity
                linarith [mul_le_mul_of_nonneg_left (hN n) hcoef]) x
  have heq : (cauchyBandShiftCLM w hw μ hμ ^ N) x =
      ⟨fun n : ℤ ↦ Complex.exp (-2 * Real.pi * w * ((μ (n + (N : ℤ)) - μ n : ℝ) : ℂ)) *
        x (n + (N : ℤ)), h.1⟩ :=
    lp.ext <| funext fun n ↦ cauchyBandShiftCLM_pow_apply w hw μ hμ N x n
  rw [heq]; exact h.2
/-- Strict contraction `‖S ^ N‖ < 1` whenever `1 ≤ μ (n + N) - μ n` for all `n : ℤ`. -/
theorem opNorm_cauchyBandShiftCLM_pow_lt_one (w : ℂ) (hw : 0 < w.re) (μ : ℤ → ℝ)
    (hμ : StrictMono μ) {N : ℕ} (hN : ∀ n : ℤ, 1 ≤ μ (n + (N : ℤ)) - μ n) :
    ‖(cauchyBandShiftCLM w hw μ hμ) ^ N‖ < 1 :=
  (opNorm_cauchyBandShiftCLM_pow_le w hw μ hμ hN).trans_lt
    (Real.exp_lt_one_iff.mpr (by have : 0 < 2 * Real.pi * w.re := by positivity
                                 linarith))
private lemma summable_norm_pow_of_opNorm_le_one_and_pow_lt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : E →L[ℂ] E}
    (hS1 : ‖S‖ ≤ 1) {N : ℕ} (hN1 : 1 ≤ N) (hSN : ‖S ^ N‖ < 1) :
    Summable (fun j : ℕ ↦ ‖S ^ j‖) := by
  set r : ℝ := ‖S ^ N‖; have hr0 : 0 ≤ r := norm_nonneg _
  have hpow_le_one : ∀ k : ℕ, ‖S ^ k‖ ≤ 1 := fun k ↦ by
    induction k with
    | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul ih hS1 (norm_nonneg S) zero_le_one).trans_eq (mul_one 1))
  have hpow_N : ∀ q : ℕ, ‖(S ^ N) ^ q‖ ≤ r ^ q := fun q ↦ by
    induction q with
    | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ q ih =>
      rw [pow_succ, pow_succ]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ih le_rfl hr0 (pow_nonneg hr0 q))
  have hbound : ∀ j : ℕ, ‖S ^ j‖ ≤ r ^ (j / N) := fun j ↦ by
    rw [show S ^ j = (S ^ N) ^ (j / N) * S ^ (j % N) by rw [← pow_mul, ← pow_add, Nat.div_add_mod]]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left (hpow_le_one (j % N)) (norm_nonneg _)).trans
        (by simpa using hpow_N (j / N)))
  have hgeom : Summable (fun q : ℕ ↦ r ^ q) := summable_geometric_of_lt_one hr0 hSN
  have hblock_sum : ∀ K : ℕ,
      ∑ j ∈ Finset.range (N * K), r ^ (j / N) = (N : ℝ) * ∑ q ∈ Finset.range K, r ^ q := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]; congr 1
      have hconst : ∀ i ∈ Finset.range N, r ^ ((N * K + i) / N) = r ^ K := fun i hi ↦ by
        rw [Finset.mem_range] at hi; rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, add_zero]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
    (summable_of_sum_range_le (fun _ ↦ pow_nonneg hr0 _)
      (c := (N : ℝ) * ∑' q : ℕ, r ^ q) fun m ↦ ?_)
  have hm_le : m ≤ N * m := Nat.le_mul_of_pos_left m (by omega)
  calc ∑ j ∈ Finset.range m, r ^ (j / N)
      ≤ ∑ j ∈ Finset.range (N * m), r ^ (j / N) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm_le) fun _ _ _ ↦ pow_nonneg hr0 _
    _ = (N : ℝ) * ∑ q ∈ Finset.range m, r ^ q := hblock_sum m
    _ ≤ (N : ℝ) * ∑' q : ℕ, r ^ q :=
        mul_le_mul_of_nonneg_left (hgeom.sum_le_tsum (Finset.range m) fun _ _ ↦ pow_nonneg hr0 _)
          (Nat.cast_nonneg N)
private lemma summable_cauchyBandShiftCLM_pow (w : ℂ) (hw : 0 < w.re) (μ : ℤ → ℝ)
    (hμ : StrictMono μ) (hsep : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℤ, 1 ≤ μ (n + (N : ℤ)) - μ n) :
    Summable (fun j : ℕ ↦ (cauchyBandShiftCLM w hw μ hμ) ^ j) := by
  obtain ⟨N, hN1, hN⟩ := hsep
  exact (summable_norm_pow_of_opNorm_le_one_and_pow_lt_one
    (opNorm_cauchyBandShiftCLM_le w hw μ hμ) hN1
    (opNorm_cauchyBandShiftCLM_pow_lt_one w hw μ hμ hN)).of_norm
/-- Invertible upper-triangular Cauchy band-coupling operator `T = ∑' j : ℕ, S ^ j` on `ℓ²(ℤ)`
with explicit bounded inverse `I - S`. -/
def cauchyBandMatrixEquiv (w : ℂ) (hw : 0 < w.re) (μ : ℤ → ℝ) (hμ : StrictMono μ)
    (hsep : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℤ, 1 ≤ μ (n + (N : ℤ)) - μ n) :
    lp (fun _ : ℤ ↦ ℂ) 2 ≃L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 := by
  let S := cauchyBandShiftCLM w hw μ hμ
  have hs := summable_cauchyBandShiftCLM_pow w hw μ hμ hsep
  have hT_left : (∑' j : ℕ, S ^ j) = 1 + S * (∑' j : ℕ, S ^ j) := by
    conv_lhs => rw [hs.tsum_eq_zero_add]
    rw [pow_zero]; congr 1; simp_rw [pow_succ']; exact hs.tsum_mul_left S
  have hT_right : (∑' j : ℕ, S ^ j) = 1 + (∑' j : ℕ, S ^ j) * S := by
    conv_lhs => rw [hs.tsum_eq_zero_add]
    rw [pow_zero]; congr 1; simp_rw [pow_succ]; exact hs.tsum_mul_right S
  refine ContinuousLinearEquiv.equivOfInverse' (∑' j : ℕ, S ^ j)
    (ContinuousLinearMap.id ℂ _ - S) ?_ ?_
  · change (∑' j : ℕ, S ^ j) * (1 - S) = 1; rw [mul_sub, mul_one]; exact sub_eq_of_eq_add hT_right
  · change (1 - S) * (∑' j : ℕ, S ^ j) = 1; rw [sub_mul, one_mul]; exact sub_eq_of_eq_add hT_left
/-- Neumann-series representation of `cauchyBandMatrixEquiv` as a continuous linear map. -/
theorem cauchyBandMatrixEquiv_toContinuousLinearMap (w : ℂ) (hw : 0 < w.re) (μ : ℤ → ℝ)
    (hμ : StrictMono μ) (hsep : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℤ, 1 ≤ μ (n + (N : ℤ)) - μ n) :
    (cauchyBandMatrixEquiv w hw μ hμ hsep : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) =
      ∑' j : ℕ, (cauchyBandShiftCLM w hw μ hμ) ^ j := by unfold cauchyBandMatrixEquiv; rfl
theorem cauchyBandMatrixEquiv_def (w : ℂ) (hw : 0 < w.re) (μ : ℤ → ℝ) (hμ : StrictMono μ)
    (hsep : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℤ, 1 ≤ μ (n + (N : ℤ)) - μ n) (x : lp (fun _ : ℤ ↦ ℂ) 2) :
    cauchyBandMatrixEquiv w hw μ hμ hsep x =
      (∑' j : ℕ, (cauchyBandShiftCLM w hw μ hμ) ^ j) x := by unfold cauchyBandMatrixEquiv; rfl
/-- Explicit inverse `I - S` of `cauchyBandMatrixEquiv` as a continuous linear map. -/
theorem cauchyBandMatrixEquiv_symm_toContinuousLinearMap (w : ℂ) (hw : 0 < w.re) (μ : ℤ → ℝ)
    (hμ : StrictMono μ) (hsep : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℤ, 1 ≤ μ (n + (N : ℤ)) - μ n) :
    ((cauchyBandMatrixEquiv w hw μ hμ hsep).symm :
      lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) =
      ContinuousLinearMap.id ℂ _ - cauchyBandShiftCLM w hw μ hμ := by
  unfold cauchyBandMatrixEquiv; rfl
@[simp, grind =] theorem cauchyBandMatrixEquiv_symm_apply (w : ℂ) (hw : 0 < w.re) (μ : ℤ → ℝ)
    (hμ : StrictMono μ) (hsep : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℤ, 1 ≤ μ (n + (N : ℤ)) - μ n)
    (x : lp (fun _ : ℤ ↦ ℂ) 2) :
    (cauchyBandMatrixEquiv w hw μ hμ hsep).symm x = x - cauchyBandShiftCLM w hw μ hμ x := by
  unfold cauchyBandMatrixEquiv; rfl
private def lpEvalCLM (n : ℤ) : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by rw [one_mul]; exact lp.norm_apply_le_norm two_ne_zero x n)
@[simp] private lemma lpEvalCLM_apply (n : ℤ) (x : lp (fun _ : ℤ ↦ ℂ) 2) :
    lpEvalCLM n x = x n := rfl
/-- For every `x ∈ ℓ²(ℤ)` and `n : ℤ`, the coordinate series
`j ↦ exp (-2π w (μ (n + j) - μ n)) * x (n + j)` is summable in `ℂ`. -/
theorem summable_cauchyBandMatrix_series (w : ℂ) (hw : 0 < w.re) (μ : ℤ → ℝ) (hμ : StrictMono μ)
    (hsep : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℤ, 1 ≤ μ (n + (N : ℤ)) - μ n)
    (x : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    Summable (fun j : ℕ ↦
      Complex.exp (-2 * Real.pi * w * ((μ (n + (j : ℤ)) - μ n : ℝ) : ℂ)) * x (n + (j : ℤ))) := by
  let L := (lpEvalCLM n).comp (ContinuousLinearMap.apply ℂ (lp (fun _ : ℤ ↦ ℂ) 2) x)
  simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    lpEvalCLM_apply, cauchyBandShiftCLM_pow_apply] using
    L.summable (summable_cauchyBandShiftCLM_pow w hw μ hμ hsep)
/-- Pointwise coordinate formula for `cauchyBandMatrixEquiv`:
`(T x) n = ∑' j : ℕ, exp (-2π w (μ (n + j) - μ n)) * x (n + j)`. -/
theorem cauchyBandMatrixEquiv_apply (w : ℂ) (hw : 0 < w.re) (μ : ℤ → ℝ) (hμ : StrictMono μ)
    (hsep : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℤ, 1 ≤ μ (n + (N : ℤ)) - μ n)
    (x : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    (cauchyBandMatrixEquiv w hw μ hμ hsep x) n =
      ∑' j : ℕ, Complex.exp (-2 * Real.pi * w * ((μ (n + (j : ℤ)) - μ n : ℝ) : ℂ)) *
        x (n + (j : ℤ)) := by
  let L := (lpEvalCLM n).comp (ContinuousLinearMap.apply ℂ (lp (fun _ : ℤ ↦ ℂ) 2) x)
  rw [cauchyBandMatrixEquiv_def]
  simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    lpEvalCLM_apply, cauchyBandShiftCLM_pow_apply] using
    L.map_tsum (summable_cauchyBandShiftCLM_pow w hw μ hμ hsep)
/-- Uniform lower norm bound `(1 / 4) * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2` for `cauchyBandMatrixEquiv`,
independent of `w`, `μ`, and `N`. -/
theorem quarter_mul_norm_sq_le_cauchyBandMatrixEquiv (w : ℂ) (hw : 0 < w.re) (μ : ℤ → ℝ)
    (hμ : StrictMono μ) (hsep : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℤ, 1 ≤ μ (n + (N : ℤ)) - μ n)
    (x : lp (fun _ : ℤ ↦ ℂ) 2) :
    (1 / 4 : ℝ) * ‖x‖ ^ 2 ≤ ‖cauchyBandMatrixEquiv w hw μ hμ hsep x‖ ^ 2 := by
  set T := cauchyBandMatrixEquiv w hw μ hμ hsep; set S := cauchyBandShiftCLM w hw μ hμ
  have hx : x = T x - S (T x) := by
    have h := (T.symm_apply_apply x).symm; rwa [cauchyBandMatrixEquiv_symm_apply] at h
  have hnorm : ‖x‖ ≤ 2 * ‖T x‖ := calc
    ‖x‖ = ‖T x - S (T x)‖ := congrArg norm hx
    _ ≤ ‖T x‖ + ‖S (T x)‖ := norm_sub_le _ _
    _ ≤ ‖T x‖ + ‖S‖ * ‖T x‖ := add_le_add_right (S.le_opNorm (T x)) _
    _ ≤ ‖T x‖ + 1 * ‖T x‖ := add_le_add_right (mul_le_mul_of_nonneg_right
        (opNorm_cauchyBandShiftCLM_le w hw μ hμ) (norm_nonneg _)) _
    _ = 2 * ‖T x‖ := by ring
  linarith [pow_le_pow_left₀ (norm_nonneg x) hnorm 2]
/-- Uniform upper norm bound `‖T x‖ ^ 2 ≤ ‖(T : ℓ²(ℤ) →L[ℂ] ℓ²(ℤ))‖ ^ 2 * ‖x‖ ^ 2` for
`cauchyBandMatrixEquiv`. -/
theorem norm_cauchyBandMatrixEquiv_sq_le (w : ℂ) (hw : 0 < w.re) (μ : ℤ → ℝ) (hμ : StrictMono μ)
    (hsep : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℤ, 1 ≤ μ (n + (N : ℤ)) - μ n) (x : lp (fun _ : ℤ ↦ ℂ) 2) :
    ‖cauchyBandMatrixEquiv w hw μ hμ hsep x‖ ^ 2 ≤
      ‖(cauchyBandMatrixEquiv w hw μ hμ hsep :
        lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)‖ ^ 2 * ‖x‖ ^ 2 := by
  set T := (cauchyBandMatrixEquiv w hw μ hμ hsep : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)
  exact (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x) 2).trans_eq (mul_pow _ _ 2)
/-- The operator norm of `cauchyBandMatrixEquiv` is strictly positive. -/
theorem opNorm_cauchyBandMatrixEquiv_pos (w : ℂ) (hw : 0 < w.re) (μ : ℤ → ℝ) (hμ : StrictMono μ)
    (hsep : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℤ, 1 ≤ μ (n + (N : ℤ)) - μ n) :
    0 < ‖(cauchyBandMatrixEquiv w hw μ hμ hsep :
      lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)‖ := by
  let e : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ)
  have he : ‖e‖ = 1 := by
    rw [show e = lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ) from rfl,
      lp.norm_single (E := fun _ : ℤ ↦ ℂ) (by norm_num : (0 : ℝ≥0∞) < 2)]; exact norm_one
  have hlo := quarter_mul_norm_sq_le_cauchyBandMatrixEquiv w hw μ hμ hsep e
  have hhi := norm_cauchyBandMatrixEquiv_sq_le w hw μ hμ hsep e
  rw [he, one_pow, mul_one] at hlo hhi
  have hpos_sq : 0 < ‖(cauchyBandMatrixEquiv w hw μ hμ hsep :
      lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)‖ ^ 2 := by linarith
  exact lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by rw [← h0] at hpos_sq; norm_num at hpos_sq
/-- Action of `cauchyBandMatrixEquiv` on a basis sequence `lp.single 2 n₀ c`. -/
theorem cauchyBandMatrixEquiv_single_apply (w : ℂ) (hw : 0 < w.re) (μ : ℤ → ℝ) (hμ : StrictMono μ)
    (hsep : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℤ, 1 ≤ μ (n + (N : ℤ)) - μ n) (n₀ : ℤ) (c : ℂ) (m : ℤ) :
    (cauchyBandMatrixEquiv w hw μ hμ hsep (lp.single (E := fun _ : ℤ ↦ ℂ) 2 n₀ c)) m =
      if m ≤ n₀ then Complex.exp (-2 * Real.pi * w * ((μ n₀ - μ m : ℝ) : ℂ)) * c else 0 := by
  rw [cauchyBandMatrixEquiv_apply]; split_ifs with hm
  · let j₀ : ℕ := (n₀ - m).toNat; have hj₀_eq : m + (j₀ : ℤ) = n₀ := by omega
    rw [tsum_eq_single j₀]
    · rw [hj₀_eq, lp.single_apply_self (E := fun _ : ℤ ↦ ℂ)]
    · intro j hj; rw [lp.single_apply_ne (E := fun _ : ℤ ↦ ℂ) 2 n₀ c (by omega), mul_zero]
  · have hzero : ∀ j : ℕ, Complex.exp (-2 * Real.pi * w * ((μ (m + (j : ℤ)) - μ m : ℝ) : ℂ)) *
        (lp.single (E := fun _ : ℤ ↦ ℂ) 2 n₀ c) (m + (j : ℤ)) = 0 := fun j ↦ by
      rw [lp.single_apply_ne (E := fun _ : ℤ ↦ ℂ) 2 n₀ c (by omega), mul_zero]
    simp_rw [hzero]; exact tsum_zero
/-- Evaluating `cauchyBandMatrixEquiv` on `lp.single 2 n₀ 1` gives `HasSum` of the one-sided
weights `exp (-4π w.re (μ n₀ - μ m))` (`m ≤ n₀`) to `‖T (e_{n₀})‖ ^ 2`. -/
theorem hasSum_exp_neg_four_pi_re_sub (w : ℂ) (hw : 0 < w.re) (μ : ℤ → ℝ) (hμ : StrictMono μ)
    (hsep : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℤ, 1 ≤ μ (n + (N : ℤ)) - μ n) (n₀ : ℤ) :
    HasSum (fun m : ℤ ↦ if m ≤ n₀ then Real.exp (-4 * Real.pi * w.re * (μ n₀ - μ m)) else 0)
      (‖cauchyBandMatrixEquiv w hw μ hμ hsep
        (lp.single (E := fun _ : ℤ ↦ ℂ) 2 n₀ (1 : ℂ))‖ ^ 2) :=
  (hasSum_norm_sq_lp_int (cauchyBandMatrixEquiv w hw μ hμ hsep
    (lp.single (E := fun _ : ℤ ↦ ℂ) 2 n₀ (1 : ℂ)))).congr_fun fun m ↦ by
    rw [cauchyBandMatrixEquiv_single_apply]; split_ifs with hm
    · rw [mul_one, norm_exp_neg_two_pi_mul, sq, ← Real.exp_add]; congr 1; ring
    · simp
/-- Summability of `m ↦ exp (-4π w.re (μ n₀ - μ m))` (`m ≤ n₀`) for every `n₀ : ℤ`. -/
theorem summable_exp_neg_four_pi_re_sub (w : ℂ) (hw : 0 < w.re) (μ : ℤ → ℝ) (hμ : StrictMono μ)
    (hsep : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℤ, 1 ≤ μ (n + (N : ℤ)) - μ n) (n₀ : ℤ) :
    Summable (fun m : ℤ ↦ if m ≤ n₀ then Real.exp (-4 * Real.pi * w.re * (μ n₀ - μ m)) else 0) :=
  (hasSum_exp_neg_four_pi_re_sub w hw μ hμ hsep n₀).summable
/-- Uniform bounds `[1, ‖T‖ ^ 2]` on `∑' m : ℤ, exp (-4π w.re (μ n₀ - μ m))` (`m ≤ n₀`). -/
theorem tsum_exp_neg_four_pi_re_sub_mem_Icc (w : ℂ) (hw : 0 < w.re) (μ : ℤ → ℝ)
    (hμ : StrictMono μ) (hsep : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℤ, 1 ≤ μ (n + (N : ℤ)) - μ n) (n₀ : ℤ) :
    (∑' m : ℤ, if m ≤ n₀ then Real.exp (-4 * Real.pi * w.re * (μ n₀ - μ m)) else 0) ∈
      Set.Icc (1 : ℝ) (‖(cauchyBandMatrixEquiv w hw μ hμ hsep :
        lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)‖ ^ 2) := by
  have hhs := hasSum_exp_neg_four_pi_re_sub w hw μ hμ hsep n₀
  refine ⟨by simpa using hhs.summable.le_tsum n₀ fun m _ ↦ by split_ifs <;> positivity, ?_⟩
  have he : ‖(lp.single (E := fun _ : ℤ ↦ ℂ) 2 n₀ (1 : ℂ) : lp (fun _ : ℤ ↦ ℂ) 2)‖ = 1 := by
    simp [lp.norm_single (E := fun _ : ℤ ↦ ℂ) (by norm_num : (0 : ℝ≥0∞) < 2)]
  rw [hhs.tsum_eq]; simpa [he] using norm_cauchyBandMatrixEquiv_sq_le w hw μ hμ hsep
    (lp.single (E := fun _ : ℤ ↦ ℂ) 2 n₀ (1 : ℂ))
end Papers.arxiv_2104_01121
