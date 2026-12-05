module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Martin Lind,
"A sharp estimate of the discrepancy of a certain numerical sequence",
arXiv:2107.13086v1, https://arxiv.org/abs/2107.13086.
Original paper copyright (c) 2021 Martin Lind, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.NumberTheory.Discrepancy.Sequence

/-!
# Finite-Block Star Discrepancy, Uniform Interior Blocks, and Rational Block Sequences

This module formalizes the discrepancy preliminaries, finite-sequence concatenation bounds,
uniform interior and prime-inverse blocks, and the motivating rational block sequence $\omega$
from Sections 1 and 2 of Martin Lind, *"A sharp estimate of the discrepancy of a certain numerical
sequence"* (`arXiv:2107.13086v1`).

## Main declarations

* `Papers.arxiv_2107_13086.seqCount`,
  `Papers.arxiv_2107_13086.seqCountIcc`,
  `Papers.arxiv_2107_13086.IsEquidistributedUnitInterval`,
  `Papers.arxiv_2107_13086.starDiscrepancyIcc`:
  $1$-indexed sequence counts $A_N(\xi, J)$ and $A_N(\xi, r) = A_N(\xi, [0, r])$, interval
  equidistribution in $[0, 1]$, closed-interval star discrepancy $D_N^*(\xi)$, agreement with
  `NumberTheory.Discrepancy.seqStarDiscrepancy`, and the equidistribution criterion
  $D_N^*(\xi) \to 0$.
* `Papers.arxiv_2107_13086.finSeqCount`,
  `Papers.arxiv_2107_13086.finSeqCountIcc`,
  `Papers.arxiv_2107_13086.finStarDiscrepancy`,
  `Papers.arxiv_2107_13086.mul_finStarDiscrepancy_append_le`,
  `Papers.arxiv_2107_13086.mul_finStarDiscrepancy_flatten_le`,
  `Papers.arxiv_2107_13086.mul_finStarDiscrepancy_biConcat_le`:
  finite-sequence counts and star discrepancy, full-length permutation invariance versus prefix
  order sensitivity, and the triangle inequality for concatenated blocks.
* `Papers.arxiv_2107_13086.uniformInteriorBlock`,
  `Papers.arxiv_2107_13086.finStarDiscrepancy_uniformInteriorBlock`,
  `Papers.arxiv_2107_13086.modInvNatRep`,
  `Papers.arxiv_2107_13086.primeInvBlock`,
  `Papers.arxiv_2107_13086.primeInvBlock_perm_uniformInteriorBlock`:
  the uniform interior block $\{j/N\}_{j=1}^{N-1}$, its exact star discrepancy $1/N$, modular
  inverses in $\{1, \dots, p - 1\}$, and permutation equivalence of $E_p$ with
  $\{j/p\}_{j=1}^{p-1}$.
* `Papers.arxiv_2107_13086.rationalBlockSeq`,
  `Papers.arxiv_2107_13086.map_range_rationalBlockSeq_eq_append`,
  `Papers.arxiv_2107_13086.starDiscrepancyIcc_rationalBlockSeq_isBigO`,
  `Papers.arxiv_2107_13086.isEquidistributedUnitInterval_rationalBlockSeq`,
  `Papers.arxiv_2107_13086.exists_frequently_gt_starDiscrepancyIcc_rationalBlockSeq`:
  the motivating rational block sequence $\omega = \{1/2, 1/3, 2/3, 1/4, 2/4, 3/4, \dots\}$ and
  both its $O(N^{-1/2})$ upper bound and infinitely-often $\Omega(N^{-1/2})$ lower bound.

## Source correspondence

* Section 1, lines 77-96 (`\label{discrepancyDefn}`, `\label{equidistrChar}`):
  `seqCount`, `seqCountIcc`, `IsEquidistributedUnitInterval`,
  `isEquidistributedUnitInterval_iff_Icc`, `starDiscrepancyIcc`,
  `starDiscrepancyIcc_eq_seqStarDiscrepancy`,
  `isEquidistributedUnitInterval_iff_tendsto_starDiscrepancyIcc`.
* Section 1, lines 102-107 (sequence $\omega$, claims (a) and (b)):
  `rationalBlockSeq`, `rationalBlockSeq_one`, `rationalBlockSeq_two`, `rationalBlockSeq_three`,
  `rationalBlockSeq_four`, `rationalBlockSeq_five`, `rationalBlockSeq_six`,
  `rationalBlockSeq_mem_Icc`, `map_range_rationalBlockSeq_eq_append`,
  `exists_starDiscrepancyIcc_rationalBlockSeq_le`, `starDiscrepancyIcc_rationalBlockSeq_isBigO`,
  `isEquidistributedUnitInterval_rationalBlockSeq`,
  `exists_frequently_gt_starDiscrepancyIcc_rationalBlockSeq`.
* Section 2, lines 151-163 (`\label{setDisc}`, `\label{triangleIneq}`):
  `finSeqCount`, `finSeqCountIcc`, `finStarDiscrepancy`, `finStarDiscrepancy_perm_length`,
  `exists_perm_finStarDiscrepancy_ne_of_lt`, `mul_finStarDiscrepancy_append_le`,
  `mul_finStarDiscrepancy_flatten_le`, `mul_finStarDiscrepancy_biConcat_le`.
* Section 2, lines 165-179 (`\label{minimalDisc}` and $E_p$):
  `uniformInteriorBlock`, `finStarDiscrepancy_uniformInteriorBlock`,
  `finStarDiscrepancy_uniformInteriorBlock_le`, `mul_finStarDiscrepancy_uniformInteriorBlock_eq`,
  `mul_finStarDiscrepancy_uniformInteriorBlock_le_one`, `modInvNatRep`, `primeInvBlock`,
  `primeInvBlock_perm_uniformInteriorBlock`, `mul_finStarDiscrepancy_primeInvBlock_eq`,
  `mul_finStarDiscrepancy_primeInvBlock_le_one`.

## Formalization notes

* In Section 2, equation (6) (`\label{minimalDisc}`, line 168 of `arXiv:2107.13086v1`), the star
  discrepancy of the $(N - 1)$-term block $\xi = \{j/N\}_{j=1}^{N-1}$ ($N \ge 2$) is written as
  $D_{N-1}^*(\xi) = 1/(N - 1)$ (and used on line 319 as $(p_j - 1) D_{p_j - 1}^*(E_{p_j}) = 1$).
  For every integer $N \ge 2$, the exact value is $D_{N-1}^*(\xi) = 1/N$
  (`finStarDiscrepancy_uniformInteriorBlock`), so $(N - 1) D_{N-1}^*(\xi) = (N - 1)/N < 1$
  (`mul_finStarDiscrepancy_uniformInteriorBlock_eq`). Consequently the upper bounds
  $D_{N-1}^*(\xi) \le 1/(N - 1)$ (`finStarDiscrepancy_uniformInteriorBlock_le`) and
  $(N - 1) D_{N-1}^*(\xi) \le 1$ (`mul_finStarDiscrepancy_uniformInteriorBlock_le_one`) hold and
  suffice for every downstream estimate in Section 4.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators

namespace Papers.arxiv_2107_13086

/-! ### 1. 1-Indexed Sequence Counts, Equidistribution, and Star Discrepancy -/

/-- Number of indices $n \in \{1, \dots, N\}$ for which $\xi_n \in J$. -/
noncomputable def seqCount (ξ : ℕ → ℝ) (N : ℕ) (J : Set ℝ) : ℕ := by
  classical exact ((Finset.Icc 1 N).filter fun n ↦ ξ n ∈ J).card

theorem seqCount_def (ξ : ℕ → ℝ) (N : ℕ) (J : Set ℝ) :
    seqCount ξ N J = (@Finset.filter ℕ (fun n ↦ ξ n ∈ J)
      (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N)).card := rfl

@[simp, grind =] theorem seqCount_eq_card_filter (ξ : ℕ → ℝ) (N : ℕ) (J : Set ℝ)
    [DecidablePred fun n : ℕ ↦ ξ n ∈ J] :
    seqCount ξ N J = ((Finset.Icc 1 N).filter fun n ↦ ξ n ∈ J).card := by
  rw [seqCount_def]; exact Subsingleton.elim (fun _ ↦ Classical.propDecidable _) _ ▸ rfl

@[simp] theorem seqCount_zero (ξ : ℕ → ℝ) (J : Set ℝ) : seqCount ξ 0 J = 0 := by
  classical simp [seqCount_eq_card_filter]

/-- The count $A_N(\xi, J)$ never exceeds $N$. -/
theorem seqCount_le (ξ : ℕ → ℝ) (N : ℕ) (J : Set ℝ) : seqCount ξ N J ≤ N := by
  classical
  simpa [seqCount_eq_card_filter, Nat.card_Icc] using
    Finset.card_filter_le (Finset.Icc 1 N) (fun n ↦ ξ n ∈ J)

private lemma seqCount_mono_set (ξ : ℕ → ℝ) (N : ℕ) {A B : Set ℝ} (hAB : A ⊆ B) :
    seqCount ξ N A ≤ seqCount ξ N B := by
  classical
  rw [seqCount_eq_card_filter, seqCount_eq_card_filter]
  exact Finset.card_le_card fun n hn ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, hAB (Finset.mem_filter.mp hn).2⟩

/-- Closed-interval prefix count $A_N(\xi, r) = A_N(\xi, [0, r])$. -/
noncomputable def seqCountIcc (ξ : ℕ → ℝ) (N : ℕ) (r : ℝ) : ℕ :=
  seqCount ξ N (Set.Icc 0 r)

theorem seqCountIcc_def (ξ : ℕ → ℝ) (N : ℕ) (r : ℝ) :
    seqCountIcc ξ N r = seqCount ξ N (Set.Icc 0 r) := rfl

@[simp] theorem seqCountIcc_zero (ξ : ℕ → ℝ) (r : ℝ) : seqCountIcc ξ 0 r = 0 := by
  simp [seqCountIcc_def]

/-- Monotonicity of $r \mapsto A_N(\xi, [0, r])$. -/
theorem seqCountIcc_mono (ξ : ℕ → ℝ) (N : ℕ) : Monotone (seqCountIcc ξ N) :=
  fun _ _ hr ↦ seqCount_mono_set ξ N (Set.Icc_subset_Icc_right hr)

/-- Interval equidistribution of a $1$-indexed sequence $\xi : \mathbb{N} \to \mathbb{R}$ in
$[0, 1]$: for every interval (order-connected subset) $J \subseteq [0, 1]$, the empirical frequency
$A_N(\xi, J) / N$ converges to the Lebesgue length of $J$. -/
def IsEquidistributedUnitInterval (ξ : ℕ → ℝ) : Prop :=
  ∀ J : Set ℝ, J ⊆ Set.Icc 0 1 → J.OrdConnected →
    Filter.Tendsto (fun N : ℕ ↦ (seqCount ξ N J : ℝ) / (N : ℝ))
      Filter.atTop (nhds (MeasureTheory.volume.real J))

theorem isEquidistributedUnitInterval_def (ξ : ℕ → ℝ) :
    IsEquidistributedUnitInterval ξ =
      (∀ J : Set ℝ, J ⊆ Set.Icc 0 1 → J.OrdConnected →
        Filter.Tendsto (fun N : ℕ ↦ (seqCount ξ N J : ℝ) / (N : ℝ))
          Filter.atTop (nhds (MeasureTheory.volume.real J))) := rfl

@[simp, grind =] theorem isEquidistributedUnitInterval_iff (ξ : ℕ → ℝ) :
    IsEquidistributedUnitInterval ξ ↔
      ∀ J : Set ℝ, J ⊆ Set.Icc 0 1 → J.OrdConnected →
        Filter.Tendsto (fun N : ℕ ↦ (seqCount ξ N J : ℝ) / (N : ℝ))
          Filter.atTop (nhds (MeasureTheory.volume.real J)) := Iff.rfl

private lemma ordConnected_Ioo_subset_and_subset_Icc {J : Set ℝ} (hJ01 : J ⊆ Set.Icc 0 1)
    (hJord : J.OrdConnected) (hne : J.Nonempty) :
    0 ≤ sInf J ∧ sInf J ≤ sSup J ∧ sSup J ≤ 1 ∧
      Set.Ioo (sInf J) (sSup J) ⊆ J ∧ J ⊆ Set.Icc (sInf J) (sSup J) := by
  have hbdd0 : BddBelow J := ⟨0, fun x hx ↦ (hJ01 hx).1⟩
  have hbdd1 : BddAbove J := ⟨1, fun x hx ↦ (hJ01 hx).2⟩
  have ⟨x₀, hx₀⟩ := hne
  refine ⟨le_csInf hne fun x hx ↦ (hJ01 hx).1, (csInf_le hbdd0 hx₀).trans (le_csSup hbdd1 hx₀),
    csSup_le hne fun x hx ↦ (hJ01 hx).2, fun z hz ↦ ?_,
    fun z hz ↦ ⟨csInf_le hbdd0 hz, le_csSup hbdd1 hz⟩⟩
  obtain ⟨x, hxJ, hxz⟩ := (csInf_lt_iff hbdd0 hne).mp hz.1
  obtain ⟨y, hyJ, hzy⟩ := (lt_csSup_iff hbdd1 hne).mp hz.2
  exact hJord.out hxJ hyJ ⟨hxz.le, hzy.le⟩

private lemma volume_real_ordConnected_eq {J : Set ℝ} (hJ01 : J ⊆ Set.Icc 0 1)
    (hJord : J.OrdConnected) (hne : J.Nonempty) :
    volume.real J = sSup J - sInf J := by
  obtain ⟨_, hab, _, hIoo, hIcc⟩ := ordConnected_Ioo_subset_and_subset_Icc hJ01 hJord hne
  have hvol : volume J = ENNReal.ofReal (sSup J - sInf J) :=
    le_antisymm ((measure_mono hIcc).trans_eq Real.volume_Icc)
      (Real.volume_Ioo.symm.trans_le (measure_mono hIoo))
  rw [measureReal_def, hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma tendsto_of_sandwich_approx {f : ℕ → ℝ} {L : ℝ}
    (h : ∀ ε > 0, ∃ (lo hi : ℕ → ℝ) (a b : ℝ), L - ε / 2 < a ∧ b < L + ε / 2 ∧
      (∀ᶠ N in Filter.atTop, lo N ≤ f N ∧ f N ≤ hi N) ∧
      Filter.Tendsto lo Filter.atTop (nhds a) ∧ Filter.Tendsto hi Filter.atTop (nhds b)) :
    Filter.Tendsto f Filter.atTop (nhds L) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨lo, hi, a, b, ha, hb, hsand, hlo, hhi⟩ := h ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hsand.and
    ((Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hlo (ε / 2) (by positivity))).and
      (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hhi (ε / 2) (by positivity)))))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hN₀ N hN; rw [Real.dist_eq] at h3 h4 ⊢
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h3).1], by linarith [(abs_lt.mp h4).2]⟩

/-- Characterization of interval equidistribution in $[0, 1]$ by closed subintervals $[a, b]$ with
$0 \le a \le b \le 1$. -/
theorem isEquidistributedUnitInterval_iff_Icc (ξ : ℕ → ℝ) :
    IsEquidistributedUnitInterval ξ ↔
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        Filter.Tendsto (fun N : ℕ ↦ (seqCount ξ N (Set.Icc a b) : ℝ) / (N : ℝ))
          Filter.atTop (nhds (b - a)) := by
  constructor
  · intro h a b ha hab hb
    have hvol : volume.real (Set.Icc a b) = b - a := by
      rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    exact hvol ▸ h (Set.Icc a b) (Set.Icc_subset_Icc ha hb) Set.ordConnected_Icc
  · intro hIcc J hJ01 hJord
    rcases J.eq_empty_or_nonempty with rfl | hne
    · rw [measureReal_def, measure_empty, ENNReal.toReal_zero]
      have h0 : (fun N : ℕ ↦ (seqCount ξ N ∅ : ℝ) / (N : ℝ)) = fun _ ↦ 0 := by
        ext N; classical simp [seqCount_eq_card_filter, Set.mem_empty_iff_false]
      rw [h0]; exact tendsto_const_nhds
    · obtain ⟨ha0, hab, hb1, hsub1, hsub2⟩ := ordConnected_Ioo_subset_and_subset_Icc hJ01 hJord hne
      rw [volume_real_ordConnected_eq hJ01 hJord hne]
      set a := sInf J; set b := sSup J
      by_cases hlt : a < b
      · refine tendsto_of_sandwich_approx fun ε hε ↦ ?_
        let δ : ℝ := min ((b - a) / 3) (ε / 6)
        have hδ : 0 < δ := lt_min (by linarith) (by positivity)
        have hab' : a + δ ≤ b - δ := by
          have : δ ≤ (b - a) / 3 := min_le_left _ _; linarith
        have hsub_in : Set.Icc (a + δ) (b - δ) ⊆ J :=
          fun z hz ↦ hsub1 ⟨by linarith [hz.1], by linarith [hz.2]⟩
        refine ⟨fun N ↦ (seqCount ξ N (Set.Icc (a + δ) (b - δ)) : ℝ) / (N : ℝ),
          fun N ↦ (seqCount ξ N (Set.Icc a b) : ℝ) / (N : ℝ),
          (b - δ) - (a + δ), b - a,
          by have : δ ≤ ε / 6 := min_le_right _ _; linarith, by linarith,
          Filter.Eventually.of_forall fun N ↦
            ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr (seqCount_mono_set ξ N hsub_in))
              (Nat.cast_nonneg N),
             div_le_div_of_nonneg_right (Nat.cast_le.mpr (seqCount_mono_set ξ N hsub2))
              (Nat.cast_nonneg N)⟩,
          hIcc (a + δ) (b - δ) (by linarith) hab' (by linarith), hIcc a b ha0 hab hb1⟩
      · have heq : a = b := le_antisymm hab (not_lt.mp hlt)
        have ⟨x₀, hx₀⟩ := hne
        have hJeq : J = Set.Icc a a := le_antisymm (heq ▸ hsub2) fun z hz ↦ by
          obtain rfl : z = a := le_antisymm hz.2 hz.1
          have hxab := hsub2 hx₀
          obtain rfl : x₀ = a := le_antisymm (heq ▸ hxab.2) hxab.1
          exact hx₀
        rw [heq, hJeq]; simpa [heq] using hIcc a a ha0 le_rfl (heq ▸ hb1)

private lemma abs_div_sub_le_one_of_le {c k : ℕ} (hck : c ≤ k) {r : ℝ}
    (hr : r ∈ Set.Ioc 0 1) : |(c : ℝ) / (k : ℝ) - r| ≤ 1 := by
  have h0 : (0 : ℝ) ≤ (c : ℝ) / (k : ℝ) := by positivity
  have h1 : (c : ℝ) / (k : ℝ) ≤ 1 := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · exact (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hck)
  exact abs_le.mpr ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩

/-- Closed-interval star discrepancy
$D_N^*(\xi) = \sup_{0 < r \le 1} |A_N(\xi, [0, r]) / N - r|$ (with $D_0^*(\xi) = 0$). -/
noncomputable def starDiscrepancyIcc (ξ : ℕ → ℝ) (N : ℕ) : ℝ :=
  if N = 0 then 0
  else sSup ((fun r : ℝ ↦ |(seqCountIcc ξ N r : ℝ) / (N : ℝ) - r|) '' Set.Ioc 0 1)

theorem starDiscrepancyIcc_def (ξ : ℕ → ℝ) (N : ℕ) :
    starDiscrepancyIcc ξ N =
      if N = 0 then 0
      else sSup ((fun r : ℝ ↦ |(seqCountIcc ξ N r : ℝ) / (N : ℝ) - r|) '' Set.Ioc 0 1) := rfl

@[simp, grind =] theorem starDiscrepancyIcc_zero (ξ : ℕ → ℝ) :
    starDiscrepancyIcc ξ 0 = 0 := by simp [starDiscrepancyIcc_def]

/-- Formula for `starDiscrepancyIcc ξ N` when $N \ge 1$. -/
theorem starDiscrepancyIcc_of_pos {ξ : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) :
    starDiscrepancyIcc ξ N =
      sSup ((fun r : ℝ ↦ |(seqCountIcc ξ N r : ℝ) / (N : ℝ) - r|) '' Set.Ioc 0 1) := by
  have hN0 : N ≠ 0 := by omega
  simp [starDiscrepancyIcc_def, hN0]

/-- Boundedness above of the supremum set defining `starDiscrepancyIcc`. -/
theorem bddAbove_abs_seqCountIcc_div_sub (ξ : ℕ → ℝ) (N : ℕ) :
    BddAbove ((fun r : ℝ ↦ |(seqCountIcc ξ N r : ℝ) / (N : ℝ) - r|) '' Set.Ioc 0 1) :=
  ⟨1, by rintro _ ⟨r, hr, rfl⟩; exact abs_div_sub_le_one_of_le (seqCount_le ξ N _) hr⟩

/-- Pointwise bound $|A_N(\xi, r) / N - r| \le D_N^*(\xi)$ for $N \ge 1$ and $r \in (0, 1]$. -/
theorem abs_seqCountIcc_div_sub_le_starDiscrepancyIcc {ξ : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    |(seqCountIcc ξ N r : ℝ) / (N : ℝ) - r| ≤ starDiscrepancyIcc ξ N := by
  rw [starDiscrepancyIcc_of_pos hN]
  exact le_csSup (bddAbove_abs_seqCountIcc_div_sub ξ N) ⟨r, hr, rfl⟩

/-- Nonnegativity of `starDiscrepancyIcc`. -/
theorem starDiscrepancyIcc_nonneg (ξ : ℕ → ℝ) (N : ℕ) : 0 ≤ starDiscrepancyIcc ξ N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · exact (abs_nonneg _).trans
      (abs_seqCountIcc_div_sub_le_starDiscrepancyIcc (by omega) ⟨zero_lt_one, le_rfl⟩)

/-- Upper bound `starDiscrepancyIcc ξ N ≤ 1`. -/
theorem starDiscrepancyIcc_le_one (ξ : ℕ → ℝ) (N : ℕ) : starDiscrepancyIcc ξ N ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · rw [starDiscrepancyIcc_of_pos (by omega)]
    refine csSup_le ⟨_, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩; exact abs_div_sub_le_one_of_le (seqCount_le ξ N _) hr

private lemma seqCount_Ico_eq_pointCount_finOne (ξ : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    seqCount ξ N (Set.Ico 0 t) =
      NumberTheory.Discrepancy.pointCount
        (NumberTheory.Discrepancy.seqPrefix (fun n (_ : Fin 1) ↦ ξ n) N)
        (NumberTheory.Discrepancy.axisBox 0 (fun _ ↦ t)) := by
  classical
  rw [seqCount_eq_card_filter, NumberTheory.Discrepancy.pointCount_seqPrefix_eq_card_Icc]
  refine congrArg Finset.card (Finset.filter_congr fun n _ ↦ ?_)
  simp [NumberTheory.Discrepancy.mem_axisBox, Set.mem_Ico]

/-- Agreement of the closed-interval star discrepancy `starDiscrepancyIcc` with the
$1$-dimensional half-open sequence star discrepancy
`NumberTheory.Discrepancy.seqStarDiscrepancy`. -/
theorem starDiscrepancyIcc_eq_seqStarDiscrepancy (ξ : ℕ → ℝ) (N : ℕ) :
    starDiscrepancyIcc ξ N =
      NumberTheory.Discrepancy.seqStarDiscrepancy (fun n (_ : Fin 1) ↦ ξ n) N := by
  classical
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  let ω : ℕ → Fin 1 → ℝ := fun n _ ↦ ξ n
  have hloc (t : ℝ) (ht0 : 0 ≤ t) :
      |NumberTheory.Discrepancy.localDiscrepancy (NumberTheory.Discrepancy.seqPrefix ω N)
          (NumberTheory.Discrepancy.axisBox 0 (fun _ ↦ t))| / (N : ℝ) =
        |(seqCount ξ N (Set.Ico 0 t) : ℝ) / (N : ℝ) - t| := by
    have hdiv : (seqCount ξ N (Set.Ico 0 t) : ℝ) / (N : ℝ) - t =
        ((seqCount ξ N (Set.Ico 0 t) : ℝ) - (N : ℝ) * t) / (N : ℝ) := by field_simp [hNpos.ne']
    rw [hdiv, abs_div, abs_of_pos hNpos, NumberTheory.Discrepancy.localDiscrepancy_def,
      ← seqCount_Ico_eq_pointCount_finOne,
      NumberTheory.Discrepancy.volume_real_axisBox_zero (fun _ ↦ ht0)]
    simp
  have hopen_le (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      |(seqCount ξ N (Set.Ico 0 t) : ℝ) / (N : ℝ) - t| ≤
        NumberTheory.Discrepancy.seqStarDiscrepancy ω N := by
    rw [← hloc t ht.1, NumberTheory.Discrepancy.seqStarDiscrepancy_def]
    exact div_le_div_of_nonneg_right
      (NumberTheory.Discrepancy.abs_localDiscrepancy_le_linfStarDiscrepancy _
        ⟨fun _ ↦ ht.1, fun _ ↦ ht.2⟩) hNpos.le
  apply le_antisymm
  · rw [starDiscrepancyIcc_of_pos hN1]
    refine csSup_le ⟨_, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩; dsimp only
    rcases eq_or_lt_of_le hr.2 with rfl | hr1
    · have hc1 : (seqCount ξ N (Set.Ico 0 1) : ℝ) ≤ seqCountIcc ξ N 1 :=
        Nat.cast_le.mpr (seqCount_mono_set ξ N Set.Ico_subset_Icc_self)
      have hc2 : (seqCountIcc ξ N 1 : ℝ) ≤ N := Nat.cast_le.mpr (seqCount_le ξ N _)
      have hle1 : |(seqCountIcc ξ N 1 : ℝ) / (N : ℝ) - 1| ≤
          |(seqCount ξ N (Set.Ico 0 1) : ℝ) / (N : ℝ) - 1| := by
        have hq1 : (seqCount ξ N (Set.Ico 0 1) : ℝ) / (N : ℝ) ≤
            (seqCountIcc ξ N 1 : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hc1 hNpos.le
        have hq2 : (seqCountIcc ξ N 1 : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hc2
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      exact hle1.trans (hopen_le 1 ⟨zero_le_one, le_rfl⟩)
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let Spos := ((Finset.Icc 1 N).image ξ).filter fun x ↦ r < x
      let u : ℝ := if h : Spos.Nonempty then min 1 (Spos.min' h) else 1
      have hru : r < u := by
        dsimp only [u]; split_ifs with h
        · exact lt_min hr1 ((Finset.lt_min'_iff Spos h).mpr fun x hx ↦
            (Finset.mem_filter.mp hx).2)
        · exact hr1
      have hu1 : u ≤ 1 := by dsimp only [u]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
      let t : ℝ := min u (r + ε)
      have hrt : r < t := lt_min hru (by linarith)
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], (min_le_left _ _).trans hu1⟩
      have hcnt : seqCount ξ N (Set.Ico 0 t) = seqCountIcc ξ N r := by
        rw [seqCountIcc_def, seqCount_eq_card_filter, seqCount_eq_card_filter]
        refine congrArg Finset.card (Finset.filter_congr fun n hn ↦ ?_)
        simp only [Set.mem_Ico, Set.mem_Icc]
        refine ⟨fun h ↦ ⟨h.1, not_lt.mp fun hgt ↦ ?_⟩, fun h ↦ ⟨h.1, h.2.trans_lt hrt⟩⟩
        have hmemS : ξ n ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ξ hn, hgt⟩
        have hneS : Spos.Nonempty := ⟨ξ n, hmemS⟩
        have hle_min : u ≤ ξ n := by
          simp only [u, hneS, ↓reduceDIte]
          exact (min_le_right _ _).trans (Finset.min'_le Spos (ξ n) hmemS)
        linarith [min_le_left u (r + ε), h.2]
      have hdiff : |(seqCountIcc ξ N r : ℝ) / (N : ℝ) - r| ≤
          |(seqCount ξ N (Set.Ico 0 t) : ℝ) / (N : ℝ) - t| + ε := by
        rw [hcnt]; have : t ≤ r + ε := min_le_right u (r + ε)
        have := abs_add_le ((seqCountIcc ξ N r : ℝ) / (N : ℝ) - t) (t - r)
        rw [sub_add_sub_cancel, abs_of_pos (sub_pos.mpr hrt)] at this; linarith
      exact hdiff.trans (add_le_add_left (hopen_le t ht_mem) ε)
  · rw [NumberTheory.Discrepancy.seqStarDiscrepancy_def, div_le_iff₀ hNpos,
      NumberTheory.Discrepancy.linfStarDiscrepancy_def]
    refine csSup_le ⟨_, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨tVec, htVec, rfl⟩; dsimp only
    rw [show tVec = fun _ ↦ tVec 0 from funext fun i ↦ congrArg tVec (Subsingleton.elim i 0)]
    set t := tVec 0
    have ht0 : 0 ≤ t := htVec.1 0; have ht1 : t ≤ 1 := htVec.2 0
    rw [← div_le_iff₀ hNpos, hloc t ht0]
    rcases eq_or_lt_of_le ht0 with ht0_eq | htpos
    · rw [← ht0_eq]
      have h0 : seqCount ξ N (Set.Ico 0 0) = 0 := by
        simp [seqCount_eq_card_filter, Set.mem_empty_iff_false]
      simpa [h0] using starDiscrepancyIcc_nonneg ξ N
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let Sneg := ((Finset.Icc 1 N).image ξ).filter fun x ↦ x < t
      let l : ℝ := if h : Sneg.Nonempty then max 0 (Sneg.max' h) else 0
      have hl0 : 0 ≤ l := by dsimp only [l]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
      have hlt : l < t := by
        dsimp only [l]; split_ifs with h
        · exact max_lt htpos ((Finset.max'_lt_iff Sneg h).mpr fun x hx ↦
            (Finset.mem_filter.mp hx).2)
        · exact htpos
      let r : ℝ := max ((l + t) / 2) (t - ε)
      have hlr : l < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hrt : r < t := max_lt (by linarith) (by linarith)
      have hr_mem : r ∈ Set.Ioc (0 : ℝ) 1 := ⟨hl0.trans_lt hlr, hrt.le.trans ht1⟩
      have hcnt : seqCountIcc ξ N r = seqCount ξ N (Set.Ico 0 t) := by
        rw [seqCountIcc_def, seqCount_eq_card_filter, seqCount_eq_card_filter]
        refine congrArg Finset.card (Finset.filter_congr fun n hn ↦ ?_)
        simp only [Set.mem_Icc, Set.mem_Ico]
        refine ⟨fun h ↦ ⟨h.1, h.2.trans_lt hrt⟩, fun h ↦ ⟨h.1, ?_⟩⟩
        have hmemS : ξ n ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ξ hn, h.2⟩
        have hneS : Sneg.Nonempty := ⟨ξ n, hmemS⟩
        have hle_l : ξ n ≤ l := by
          simp only [l, hneS, ↓reduceDIte]
          exact (Finset.le_max' Sneg (ξ n) hmemS).trans (le_max_right 0 _)
        exact hle_l.trans hlr.le
      have hdiff : |(seqCount ξ N (Set.Ico 0 t) : ℝ) / (N : ℝ) - t| ≤
          |(seqCountIcc ξ N r : ℝ) / (N : ℝ) - r| + ε := by
        rw [← hcnt]; have : t - ε ≤ r := le_max_right _ _
        have := abs_add_le ((seqCountIcc ξ N r : ℝ) / (N : ℝ) - r) (r - t)
        rw [sub_add_sub_cancel, abs_of_neg (sub_neg.mpr hrt)] at this; linarith
      exact hdiff.trans
        (add_le_add_left (abs_seqCountIcc_div_sub_le_starDiscrepancyIcc hN1 hr_mem) ε)

/-- Quantitative equidistribution characterization: $\xi$ is equidistributed in $[0, 1]$ if and
only if $D_N^*(\xi) \to 0$ as $N \to \infty$. -/
theorem isEquidistributedUnitInterval_iff_tendsto_starDiscrepancyIcc (ξ : ℕ → ℝ) :
    IsEquidistributedUnitInterval ξ ↔
      Filter.Tendsto (starDiscrepancyIcc ξ) Filter.atTop (nhds 0) := by
  classical
  let ω : ℕ → Fin 1 → ℝ := fun n _ ↦ ξ n
  have hfun : starDiscrepancyIcc ξ = NumberTheory.Discrepancy.seqStarDiscrepancy ω :=
    funext (starDiscrepancyIcc_eq_seqStarDiscrepancy ξ)
  rw [hfun, ← NumberTheory.Discrepancy.isUniformlyDistributedCube_iff_tendsto_seqStarDiscrepancy,
    isEquidistributedUnitInterval_iff_Icc]
  constructor
  · intro hIcc
    rw [NumberTheory.Discrepancy.isUniformlyDistributedCube_iff]
    intro x hx y hy hxy
    rw [show x = fun _ ↦ x 0 from funext fun i ↦ congrArg x (Subsingleton.elim i 0),
      show y = fun _ ↦ y 0 from funext fun i ↦ congrArg y (Subsingleton.elim i 0),
      NumberTheory.Discrepancy.volume_real_axisBox (fun _ ↦ hxy 0)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
    set a := x 0; set b := y 0
    have hcnt (c d : ℝ) (N : ℕ) :
        (NumberTheory.Discrepancy.pointCount (NumberTheory.Discrepancy.seqPrefix ω N)
          (NumberTheory.Discrepancy.axisBox (fun _ ↦ c) (fun _ ↦ d)) : ℝ) =
          seqCount ξ N (Set.Ico c d) := by
      rw [NumberTheory.Discrepancy.pointCount_seqPrefix_eq_card_Icc, seqCount_eq_card_filter]
      exact congrArg (Nat.cast ∘ Finset.card) (Finset.filter_congr fun n _ ↦ by
        simp [ω, NumberTheory.Discrepancy.mem_axisBox])
    simp_rw [hcnt]
    by_cases hlt : a < b
    · refine tendsto_of_sandwich_approx fun ε hε ↦ ?_
      let b' : ℝ := max ((a + b) / 2) (b - ε / 4)
      have hab' : a < b' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hb'b : b' < b := max_lt (by linarith) (by linarith)
      refine ⟨fun N ↦ (seqCount ξ N (Set.Icc a b') : ℝ) / (N : ℝ),
        fun N ↦ (seqCount ξ N (Set.Icc a b) : ℝ) / (N : ℝ), b' - a, b - a,
        by linarith [le_max_right ((a + b) / 2) (b - ε / 4)], by linarith,
        Filter.Eventually.of_forall fun N ↦
          ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr (seqCount_mono_set ξ N
            (fun _ hz ↦ ⟨hz.1, hz.2.trans_lt hb'b⟩))) (Nat.cast_nonneg N),
           div_le_div_of_nonneg_right (Nat.cast_le.mpr (seqCount_mono_set ξ N
            Set.Ico_subset_Icc_self)) (Nat.cast_nonneg N)⟩,
        hIcc a b' (hx.1 0) hab'.le (hb'b.le.trans (hy.2 0)), hIcc a b (hx.1 0) hlt.le (hy.2 0)⟩
    · have heq : a = b := le_antisymm (hxy 0) (not_lt.mp hlt)
      simp_rw [heq, Set.Ico_self, sub_self]
      have h0 : (fun N : ℕ ↦ (seqCount ξ N ∅ : ℝ) / (N : ℝ)) = fun _ ↦ 0 := by
        ext N
        rw [seqCount_eq_card_filter, Finset.filter_false_of_mem (by simp)]
        simp
      rw [h0]; exact tendsto_const_nhds
  · intro hud a b ha0 hab hb1
    have hopen := (NumberTheory.Discrepancy.isUniformlyDistributedCube_iff_openBox ω).mp hud
    have hIoo (u v : ℝ) (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
        Filter.Tendsto (fun N : ℕ ↦ (seqCount ξ N (Set.Ioo u v) : ℝ) / (N : ℝ))
          Filter.atTop (nhds (v - u)) := by
      have hvol : volume.real (NumberTheory.Discrepancy.axisBox
          (fun _ : Fin 1 ↦ u) (fun _ ↦ v)) = v - u := by
        rw [NumberTheory.Discrepancy.volume_real_axisBox (fun _ ↦ huv)]; simp
      refine (hvol ▸ hopen (fun _ ↦ u) ⟨fun _ ↦ hu0, fun _ ↦ huv.trans hv1⟩
        (fun _ ↦ v) ⟨fun _ ↦ hu0.trans huv, fun _ ↦ hv1⟩ (fun _ ↦ huv)).congr fun N ↦ ?_
      rw [seqCount_eq_card_filter]
      refine congrArg (fun k : ℕ ↦ (k : ℝ) / (N : ℝ))
        (congrArg Finset.card (Finset.filter_congr fun n _ ↦ ?_))
      simp [ω]
    refine tendsto_of_sandwich_approx fun ε hε ↦ ?_
    let a' : ℝ := max 0 (a - ε / 6)
    let b' : ℝ := min 1 (b + ε / 6)
    have ha'0 : 0 ≤ a' := le_max_left _ _
    have ha'a : a' ≤ a := max_le ha0 (by linarith)
    have hbb' : b ≤ b' := le_min hb1 (by linarith)
    have ha'b' : a' ≤ b' := ha'a.trans (hab.trans hbb')
    have hb'1 : b' ≤ 1 := min_le_left _ _
    refine ⟨fun N ↦ (seqCount ξ N (Set.Ioo a b) : ℝ) / (N : ℝ),
      fun N ↦ (seqCount ξ N (Set.Ioo a' b') : ℝ) / (N : ℝ) +
        (1 - (seqCount ξ N (Set.Ioo 0 1) : ℝ) / (N : ℝ)),
      b - a, (b' - a') + (1 - 1),
      by linarith,
      by linarith [le_max_right 0 (a - ε / 6), min_le_right 1 (b + ε / 6)],
      (Filter.eventually_ge_atTop 1).mono fun N hN1 ↦ ?_,
      hIoo a b ha0 hab hb1,
      (hIoo a' b' ha'0 ha'b' hb'1).add
        (tendsto_const_nhds.sub (by simpa using hIoo 0 1 le_rfl zero_le_one le_rfl))⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    refine ⟨div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (seqCount_mono_set ξ N Set.Ioo_subset_Icc_self)) hNpos.le, ?_⟩
    dsimp only
    rw [seqCount_eq_card_filter, seqCount_eq_card_filter, seqCount_eq_card_filter]
    have hcard : ((Finset.Icc 1 N).filter fun n ↦ ξ n ∈ Set.Icc a b).card ≤
        ((Finset.Icc 1 N).filter fun n ↦ ξ n ∈ Set.Ioo a' b').card +
          ((Finset.Icc 1 N).filter fun n ↦ ξ n ∉ Set.Ioo 0 1).card := by
      refine (Finset.card_le_card fun n hn ↦ ?_).trans (Finset.card_union_le _ _)
      rw [Finset.mem_filter] at hn; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h01 : ξ n ∈ Set.Ioo 0 1
      · exact Or.inl ⟨hn.1, max_lt h01.1 (by linarith [hn.2.1]),
          lt_min h01.2 (by linarith [hn.2.2])⟩
      · exact Or.inr ⟨hn.1, h01⟩
    have hcomp : ((Finset.Icc 1 N).filter fun n ↦ ξ n ∈ Set.Ioo 0 1).card +
        ((Finset.Icc 1 N).filter fun n ↦ ξ n ∉ Set.Ioo 0 1).card = N := by
      simpa [Nat.card_Icc] using Finset.card_filter_add_card_filter_not
        (s := Finset.Icc 1 N) (p := fun n ↦ ξ n ∈ Set.Ioo 0 1)
    have hcard_r : (((Finset.Icc 1 N).filter fun n ↦ ξ n ∈ Set.Icc a b).card : ℝ) ≤
        (((Finset.Icc 1 N).filter fun n ↦ ξ n ∈ Set.Ioo a' b').card : ℝ) +
          ((N : ℝ) - (((Finset.Icc 1 N).filter fun n ↦ ξ n ∈ Set.Ioo 0 1).card : ℝ)) := by
      have h1 : (((Finset.Icc 1 N).filter fun n ↦ ξ n ∈ Set.Icc a b).card : ℝ) ≤
          (((Finset.Icc 1 N).filter fun n ↦ ξ n ∈ Set.Ioo a' b').card : ℝ) +
            (((Finset.Icc 1 N).filter fun n ↦ ξ n ∉ Set.Ioo 0 1).card : ℝ) := by
        exact_mod_cast hcard
      have h2 : (((Finset.Icc 1 N).filter fun n ↦ ξ n ∈ Set.Ioo 0 1).card : ℝ) +
          (((Finset.Icc 1 N).filter fun n ↦ ξ n ∉ Set.Ioo 0 1).card : ℝ) = (N : ℝ) := by
        exact_mod_cast hcomp
      linarith
    exact (div_le_div_of_nonneg_right hcard_r hNpos.le).trans_eq (by field_simp [hNpos.ne'])

/-! ### 2. Finite Sequences, Order Sensitivity, and Concatenation Triangle Inequality -/

/-- Number of terms among the first $k$ elements of a finite sequence $L$ (counted with
multiplicity) that belong to $J$. -/
noncomputable def finSeqCount (L : List ℝ) (k : ℕ) (J : Set ℝ) : ℕ := by
  classical exact (L.take k).countP fun x ↦ decide (x ∈ J)

theorem finSeqCount_def (L : List ℝ) (k : ℕ) (J : Set ℝ) :
    finSeqCount L k J =
      (L.take k).countP (fun x ↦ @decide (x ∈ J) (Classical.propDecidable _)) := rfl

@[simp, grind =] theorem finSeqCount_eq_countP_take (L : List ℝ) (k : ℕ) (J : Set ℝ)
    [DecidablePred fun x : ℝ ↦ x ∈ J] :
    finSeqCount L k J = (L.take k).countP fun x ↦ decide (x ∈ J) := by
  rw [finSeqCount_def]
  congr 1; ext x; by_cases hx : x ∈ J <;> simp [hx]

@[simp] theorem finSeqCount_zero (L : List ℝ) (J : Set ℝ) : finSeqCount L 0 J = 0 := by
  simp [finSeqCount_def]

/-- Taking the length-$k$ prefix of $L$ before counting the first $k$ terms leaves `finSeqCount`
unchanged. -/
@[simp] theorem finSeqCount_take (L : List ℝ) (k : ℕ) (J : Set ℝ) :
    finSeqCount (L.take k) k J = finSeqCount L k J := by
  simp [finSeqCount_def, List.take_take]

private lemma finSeqCount_le (L : List ℝ) (k : ℕ) (J : Set ℝ) : finSeqCount L k J ≤ k := by
  rw [finSeqCount_def]
  exact List.countP_le_length.trans (List.length_take_le k L)

/-- Full-length additivity of `finSeqCount` under list concatenation. -/
theorem finSeqCount_append (L₁ L₂ : List ℝ) (J : Set ℝ) :
    finSeqCount (L₁ ++ L₂) (L₁ ++ L₂).length J =
      finSeqCount L₁ L₁.length J + finSeqCount L₂ L₂.length J := by
  rw [finSeqCount_def, finSeqCount_def, finSeqCount_def, List.take_length, List.take_length,
    List.take_length, List.countP_append]

/-- Full-length additivity of `finSeqCount` across `List.flatten`. -/
theorem finSeqCount_flatten (blocks : List (List ℝ)) (J : Set ℝ) :
    finSeqCount blocks.flatten blocks.flatten.length J =
      (blocks.map fun ξ ↦ finSeqCount ξ ξ.length J).sum := by
  induction blocks with
  | nil => simp
  | cons ξ rest ih =>
    rw [List.flatten_cons, finSeqCount_append, List.map_cons, List.sum_cons, ih]

/-- Full-length permutation invariance of `finSeqCount`. -/
theorem finSeqCount_perm_length {L₁ L₂ : List ℝ} (h : L₁.Perm L₂) (J : Set ℝ) :
    finSeqCount L₁ L₁.length J = finSeqCount L₂ L₂.length J := by
  rw [finSeqCount_def, finSeqCount_def, List.take_length, List.take_length]
  exact h.countP_eq _

/-- Agreement between $1$-indexed `seqCount` and `finSeqCount` on `(List.range N).map`. -/
theorem seqCount_eq_finSeqCount_map_range (ξ : ℕ → ℝ) (N : ℕ) (J : Set ℝ) :
    seqCount ξ N J = finSeqCount ((List.range N).map fun i ↦ ξ (i + 1)) N J := by
  classical
  induction N with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotMem : n + 1 ∉ Finset.Icc 1 n := by simp
    let pref : List ℝ := (List.range n).map fun i ↦ ξ (i + 1)
    have hmap : ((List.range (n + 1)).map fun i ↦ ξ (i + 1)) = pref ++ [ξ (n + 1)] := by
      simp [pref, List.range_succ]
    have hlen_app : (pref ++ [ξ (n + 1)]).length = n + 1 := by simp [pref]
    have hlen_pref : pref.length = n := by simp [pref]
    have hrhs : finSeqCount (pref ++ [ξ (n + 1)]) (n + 1) J =
        finSeqCount pref n J + finSeqCount [ξ (n + 1)] 1 J := by
      simpa [hlen_app, hlen_pref] using finSeqCount_append pref [ξ (n + 1)] J
    rw [seqCount_eq_card_filter, hIcc, Finset.filter_insert, hmap, hrhs, ← ih,
      seqCount_eq_card_filter]
    by_cases hmem : ξ (n + 1) ∈ J
    · simp only [hmem, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp [hnotMem]), finSeqCount_eq_countP_take]
      simp [hmem]
    · simp only [hmem, ↓reduceIte]
      rw [finSeqCount_eq_countP_take]; simp [hmem]

/-- Closed-interval count $A_k(L, r) = A_k(L, [0, r])$ for a finite sequence $L$. -/
noncomputable def finSeqCountIcc (L : List ℝ) (k : ℕ) (r : ℝ) : ℕ :=
  finSeqCount L k (Set.Icc 0 r)

theorem finSeqCountIcc_def (L : List ℝ) (k : ℕ) (r : ℝ) :
    finSeqCountIcc L k r = finSeqCount L k (Set.Icc 0 r) := rfl

@[simp] theorem finSeqCountIcc_zero (L : List ℝ) (r : ℝ) : finSeqCountIcc L 0 r = 0 := by
  simp [finSeqCountIcc_def]

/-- Star discrepancy $D_k^*(L) = \sup_{0 < r \le 1} |A_k(L, r) / k - r|$ of the first $k$ terms of
a finite sequence $L$ (with $D_0^*(L) = 0$). -/
noncomputable def finStarDiscrepancy (L : List ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else sSup ((fun r : ℝ ↦ |(finSeqCountIcc L k r : ℝ) / (k : ℝ) - r|) '' Set.Ioc 0 1)

theorem finStarDiscrepancy_def (L : List ℝ) (k : ℕ) :
    finStarDiscrepancy L k =
      if k = 0 then 0
      else sSup ((fun r : ℝ ↦ |(finSeqCountIcc L k r : ℝ) / (k : ℝ) - r|) '' Set.Ioc 0 1) := rfl

@[simp, grind =] theorem finStarDiscrepancy_zero (L : List ℝ) :
    finStarDiscrepancy L 0 = 0 := by simp [finStarDiscrepancy_def]

/-- Formula for `finStarDiscrepancy L k` when $k \ge 1$. -/
theorem finStarDiscrepancy_of_pos {L : List ℝ} {k : ℕ} (hk : 1 ≤ k) :
    finStarDiscrepancy L k =
      sSup ((fun r : ℝ ↦ |(finSeqCountIcc L k r : ℝ) / (k : ℝ) - r|) '' Set.Ioc 0 1) := by
  have hk0 : k ≠ 0 := by omega
  simp [finStarDiscrepancy_def, hk0]

/-- Boundedness above of the supremum set defining `finStarDiscrepancy`. -/
theorem bddAbove_abs_finSeqCountIcc_div_sub (L : List ℝ) (k : ℕ) :
    BddAbove ((fun r : ℝ ↦ |(finSeqCountIcc L k r : ℝ) / (k : ℝ) - r|) '' Set.Ioc 0 1) :=
  ⟨1, by rintro _ ⟨r, hr, rfl⟩; exact abs_div_sub_le_one_of_le (finSeqCount_le L k _) hr⟩

/-- Pointwise bound $|A_k(L, r) / k - r| \le D_k^*(L)$ for $k \ge 1$ and $r \in (0, 1]$. -/
theorem abs_finSeqCountIcc_div_sub_le_finStarDiscrepancy {L : List ℝ} {k : ℕ} (hk : 1 ≤ k)
    {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    |(finSeqCountIcc L k r : ℝ) / (k : ℝ) - r| ≤ finStarDiscrepancy L k := by
  rw [finStarDiscrepancy_of_pos hk]
  exact le_csSup (bddAbove_abs_finSeqCountIcc_div_sub L k) ⟨r, hr, rfl⟩

/-- Nonnegativity of `finStarDiscrepancy`. -/
theorem finStarDiscrepancy_nonneg (L : List ℝ) (k : ℕ) : 0 ≤ finStarDiscrepancy L k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact (abs_nonneg _).trans
      (abs_finSeqCountIcc_div_sub_le_finStarDiscrepancy (by omega) ⟨zero_lt_one, le_rfl⟩)

/-- Upper bound `finStarDiscrepancy L k ≤ 1`. -/
theorem finStarDiscrepancy_le_one (L : List ℝ) (k : ℕ) : finStarDiscrepancy L k ≤ 1 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [finStarDiscrepancy_of_pos (by omega)]
    refine csSup_le ⟨_, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩; exact abs_div_sub_le_one_of_le (finSeqCount_le L k _) hr

/-- Prefix invariance $D_k^*(L.\mathrm{take}\,k) = D_k^*(L)$. -/
@[simp] theorem finStarDiscrepancy_take {L : List ℝ} {k : ℕ} :
    finStarDiscrepancy (L.take k) k = finStarDiscrepancy L k := by
  rw [finStarDiscrepancy_def, finStarDiscrepancy_def]
  simp_rw [finSeqCountIcc_def, finSeqCount_take]

/-- Bridge between infinite-sequence `starDiscrepancyIcc` and `finStarDiscrepancy` on the
$N$-element prefix list. -/
theorem starDiscrepancyIcc_eq_finStarDiscrepancy (ξ : ℕ → ℝ) (N : ℕ) :
    starDiscrepancyIcc ξ N = finStarDiscrepancy ((List.range N).map fun i ↦ ξ (i + 1)) N := by
  simp_rw [starDiscrepancyIcc_def, finStarDiscrepancy_def, seqCountIcc_def, finSeqCountIcc_def,
    seqCount_eq_finSeqCount_map_range]

/-- Full-length star discrepancy $D_N^*(L)$ is invariant under arbitrary permutations of $L$. -/
theorem finStarDiscrepancy_perm_length {L₁ L₂ : List ℝ} (h : L₁.Perm L₂) :
    finStarDiscrepancy L₁ L₁.length = finStarDiscrepancy L₂ L₂.length := by
  have hlen : L₁.length = L₂.length := h.length_eq
  rw [finStarDiscrepancy_def, finStarDiscrepancy_def, hlen]
  split_ifs with hk0
  · rfl
  · congr 1; ext y; refine exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
    dsimp only
    rw [← hlen, finSeqCountIcc_def, finSeqCountIcc_def, finSeqCount_perm_length h, hlen]

/-- Order sensitivity for proper prefixes ($1 \le k < N$): permuting a finite sequence can change
$D_k^*$. -/
theorem exists_perm_finStarDiscrepancy_ne_of_lt :
    ∃ (L₁ L₂ : List ℝ) (k : ℕ),
      L₁.Perm L₂ ∧ 1 ≤ k ∧ k < L₁.length ∧ finStarDiscrepancy L₁ k ≠ finStarDiscrepancy L₂ k := by
  classical
  refine ⟨[1 / 2, 1 / 4], [1 / 4, 1 / 2], 1, List.Perm.swap (1 / 4) (1 / 2) [], le_rfl,
    by simp, ?_⟩
  have hle : finStarDiscrepancy [1 / 2, 1 / 4] 1 ≤ 1 / 2 := by
    rw [finStarDiscrepancy_of_pos le_rfl]
    refine csSup_le ⟨_, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩; dsimp only
    rw [finSeqCountIcc_def, finSeqCount_eq_countP_take]
    simp only [List.take, List.countP_cons, List.countP_nil, zero_add, decide_eq_true_eq,
      Set.mem_Icc, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, div_one]
    split_ifs with hmem
    · exact abs_le.mpr ⟨by linarith [hr.2], by linarith [hmem.2]⟩
    · have hrlt : r < 1 / 2 := by
        by_contra hge; exact hmem ⟨by norm_num, not_lt.mp hge⟩
      exact abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.1, hrlt]⟩
  have hge : 3 / 4 ≤ finStarDiscrepancy [1 / 4, 1 / 2] 1 := by
    have hpt := abs_finSeqCountIcc_div_sub_le_finStarDiscrepancy (L := [1 / 4, 1 / 2]) le_rfl
      (r := 1 / 4) ⟨by norm_num, by norm_num⟩
    rw [finSeqCountIcc_def, finSeqCount_eq_countP_take] at hpt
    have hcnt : (([1 / 4, 1 / 2] : List ℝ).take 1).countP
        (fun x ↦ decide (x ∈ Set.Icc (0 : ℝ) (1 / 4))) = 1 := by
      simp [Set.mem_Icc]
    rw [hcnt] at hpt; norm_num at hpt; exact hpt
  linarith

private lemma abs_finSeqCountIcc_sub_mul_le (L : List ℝ) {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    |(finSeqCountIcc L L.length r : ℝ) - (L.length : ℝ) * r| ≤
      (L.length : ℝ) * finStarDiscrepancy L L.length := by
  rcases eq_or_ne L.length 0 with h0 | hpos
  · simp [h0]
  · have hlen_pos : (0 : ℝ) < (L.length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hpos
    have heq : (finSeqCountIcc L L.length r : ℝ) - (L.length : ℝ) * r =
        (L.length : ℝ) * ((finSeqCountIcc L L.length r : ℝ) / (L.length : ℝ) - r) := by
      field_simp [hlen_pos.ne']
    rw [heq, abs_mul, abs_of_pos hlen_pos]
    exact mul_le_mul_of_nonneg_left
      (abs_finSeqCountIcc_div_sub_le_finStarDiscrepancy (by omega) hr) hlen_pos.le

/-- Binary triangle inequality for finite-sequence star discrepancy under concatenation. -/
theorem mul_finStarDiscrepancy_append_le (L₁ L₂ : List ℝ) :
    ((L₁ ++ L₂).length : ℝ) * finStarDiscrepancy (L₁ ++ L₂) (L₁ ++ L₂).length ≤
      (L₁.length : ℝ) * finStarDiscrepancy L₁ L₁.length +
        (L₂.length : ℝ) * finStarDiscrepancy L₂ L₂.length := by
  rcases eq_or_ne (L₁ ++ L₂).length 0 with h0 | hpos
  · rw [h0, Nat.cast_zero, zero_mul]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (finStarDiscrepancy_nonneg _ _))
      (mul_nonneg (Nat.cast_nonneg _) (finStarDiscrepancy_nonneg _ _))
  · have hlen_pos : (0 : ℝ) < ((L₁ ++ L₂).length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hpos
    rw [finStarDiscrepancy_of_pos (by omega), ← le_div_iff₀' hlen_pos]
    refine csSup_le ⟨_, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩; dsimp only
    have hdiv : (finSeqCountIcc (L₁ ++ L₂) (L₁ ++ L₂).length r : ℝ) / ((L₁ ++ L₂).length : ℝ) - r =
        ((finSeqCountIcc (L₁ ++ L₂) (L₁ ++ L₂).length r : ℝ) -
          ((L₁ ++ L₂).length : ℝ) * r) / ((L₁ ++ L₂).length : ℝ) := by
      field_simp [hlen_pos.ne']
    rw [hdiv, abs_div, abs_of_pos hlen_pos, div_le_div_iff_of_pos_right hlen_pos,
      finSeqCountIcc_def, finSeqCount_append, Nat.cast_add, List.length_append, Nat.cast_add,
      show (finSeqCount L₁ L₁.length (Set.Icc 0 r) : ℝ) +
          (finSeqCount L₂ L₂.length (Set.Icc 0 r) : ℝ) -
          ((L₁.length : ℝ) + (L₂.length : ℝ)) * r =
        ((finSeqCountIcc L₁ L₁.length r : ℝ) - (L₁.length : ℝ) * r) +
          ((finSeqCountIcc L₂ L₂.length r : ℝ) - (L₂.length : ℝ) * r) by
        simp [finSeqCountIcc_def]; ring]
    exact (abs_add_le _ _).trans
      (add_le_add (abs_finSeqCountIcc_sub_mul_le L₁ hr) (abs_finSeqCountIcc_sub_mul_le L₂ hr))

/-- Triangle inequality for the star discrepancy of a flattened list of finite blocks. -/
theorem mul_finStarDiscrepancy_flatten_le (blocks : List (List ℝ)) :
    (blocks.flatten.length : ℝ) * finStarDiscrepancy blocks.flatten blocks.flatten.length ≤
      (blocks.map fun ξ ↦ (ξ.length : ℝ) * finStarDiscrepancy ξ ξ.length).sum := by
  induction blocks with
  | nil => simp
  | cons ξ rest ih =>
    rw [List.flatten_cons, List.map_cons, List.sum_cons]
    exact (mul_finStarDiscrepancy_append_le ξ rest.flatten).trans (add_le_add_right ih _)

/-- Indexed concatenation triangle inequality
$N D_N^*(\xi) \le \sum_{j=1}^k N_j D_{N_j}^*(\xi_j)$ for finite sequences $\xi_1, \dots, \xi_k$. -/
theorem mul_finStarDiscrepancy_biConcat_le (k : ℕ) (ξ : ℕ → List ℝ) :
    (((List.range k).map fun j ↦ ξ (j + 1)).flatten.length : ℝ) *
        finStarDiscrepancy ((List.range k).map fun j ↦ ξ (j + 1)).flatten
          ((List.range k).map fun j ↦ ξ (j + 1)).flatten.length ≤
      ∑ j ∈ Finset.Icc 1 k, ((ξ j).length : ℝ) * finStarDiscrepancy (ξ j) (ξ j).length := by
  refine (mul_finStarDiscrepancy_flatten_le _).trans_eq ?_
  induction k with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih, hIcc,
      Finset.sum_insert (by simp)]
    simp [add_comm]

/-! ### 3. Uniform Interior Block $\{j/N\}_{j=1}^{N-1}$ and Prime-Inverse Block $E_p$ -/

private lemma finSeqCount_map_range_eq_card_filter (f : ℕ → ℝ) {m k : ℕ} (hk : k ≤ m)
    (J : Set ℝ) [DecidablePred fun j : ℕ ↦ f j ∈ J] :
    finSeqCount ((List.range m).map fun i ↦ f (i + 1)) k J =
      ((Finset.Icc 1 k).filter fun j ↦ f j ∈ J).card := by
  have htake : (((List.range m).map fun i ↦ f (i + 1)).take k) =
      (List.range k).map fun i ↦ f (i + 1) := by
    rw [← List.map_take, List.take_range, Nat.min_eq_left hk]
  rw [← finSeqCount_take, htake, ← seqCount_eq_finSeqCount_map_range, seqCount_eq_card_filter]

/-- The increasing $(N - 1)$-element block $\{1/N, 2/N, \dots, (N - 1)/N\}$ of interior rationals
with denominator $N$. -/
noncomputable def uniformInteriorBlock (N : ℕ) : List ℝ :=
  (List.range (N - 1)).map fun i ↦ ((i + 1 : ℕ) : ℝ) / (N : ℝ)

theorem uniformInteriorBlock_def (N : ℕ) :
    uniformInteriorBlock N = (List.range (N - 1)).map fun i ↦ ((i + 1 : ℕ) : ℝ) / (N : ℝ) := rfl

@[simp] theorem length_uniformInteriorBlock (N : ℕ) :
    (uniformInteriorBlock N).length = N - 1 := by simp [uniformInteriorBlock_def]

/-- Prefix count formula for `uniformInteriorBlock N` as a filtered cardinality on $\{1, \dots, k\}$
for $k \le N - 1$. -/
theorem finSeqCountIcc_uniformInteriorBlock_eq_card_filter {N k : ℕ} (hk : k ≤ N - 1) (r : ℝ)
    [DecidablePred fun j : ℕ ↦ ((j : ℝ) / (N : ℝ)) ∈ Set.Icc 0 r] :
    finSeqCountIcc (uniformInteriorBlock N) k r =
      ((Finset.Icc 1 k).filter fun j : ℕ ↦ ((j : ℝ) / (N : ℝ)) ∈ Set.Icc 0 r).card :=
  finSeqCount_map_range_eq_card_filter (fun j : ℕ ↦ (j : ℝ) / (N : ℝ)) hk (Set.Icc 0 r)

/-- Exact star discrepancy $D_{N-1}^*(\{j/N\}_{j=1}^{N-1}) = 1/N$ for every $N \ge 2$. -/
theorem finStarDiscrepancy_uniformInteriorBlock {N : ℕ} (hN : 2 ≤ N) :
    finStarDiscrepancy (uniformInteriorBlock N) (N - 1) = 1 / (N : ℝ) := by
  classical
  have hN1 : 1 ≤ N - 1 := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hN1
  have hNm1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  apply le_antisymm
  · rw [finStarDiscrepancy_of_pos hN1]
    refine csSup_le ⟨_, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩; dsimp only
    rcases eq_or_lt_of_le hr.2 with rfl | hr1
    · have hall : finSeqCountIcc (uniformInteriorBlock N) (N - 1) 1 = N - 1 := by
        rw [finSeqCountIcc_uniformInteriorBlock_eq_card_filter le_rfl,
          Finset.filter_true_of_mem fun j hj ↦ by
            rw [Finset.mem_Icc] at hj
            exact ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast (by omega : j ≤ N))⟩]
        simp
      rw [hall, div_self hNm1_pos.ne', sub_self, abs_zero]; positivity
    · have hNr_pos : 0 < (N : ℝ) * r := mul_pos hNpos hr.1
      let j : ℕ := ⌊(N : ℝ) * r⌋₊
      have hj_le : j ≤ N - 1 := by
        have hlt : j < N := (Nat.floor_lt hNr_pos.le).mpr (by nlinarith)
        omega
      have hj_cnt : finSeqCountIcc (uniformInteriorBlock N) (N - 1) r = j := by
        rw [finSeqCountIcc_uniformInteriorBlock_eq_card_filter le_rfl]
        have hfilt : ((Finset.Icc 1 (N - 1)).filter fun m : ℕ ↦ ((m : ℝ) / (N : ℝ)) ∈ Set.Icc 0 r) =
            Finset.Icc 1 j := by
          ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_Icc]
          constructor
          · rintro ⟨⟨hm1, _⟩, _, hmr⟩
            exact ⟨hm1, Nat.le_floor (by linarith [(div_le_iff₀ hNpos).mp hmr])⟩
          · rintro ⟨hm1, hmj⟩
            refine ⟨⟨hm1, hmj.trans hj_le⟩, by positivity, (div_le_iff₀ hNpos).mpr ?_⟩
            linarith [(Nat.cast_le (α := ℝ)).mpr hmj, Nat.floor_le hNr_pos.le]
        rw [hfilt, Nat.card_Icc]; omega
      rw [hj_cnt, hNm1_cast]
      have hNm1_ne : (N : ℝ) - 1 ≠ 0 := by linarith
      have hprod_pos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) - 1) := mul_pos hNpos (by linarith)
      have hmul_abs : (N : ℝ) * ((N : ℝ) - 1) * |(j : ℝ) / ((N : ℝ) - 1) - r| =
          |(N : ℝ) * (j : ℝ) - ((N : ℝ) - 1) * ((N : ℝ) * r)| := by
        have hdiv : (j : ℝ) / ((N : ℝ) - 1) - r =
            ((N : ℝ) * (j : ℝ) - ((N : ℝ) - 1) * ((N : ℝ) * r)) /
              ((N : ℝ) * ((N : ℝ) - 1)) := by field_simp [hNpos.ne', hNm1_ne]
        rw [hdiv, abs_div, abs_of_pos hprod_pos, mul_div_cancel₀ _ hprod_pos.ne']
      rw [← mul_le_mul_iff_right₀ hprod_pos, hmul_abs,
        show (N : ℝ) * ((N : ℝ) - 1) * (1 / (N : ℝ)) = (N : ℝ) - 1 by field_simp [hNpos.ne']]
      have hfl1 : (j : ℝ) ≤ (N : ℝ) * r := Nat.floor_le hNr_pos.le
      have hfl2 : (N : ℝ) * r ≤ (j : ℝ) + 1 := (Nat.lt_floor_add_one _).le
      have hj_r : (j : ℝ) ≤ (N : ℝ) - 1 := by rw [← hNm1_cast]; exact_mod_cast hj_le
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · let r₀ : ℝ := ((N : ℝ) - 1) / (N : ℝ)
    have hr₀ : r₀ ∈ Set.Ioc 0 1 :=
      ⟨div_pos (by linarith) hNpos, (div_le_one hNpos).mpr (by linarith)⟩
    have hpt := abs_finSeqCountIcc_div_sub_le_finStarDiscrepancy
      (L := uniformInteriorBlock N) hN1 hr₀
    have hall : finSeqCountIcc (uniformInteriorBlock N) (N - 1) r₀ = N - 1 := by
      rw [finSeqCountIcc_uniformInteriorBlock_eq_card_filter le_rfl,
        Finset.filter_true_of_mem fun j hj ↦ by
          rw [Finset.mem_Icc] at hj
          refine ⟨by positivity, div_le_div_of_nonneg_right ?_ hNpos.le⟩
          rw [← hNm1_cast]; exact_mod_cast hj.2]
      simp
    rw [hall, div_self hNm1_pos.ne'] at hpt
    have heq : |1 - r₀| = 1 / (N : ℝ) := by
      dsimp only [r₀]
      rw [show 1 - ((N : ℝ) - 1) / (N : ℝ) = 1 / (N : ℝ) by field_simp [hNpos.ne']; ring,
        abs_of_pos (by positivity)]
    linarith

/-- Upper bound $D_{N-1}^*(\{j/N\}_{j=1}^{N-1}) \le 1/(N - 1)$ for $N \ge 2$. -/
theorem finStarDiscrepancy_uniformInteriorBlock_le {N : ℕ} (hN : 2 ≤ N) :
    finStarDiscrepancy (uniformInteriorBlock N) (N - 1) ≤ 1 / ((N : ℝ) - 1) := by
  have hN_cast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [finStarDiscrepancy_uniformInteriorBlock hN]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- Exact unnormalized star discrepancy $(N - 1) D_{N-1}^*(\{j/N\}_{j=1}^{N-1}) = (N - 1)/N$ for
$N \ge 2$. -/
theorem mul_finStarDiscrepancy_uniformInteriorBlock_eq {N : ℕ} (hN : 2 ≤ N) :
    ((N - 1 : ℕ) : ℝ) * finStarDiscrepancy (uniformInteriorBlock N) (N - 1) =
      ((N : ℝ) - 1) / (N : ℝ) := by
  rw [finStarDiscrepancy_uniformInteriorBlock hN, Nat.cast_sub (by omega), Nat.cast_one]
  ring

/-- Uniform upper bound $(N - 1) D_{N-1}^*(\{j/N\}_{j=1}^{N-1}) \le 1$ for all
$N \in \mathbb{N}$. -/
theorem mul_finStarDiscrepancy_uniformInteriorBlock_le_one (N : ℕ) :
    ((N - 1 : ℕ) : ℝ) * finStarDiscrepancy (uniformInteriorBlock N) (N - 1) ≤ 1 := by
  by_cases hN : 2 ≤ N
  · rw [mul_finStarDiscrepancy_uniformInteriorBlock_eq hN]
    exact (div_le_one (by positivity)).mpr (by linarith)
  · have h0 : N - 1 = 0 := by omega
    simp [h0]

/-- Canonical representative $\overline{j} \in \{0, \dots, p - 1\}$ of $j^{-1} \pmod p$. -/
def modInvNatRep (p j : ℕ) : ℕ := ((j : ZMod p)⁻¹).val

theorem modInvNatRep_def (p j : ℕ) : modInvNatRep p j = ((j : ZMod p)⁻¹).val := rfl

private lemma modInvNatRep_involutive_on {p j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j)
    (hjp : j ≤ p - 1) : modInvNatRep p j ∈ Set.Icc 1 (p - 1) ∧
      modInvNatRep p (modInvNatRep p j) = j := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hjlt : j < p := by omega
  have hj_ne : (j : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hjlt
  have hinv_ne : (j : ZMod p)⁻¹ ≠ 0 := inv_ne_zero hj_ne
  have hval_pos : 1 ≤ ((j : ZMod p)⁻¹).val :=
    Nat.one_le_iff_ne_zero.mpr (by simpa [ZMod.val_eq_zero] using hinv_ne)
  have hval_lt : ((j : ZMod p)⁻¹).val < p := ZMod.val_lt _
  refine ⟨⟨hval_pos, ?_⟩, ?_⟩
  · rw [modInvNatRep_def]; omega
  · rw [modInvNatRep_def, modInvNatRep_def, ZMod.natCast_zmod_val, inv_inv,
      ZMod.val_natCast_of_lt hjlt]

/-- For prime $p$ and $j \in \{1, \dots, p - 1\}$, the modular inverse representative lies in
$\{1, \dots, p - 1\}$. -/
theorem modInvNatRep_mem_Icc {p j : ℕ} (hp : p.Prime) (hj : j ∈ Finset.Icc 1 (p - 1)) :
    modInvNatRep p j ∈ Finset.Icc 1 (p - 1) := by
  rw [Finset.mem_Icc] at hj ⊢
  exact (modInvNatRep_involutive_on hp hj.1 hj.2).1

/-- Modular inversion $j \mapsto \overline{j}$ restricts to a bijection on $\{1, \dots, p - 1\}$
for every prime $p$. -/
theorem bijOn_modInvNatRep {p : ℕ} (hp : p.Prime) :
    Set.BijOn (modInvNatRep p) (Set.Icc 1 (p - 1)) (Set.Icc 1 (p - 1)) := by
  refine ⟨fun j hj ↦ (modInvNatRep_involutive_on hp hj.1 hj.2).1,
    fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← (modInvNatRep_involutive_on hp hx.1 hx.2).2, hxy,
      (modInvNatRep_involutive_on hp hy.1 hy.2).2]
  · exact ⟨modInvNatRep p y, (modInvNatRep_involutive_on hp hy.1 hy.2).1,
      (modInvNatRep_involutive_on hp hy.1 hy.2).2⟩

/-- The $(p - 1)$-term prime-inverse block $E_p = \{\overline{j} / p\}_{j=1}^{p-1}$. -/
noncomputable def primeInvBlock (p : ℕ) : List ℝ :=
  (List.range (p - 1)).map fun i ↦ (modInvNatRep p (i + 1) : ℝ) / (p : ℝ)

theorem primeInvBlock_def (p : ℕ) :
    primeInvBlock p =
      (List.range (p - 1)).map fun i ↦ (modInvNatRep p (i + 1) : ℝ) / (p : ℝ) := rfl

@[simp] theorem length_primeInvBlock (p : ℕ) :
    (primeInvBlock p).length = p - 1 := by simp [primeInvBlock_def]

/-- Prefix count formula for `primeInvBlock p` as a filtered cardinality on $\{1, \dots, k\}$ for
$k \le p - 1$. -/
theorem finSeqCountIcc_primeInvBlock_eq_card_filter {p k : ℕ} (hk : k ≤ p - 1) (r : ℝ)
    [DecidablePred fun j : ℕ ↦ ((modInvNatRep p j : ℝ) / (p : ℝ)) ∈ Set.Icc 0 r] :
    finSeqCountIcc (primeInvBlock p) k r =
      ((Finset.Icc 1 k).filter fun j : ℕ ↦
        ((modInvNatRep p j : ℝ) / (p : ℝ)) ∈ Set.Icc 0 r).card :=
  finSeqCount_map_range_eq_card_filter (fun j : ℕ ↦ (modInvNatRep p j : ℝ) / (p : ℝ)) hk
    (Set.Icc 0 r)

/-- For prime $p$, the prime-inverse block $E_p$ is a permutation of `uniformInteriorBlock p`. -/
theorem primeInvBlock_perm_uniformInteriorBlock {p : ℕ} (hp : p.Prime) :
    (primeInvBlock p).Perm (uniformInteriorBlock p) := by
  have hbij := bijOn_modInvNatRep hp
  let L₁ : List ℕ := (List.range (p - 1)).map fun i ↦ modInvNatRep p (i + 1)
  let L₂ : List ℕ := (List.range (p - 1)).map fun i ↦ i + 1
  have hmem₂ (m : ℕ) : m ∈ L₂ ↔ m ∈ Set.Icc 1 (p - 1) := by
    simp only [L₂, List.mem_map, List.mem_range, Set.mem_Icc]
    exact ⟨by rintro ⟨i, hi, rfl⟩; omega, fun hm ↦ ⟨m - 1, by omega, by omega⟩⟩
  have hnodup₂ : L₂.Nodup := List.Nodup.map (fun _ _ h ↦ by omega) List.nodup_range
  have hL₁_eq : L₁ = L₂.map (modInvNatRep p) := by simp [L₁, L₂, List.map_map, Function.comp_def]
  have hnodup₁ : L₁.Nodup := by
    rw [hL₁_eq]
    exact List.Nodup.map_on
      (fun x hx y hy hxy ↦ hbij.injOn ((hmem₂ x).mp hx) ((hmem₂ y).mp hy) hxy) hnodup₂
  have hperm_nat : L₁.Perm L₂ := by
    rw [List.perm_ext_iff_of_nodup hnodup₁ hnodup₂]
    intro m; rw [hL₁_eq, List.mem_map, hmem₂]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact hbij.mapsTo ((hmem₂ x).mp hx),
      fun hm ↦ let ⟨x, hx, hxm⟩ := hbij.surjOn hm; ⟨x, (hmem₂ x).mpr hx, hxm⟩⟩
  have hmap₁ : L₁.map (fun m : ℕ ↦ (m : ℝ) / (p : ℝ)) = primeInvBlock p := by
    simp [L₁, primeInvBlock_def, List.map_map, Function.comp_def]
  have hmap₂ : L₂.map (fun m : ℕ ↦ (m : ℝ) / (p : ℝ)) = uniformInteriorBlock p := by
    simp [L₂, uniformInteriorBlock_def, List.map_map, Function.comp_def]
  exact hmap₁ ▸ hmap₂ ▸ hperm_nat.map fun m : ℕ ↦ (m : ℝ) / (p : ℝ)

/-- Exact unnormalized full-block star discrepancy $(p - 1) D_{p-1}^*(E_p) = (p - 1)/p$ for prime
$p$. -/
theorem mul_finStarDiscrepancy_primeInvBlock_eq {p : ℕ} (hp : p.Prime) :
    ((p - 1 : ℕ) : ℝ) * finStarDiscrepancy (primeInvBlock p) (p - 1) =
      ((p : ℝ) - 1) / (p : ℝ) := by
  have hperm := finStarDiscrepancy_perm_length (primeInvBlock_perm_uniformInteriorBlock hp)
  simp only [length_primeInvBlock, length_uniformInteriorBlock] at hperm
  rw [hperm, mul_finStarDiscrepancy_uniformInteriorBlock_eq hp.two_le]

/-- Upper bound $(p - 1) D_{p-1}^*(E_p) \le 1$ for prime $p$. -/
theorem mul_finStarDiscrepancy_primeInvBlock_le_one {p : ℕ} (hp : p.Prime) :
    ((p - 1 : ℕ) : ℝ) * finStarDiscrepancy (primeInvBlock p) (p - 1) ≤ 1 := by
  rw [mul_finStarDiscrepancy_primeInvBlock_eq hp]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  exact (div_le_one hp_pos).mpr (by linarith)

/-! ### 4. Motivating Rational Block Sequence $\omega = \{1/2, 1/3, 2/3, 1/4, 2/4, 3/4, \dots\}$ -/

/-- The $1$-indexed rational block sequence $\omega = \{1/2, 1/3, 2/3, 1/4, 2/4, 3/4, \dots\}$
formed by concatenating `uniformInteriorBlock 2 ++ uniformInteriorBlock 3 ++ ...` (with
$\omega(0) = 0$). -/
noncomputable def rationalBlockSeq (n : ℕ) : ℝ :=
  if n = 0 then 0
  else (((List.range n).map fun b ↦ uniformInteriorBlock (b + 2)).flatten).getD (n - 1) 0

theorem rationalBlockSeq_def (n : ℕ) :
    rationalBlockSeq n =
      if n = 0 then 0
      else (((List.range n).map fun b ↦ uniformInteriorBlock (b + 2)).flatten).getD (n - 1) 0 :=
  rfl

@[simp] theorem rationalBlockSeq_zero : rationalBlockSeq 0 = 0 := rfl

private lemma triangular_succ (b : ℕ) :
    (b + 1) * (b + 2) / 2 = b * (b + 1) / 2 + (b + 1) := by
  have h : (b + 1) * (b + 2) = b * (b + 1) + 2 * (b + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by omega)]

private lemma length_flatten_uniformInteriorBlock (B : ℕ) :
    (((List.range B).map fun b ↦ uniformInteriorBlock (b + 2)).flatten).length =
      B * (B + 1) / 2 := by
  induction B with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append, ih, length_uniformInteriorBlock,
      triangular_succ]; omega

private lemma flatten_uniformInteriorBlock_isPrefix {B M : ℕ} (hBM : B ≤ M) :
    (((List.range B).map fun b ↦ uniformInteriorBlock (b + 2)).flatten) <+:
      (((List.range M).map fun b ↦ uniformInteriorBlock (b + 2)).flatten) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hBM
  clear hBM
  induction d with
  | zero => exact List.prefix_refl _
  | succ k ih =>
    refine ih.trans ?_
    rw [Nat.add_succ, List.range_succ, List.map_append, List.flatten_append]
    exact List.prefix_append _ _

private lemma getD_of_isPrefix {L₁ L₂ : List ℝ} (h : L₁ <+: L₂) {i : ℕ} (hi : i < L₁.length) :
    L₁.getD i 0 = L₂.getD i 0 := by
  obtain ⟨t, rfl⟩ := h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma map_range_rationalBlockSeq_eq_take (M N : ℕ) (hN : N ≤ M * (M + 1) / 2) :
    (List.range N).map (fun i ↦ rationalBlockSeq (i + 1)) =
      (((List.range M).map fun b ↦ uniformInteriorBlock (b + 2)).flatten).take N := by
  let prefM := ((List.range M).map fun b ↦ uniformInteriorBlock (b + 2)).flatten
  have hlenM : prefM.length = M * (M + 1) / 2 := length_flatten_uniformInteriorBlock M
  apply List.ext_getElem
  · simp [prefM, hlenM, Nat.min_eq_left hN]
  · intro i hi₁ hi₂
    simp only [List.length_map, List.length_range] at hi₁
    have hi_ltM : i < prefM.length := hlenM ▸ hi₁.trans_le hN
    have hi_lt_self : i < (((List.range (i + 1)).map fun b ↦
        uniformInteriorBlock (b + 2)).flatten).length := by
      rw [length_flatten_uniformInteriorBlock, triangular_succ]; omega
    have hK₁ := flatten_uniformInteriorBlock_isPrefix (Nat.le_max_left (i + 1) M)
    have hK₂ := flatten_uniformInteriorBlock_isPrefix (Nat.le_max_right (i + 1) M)
    have heq_getD : rationalBlockSeq (i + 1) = prefM.getD i 0 := by
      have hne0 : i + 1 ≠ 0 := by omega
      simp only [rationalBlockSeq_def, hne0, ↓reduceIte, Nat.add_sub_cancel]
      exact (getD_of_isPrefix hK₁ hi_lt_self).trans (getD_of_isPrefix hK₂ hi_ltM).symm
    rw [List.getElem_map, List.getElem_range, heq_getD, List.getElem_take]
    simp [prefM, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_ltM]

/-- Prefix decomposition of $\omega_1, \dots, \omega_N$ into $B$ complete blocks followed by a
prefix of `uniformInteriorBlock (B + 2)` whenever $B(B + 1)/2 \le N < (B + 1)(B + 2)/2$. -/
theorem map_range_rationalBlockSeq_eq_append {N B : ℕ} (hlo : B * (B + 1) / 2 ≤ N)
    (hhi : N < (B + 1) * (B + 2) / 2) :
    (List.range N).map (fun i ↦ rationalBlockSeq (i + 1)) =
      ((List.range B).map fun b ↦ uniformInteriorBlock (b + 2)).flatten ++
        (uniformInteriorBlock (B + 2)).take (N - B * (B + 1) / 2) := by
  rw [map_range_rationalBlockSeq_eq_take (B + 1) N hhi.le, List.range_succ, List.map_append,
    List.map_singleton, List.flatten_append, List.flatten_singleton, List.take_append,
    length_flatten_uniformInteriorBlock, List.take_of_length_le (by
      rw [length_flatten_uniformInteriorBlock]; exact hlo)]

/-- Evaluation $\omega_1 = 1/2$. -/
theorem rationalBlockSeq_one : rationalBlockSeq 1 = 1 / 2 := by
  simp [rationalBlockSeq_def, uniformInteriorBlock_def]

/-- Evaluation $\omega_2 = 1/3$. -/
theorem rationalBlockSeq_two : rationalBlockSeq 2 = 1 / 3 := by
  have h := congrArg (fun L : List ℝ ↦ L.getD 1 0)
    (map_range_rationalBlockSeq_eq_take 2 2 (by norm_num))
  simp only [uniformInteriorBlock_def, List.range_succ] at h
  exact h.trans (by norm_num)

/-- Evaluation $\omega_3 = 2/3$. -/
theorem rationalBlockSeq_three : rationalBlockSeq 3 = 2 / 3 := by
  have h := congrArg (fun L : List ℝ ↦ L.getD 2 0)
    (map_range_rationalBlockSeq_eq_take 2 3 (by norm_num))
  simp only [uniformInteriorBlock_def, List.range_succ] at h
  exact h.trans (by norm_num)

/-- Evaluation $\omega_4 = 1/4$. -/
theorem rationalBlockSeq_four : rationalBlockSeq 4 = 1 / 4 := by
  have h := congrArg (fun L : List ℝ ↦ L.getD 3 0)
    (map_range_rationalBlockSeq_eq_take 3 4 (by norm_num))
  simp only [uniformInteriorBlock_def, List.range_succ] at h
  exact h.trans (by norm_num)

/-- Evaluation $\omega_5 = 2/4$. -/
theorem rationalBlockSeq_five : rationalBlockSeq 5 = 2 / 4 := by
  have h := congrArg (fun L : List ℝ ↦ L.getD 4 0)
    (map_range_rationalBlockSeq_eq_take 3 5 (by norm_num))
  simp only [uniformInteriorBlock_def, List.range_succ] at h
  exact h.trans (by norm_num)

/-- Evaluation $\omega_6 = 3/4$. -/
theorem rationalBlockSeq_six : rationalBlockSeq 6 = 3 / 4 := by
  have h := congrArg (fun L : List ℝ ↦ L.getD 5 0)
    (map_range_rationalBlockSeq_eq_take 3 6 (by norm_num))
  simp only [uniformInteriorBlock_def, List.range_succ] at h
  exact h.trans (by norm_num)

/-- Every term $\omega_n$ ($n \ge 1$) belongs to $[0, 1]$. -/
theorem rationalBlockSeq_mem_Icc {n : ℕ} (hn : 1 ≤ n) : rationalBlockSeq n ∈ Set.Icc 0 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hlen : m <
      (((List.range (1 + m)).map fun b ↦ uniformInteriorBlock (b + 2)).flatten).length := by
    rw [length_flatten_uniformInteriorBlock, show 1 + m = m + 1 by omega, triangular_succ]; omega
  set L := ((List.range (1 + m)).map fun b ↦ uniformInteriorBlock (b + 2)).flatten
  have hmem : L[m] ∈ L := List.getElem_mem hlen
  have heq : rationalBlockSeq (1 + m) = L[m] := by
    have hn0 : 1 + m ≠ 0 := by omega
    simp only [rationalBlockSeq_def, hn0, ↓reduceIte, show 1 + m - 1 = m by omega,
      List.getD_eq_getElem?_getD]
    exact congrArg (fun o : Option ℝ ↦ o.getD 0) (List.getElem?_eq_getElem hlen)
  rw [heq]
  obtain ⟨blk, hblk, hx⟩ := List.mem_flatten.mp hmem
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hblk
  obtain ⟨i, hi, hxi⟩ := List.mem_map.mp hx
  rw [List.mem_range] at hi; rw [← hxi]
  exact ⟨by positivity,
    (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : i + 1 ≤ b + 2))⟩

private lemma exists_triangular_interval (N : ℕ) :
    ∃ B : ℕ, B * (B + 1) / 2 ≤ N ∧ N < (B + 1) * (B + 2) / 2 := by
  induction N with
  | zero => exact ⟨0, by simp, by norm_num⟩
  | succ n ih =>
    obtain ⟨B, hlo, hhi⟩ := ih
    by_cases hlt : n + 1 < (B + 1) * (B + 2) / 2
    · exact ⟨B, by omega, hlt⟩
    · refine ⟨B + 1, show (B + 1) * (B + 2) / 2 ≤ n + 1 by omega, ?_⟩
      have htr : (B + 1 + 1) * (B + 1 + 2) / 2 = (B + 1) * (B + 2) / 2 + (B + 2) :=
        triangular_succ (B + 1)
      rw [htr]; omega

/-- Explicit upper bound $D_N^*(\omega) \le C \cdot N^{-1/2}$ for the rational block sequence
$\omega$. -/
theorem exists_starDiscrepancyIcc_rationalBlockSeq_le :
    ∃ C > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀,
      starDiscrepancyIcc rationalBlockSeq N ≤ C * (1 / Real.sqrt (N : ℝ)) := by
  refine ⟨5, by norm_num, 1, le_rfl, fun N hN ↦ ?_⟩
  obtain ⟨B, hlo, hhi⟩ := exists_triangular_interval N
  let k : ℕ := N - B * (B + 1) / 2
  let rem : List ℝ := (uniformInteriorBlock (B + 2)).take k
  have hk_le : k ≤ B + 1 := by
    have := triangular_succ B; omega
  have hrem_len : rem.length = k := by
    simp [rem, length_uniformInteriorBlock, Nat.min_eq_left hk_le]
  let full := ((List.range B).map fun b ↦ uniformInteriorBlock (b + 2)).flatten
  have hfull_len : full.length = B * (B + 1) / 2 := length_flatten_uniformInteriorBlock B
  have htot_len : (full ++ rem).length = N := by
    rw [List.length_append, hfull_len, hrem_len]; omega
  have hmul_le : (N : ℝ) * starDiscrepancyIcc rationalBlockSeq N ≤ 2 * (B : ℝ) + 1 := by
    rw [starDiscrepancyIcc_eq_finStarDiscrepancy, map_range_rationalBlockSeq_eq_append hlo hhi]
    change (N : ℝ) * finStarDiscrepancy (full ++ rem) N ≤ 2 * (B : ℝ) + 1
    rw [← htot_len]
    have h1 := mul_finStarDiscrepancy_append_le full rem
    have h2 : (full.length : ℝ) * finStarDiscrepancy full full.length ≤ (B : ℝ) := by
      refine (mul_finStarDiscrepancy_flatten_le _).trans ?_
      have hsum_le : ∀ m : ℕ,
          (((List.range m).map fun b ↦ uniformInteriorBlock (b + 2)).map
            fun ξ ↦ (ξ.length : ℝ) * finStarDiscrepancy ξ ξ.length).sum ≤ (m : ℝ) := by
        intro m; induction m with
        | zero => simp
        | succ j ih =>
          rw [List.range_succ, List.map_append, List.map_append, List.sum_append, Nat.cast_succ]
          simp only [List.map_singleton, List.sum_singleton, length_uniformInteriorBlock]
          have hblk := mul_finStarDiscrepancy_uniformInteriorBlock_le_one (j + 2)
          have hj1 : j + 2 - 1 = j + 1 := by omega
          rw [hj1] at hblk ⊢
          linarith
      exact hsum_le B
    have h3 : (rem.length : ℝ) * finStarDiscrepancy rem rem.length ≤ (B : ℝ) + 1 := by
      have hk_r : (rem.length : ℝ) ≤ (B : ℝ) + 1 := by exact_mod_cast (hrem_len ▸ hk_le)
      nlinarith [finStarDiscrepancy_le_one rem rem.length,
        finStarDiscrepancy_nonneg rem rem.length]
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
  have hsqrt_ge_one : 1 ≤ Real.sqrt (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [hsqrt_pos.le]
  have hB_le : (B : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    obtain ⟨m, hm⟩ := Nat.even_mul_succ_self B
    have hB2_nat : B * B ≤ 2 * N := by
      have : B * B ≤ B * (B + 1) := Nat.mul_le_mul_left B (Nat.le_succ B)
      omega
    have hB2 : (B : ℝ) * (B : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hB2_nat
    nlinarith [hsqrt_pos.le, Nat.cast_nonneg (α := ℝ) B, hsq]
  have h5 : (N : ℝ) * starDiscrepancyIcc rationalBlockSeq N ≤ 5 * Real.sqrt (N : ℝ) := by linarith
  rw [← mul_le_mul_iff_right₀ hNpos]
  refine h5.trans_eq ?_
  calc 5 * Real.sqrt (N : ℝ)
      = (Real.sqrt (N : ℝ) ^ 2) * (5 * (1 / Real.sqrt (N : ℝ))) := by
        field_simp [hsqrt_pos.ne']
    _ = (N : ℝ) * (5 * (1 / Real.sqrt (N : ℝ))) := by rw [hsq]

/-- Big-$O$ bound $D_N^*(\omega) = O(1 / \sqrt{N})$ as $N \to \infty$. -/
theorem starDiscrepancyIcc_rationalBlockSeq_isBigO :
    Asymptotics.IsBigO Filter.atTop (starDiscrepancyIcc rationalBlockSeq)
      (fun N : ℕ ↦ 1 / Real.sqrt (N : ℝ)) := by
  obtain ⟨C, _, N₀, _, hC⟩ := exists_starDiscrepancyIcc_rationalBlockSeq_le
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
  rw [Real.norm_of_nonneg (starDiscrepancyIcc_nonneg _ _),
    Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))]
  exact hC N hN

/-- The rational block sequence $\omega$ is equidistributed in $[0, 1]$. -/
theorem isEquidistributedUnitInterval_rationalBlockSeq :
    IsEquidistributedUnitInterval rationalBlockSeq := by
  rw [isEquidistributedUnitInterval_iff_tendsto_starDiscrepancyIcc]
  obtain ⟨C, _, N₀, _, hC⟩ := exists_starDiscrepancyIcc_rationalBlockSeq_le
  have htend_sqrt : Filter.Tendsto (fun N : ℕ ↦ C * (1 / Real.sqrt (N : ℝ)))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun N : ℕ ↦ (Real.sqrt (N : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [one_div] using hinv.const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_sqrt
    (Filter.Eventually.of_forall (starDiscrepancyIcc_nonneg rationalBlockSeq))
    (Filter.eventually_atTop.mpr ⟨N₀, hC⟩)

private lemma finSeqCountIcc_uniformInteriorBlock_half (d : ℕ) (hd : 2 ≤ d) :
    ((d - 1 : ℕ) : ℝ) / 2 ≤
      (finSeqCountIcc (uniformInteriorBlock d) (d - 1) (1 / 2) : ℝ) := by
  classical
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  rw [finSeqCountIcc_uniformInteriorBlock_eq_card_filter le_rfl]
  have hfilt : ((Finset.Icc 1 (d - 1)).filter fun j : ℕ ↦ ((j : ℝ) / (d : ℝ)) ∈ Set.Icc 0 (1 / 2)) =
      Finset.Icc 1 (d / 2) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_Icc]
    constructor
    · rintro ⟨⟨hj1, _⟩, _, hle⟩
      have h2j : (2 : ℝ) * (j : ℝ) ≤ (d : ℝ) := by linarith [(div_le_iff₀ hdpos).mp hle]
      have h2j_nat : 2 * j ≤ d := by exact_mod_cast h2j
      exact ⟨hj1, by omega⟩
    · rintro ⟨hj1, hjd⟩
      refine ⟨⟨hj1, by omega⟩, by positivity, (div_le_iff₀ hdpos).mpr ?_⟩
      have h2j_nat : 2 * j ≤ d := by omega
      have h2j : (2 : ℝ) * (j : ℝ) ≤ (d : ℝ) := by exact_mod_cast h2j_nat
      linarith
  rw [hfilt, Nat.card_Icc]
  have hnat : d - 1 ≤ 2 * (d / 2 + 1 - 1) := by omega
  have hr : ((d - 1 : ℕ) : ℝ) ≤ 2 * ((d / 2 + 1 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith

/-- Sharpness of the $N^{-1/2}$ rate for $\omega$: there exists $c > 0$ such that
$D_N^*(\omega) > c / \sqrt{N}$ for infinitely many $N \in \mathbb{N}$. -/
theorem exists_frequently_gt_starDiscrepancyIcc_rationalBlockSeq :
    ∃ c > 0, ∃ᶠ N : ℕ in Filter.atTop,
      c / Real.sqrt (N : ℝ) < starDiscrepancyIcc rationalBlockSeq N := by
  classical
  refine ⟨1 / 8, by norm_num, Filter.frequently_atTop.mpr fun M ↦ ?_⟩
  let m : ℕ := max M 2
  have hm2 : 2 ≤ m := le_max_right M 2
  let B : ℕ := 2 * m - 2
  let N : ℕ := B * (B + 1) / 2 + m
  have hN_ge_M : M ≤ N := (le_max_left M 2).trans (Nat.le_add_left m _)
  have hN1 : 1 ≤ N := by omega
  have hlo : B * (B + 1) / 2 ≤ N := Nat.le_add_right _ _
  have hhi : N < (B + 1) * (B + 2) / 2 := by
    rw [triangular_succ B]; omega
  refine ⟨N, hN_ge_M, ?_⟩
  have hfull_half : ∀ k : ℕ, (((k * (k + 1) / 2 : ℕ) : ℝ) / 2) ≤
      (finSeqCount (((List.range k).map fun b ↦ uniformInteriorBlock (b + 2)).flatten)
        (((List.range k).map fun b ↦ uniformInteriorBlock (b + 2)).flatten).length
        (Set.Icc 0 (1 / 2)) : ℝ) := by
    intro k; induction k with
    | zero => simp
    | succ j ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, finSeqCount_append, Nat.cast_add, length_uniformInteriorBlock]
      have hblk := finSeqCountIcc_uniformInteriorBlock_half (j + 2) (by omega)
      have hj1 : j + 2 - 1 = j + 1 := by omega
      rw [finSeqCountIcc_def, hj1] at hblk
      rw [hj1, triangular_succ j, Nat.cast_add]; linarith
  have hB2 : B + 2 = 2 * m := by omega
  have hrem_cnt : finSeqCount ((uniformInteriorBlock (B + 2)).take m) m (Set.Icc 0 (1 / 2)) =
      m := by
    rw [finSeqCount_take, hB2, ← finSeqCountIcc_def,
      finSeqCountIcc_uniformInteriorBlock_eq_card_filter (by omega),
      Finset.filter_true_of_mem fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        have hmpos : (0 : ℝ) < (2 * m : ℕ) := by positivity
        refine ⟨by positivity, (div_le_iff₀ hmpos).mpr ?_⟩
        have h2j : 2 * j ≤ 2 * m := by omega
        have h2j_r : (2 : ℝ) * (j : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast h2j
        linarith]
    simp [Nat.card_Icc]
  have hrem_len : ((uniformInteriorBlock (B + 2)).take m).length = m := by
    simp [length_uniformInteriorBlock, hB2, Nat.min_eq_left (show m ≤ 2 * m - 1 by omega)]
  have htot_cnt : (N : ℝ) / 2 + (m : ℝ) / 2 ≤
      (seqCountIcc rationalBlockSeq N (1 / 2) : ℝ) := by
    rw [seqCountIcc_def, seqCount_eq_finSeqCount_map_range,
      map_range_rationalBlockSeq_eq_append hlo hhi]
    have hlen_app : (((List.range B).map fun b ↦ uniformInteriorBlock (b + 2)).flatten ++
        (uniformInteriorBlock (B + 2)).take m).length = N := by
      rw [List.length_append, length_flatten_uniformInteriorBlock, hrem_len]
    have hsub_eq : N - B * (B + 1) / 2 = m := by omega
    rw [hsub_eq, ← hlen_app, finSeqCount_append, hlen_app, hrem_len, hrem_cnt]
    push_cast
    have hN_cast : (N : ℝ) = ((B * (B + 1) / 2 : ℕ) : ℝ) + (m : ℝ) := by
      dsimp only [N]; push_cast; rfl
    linarith [hfull_half B, hN_cast]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hpt := abs_seqCountIcc_div_sub_le_starDiscrepancyIcc (ξ := rationalBlockSeq) hN1
    (r := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hdiv_ge : (m : ℝ) / (2 * (N : ℝ)) ≤
      (seqCountIcc rationalBlockSeq N (1 / 2) : ℝ) / (N : ℝ) - 1 / 2 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hNpos]
    have : ((m : ℝ) / (2 * (N : ℝ)) + 1 / 2) * (N : ℝ) = (N : ℝ) / 2 + (m : ℝ) / 2 := by
      field_simp [hNpos.ne']; ring
    linarith
  have hm_div_le : (m : ℝ) / (2 * (N : ℝ)) ≤ starDiscrepancyIcc rationalBlockSeq N := by
    refine (hdiv_ge.trans (le_abs_self _)).trans hpt
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hN_lt_4m2 : N < 4 * (m * m) := by
    have hBB : B * (B + 1) ≤ (2 * m) * (2 * m) := Nat.mul_le_mul (by omega) (by omega)
    have hBB_div : B * (B + 1) / 2 ≤ 2 * (m * m) := by
      have hdiv := Nat.div_le_div_right (c := 2) hBB
      have heq : (2 * m) * (2 * m) = 2 * (2 * (m * m)) := by ring
      rw [heq, Nat.mul_div_right _ (by omega)] at hdiv
      exact hdiv
    have hm_lt : m < 2 * (m * m) := by nlinarith
    dsimp only [N]; omega
  have hsqrt_lt : Real.sqrt (N : ℝ) < 2 * (m : ℝ) := by
    have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
    have hlt_r : (N : ℝ) < 4 * ((m : ℝ) * (m : ℝ)) := by exact_mod_cast hN_lt_4m2
    nlinarith [hsqrt_pos.le, show (0 : ℝ) < (m : ℝ) by positivity]
  have hstrict : (1 / 8 : ℝ) / Real.sqrt (N : ℝ) < (m : ℝ) / (2 * (N : ℝ)) := by
    rw [div_lt_div_iff₀ hsqrt_pos (by positivity)]
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    nlinarith
  exact hstrict.trans_le hm_div_le

end Papers.arxiv_2107_13086
