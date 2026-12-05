module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongyang Chen, Tomasz Kania, Yingbin Ruan,
   "Quantifying properties ($K$) and ($\mu^{s}$)", arXiv:2102.00857,
   https://arxiv.org/abs/2102.00857. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00857.SequenceAPIs

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Basic APIs for `ca_{ρ*}`, `α`, `β`, and `cα`

Provides nonnegativity, upper bounds, witness-extraction, subadditivity, scaling, and
zero-characterization APIs for the Mackey and weak-nullity defects `caRhoStar`, `alpha`, `beta`,
and `cAlpha`.

## Source correspondence

- `main.tex:213-217`: `caRhoStar`, `alpha`, `beta`.
- `main.tex:567-570`: `cAlpha`.
-/

public section

noncomputable section

open Bornology Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2102_00857

section CaRhoStarProps

open scoped Pointwise

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma caRhoStar_range_bddBelow (f : ℕ → StrongDual 𝕜 X) (K : Set X) :
    BddBelow (Set.range fun n : ℕ ↦
      ⨆ p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l }, supEvalOn 𝕜 (f p.1.1 - f p.2.1) K) :=
  ⟨0, fun _ ⟨_, hn⟩ ↦ hn ▸ Real.iSup_nonneg fun _ ↦ supEvalOn_nonneg _ _⟩

/-- `caRhoStar 𝕜 f` is always nonnegative. -/
theorem caRhoStar_nonneg (f : ℕ → StrongDual 𝕜 X) : 0 ≤ caRhoStar 𝕜 f := by
  rw [caRhoStar_def]
  exact Real.sSup_nonneg fun r ⟨_, _, hr⟩ ↦ hr ▸ Real.iInf_nonneg fun _ ↦
    Real.iSup_nonneg fun _ ↦ supEvalOn_nonneg _ _

/-- Upper bound `caRhoStar 𝕜 f ≤ 2 * M` when `∀ n, ‖f n‖ ≤ M`. -/
theorem caRhoStar_le_two_mul {f : ℕ → StrongDual 𝕜 X} {M : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ M) : caRhoStar 𝕜 f ≤ 2 * M := by
  rw [caRhoStar_def]
  refine csSup_le ?_ ?_
  · refine ⟨0, {0}, singleton_zero_mem_weaklyCompactUnitBallFamily 𝕜 X, ?_⟩
    simp only [supEvalOn_singleton_zero, ciSup_const, ciInf_const]
  · rintro _ ⟨K, hK, rfl⟩
    rw [mem_weaklyCompactUnitBallFamily_iff] at hK
    refine (ciInf_le (caRhoStar_range_bddBelow f K) 0).trans ?_
    have : Nonempty ({ k : ℕ // 0 ≤ k } × { l : ℕ // 0 ≤ l }) := ⟨⟨⟨0, le_rfl⟩, ⟨0, le_rfl⟩⟩⟩
    exact ciSup_le fun p ↦ (supEvalOn_le_norm _ hK.1).trans
      ((norm_sub_le _ _).trans (by linarith [hf p.1.1, hf p.2.1]))

/-- Upper bound on `caRhoStar 𝕜 f` from uniform bounds on each `K ∈ ℱ_X`. -/
theorem caRhoStar_le_of_forall {f : ℕ → StrongDual 𝕜 X} {c : ℝ}
    (h : ∀ K ∈ WeaklyCompactUnitBallFamily 𝕜 X,
      ∃ n : ℕ, ∀ k l : ℕ, n ≤ k → n ≤ l → supEvalOn 𝕜 (f k - f l) K ≤ c) :
    caRhoStar 𝕜 f ≤ c := by
  rw [caRhoStar_def]
  refine csSup_le ⟨0, {0}, singleton_zero_mem_weaklyCompactUnitBallFamily 𝕜 X, by simp⟩ ?_
  rintro _ ⟨K, hK, rfl⟩
  obtain ⟨n, hn⟩ := h K hK
  refine (ciInf_le (caRhoStar_range_bddBelow f K) n).trans ?_
  have : Nonempty ({ k : ℕ // n ≤ k } × { l : ℕ // n ≤ l }) := ⟨⟨⟨n, le_rfl⟩, ⟨n, le_rfl⟩⟩⟩
  exact ciSup_le fun p ↦ hn p.1.1 p.2.1 p.1.2 p.2.2

/-- Extracting an index bound from `caRhoStar 𝕜 f < c` for a bounded sequence. -/
theorem exists_supEvalOn_sub_lt_of_caRhoStar_lt {f : ℕ → StrongDual 𝕜 X} {M c : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ M) (hc : caRhoStar 𝕜 f < c)
    {K : Set X} (hK : K ∈ WeaklyCompactUnitBallFamily 𝕜 X) :
    ∃ n : ℕ, ∀ k l : ℕ, n ≤ k → n ≤ l → supEvalOn 𝕜 (f k - f l) K < c := by
  have hle : (⨅ n : ℕ, ⨆ p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l },
      supEvalOn 𝕜 (f p.1.1 - f p.2.1) K) ≤ caRhoStar 𝕜 f := by
    rw [caRhoStar_def]
    refine le_csSup ?_ ⟨K, hK, rfl⟩
    refine ⟨2 * max M 0, ?_⟩
    rintro _ ⟨K', hK', rfl⟩
    rw [mem_weaklyCompactUnitBallFamily_iff] at hK'
    refine (ciInf_le (caRhoStar_range_bddBelow f K') 0).trans ?_
    have : Nonempty ({ k : ℕ // 0 ≤ k } × { l : ℕ // 0 ≤ l }) := ⟨⟨⟨0, le_rfl⟩, ⟨0, le_rfl⟩⟩⟩
    exact ciSup_le fun p ↦ (supEvalOn_le_norm _ hK'.1).trans ((norm_sub_le _ _).trans
      (by linarith [(hf p.1.1).trans (le_max_left M 0), (hf p.2.1).trans (le_max_left M 0)]))
  have hlt : (⨅ n : ℕ, ⨆ p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l },
      supEvalOn 𝕜 (f p.1.1 - f p.2.1) K) < c := hle.trans_lt hc
  rw [ciInf_lt_iff (caRhoStar_range_bddBelow f K)] at hlt
  obtain ⟨n, hn⟩ := hlt
  refine ⟨n, fun k l hk hl ↦ ?_⟩
  rw [mem_weaklyCompactUnitBallFamily_iff] at hK
  have hbdd : BddAbove (Set.range fun p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l } ↦
      supEvalOn 𝕜 (f p.1.1 - f p.2.1) K) :=
    ⟨2 * max M 0, fun _ ⟨p, hp⟩ ↦ hp ▸ (supEvalOn_le_norm _ hK.1).trans ((norm_sub_le _ _).trans
      (by linarith [(hf p.1.1).trans (le_max_left M 0), (hf p.2.1).trans (le_max_left M 0)]))⟩
  exact (le_ciSup hbdd (⟨k, hk⟩, ⟨l, hl⟩)).trans_lt hn

/-- Scalar scaling of `caRhoStar`. -/
theorem caRhoStar_smul (c : 𝕜) (f : ℕ → StrongDual 𝕜 X) :
    caRhoStar 𝕜 (fun n ↦ c • f n) = ‖c‖ * caRhoStar 𝕜 f := by
  rcases eq_or_ne c 0 with rfl | hc
  · refine le_antisymm ?_ (by simp [caRhoStar_nonneg])
    rw [caRhoStar_def, norm_zero, zero_mul]
    refine Real.sSup_nonpos ?_
    rintro _ ⟨K, _, rfl⟩
    have h0 : supEvalOn 𝕜 (0 : StrongDual 𝕜 X) K = 0 := by
      rw [supEvalOn_def]
      exact le_antisymm (Real.sSup_nonpos fun _ ⟨_, _, hx⟩ ↦ by simpa using hx.ge)
        (Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ by simpa using hx.le)
    simp [h0]
  have hpos : (0 : ℝ) < ‖c‖ := norm_pos_iff.mpr hc
  have hcon (K : Set X) :
      (⨅ n : ℕ, ⨆ p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l },
          supEvalOn 𝕜 (c • f p.1.1 - c • f p.2.1) K) =
        ‖c‖ * ⨅ n : ℕ, ⨆ p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l },
          supEvalOn 𝕜 (f p.1.1 - f p.2.1) K := by
    have hin (n : ℕ) : (⨆ p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l },
          supEvalOn 𝕜 (c • f p.1.1 - c • f p.2.1) K) =
        ‖c‖ * ⨆ p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l },
          supEvalOn 𝕜 (f p.1.1 - f p.2.1) K := by
      have hterm (p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l }) :
          supEvalOn 𝕜 (c • f p.1.1 - c • f p.2.1) K =
            ‖c‖ * supEvalOn 𝕜 (f p.1.1 - f p.2.1) K := by
        rw [← smul_sub, supEvalOn_smul]
      simp_rw [hterm]
      have : Nonempty ({ k : ℕ // n ≤ k } × { l : ℕ // n ≤ l }) := ⟨⟨⟨n, le_rfl⟩, ⟨n, le_rfl⟩⟩⟩
      by_cases hbdd : BddAbove (Set.range fun p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l } ↦
          supEvalOn 𝕜 (f p.1.1 - f p.2.1) K)
      · exact (Real.mul_iSup_of_nonneg hpos.le _).symm
      · have hbdd' : ¬ BddAbove (Set.range fun p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l } ↦
            ‖c‖ * supEvalOn 𝕜 (f p.1.1 - f p.2.1) K) := by
          intro ⟨B, hB⟩
          refine hbdd ⟨B / ‖c‖, fun r ⟨p, hp⟩ ↦ ?_⟩
          have hp' : ‖c‖ * supEvalOn 𝕜 (f p.1.1 - f p.2.1) K ≤ B := hB ⟨p, rfl⟩
          rw [← hp]
          exact (le_div_iff₀ hpos).mpr (by linarith)
        rw [Real.iSup_of_not_bddAbove hbdd, Real.iSup_of_not_bddAbove hbdd', mul_zero]
    simp_rw [hin]
    exact (Real.mul_iInf_of_nonneg hpos.le _).symm
  rw [caRhoStar_def, caRhoStar_def]
  have himg : { r : ℝ | ∃ K ∈ WeaklyCompactUnitBallFamily 𝕜 X,
      r = ⨅ n : ℕ, ⨆ p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l },
        supEvalOn 𝕜 (c • f p.1.1 - c • f p.2.1) K } =
      ‖c‖ • { r : ℝ | ∃ K ∈ WeaklyCompactUnitBallFamily 𝕜 X,
        r = ⨅ n : ℕ, ⨆ p : { k : ℕ // n ≤ k } × { l : ℕ // n ≤ l },
          supEvalOn 𝕜 (f p.1.1 - f p.2.1) K } := by
    ext r
    simp only [mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨K, hK, rfl⟩
      exact ⟨_, ⟨K, hK, rfl⟩, (hcon K).symm⟩
    · rintro ⟨_, ⟨K, hK, rfl⟩, rfl⟩
      exact ⟨K, hK, (hcon K).symm⟩
  rw [himg, Real.sSup_smul_of_nonneg hpos.le, smul_eq_mul]

/-- `caRhoStar 𝕜 f ≤ ca f` for bounded sequences. -/
theorem caRhoStar_le_ca {f : ℕ → StrongDual 𝕜 X} {M : ℝ} (hf : ∀ n, ‖f n‖ ≤ M) :
    caRhoStar 𝕜 f ≤ ca f := by
  rw [caRhoStar_def, ca_def]
  refine csSup_le ⟨0, {0}, singleton_zero_mem_weaklyCompactUnitBallFamily 𝕜 X, by simp⟩ ?_
  rintro _ ⟨K, hK, rfl⟩
  rw [mem_weaklyCompactUnitBallFamily_iff] at hK
  refine ciInf_mono (caRhoStar_range_bddBelow f K) fun n ↦ ?_
  have : Nonempty ({ k : ℕ // n ≤ k } × { l : ℕ // n ≤ l }) := ⟨⟨⟨n, le_rfl⟩, ⟨n, le_rfl⟩⟩⟩
  refine ciSup_mono ⟨2 * M, fun _ ⟨p, hp⟩ ↦ hp ▸ (norm_sub_le _ _).trans
    (by linarith [hf p.1.1, hf p.2.1])⟩ fun p ↦ supEvalOn_le_norm _ hK.1

end CaRhoStarProps

section AlphaProps

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma isBoundedUnder_supEvalOn {f : ℕ → StrongDual 𝕜 X} {M : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ M) {K : Set X} (hK : K ⊆ Metric.closedBall (0 : X) 1) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ supEvalOn 𝕜 (f n) K) :=
  ⟨M, eventually_atTop.mpr ⟨0, fun n _ ↦ (supEvalOn_le_norm (f n) hK).trans (hf n)⟩⟩

private lemma isCoboundedUnder_supEvalOn (f : ℕ → StrongDual 𝕜 X) (K : Set X) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ supEvalOn 𝕜 (f n) K) :=
  isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ supEvalOn_nonneg _ _)

private lemma isBoundedUnder_ge_supEvalOn (f : ℕ → StrongDual 𝕜 X) (K : Set X) :
    IsBoundedUnder (· ≥ ·) atTop (fun n ↦ supEvalOn 𝕜 (f n) K) :=
  ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦ supEvalOn_nonneg (f n) K)⟩

private lemma bddAbove_alpha_set {f : ℕ → StrongDual 𝕜 X} {M : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ M) :
    BddAbove { r : ℝ | ∃ K ∈ WeaklyCompactUnitBallFamily 𝕜 X,
      r = Filter.limsup (fun n ↦ supEvalOn 𝕜 (f n) K) atTop } := by
  refine ⟨M, ?_⟩
  rintro _ ⟨K, hK, rfl⟩
  rw [mem_weaklyCompactUnitBallFamily_iff] at hK
  exact Filter.limsup_le_of_le (isCoboundedUnder_supEvalOn f K)
    (Eventually.of_forall fun n ↦ (supEvalOn_le_norm (f n) hK.1).trans (hf n))

/-- `alpha 𝕜 f` is always nonnegative. -/
theorem alpha_nonneg (f : ℕ → StrongDual 𝕜 X) : 0 ≤ alpha 𝕜 f := by
  rw [alpha_def]
  by_cases hbdd : BddAbove { r : ℝ | ∃ K ∈ WeaklyCompactUnitBallFamily 𝕜 X,
      r = Filter.limsup (fun n ↦ supEvalOn 𝕜 (f n) K) atTop }
  · refine le_csSup hbdd ⟨{0}, singleton_zero_mem_weaklyCompactUnitBallFamily 𝕜 X, ?_⟩
    simp [supEvalOn_singleton_zero]
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Upper bound `alpha 𝕜 f ≤ M` when `∀ n, ‖f n‖ ≤ M`. -/
theorem alpha_le {f : ℕ → StrongDual 𝕜 X} {M : ℝ} (hf : ∀ n, ‖f n‖ ≤ M) :
    alpha 𝕜 f ≤ M := by
  rw [alpha_def]
  refine csSup_le ⟨0, {0}, singleton_zero_mem_weaklyCompactUnitBallFamily 𝕜 X, by simp⟩ ?_
  rintro _ ⟨K, hK, rfl⟩
  rw [mem_weaklyCompactUnitBallFamily_iff] at hK
  exact Filter.limsup_le_of_le (isCoboundedUnder_supEvalOn f K)
    (Eventually.of_forall fun n ↦ (supEvalOn_le_norm (f n) hK.1).trans (hf n))

/-- Upper bound on `alpha 𝕜 f` from uniform bounds on each `K ∈ ℱ_X`. -/
theorem alpha_le_of_forall {f : ℕ → StrongDual 𝕜 X} {c : ℝ}
    (h : ∀ K ∈ WeaklyCompactUnitBallFamily 𝕜 X,
      Filter.limsup (fun n ↦ supEvalOn 𝕜 (f n) K) atTop ≤ c) : alpha 𝕜 f ≤ c := by
  rw [alpha_def]
  refine csSup_le ⟨0, {0}, singleton_zero_mem_weaklyCompactUnitBallFamily 𝕜 X, by simp⟩ ?_
  rintro _ ⟨K, hK, rfl⟩
  exact h K hK

/-- Characterization of `alpha 𝕜 f ≤ c` for bounded `f`. -/
theorem alpha_le_iff {f : ℕ → StrongDual 𝕜 X} {M c : ℝ} (hf : ∀ n, ‖f n‖ ≤ M) :
    alpha 𝕜 f ≤ c ↔
      ∀ K ∈ WeaklyCompactUnitBallFamily 𝕜 X,
        Filter.limsup (fun n ↦ supEvalOn 𝕜 (f n) K) atTop ≤ c := by
  refine ⟨fun h K hK ↦ ?_, alpha_le_of_forall⟩
  rw [alpha_def] at h
  exact (le_csSup (bddAbove_alpha_set hf) ⟨K, hK, rfl⟩).trans h

/-- Extracting `K ∈ ℱ_X` and subsequence witness from `c < alpha 𝕜 f` for bounded `f`. -/
theorem exists_mem_weaklyCompactUnitBallFamily_of_lt_alpha {f : ℕ → StrongDual 𝕜 X}
    {M c : ℝ} (hf : ∀ n, ‖f n‖ ≤ M) (hc : c < alpha 𝕜 f) :
    ∃ K ∈ WeaklyCompactUnitBallFamily 𝕜 X,
      c < Filter.limsup (fun n ↦ supEvalOn 𝕜 (f n) K) atTop := by
  rw [alpha_def] at hc
  obtain ⟨_, ⟨K, hK, rfl⟩, hlt⟩ := (lt_csSup_iff (bddAbove_alpha_set hf)
    ⟨0, {0}, singleton_zero_mem_weaklyCompactUnitBallFamily 𝕜 X, by simp⟩).mp hc
  exact ⟨K, hK, hlt⟩

/-- `alpha` is bounded above by `limsup ‖f n‖`. -/
theorem alpha_le_limsup_norm {f : ℕ → StrongDual 𝕜 X} {M : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ M) :
    alpha 𝕜 f ≤ Filter.limsup (fun n ↦ ‖f n‖) atTop := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖f n‖) :=
    ⟨M, eventually_map.mpr (Eventually.of_forall hf)⟩
  refine alpha_le_of_forall fun K hK ↦ ?_
  rw [mem_weaklyCompactUnitBallFamily_iff] at hK
  exact Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ supEvalOn_le_norm (f n) hK.1)
    (isCoboundedUnder_supEvalOn f K) hbdd

/-- `alpha` is nonincreasing on subsequences of bounded sequences. -/
theorem alpha_subseq_le {f g : ℕ → StrongDual 𝕜 X} (hfg : Subseq f g) {M : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ M) : alpha 𝕜 g ≤ alpha 𝕜 f := by
  rw [subseq_iff] at hfg
  rcases hfg with ⟨φ, hφ, rfl⟩
  refine alpha_le_of_forall fun K hK ↦ ?_
  have hK' := (mem_weaklyCompactUnitBallFamily_iff (𝕜 := 𝕜)).mp hK
  calc
    Filter.limsup (fun n ↦ supEvalOn 𝕜 (f (φ n)) K) atTop
      ≤ Filter.limsup (fun n ↦ supEvalOn 𝕜 (f n) K) atTop := by
        rw [Filter.limsup_eq, Filter.limsup_eq]
        refine csInf_le_csInf ⟨0, fun b hb ↦ ?_⟩
          (isBoundedUnder_supEvalOn hf hK'.1)
          (fun a ha ↦ hφ.tendsto_atTop.eventually ha)
        obtain ⟨n, hn⟩ := hb.exists
        exact (supEvalOn_nonneg _ _).trans hn
    _ ≤ alpha 𝕜 f := by
        rw [alpha_def]
        exact le_csSup (bddAbove_alpha_set hf) ⟨K, hK, rfl⟩

/-- Subadditivity of `alpha` for bounded sequences. -/
theorem alpha_add_le {f g : ℕ → StrongDual 𝕜 X} {Mf Mg : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ Mf) (hg : ∀ n, ‖g n‖ ≤ Mg) :
    alpha 𝕜 (fun n ↦ f n + g n) ≤ alpha 𝕜 f + alpha 𝕜 g := by
  refine alpha_le_of_forall fun K hK ↦ ?_
  have hK' := (mem_weaklyCompactUnitBallFamily_iff (𝕜 := 𝕜)).mp hK
  have h1 : Filter.limsup (fun n ↦ supEvalOn 𝕜 (f n + g n) K) atTop ≤
      Filter.limsup (fun n ↦ supEvalOn 𝕜 (f n) K + supEvalOn 𝕜 (g n) K) atTop :=
    Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ supEvalOn_add_le (f n) (g n) hK'.1)
      (isCoboundedUnder_supEvalOn (fun n ↦ f n + g n) K)
      ⟨Mf + Mg, eventually_map.mpr (Eventually.of_forall fun n ↦
        add_le_add ((supEvalOn_le_norm (f n) hK'.1).trans (hf n))
          ((supEvalOn_le_norm (g n) hK'.1).trans (hg n)))⟩
  have h2 : Filter.limsup (fun n ↦ supEvalOn 𝕜 (f n) K + supEvalOn 𝕜 (g n) K) atTop ≤
      Filter.limsup (fun n ↦ supEvalOn 𝕜 (f n) K) atTop +
        Filter.limsup (fun n ↦ supEvalOn 𝕜 (g n) K) atTop :=
    _root_.limsup_add_le (isBoundedUnder_ge_supEvalOn f K) (isBoundedUnder_supEvalOn hf hK'.1)
      (isCoboundedUnder_supEvalOn g K) (isBoundedUnder_supEvalOn hg hK'.1)
  have hfa : Filter.limsup (fun n ↦ supEvalOn 𝕜 (f n) K) atTop ≤ alpha 𝕜 f := by
    rw [alpha_def]
    exact le_csSup (bddAbove_alpha_set hf) ⟨K, hK, rfl⟩
  have hga : Filter.limsup (fun n ↦ supEvalOn 𝕜 (g n) K) atTop ≤ alpha 𝕜 g := by
    rw [alpha_def]
    exact le_csSup (bddAbove_alpha_set hg) ⟨K, hK, rfl⟩
  exact h1.trans (h2.trans (add_le_add hfa hga))

/-- Scalar homogeneity of `alpha`. -/
theorem alpha_smul (c : 𝕜) {f : ℕ → StrongDual 𝕜 X} {M : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ M) : alpha 𝕜 (fun n ↦ c • f n) = ‖c‖ * alpha 𝕜 f := by
  rcases eq_or_ne c 0 with rfl | hc
  · refine le_antisymm ?_ (by simp [alpha_nonneg])
    rw [alpha_def, norm_zero, zero_mul]
    refine Real.sSup_nonpos ?_
    rintro _ ⟨K, _, rfl⟩
    have h0 : supEvalOn 𝕜 (0 : StrongDual 𝕜 X) K = 0 := by
      rw [supEvalOn_def]
      exact le_antisymm (Real.sSup_nonpos fun _ ⟨_, _, hx⟩ ↦ by simpa using hx.ge)
        (Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ by simpa using hx.le)
    simp [h0]
  have hpos : (0 : ℝ) < ‖c‖ := norm_pos_iff.mpr hc
  have hlim (K : Set X) (hK : K ∈ WeaklyCompactUnitBallFamily 𝕜 X) :
      Filter.limsup (fun n ↦ supEvalOn 𝕜 (c • f n) K) atTop =
        ‖c‖ * Filter.limsup (fun n ↦ supEvalOn 𝕜 (f n) K) atTop := by
    have hK' := (mem_weaklyCompactUnitBallFamily_iff (𝕜 := 𝕜)).mp hK
    simp_rw [supEvalOn_smul]
    exact (Monotone.map_limsSup_of_continuousAt
      (F := atTop.map fun n ↦ supEvalOn 𝕜 (f n) K)
      (f := fun r : ℝ ↦ ‖c‖ * r) (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hpos.le)
      (continuous_const_mul ‖c‖).continuousAt
      (isBoundedUnder_supEvalOn hf hK'.1) (isCoboundedUnder_supEvalOn f K)).symm
  refine le_antisymm ?_ ?_
  · refine alpha_le_of_forall fun K hK ↦ ?_
    rw [hlim K hK]
    have hle : Filter.limsup (fun n ↦ supEvalOn 𝕜 (f n) K) atTop ≤ alpha 𝕜 f := by
      rw [alpha_def]
      exact le_csSup (bddAbove_alpha_set hf) ⟨K, hK, rfl⟩
    exact mul_le_mul_of_nonneg_left hle hpos.le
  · refine (le_div_iff₀' hpos).mp ?_
    refine alpha_le_of_forall fun K hK ↦ ?_
    rw [le_div_iff₀' hpos, ← hlim K hK, alpha_def]
    refine le_csSup (bddAbove_alpha_set (M := ‖c‖ * M) fun n ↦ ?_) ⟨K, hK, rfl⟩
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hf n) hpos.le

/-- `alpha 𝕜 f = 0` iff for every `K ∈ ℱ_X`, `supEvalOn 𝕜 (f n) K → 0`. -/
theorem alpha_eq_zero_iff {f : ℕ → StrongDual 𝕜 X} {M : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ M) :
    alpha 𝕜 f = 0 ↔
      ∀ K ∈ WeaklyCompactUnitBallFamily 𝕜 X,
        Tendsto (fun n ↦ supEvalOn 𝕜 (f n) K) atTop (𝓝 0) := by
  constructor
  · intro ha K hK
    have hK' := (mem_weaklyCompactUnitBallFamily_iff (𝕜 := 𝕜)).mp hK
    have hlim_le : Filter.limsup (fun n ↦ supEvalOn 𝕜 (f n) K) atTop ≤ 0 := by
      rw [alpha_def] at ha
      exact ha ▸ le_csSup (bddAbove_alpha_set hf) ⟨K, hK, rfl⟩
    have hlim_nonneg : 0 ≤ Filter.liminf (fun n ↦ supEvalOn 𝕜 (f n) K) atTop :=
      Filter.le_liminf_of_le (isBoundedUnder_supEvalOn hf hK'.1).isCoboundedUnder_ge
        (Eventually.of_forall fun n ↦ supEvalOn_nonneg (f n) K)
    have hlim_eq : Filter.limsup (fun n ↦ supEvalOn 𝕜 (f n) K) atTop = 0 :=
      le_antisymm hlim_le (Filter.le_limsup_of_frequently_le
        (Frequently.of_forall fun n ↦ supEvalOn_nonneg (f n) K)
        (isBoundedUnder_supEvalOn hf hK'.1))
    exact tendsto_of_liminf_eq_limsup (le_antisymm
      ((Filter.liminf_le_limsup (isBoundedUnder_supEvalOn hf hK'.1)
        (isBoundedUnder_ge_supEvalOn f K)).trans hlim_le) hlim_nonneg) hlim_eq
      (isBoundedUnder_supEvalOn hf hK'.1) (isBoundedUnder_ge_supEvalOn f K)
  · intro ht
    refine le_antisymm ?_ (alpha_nonneg f)
    refine alpha_le_of_forall fun K hK ↦ ?_
    rw [(ht K hK).limsup_eq]

end AlphaProps

section BetaCAlphaProps

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma bddAbove_beta_set {f : ℕ → StrongDual 𝕜 X} {M : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ M) :
    BddAbove { r : ℝ | ∃ x : ℕ → X, (∀ n, ‖x n‖ ≤ 1) ∧ IsWeakNull 𝕜 x ∧
      r = Filter.limsup (fun n ↦ ‖f n (x n)‖) atTop } := by
  refine ⟨M, ?_⟩
  rintro _ ⟨x, hx, _, rfl⟩
  refine Filter.limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall fun _ ↦ norm_nonneg _)) (Eventually.of_forall fun n ↦ ?_)
  exact ((f n).le_opNorm (x n)).trans
    ((mul_le_of_le_one_right (norm_nonneg (f n)) (hx n)).trans (hf n))

/-- `beta 𝕜 f` is always nonnegative. -/
theorem beta_nonneg (f : ℕ → StrongDual 𝕜 X) : 0 ≤ beta 𝕜 f := by
  rw [beta_def]
  by_cases hbdd : BddAbove { r : ℝ | ∃ x : ℕ → X, (∀ n, ‖x n‖ ≤ 1) ∧ IsWeakNull 𝕜 x ∧
      r = Filter.limsup (fun n ↦ ‖f n (x n)‖) atTop }
  · refine le_csSup hbdd ⟨fun _ ↦ (0 : X), fun _ ↦ by simp, isWeakNull_zero, ?_⟩
    simp
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Upper bound `beta 𝕜 f ≤ M` when `∀ n, ‖f n‖ ≤ M`. -/
theorem beta_le {f : ℕ → StrongDual 𝕜 X} {M : ℝ} (hf : ∀ n, ‖f n‖ ≤ M) :
    beta 𝕜 f ≤ M := by
  rw [beta_def]
  refine csSup_le ⟨0, fun _ ↦ 0, fun _ ↦ by simp, isWeakNull_zero, by simp⟩ ?_
  rintro _ ⟨x, hx, _, rfl⟩
  refine Filter.limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall fun _ ↦ norm_nonneg _)) (Eventually.of_forall fun n ↦ ?_)
  exact ((f n).le_opNorm (x n)).trans
    ((mul_le_of_le_one_right (norm_nonneg (f n)) (hx n)).trans (hf n))

/-- Lower bound on `beta 𝕜 f` from a weakly null witness in `B_X`. -/
theorem le_beta_of_witness {f : ℕ → StrongDual 𝕜 X} {M : ℝ} (hf : ∀ n, ‖f n‖ ≤ M)
    {x : ℕ → X} (hx : ∀ n, ‖x n‖ ≤ 1) (hxw : IsWeakNull 𝕜 x) :
    Filter.limsup (fun n ↦ ‖f n (x n)‖) atTop ≤ beta 𝕜 f := by
  rw [beta_def]
  exact le_csSup (bddAbove_beta_set hf) ⟨x, hx, hxw, rfl⟩

/-- Upper bound on `beta 𝕜 f` from uniform bounds on weakly null sequences in `B_X`. -/
theorem beta_le_of_forall {f : ℕ → StrongDual 𝕜 X} {c : ℝ}
    (h : ∀ x : ℕ → X, (∀ n, ‖x n‖ ≤ 1) → IsWeakNull 𝕜 x →
      Filter.limsup (fun n ↦ ‖f n (x n)‖) atTop ≤ c) : beta 𝕜 f ≤ c := by
  rw [beta_def]
  refine csSup_le ⟨0, fun _ ↦ 0, fun _ ↦ by simp, isWeakNull_zero, by simp⟩ ?_
  rintro _ ⟨x, hx, hxw, rfl⟩
  exact h x hx hxw

/-- `cAlpha 𝕜 f` is always nonnegative. -/
theorem cAlpha_nonneg (f : ℕ → StrongDual 𝕜 X) : 0 ≤ cAlpha 𝕜 f := by
  rw [cAlpha_def]
  exact alpha_nonneg _

/-- Upper bound `cAlpha 𝕜 f ≤ M` when `∀ n, ‖f n‖ ≤ M`. -/
theorem cAlpha_le {f : ℕ → StrongDual 𝕜 X} {M : ℝ} (hf : ∀ n, ‖f n‖ ≤ M) :
    cAlpha 𝕜 f ≤ M := by
  rw [cAlpha_def]
  exact alpha_le (norm_cesaroMean_le f hf)

/-- Scalar scaling of `cAlpha`. -/
theorem cAlpha_smul (c : 𝕜) {f : ℕ → StrongDual 𝕜 X} {M : ℝ} (hf : ∀ n, ‖f n‖ ≤ M) :
    cAlpha 𝕜 (fun n ↦ c • f n) = ‖c‖ * cAlpha 𝕜 f := by
  have h : cesaroMean 𝕜 (fun n ↦ c • f n) = fun n ↦ c • cesaroMean 𝕜 f n :=
    funext (cesaroMean_smul c f)
  rw [cAlpha_def, cAlpha_def, h]
  exact alpha_smul c (norm_cesaroMean_le f hf)

end BetaCAlphaProps

end Papers.arxiv_2102_00857
