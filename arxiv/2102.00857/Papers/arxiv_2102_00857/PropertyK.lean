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

public import PaperLib.Analysis.SequenceSpace.Grothendieck
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2102_00857.Preliminaries
public import Papers.arxiv_2102_00857.WeakCompactAndGamma

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Topology.Algebra.Module.WeakSpace
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Property `(K)`, Equivalences, and Quantitative Estimates (`K₁`, `K₂`, `K₃`)

Formalizes the core theory of property `(K)` (Section 3 and Section 1) and its quantitative
invariants `K1`, `K2`, `K3`:
1. `Lemma 3.8` (`alpha_convexBlockSubseq_le`) and tail invariance `alpha_tail_shift`.
2. `Lemma 3.1` (`beta_le_alpha_and_alpha_le_two_beta`), `Lemma 3.2`
   (`caRhoStar_le_two_mul_alpha_sub`), and `Lemma 3.3` (`alpha_sub_le_caRhoStar`).
3. `Proposition 3.5`: `K2 ≤ K1 ≤ 2 K2` and `K1 ≤ K3 ≤ 4 K1`.
4. `Theorem 3.6` (`hasPropertyK_iff_K1_eq_zero`) and the 4-way TFAE characterization (`§1`).
5. Introductory results (`§1`): Grothendieck spaces, reflexive spaces, and Schur spaces have
   property `(K)`, whereas `c₀` fails property `(K)`.

## Source correspondence
- `main.tex:100`: `hasPropertyK_of_isGrothendieck`,
  `hasPropertyK_of_surjective_inclusionInDoubleDual`, `hasPropertyK_of_schur`,
  `not_hasPropertyK_zeroAtInfty`.
- `main.tex:107-113`: `propertyK_tfae`.
- `main.tex:220-250` (Lemmas 3.1, 3.2, and 3.3):
  `beta_le_alpha_and_alpha_le_two_beta`, `caRhoStar_le_two_mul_alpha_sub`,
  `alpha_sub_le_caRhoStar`.
- `main.tex:266-314` (Proposition 3.5, Theorem 3.6, and Lemma 3.8):
  `K2_le_K1_and_K1_le_two_mul_K2`, `K1_le_K3_and_K3_le_four_mul_K1`,
  `hasPropertyK_iff_K1_eq_zero`, `alpha_convexBlockSubseq_le`.
-/

public section

noncomputable section

open Bornology Filter Metric Set Topology
open scoped BigOperators ZeroAtInfty

namespace Papers.arxiv_2102_00857

section PropertyKQuantities

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Every weak* null sequence in the dual of a Banach space is norm-bounded (Banach–Steinhaus). -/
theorem bounded_of_isWeakStarNull [CompleteSpace X] {f : ℕ → StrongDual 𝕜 X}
    (hfw : IsWeakStarNull 𝕜 f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖f n‖ ≤ M := by
  rw [isWeakStarNull_iff_forall_eval] at hfw
  have hpt : ∀ x : X, ∃ C : ℝ, ∀ n : ℕ, ‖f n x‖ ≤ C := fun x ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hfw x) 1 zero_lt_one
    let C₀ : ℝ := ∑ i ∈ Finset.range N, ‖f i x‖
    refine ⟨max 1 C₀, fun n ↦ ?_⟩
    by_cases hn : n < N
    · exact (Finset.single_le_sum (f := fun i ↦ ‖f i x‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr hn)).trans (le_max_right 1 C₀)
    · have hle := (hN n (Nat.le_of_not_lt hn)).le
      rw [dist_zero_right] at hle
      exact hle.trans (le_max_left 1 C₀)
  obtain ⟨M₀, hM₀⟩ := banach_steinhaus hpt
  exact ⟨max M₀ 0, le_max_right _ _, fun n ↦ (hM₀ n).trans (le_max_left _ _)⟩

/-- Every weak* convergent sequence in the dual of a Banach space is norm-bounded. -/
theorem bounded_of_isWeakStarTendsto [CompleteSpace X] {f : ℕ → StrongDual 𝕜 X}
    {f₀ : StrongDual 𝕜 X} (hf : IsWeakStarTendsto 𝕜 f f₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖f n‖ ≤ M := by
  obtain ⟨M₀, hM₀, hbd⟩ := bounded_of_isWeakStarNull hf.sub_const
  refine ⟨M₀ + ‖f₀‖, add_nonneg hM₀ (norm_nonneg _), fun n ↦ ?_⟩
  calc
    ‖f n‖ = ‖(f n - f₀) + f₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖f n - f₀‖ + ‖f₀‖ := norm_add_le _ _
    _ ≤ M₀ + ‖f₀‖ := add_le_add (hbd n) le_rfl

private lemma caRhoStar_sub_const (f : ℕ → StrongDual 𝕜 X) (f₀ : StrongDual 𝕜 X) :
    caRhoStar 𝕜 (fun n ↦ f n - f₀) = caRhoStar 𝕜 f := by
  simp only [caRhoStar_def, sub_sub_sub_cancel_right]

private lemma bddAbove_alpha_set_local {f : ℕ → StrongDual 𝕜 X} {M : ℝ} (hf : ∀ n, ‖f n‖ ≤ M) :
    BddAbove { r : ℝ | ∃ K ∈ WeaklyCompactUnitBallFamily 𝕜 X,
      r = Filter.limsup (fun n ↦ supEvalOn 𝕜 (f n) K) atTop } := by
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨K, hK, rfl⟩
  have hK' := (mem_weaklyCompactUnitBallFamily_iff (𝕜 := 𝕜)).mp hK
  exact Filter.limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ supEvalOn_nonneg _ _))
    (Eventually.of_forall fun n ↦
      (supEvalOn_le_norm (f n) hK'.1).trans ((hf n).trans (le_max_left M 0)))

/-- Tail-shift invariance of `α`: `α((f_{n+k})) = α((f_n))`. -/
theorem alpha_tail_shift (f : ℕ → StrongDual 𝕜 X) (k : ℕ) :
    alpha 𝕜 (fun n ↦ f (n + k)) = alpha 𝕜 f := by
  have hlim (K : Set X) :
      Filter.limsup (fun n ↦ supEvalOn 𝕜 (f (n + k)) K) atTop =
        Filter.limsup (fun n ↦ supEvalOn 𝕜 (f n) K) atTop := by
    simp only [Filter.limsup_eq]
    congr 1
    ext a
    simp only [Set.mem_ofPred_eq, eventually_atTop]
    constructor
    · rintro ⟨N, hN⟩
      exact ⟨N + k, fun m hm ↦ by
        simpa only [Nat.sub_add_cancel (Nat.le_of_add_left_le hm)] using
          hN (m - k) (Nat.le_sub_of_add_le hm)⟩
    · rintro ⟨N, hN⟩
      exact ⟨N, fun n hn ↦ hN (n + k) (hn.trans (Nat.le_add_right n k))⟩
  simp only [alpha_def, hlim]

/-- Monotonicity under convex block subsequences: `α` does not increase along a convex block
subsequence of a bounded sequence in `X*`. -/
theorem alpha_convexBlockSubseq_le {f g : ℕ → StrongDual 𝕜 X} (hfg : ConvexBlockSubseq 𝕜 f g)
    {M : ℝ} (hf : ∀ n, ‖f n‖ ≤ M) : alpha 𝕜 g ≤ alpha 𝕜 f := by
  rw [convexBlockSubseq_iff] at hfg
  rcases hfg with ⟨k, w, _, hk_strict, hw0, hw1, hg⟩
  refine alpha_le_of_forall fun K hK ↦ ?_
  have hK' := (mem_weaklyCompactUnitBallFamily_iff (𝕜 := 𝕜)).mp hK
  have hbdd_f : IsBoundedUnder (· ≤ ·) atTop (fun m ↦ supEvalOn 𝕜 (f m) K) :=
    ⟨M, eventually_atTop.mpr ⟨0, fun m _ ↦ (supEvalOn_le_norm (f m) hK'.1).trans (hf m)⟩⟩
  have hle_lim : Filter.limsup (fun n ↦ supEvalOn 𝕜 (g n) K) atTop ≤
      Filter.limsup (fun m ↦ supEvalOn 𝕜 (f m) K) atTop := by
    rw [Filter.limsup_eq, Filter.limsup_eq]
    refine csInf_le_csInf ⟨0, fun a ha ↦ ?_⟩ hbdd_f ?_
    · obtain ⟨n, hn⟩ := ha.exists
      exact (supEvalOn_nonneg _ _).trans hn
    · intro a ha
      rw [mem_ofPred_eq, eventually_atTop] at ha ⊢
      obtain ⟨N, hN⟩ := ha
      refine ⟨N, fun n hn ↦ ?_⟩
      have ha0 : 0 ≤ a := (supEvalOn_nonneg (f N) K).trans (hN N le_rfl)
      rw [supEvalOn_le_iff _ hK'.1 ha0]
      intro x hx
      rw [hg n, sum_apply]
      have htri : ‖∑ i ∈ Finset.Ico (k n) (k (n + 1)), ((w n i : 𝕜) • f i) x‖ ≤
          ∑ i ∈ Finset.Ico (k n) (k (n + 1)), w n i * ‖f i x‖ := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i hi ↦ ?_)
        rw [smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hw0 n i hi)]
      calc
        ‖∑ i ∈ Finset.Ico (k n) (k (n + 1)), ((w n i : 𝕜) • f i) x‖
          ≤ ∑ i ∈ Finset.Ico (k n) (k (n + 1)), w n i * ‖f i x‖ := htri
        _ ≤ ∑ i ∈ Finset.Ico (k n) (k (n + 1)), w n i * a := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw0 n i hi)
          have hiN : N ≤ i := hn.trans ((hk_strict.id_le n).trans (Finset.mem_Ico.mp hi).1)
          exact (norm_apply_le_supEvalOn (f i) hK'.1 hx).trans (hN i hiN)
        _ = a := by rw [← Finset.sum_mul, hw1 n, one_mul]
  refine hle_lim.trans ?_
  rw [alpha_def]
  exact le_csSup (bddAbove_alpha_set_local hf) ⟨K, hK, rfl⟩

/-- For any bounded sequence `(f_n)` in `X*`, `β((f_n)) ≤ α((f_n))`. -/
theorem beta_le_alpha_of_bdd {f : ℕ → StrongDual 𝕜 X} {M : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ M) : beta 𝕜 f ≤ alpha 𝕜 f := by
  refine beta_le_of_forall fun x hx hxw ↦ ?_
  let K : Set X := insert (0 : X) (Set.range x)
  have hK_ball : K ⊆ Metric.closedBall (0 : X) 1 := by
    rintro y (rfl | ⟨n, rfl⟩)
    · exact Metric.mem_closedBall_self zero_le_one
    · exact mem_closedBall_zero_iff.mpr (hx n)
  have hK_cpt : IsCompact (toWeakSpace 𝕜 X '' K) := by
    have himg : toWeakSpace 𝕜 X '' K =
        insert (0 : WeakSpace 𝕜 X) (Set.range fun n ↦ toWeakSpace 𝕜 X (x n)) := by
      ext y
      simp only [K, mem_image, mem_insert_iff, mem_range]
      constructor
      · rintro ⟨z, rfl | ⟨n, rfl⟩, rfl⟩
        · left; simp
        · right; exact ⟨n, rfl⟩
      · rintro (rfl | ⟨n, rfl⟩)
        · exact ⟨0, Or.inl rfl, map_zero _⟩
        · exact ⟨x n, Or.inr ⟨n, rfl⟩, rfl⟩
    rw [himg]
    rw [isWeakNull_def] at hxw
    exact hxw.isCompact_insert_range
  have hK_mem : K ∈ WeaklyCompactUnitBallFamily 𝕜 X :=
    (mem_weaklyCompactUnitBallFamily_iff (𝕜 := 𝕜)).mpr ⟨hK_ball, hK_cpt⟩
  have hle : Filter.limsup (fun n ↦ ‖f n (x n)‖) atTop ≤
      Filter.limsup (fun n ↦ supEvalOn 𝕜 (f n) K) atTop := by
    refine Filter.limsup_le_limsup ?_
      (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ norm_nonneg _))
      ⟨M, eventually_atTop.mpr ⟨0, fun n _ ↦ (supEvalOn_le_norm (f n) hK_ball).trans (hf n)⟩⟩
    exact Eventually.of_forall fun n ↦
      norm_apply_le_supEvalOn (f n) hK_ball (Or.inr ⟨n, rfl⟩)
  refine hle.trans ?_
  rw [alpha_def]
  exact le_csSup (bddAbove_alpha_set_local hf) ⟨K, hK_mem, rfl⟩

/-- For any bounded weak* null sequence `(f_n)` in `X*`, `α((f_n)) ≤ 2 β((f_n))`. -/
theorem alpha_le_two_mul_beta_of_bdd {f : ℕ → StrongDual 𝕜 X} {M : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ M) (hfw : IsWeakStarNull 𝕜 f) : alpha 𝕜 f ≤ 2 * beta 𝕜 f := by
  classical
  rcases (alpha_nonneg f).eq_or_lt with hα0 | hα_pos
  · rw [← hα0]
    exact mul_nonneg (by norm_num) (beta_nonneg f)
  suffices h : ∀ c : ℝ, 0 < c → c < alpha 𝕜 f → c / 2 ≤ beta 𝕜 f by
    by_contra hlt
    push Not at hlt
    have hc_pos : 0 < (2 * beta 𝕜 f + alpha 𝕜 f) / 2 := by linarith [beta_nonneg f]
    have hc_lt : (2 * beta 𝕜 f + alpha 𝕜 f) / 2 < alpha 𝕜 f := by linarith
    linarith [h ((2 * beta 𝕜 f + alpha 𝕜 f) / 2) hc_pos hc_lt]
  intro c hc_pos hc_lt
  obtain ⟨K, hK, hK_lim⟩ := exists_mem_weaklyCompactUnitBallFamily_of_lt_alpha hf hc_lt
  have hK' := (mem_weaklyCompactUnitBallFamily_iff (𝕜 := 𝕜)).mp hK
  have hfreq : ∀ N : ℕ, ∃ n ≥ N, c < supEvalOn 𝕜 (f n) K := by
    intro N
    by_contra hno
    push Not at hno
    have hle : Filter.limsup (fun n ↦ supEvalOn 𝕜 (f n) K) atTop ≤ c :=
      Filter.limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop
          (Eventually.of_forall fun _ ↦ supEvalOn_nonneg _ _))
        (eventually_atTop.mpr ⟨N, hno⟩)
    linarith
  have hpair : ∀ N : ℕ, ∃ n ≥ N, ∃ x ∈ K, c < ‖f n x‖ := by
    intro N
    obtain ⟨n, hnN, hcn⟩ := hfreq N
    have hKne : K.Nonempty := by
      by_contra hKe
      rw [Set.not_nonempty_iff_eq_empty.mp hKe] at hcn
      have h0 : supEvalOn 𝕜 (f n) ∅ = 0 := by simp [supEvalOn_def]
      linarith
    have hbdd_eval : BddAbove ((fun x ↦ ‖f n x‖) '' K) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact (norm_apply_le_supEvalOn (f n) hK'.1 hx).trans
        ((supEvalOn_le_norm (f n) hK'.1).trans (hf n))
    rw [supEvalOn_def] at hcn
    obtain ⟨_, ⟨x, hx, rfl⟩, hx_lt⟩ := (lt_csSup_iff hbdd_eval (hKne.image _)).mp hcn
    exact ⟨n, hnN, x, hx, hx_lt⟩
  choose k_step hk_ge x_step hx_mem hx_lt using hpair
  let k : ℕ → ℕ := Nat.rec (k_step 0) fun n pn ↦ k_step (pn + 1)
  have hk_strict : StrictMono k := strictMono_nat_of_lt_succ fun n ↦ by
    change k n < k_step (k n + 1)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (k n)) (hk_ge (k n + 1))
  let x : ℕ → X := fun n ↦ match n with
    | 0 => x_step 0
    | n + 1 => x_step (k n + 1)
  have hxK (n : ℕ) : x n ∈ K := by
    cases n with
    | zero => exact hx_mem 0
    | succ m => exact hx_mem (k m + 1)
  have hfk_gt (n : ℕ) : c < ‖f (k n) (x n)‖ := by
    cases n with
    | zero => exact hx_lt 0
    | succ m => exact hx_lt (k m + 1)
  have hseq_cpt : IsSeqCompact (toWeakSpace 𝕜 X '' K) :=
    TauCeti.isCompact_toWeakSpace_iff_isSeqCompact.mp hK'.2
  obtain ⟨_, ⟨x₀, hx₀K, rfl⟩, m, hm_strict, hm_tendsto⟩ :=
    hseq_cpt (fun n ↦ mem_image_of_mem _ (hxK n))
  let φ : ℕ → ℕ := k ∘ m
  have hφ_strict : StrictMono φ := hk_strict.comp hm_strict
  let z : ℕ → X := fun n ↦
    if h : ∃ j : ℕ, φ j = n then ((2 : ℝ)⁻¹ : 𝕜) • (x (m h.choose) - x₀) else 0
  have hz_ball (n : ℕ) : ‖z n‖ ≤ 1 := by
    dsimp [z]
    split_ifs with h
    · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
      have h1 : ‖x (m h.choose)‖ ≤ 1 := mem_closedBall_zero_iff.mp (hK'.1 (hxK (m h.choose)))
      have h2 : ‖x₀‖ ≤ 1 := mem_closedBall_zero_iff.mp (hK'.1 hx₀K)
      calc
        (2 : ℝ)⁻¹ * ‖x (m h.choose) - x₀‖
          ≤ (2 : ℝ)⁻¹ * (‖x (m h.choose)‖ + ‖x₀‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
        _ ≤ (2 : ℝ)⁻¹ * (1 + 1) := by linarith
        _ = 1 := by norm_num
    · simp
  have hz_weakNull : IsWeakNull 𝕜 z := by
    rw [isWeakNull_iff_forall_eval]
    intro ψ
    have hψ_tend : Tendsto (fun j ↦ ψ (x (m j) - x₀)) atTop (𝓝 0) := by
      have h1 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hm_tendsto) ψ
      simpa only [map_sub, sub_self] using h1.sub_const (ψ x₀)
    rw [Metric.tendsto_atTop] at hψ_tend ⊢
    intro ε hε
    obtain ⟨J, hJ⟩ := hψ_tend (2 * ε) (by positivity)
    refine ⟨φ J, fun n hn ↦ ?_⟩
    rw [dist_zero_right]
    dsimp [z]
    split_ifs with h
    · have hj_eq : φ h.choose = n := h.choose_spec
      have hJj : J ≤ h.choose := hφ_strict.le_iff_le.mp (hj_eq.symm ▸ hn)
      have hlt := hJ h.choose hJj
      rw [dist_zero_right] at hlt
      rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
      linarith
    · simpa using hε
  have hz_at (j : ℕ) : z (φ j) = ((2 : ℝ)⁻¹ : 𝕜) • (x (m j) - x₀) := by
    dsimp [z]
    split_ifs with h
    · rw [hφ_strict.injective h.choose_spec]
    · exact absurd ⟨j, rfl⟩ h
  have hsub_lb : c / 2 ≤ Filter.limsup (fun j ↦ ‖f (φ j) (z (φ j))‖) atTop := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hfx₀ : Tendsto (fun j ↦ ‖f (φ j) x₀‖) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, norm_zero] using
        (((isWeakStarNull_iff_forall_eval 𝕜).mp hfw x₀).comp hφ_strict.tendsto_atTop).norm
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hfx₀ (2 * ε) (by positivity)
    have hbdd_sub : IsBoundedUnder (· ≤ ·) atTop (fun j ↦ ‖f (φ j) (z (φ j))‖) :=
      ⟨M, eventually_atTop.mpr ⟨0, fun j _ ↦ ((f (φ j)).le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (hz_ball (φ j))).trans (hf (φ j)))⟩⟩
    have hge_ev : ∀ᶠ j in atTop, c / 2 - ε ≤ ‖f (φ j) (z (φ j))‖ := by
      refine eventually_atTop.mpr ⟨J, fun j hj ↦ ?_⟩
      have hJ0 : ‖f (φ j) x₀‖ < 2 * ε := by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hJ j hj
      rw [hz_at j, map_smul, map_sub, norm_smul, norm_inv, RCLike.norm_ofReal,
        abs_of_nonneg (by positivity)]
      have htri : c < ‖f (φ j) (x (m j)) - f (φ j) x₀‖ + ‖f (φ j) x₀‖ := by
        calc
          c < ‖f (k (m j)) (x (m j))‖ := hfk_gt (m j)
          _ = ‖(f (φ j) (x (m j)) - f (φ j) x₀) + f (φ j) x₀‖ := by simp [φ]
          _ ≤ ‖f (φ j) (x (m j)) - f (φ j) x₀‖ + ‖f (φ j) x₀‖ := norm_add_le _ _
      linarith
    have hlim_sub := Filter.le_limsup_of_frequently_le hge_ev.frequently hbdd_sub
    linarith
  have hsub_le_whole : Filter.limsup (fun j ↦ ‖f (φ j) (z (φ j))‖) atTop ≤
      Filter.limsup (fun n ↦ ‖f n (z n)‖) atTop := by
    rw [Filter.limsup_eq, Filter.limsup_eq]
    refine csInf_le_csInf ⟨0, fun a ha ↦ ?_⟩
      ⟨M, eventually_atTop.mpr ⟨0, fun n _ ↦ ((f n).le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (hz_ball n)).trans (hf n))⟩⟩
      (fun a ha ↦ hφ_strict.tendsto_atTop.eventually ha)
    obtain ⟨j, hj⟩ := ha.exists
    exact (norm_nonneg _).trans hj
  exact (hsub_lb.trans hsub_le_whole).trans (le_beta_of_witness hf hz_ball hz_weakNull)

/-- For every weak* null sequence `(f_n)` in `X*`, `β((f_n)) ≤ α((f_n)) ≤ 2 β((f_n))`. -/
theorem beta_le_alpha_and_alpha_le_two_beta [CompleteSpace X] {f : ℕ → StrongDual 𝕜 X}
    (hfw : IsWeakStarNull 𝕜 f) : beta 𝕜 f ≤ alpha 𝕜 f ∧ alpha 𝕜 f ≤ 2 * beta 𝕜 f := by
  obtain ⟨_, _, hf⟩ := bounded_of_isWeakStarNull hfw
  exact ⟨beta_le_alpha_of_bdd hf, alpha_le_two_mul_beta_of_bdd hf hfw⟩

/-- For any bounded sequence `(f_n)` in `X*` and `f₀ ∈ X*`, `ca_{ρ*}((f_n)) ≤ 2 α((f_n - f₀))`. -/
theorem caRhoStar_le_two_mul_alpha_sub {f : ℕ → StrongDual 𝕜 X} {M : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ M) (f₀ : StrongDual 𝕜 X) :
    caRhoStar 𝕜 f ≤ 2 * alpha 𝕜 (fun n ↦ f n - f₀) := by
  suffices h : ∀ c : ℝ, alpha 𝕜 (fun n ↦ f n - f₀) < c → caRhoStar 𝕜 f ≤ 2 * c by
    by_contra hlt
    push Not at hlt
    have h1 : alpha 𝕜 (fun n ↦ f n - f₀) <
        (caRhoStar 𝕜 f / 2 + alpha 𝕜 (fun n ↦ f n - f₀)) / 2 := by linarith
    linarith [h ((caRhoStar 𝕜 f / 2 + alpha 𝕜 (fun n ↦ f n - f₀)) / 2) h1]
  intro c hc
  have hc_pos : 0 < c := (alpha_nonneg _).trans_lt hc
  refine caRhoStar_le_of_forall fun K hK ↦ ?_
  have hK' := (mem_weaklyCompactUnitBallFamily_iff (𝕜 := 𝕜)).mp hK
  have hbd_sub : ∀ n, ‖f n - f₀‖ ≤ M + ‖f₀‖ := fun n ↦
    (norm_sub_le _ _).trans (add_le_add (hf n) le_rfl)
  have hlim_lt : Filter.limsup (fun n ↦ supEvalOn 𝕜 (f n - f₀) K) atTop < c := by
    have hle : Filter.limsup (fun n ↦ supEvalOn 𝕜 (f n - f₀) K) atTop ≤
        alpha 𝕜 (fun n ↦ f n - f₀) := by
      rw [alpha_def]
      exact le_csSup (bddAbove_alpha_set_local hbd_sub) ⟨K, hK, rfl⟩
    exact hle.trans_lt hc
  have hbdd_b : BddBelow { a : ℝ | ∀ᶠ n in atTop, supEvalOn 𝕜 (f n - f₀) K ≤ a } :=
    ⟨0, fun a ha ↦ by obtain ⟨n, hn⟩ := ha.exists; exact (supEvalOn_nonneg _ _).trans hn⟩
  have hne_b : { a : ℝ | ∀ᶠ n in atTop, supEvalOn 𝕜 (f n - f₀) K ≤ a }.Nonempty :=
    ⟨M + ‖f₀‖, Eventually.of_forall fun n ↦
      (supEvalOn_le_norm (f n - f₀) hK'.1).trans (hbd_sub n)⟩
  rw [Filter.limsup_eq] at hlim_lt
  obtain ⟨a, ha, hac⟩ := (csInf_lt_iff hbdd_b hne_b).mp hlim_lt
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha
  refine ⟨N, fun k l hk hl ↦ ?_⟩
  have heq : f k - f l = (f k - f₀) - (f l - f₀) := by abel
  rw [heq, sub_eq_add_neg]
  calc
    supEvalOn 𝕜 ((f k - f₀) + -(f l - f₀)) K
      ≤ supEvalOn 𝕜 (f k - f₀) K + supEvalOn 𝕜 (-(f l - f₀)) K :=
        supEvalOn_add_le _ _ hK'.1
    _ = supEvalOn 𝕜 (f k - f₀) K + supEvalOn 𝕜 (f l - f₀) K := by
        have hneg : -(f l - f₀) = (-1 : 𝕜) • (f l - f₀) := by simp
        rw [hneg, supEvalOn_smul, norm_neg, norm_one, one_mul]
    _ ≤ a + a := add_le_add (hN k hk) (hN l hl)
    _ ≤ 2 * c := by linarith

/-- If `(f_n)` converges weak* to `f₀` and is bounded, then `α((f_n - f₀)) ≤ ca_{ρ*}((f_n))`. -/
theorem alpha_sub_le_caRhoStar {f : ℕ → StrongDual 𝕜 X} {f₀ : StrongDual 𝕜 X}
    (hf : IsWeakStarTendsto 𝕜 f f₀) {M : ℝ} (hf_bd : ∀ n, ‖f n‖ ≤ M) :
    alpha 𝕜 (fun n ↦ f n - f₀) ≤ caRhoStar 𝕜 f := by
  suffices h : ∀ c : ℝ, caRhoStar 𝕜 f < c → alpha 𝕜 (fun n ↦ f n - f₀) ≤ c by
    by_contra hlt
    push Not at hlt
    linarith [h ((caRhoStar 𝕜 f + alpha 𝕜 (fun n ↦ f n - f₀)) / 2) (by linarith)]
  intro c hc
  have hc_pos : 0 < c := (caRhoStar_nonneg f).trans_lt hc
  refine alpha_le_of_forall fun K hK ↦ ?_
  have hK' := (mem_weaklyCompactUnitBallFamily_iff (𝕜 := 𝕜)).mp hK
  obtain ⟨n, hn⟩ := exists_supEvalOn_sub_lt_of_caRhoStar_lt hf_bd hc hK
  have hev : ∀ k : ℕ, n ≤ k → supEvalOn 𝕜 (f k - f₀) K ≤ c := fun k hk ↦ by
    rw [supEvalOn_le_iff _ hK'.1 hc_pos.le]
    intro x hx
    have hlim : Tendsto (fun l ↦ ‖(f k - f l) x‖) atTop (𝓝 ‖(f k - f₀) x‖) := by
      have hx_tend := ((isWeakStarTendsto_iff_forall_eval 𝕜).mp hf) x
      simpa only [sub_apply] using (tendsto_const_nhds.sub hx_tend).norm
    refine le_of_tendsto hlim (eventually_atTop.mpr ⟨n, fun l hl ↦ ?_⟩)
    exact (norm_apply_le_supEvalOn (f k - f l) hK'.1 hx).trans (hn k l hk hl).le
  exact Filter.limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ supEvalOn_nonneg _ _))
    (eventually_atTop.mpr ⟨n, hev⟩)

/-- On Banach spaces, if `(f_n)` converges weak* to `f₀`, then
`α((f_n - f₀)) ≤ ca_{ρ*}((f_n))`. -/
theorem alpha_sub_le_caRhoStar_of_complete [CompleteSpace X] {f : ℕ → StrongDual 𝕜 X}
    {f₀ : StrongDual 𝕜 X} (hf : IsWeakStarTendsto 𝕜 f f₀) :
    alpha 𝕜 (fun n ↦ f n - f₀) ≤ caRhoStar 𝕜 f := by
  obtain ⟨_, _, hf_bd⟩ := bounded_of_isWeakStarTendsto hf
  exact alpha_sub_le_caRhoStar hf hf_bd

/-- Quantitative equivalence between `K₁` and `K₂`: `K₂(X) ≤ K₁(X) ≤ 2 K₂(X)`. -/
theorem K2_le_K1_and_K1_le_two_mul_K2 :
    K2 𝕜 X ≤ K1 𝕜 X ∧ K1 𝕜 X ≤ 2 * K2 𝕜 X := by
  constructor
  · rcases (K2_nonneg (𝕜 := 𝕜) (X := X)).eq_or_lt with h0 | hpos
    · rw [← h0]; exact K1_nonneg
    · by_contra hlt
      push Not at hlt
      have hc : (K1 𝕜 X + K2 𝕜 X) / 2 < K2 𝕜 X := by linarith
      obtain ⟨f, hf, hfw, hfc⟩ := exists_seq_of_lt_K2 hc
      have hc_le : (K1 𝕜 X + K2 𝕜 X) / 2 ≤ K1 𝕜 X := le_K1_of_witness hf hfw fun g hfg ↦
        (hfc g hfg).le.trans (beta_le_alpha_of_bdd (hfg.norm_le hf))
      linarith
  · rcases (K1_nonneg (𝕜 := 𝕜) (X := X)).eq_or_lt with h0 | hpos
    · rw [← h0]; exact mul_nonneg (by norm_num) K2_nonneg
    · by_contra hlt
      push Not at hlt
      have hc : (2 * K2 𝕜 X + K1 𝕜 X) / 2 < K1 𝕜 X := by linarith
      obtain ⟨f, hf, hfw, hfc⟩ := exists_seq_of_lt_K1 hc
      have hc_le : ((2 * K2 𝕜 X + K1 𝕜 X) / 2) / 2 ≤ K2 𝕜 X :=
          le_K2_of_witness hf hfw fun g hfg ↦ by
        have hα := alpha_le_two_mul_beta_of_bdd (hfg.norm_le hf)
          (hfw.convexBlockSubseq hfg)
        linarith [hfc g hfg]
      linarith

/-- Quantitative equivalence between `K₁` and `K₃` on Banach spaces:
`K₁(X) ≤ K₃(X) ≤ 4 K₁(X)`. -/
theorem K1_le_K3_and_K3_le_four_mul_K1 [CompleteSpace X] :
    K1 𝕜 X ≤ K3 𝕜 X ∧ K3 𝕜 X ≤ 4 * K1 𝕜 X := by
  constructor
  · rcases (K1_nonneg (𝕜 := 𝕜) (X := X)).eq_or_lt with h0 | hpos
    · rw [← h0]; exact K3_nonneg
    · by_contra hlt
      push Not at hlt
      obtain ⟨f, hf, hfw, hfc⟩ :=
        exists_seq_of_lt_K1 (by linarith : (K3 𝕜 X + K1 𝕜 X) / 2 < K1 𝕜 X)
      have hfc_cau : IsWeakStarCauchy 𝕜 f :=
        IsWeakStarTendsto.isWeakStarCauchy (by simpa [isWeakStarNull_def] using hfw)
      have hc_le : (K3 𝕜 X + K1 𝕜 X) / 2 ≤ K3 𝕜 X := le_K3_of_witness hf hfc_cau fun g hfg ↦ by
        have hg_w : IsWeakStarTendsto 𝕜 g 0 := by
          simpa [isWeakStarNull_def] using hfw.convexBlockSubseq hfg
        have hlem := alpha_sub_le_caRhoStar hg_w (hfg.norm_le hf)
        simp only [sub_zero] at hlem
        exact (hfc g hfg).le.trans hlem
      linarith
  · rcases (K3_nonneg (𝕜 := 𝕜) (X := X)).eq_or_lt with h0 | hpos
    · rw [← h0]; exact mul_nonneg (by norm_num) K1_nonneg
    · by_contra hlt
      push Not at hlt
      obtain ⟨f, hf, hfc, hwitness⟩ :=
        exists_seq_of_lt_K3 (by linarith : (4 * K1 𝕜 X + K3 𝕜 X) / 2 < K3 𝕜 X)
      obtain ⟨f₀, hf₀_norm, hf₀_tend⟩ :=
        exists_isWeakStarTendsto_norm_le_of_isWeakStarCauchy hf hfc
      let f' : ℕ → StrongDual 𝕜 X := fun n ↦ ((2⁻¹ : ℝ) : 𝕜) • (f n - f₀)
      have hf'_norm (n : ℕ) : ‖f' n‖ ≤ 1 := by
        dsimp [f']
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
        calc
          (2 : ℝ)⁻¹ * ‖f n - f₀‖ ≤ (2 : ℝ)⁻¹ * (‖f n‖ + ‖f₀‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
          _ ≤ (2 : ℝ)⁻¹ * (1 + 1) := by linarith [hf n, hf₀_norm]
          _ = 1 := by norm_num
      have hf'_null : IsWeakStarNull 𝕜 f' :=
        hf₀_tend.sub_const.smul ((2⁻¹ : ℝ) : 𝕜)
      have hc_le : ((4 * K1 𝕜 X + K3 𝕜 X) / 2) / 4 ≤ K1 𝕜 X :=
          le_K1_of_witness hf'_norm hf'_null fun g hfg ↦ by
        let h : ℕ → StrongDual 𝕜 X := fun n ↦ (2 : 𝕜) • g n + f₀
        have hfh : ConvexBlockSubseq 𝕜 f h := by
          rw [convexBlockSubseq_iff] at hfg ⊢
          rcases hfg with ⟨k, w, hk0, hk_strict, hw0, hw1, hg⟩
          refine ⟨k, w, hk0, hk_strict, hw0, hw1, fun n ↦ ?_⟩
          have hg' : (2 : 𝕜) • g n =
              (∑ i ∈ Finset.Ico (k n) (k (n + 1)), (w n i : 𝕜) • f i) - f₀ := by
            rw [hg n]
            simp only [f']
            calc
              (2 : 𝕜) • ∑ i ∈ Finset.Ico (k n) (k (n + 1)),
                  (w n i : 𝕜) • (((2⁻¹ : ℝ) : 𝕜) • (f i - f₀))
                = ∑ i ∈ Finset.Ico (k n) (k (n + 1)),
                    (w n i : 𝕜) • ((2 : 𝕜) • (((2⁻¹ : ℝ) : 𝕜) • (f i - f₀))) := by
                  rw [Finset.smul_sum]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [smul_comm]
              _ = ∑ i ∈ Finset.Ico (k n) (k (n + 1)), (w n i : 𝕜) • (f i - f₀) := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [smul_smul, smul_smul, mul_assoc]
                  have h2 : (2 : 𝕜) * ((2⁻¹ : ℝ) : 𝕜) = 1 := by
                    rw [← RCLike.ofReal_ofNat, ← map_mul]
                    norm_num
                  rw [h2, mul_one]
              _ = (∑ i ∈ Finset.Ico (k n) (k (n + 1)), (w n i : 𝕜) • f i) - f₀ := by
                  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← map_sum,
                    hw1 n, RCLike.ofReal_one, one_smul]
          dsimp [h]
          rw [hg', sub_add_cancel]
        have hdiff : (fun n ↦ h n - f₀) = fun n ↦ (2 : 𝕜) • g n := by
          ext n x; simp [h]
        have hc_lt_ca : (4 * K1 𝕜 X + K3 𝕜 X) / 2 < caRhoStar 𝕜 h := hwitness h hfh
        have hca_eq : caRhoStar 𝕜 h = 2 * caRhoStar 𝕜 g := by
          rw [← caRhoStar_sub_const h f₀, hdiff, caRhoStar_smul]
          norm_num
        have hlem := caRhoStar_le_two_mul_alpha_sub (hfg.norm_le hf'_norm) 0
        simp only [sub_zero] at hlem
        linarith
      linarith

end PropertyKQuantities

section PropertyKTheorem

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma tendsto_eval_zero_of_alpha_eq_zero {f : ℕ → StrongDual 𝕜 X} {M : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ M) (hα : alpha 𝕜 f = 0) {x : ℕ → X}
    (hx : IsWeakNull 𝕜 x) : Tendsto (fun n ↦ f n (x n)) atTop (𝓝 0) := by
  have hβ0 : beta 𝕜 f = 0 := by
    have hle := (beta_le_alpha_of_bdd hf).trans_eq hα
    exact le_antisymm hle (beta_nonneg f)
  have hx_bd : Bornology.IsBounded (Set.range x) := by
    rw [isWeakNull_def] at hx
    exact hx.isBounded_range_of_toWeakSpace
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hx_bd
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  let y : ℕ → X := fun n ↦ ((R⁻¹ : ℝ) : 𝕜) • x n
  have hy_ball (n : ℕ) : ‖y n‖ ≤ 1 := by
    dsimp [y]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((hR₀ (x n) (mem_range_self n)).trans (le_max_left _ _))
      (by positivity)).trans_eq (inv_mul_cancel₀ hR_pos.ne')
  have hy_weak : IsWeakNull 𝕜 y := by
    rw [isWeakNull_iff_forall_eval] at hx ⊢
    intro ψ
    simpa only [y, map_smul, smul_eq_mul, mul_zero] using (hx ψ).const_mul ((R⁻¹ : ℝ) : 𝕜)
  have hlim_le : Filter.limsup (fun n ↦ ‖f n (y n)‖) atTop ≤ 0 :=
    (le_beta_of_witness hf hy_ball hy_weak).trans_eq hβ0
  have hbdd_y : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖f n (y n)‖) :=
    ⟨M, eventually_atTop.mpr ⟨0, fun n _ ↦ ((f n).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hy_ball n)).trans (hf n))⟩⟩
  have hcobdd_y : IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ ‖f n (y n)‖) :=
    isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have hlim_eq : Filter.limsup (fun n ↦ ‖f n (y n)‖) atTop = 0 :=
    le_antisymm hlim_le (Filter.le_limsup_of_frequently_le
      (Frequently.of_forall fun _ ↦ norm_nonneg _) hbdd_y)
  have hinf_ge : 0 ≤ Filter.liminf (fun n ↦ ‖f n (y n)‖) atTop :=
    Filter.le_liminf_of_le hbdd_y.isCoboundedUnder_ge (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have hy_tend : Tendsto (fun n ↦ f n (y n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_liminf_eq_limsup (le_antisymm
      ((Filter.liminf_le_limsup hbdd_y ⟨0, eventually_atTop.mpr ⟨0, fun _ _ ↦ norm_nonneg _⟩⟩).trans
        hlim_le) hinf_ge)
      hlim_eq hbdd_y ⟨0, eventually_atTop.mpr ⟨0, fun _ _ ↦ norm_nonneg _⟩⟩
  have hmul : (fun n ↦ f n (x n)) = fun n ↦ ((R : ℝ) : 𝕜) * f n (y n) := by
    ext n
    simp only [y, map_smul, smul_eq_mul, ← mul_assoc, ← RCLike.ofReal_mul]
    have hRR : R * R⁻¹ = 1 := mul_inv_cancel₀ hR_pos.ne'
    rw [hRR, RCLike.ofReal_one, one_mul]
  rw [hmul]
  simpa using hy_tend.const_mul ((R : ℝ) : 𝕜)

/-- A Banach space `X` has property `(K)` if and only if `K₁(X) = 0`. -/
theorem hasPropertyK_iff_K1_eq_zero [CompleteSpace X] :
    HasPropertyK 𝕜 X ↔ K1 𝕜 X = 0 := by
  constructor
  · intro hK
    rw [hasPropertyK_iff] at hK
    refine le_antisymm ?_ K1_nonneg
    refine K1_le_of_forall fun f hf hfw ↦ ?_
    obtain ⟨g, hfg, hg⟩ := hK f hfw
    refine ⟨g, hfg, ?_⟩
    have hβ0 : beta 𝕜 g = 0 := by
      refine le_antisymm ?_ (beta_nonneg g)
      refine beta_le_of_forall fun x _ hxw ↦ ?_
      rw [(hg x hxw).norm.limsup_eq, norm_zero]
    have hα_le := alpha_le_two_mul_beta_of_bdd (hfg.norm_le hf) (hfw.convexBlockSubseq hfg)
    linarith
  · intro hK1
    rw [hasPropertyK_iff]
    intro f hfw
    obtain ⟨M, _, hf_bd⟩ := bounded_of_isWeakStarNull hfw
    let R : ℝ := max M 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    let f₀ : ℕ → StrongDual 𝕜 X := fun n ↦ ((R⁻¹ : ℝ) : 𝕜) • f n
    have hf₀_bd (n : ℕ) : ‖f₀ n‖ ≤ 1 := by
      dsimp [f₀]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left ((hf_bd n).trans (le_max_left M 1))
        (by positivity)).trans_eq (inv_mul_cancel₀ hR_pos.ne')
    have hf₀_w : IsWeakStarNull 𝕜 f₀ := hfw.smul ((R⁻¹ : ℝ) : 𝕜)
    have hstep : ∀ (u : ℕ → StrongDual 𝕜 X) (hu_bd : ∀ n, ‖u n‖ ≤ 1)
        (hu_w : IsWeakStarNull 𝕜 u) (k : ℕ),
        ∃ v : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 u v ∧ alpha 𝕜 v < 1 / ((k : ℝ) + 1) := by
      intro u hu_bd hu_w k
      have hinf_le : sInf { s : ℝ | ∃ v : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 u v ∧
          s = alpha 𝕜 v } ≤ K1 𝕜 X := by
        rw [K1_def]
        refine le_csSup ?_ ⟨u, hu_bd, hu_w, rfl⟩
        refine ⟨1, ?_⟩
        rintro _ ⟨u', hu', _, rfl⟩
        have hbd : BddBelow { s : ℝ | ∃ v : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 u' v ∧
            s = alpha 𝕜 v } := ⟨0, fun _ ⟨_, _, hs⟩ ↦ hs ▸ alpha_nonneg _⟩
        exact (csInf_le hbd ⟨u', ConvexBlockSubseq.refl u', rfl⟩).trans (alpha_le hu')
      have hlt : sInf { s : ℝ | ∃ v : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 u v ∧
          s = alpha 𝕜 v } < 1 / ((k : ℝ) + 1) := by
        rw [hK1] at hinf_le
        exact hinf_le.trans_lt (by positivity)
      have hbd : BddBelow { s : ℝ | ∃ v : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 u v ∧
          s = alpha 𝕜 v } := ⟨0, fun _ ⟨_, _, hs⟩ ↦ hs ▸ alpha_nonneg _⟩
      obtain ⟨_, ⟨v, huv, rfl⟩, hv_lt⟩ :=
        (csInf_lt_iff hbd ⟨_, u, ConvexBlockSubseq.refl u, rfl⟩).mp hlt
      exact ⟨v, huv, hv_lt⟩
    let CbsState := Σ' (u : ℕ → StrongDual 𝕜 X), (∀ n, ‖u n‖ ≤ 1) ∧ IsWeakStarNull 𝕜 u
    let stepFn (k : ℕ) (st : CbsState) : CbsState :=
      let h := hstep st.1 st.2.1 st.2.2 k
      let v := Classical.choose h
      ⟨v, (Classical.choose_spec h).1.norm_le st.2.1,
        st.2.2.convexBlockSubseq (Classical.choose_spec h).1⟩
    let chain : ℕ → CbsState := Nat.rec ⟨f₀, hf₀_bd, hf₀_w⟩ stepFn
    have hchain_cbs (k : ℕ) : ConvexBlockSubseq 𝕜 (chain k).1 (chain (k + 1)).1 :=
      (Classical.choose_spec (hstep (chain k).1 (chain k).2.1 (chain k).2.2 k)).1
    have hchain_lt (k : ℕ) : alpha 𝕜 (chain (k + 1)).1 < 1 / ((k : ℝ) + 1) :=
      (Classical.choose_spec (hstep (chain k).1 (chain k).2.1 (chain k).2.2 k)).2
    obtain ⟨g₀, hfg₀, hg₀_tail⟩ := exists_diag_convexBlockSubseq hchain_cbs
    have hα_g₀ : alpha 𝕜 g₀ = 0 := by
      refine le_antisymm ?_ (alpha_nonneg g₀)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      have h1 : alpha 𝕜 g₀ = alpha 𝕜 (fun n ↦ g₀ (n + (k + 1))) :=
        (alpha_tail_shift g₀ (k + 1)).symm
      have h2 : alpha 𝕜 (fun n ↦ g₀ (n + (k + 1))) ≤ alpha 𝕜 (chain (k + 1)).1 :=
        alpha_convexBlockSubseq_le (hg₀_tail (k + 1)) (chain (k + 1)).2.1
      exact (h1 ▸ h2.trans (hchain_lt k).le).trans hk.le
    let g : ℕ → StrongDual 𝕜 X := fun n ↦ ((R : ℝ) : 𝕜) • g₀ n
    have hfg : ConvexBlockSubseq 𝕜 f g := by
      have hf_eq : f = fun n ↦ ((R : ℝ) : 𝕜) • f₀ n := by
        ext n x
        simp only [f₀, smul_apply, smul_eq_mul, ← mul_assoc, ← RCLike.ofReal_mul]
        have hRR : R * R⁻¹ = 1 := mul_inv_cancel₀ hR_pos.ne'
        rw [hRR, RCLike.ofReal_one, one_mul]
      rw [hf_eq]
      exact hfg₀.smul ((R : ℝ) : 𝕜)
    have hg_bd (n : ℕ) : ‖g n‖ ≤ R := by
      dsimp [g]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hR_pos.le]
      exact mul_le_of_le_one_right hR_pos.le (hfg₀.norm_le hf₀_bd n)
    have hα_g : alpha 𝕜 g = 0 := by
      change alpha 𝕜 (fun n ↦ ((R : ℝ) : 𝕜) • g₀ n) = 0
      rw [alpha_smul _ (hfg₀.norm_le hf₀_bd), hα_g₀, mul_zero]
    exact ⟨g, hfg, fun x hx ↦ tendsto_eval_zero_of_alpha_eq_zero hg_bd hα_g hx⟩

/-- Quantitative characterization of property `(K)`: `HasPropertyK 𝕜 X ↔ K₂(X) = 0`. -/
theorem hasPropertyK_iff_K2_eq_zero [CompleteSpace X] :
    HasPropertyK 𝕜 X ↔ K2 𝕜 X = 0 := by
  rw [hasPropertyK_iff_K1_eq_zero]
  obtain ⟨h21, h12⟩ := K2_le_K1_and_K1_le_two_mul_K2 (𝕜 := 𝕜) (X := X)
  constructor
  · intro h1; exact le_antisymm (h21.trans_eq h1) K2_nonneg
  · intro h2; exact le_antisymm (by linarith) K1_nonneg

/-- Quantitative characterization of property `(K)`: `HasPropertyK 𝕜 X ↔ K₃(X) = 0`. -/
theorem hasPropertyK_iff_K3_eq_zero [CompleteSpace X] :
    HasPropertyK 𝕜 X ↔ K3 𝕜 X = 0 := by
  rw [hasPropertyK_iff_K1_eq_zero]
  obtain ⟨h13, h31⟩ := K1_le_K3_and_K3_le_four_mul_K1 (𝕜 := 𝕜) (X := X)
  constructor
  · intro h1; exact le_antisymm (by linarith) K3_nonneg
  · intro h3; exact le_antisymm (h13.trans_eq h3) K1_nonneg

/-- **Four-way TFAE characterization of property `(K)`**:
1. `HasPropertyK 𝕜 X`;
2. Every weak* null sequence in `X*` admits a convex block subsequence `(g_n)` with
   `g_n(x_n) → 0` for every weakly null `(x_n)` in `X`;
3. Every weak* null sequence in `X*` admits a `μ(X*, X)`-null convex block subsequence;
4. Every weak* convergent sequence in `X*` admits a `μ(X*, X)`-Cauchy convex block subsequence. -/
theorem propertyK_tfae [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] :
    List.TFAE [
      HasPropertyK 𝕜 X,
      ∀ f : ℕ → StrongDual 𝕜 X, IsWeakStarNull 𝕜 f →
        ∃ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g ∧
          ∀ x : ℕ → X, IsWeakNull 𝕜 x → Tendsto (fun n ↦ g n (x n)) atTop (𝓝 0),
      ∀ f : ℕ → StrongDual 𝕜 X, IsWeakStarNull 𝕜 f →
        ∃ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g ∧
          Tendsto (fun n ↦ toMackeySpace (topDualPairing 𝕜 X) (g n)) atTop (𝓝 0),
      ∀ f : ℕ → StrongDual 𝕜 X, (∃ f₀ : StrongDual 𝕜 X, IsWeakStarTendsto 𝕜 f f₀) →
        ∃ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g ∧
          @CauchySeq (MackeySpace (topDualPairing 𝕜 X)) ℕ
            (IsTopologicalAddGroup.rightUniformSpace (MackeySpace (topDualPairing 𝕜 X))) _
            (fun n ↦ toMackeySpace (topDualPairing 𝕜 X) (g n))
    ] := by
  tfae_have 1 ↔ 2 := hasPropertyK_iff 𝕜 X
  tfae_have 2 → 3 := by
    intro h2 f hfw
    obtain ⟨g, hfg, hg⟩ := h2 f hfw
    obtain ⟨_, _, hg_bd⟩ := bounded_of_isWeakStarNull (hfw.convexBlockSubseq hfg)
    have hβ0 : beta 𝕜 g = 0 := by
      refine le_antisymm ?_ (beta_nonneg g)
      refine beta_le_of_forall fun x _ hxw ↦ ?_
      rw [(hg x hxw).norm.limsup_eq, norm_zero]
    have hα0 : alpha 𝕜 g = 0 := by
      have hle := alpha_le_two_mul_beta_of_bdd hg_bd (hfw.convexBlockSubseq hfg)
      exact le_antisymm (by linarith) (alpha_nonneg g)
    exact ⟨g, hfg, (alpha_eq_zero_iff_tendsto_mackey hg_bd).mp hα0⟩
  tfae_have 3 → 4 := by
    intro h3 f ⟨f₀, hf₀⟩
    obtain ⟨g₀, hfg₀, hg₀_lim⟩ := h3 (fun n ↦ f n - f₀) hf₀.sub_const
    let g : ℕ → StrongDual 𝕜 X := fun n ↦ g₀ n + f₀
    have hfg : ConvexBlockSubseq 𝕜 f g := by
      have hf_eq : f = fun n ↦ (f n - f₀) + f₀ := by ext n x; simp
      have hg_eq : g = fun n ↦ g₀ n - (-f₀) := by ext n x; simp [g, sub_neg_eq_add]
      rw [hf_eq, hg_eq]
      have h := hfg₀.sub_const (-f₀)
      simpa only [sub_neg_eq_add] using h
    obtain ⟨M, _, hg_bd⟩ := bounded_of_isWeakStarTendsto (hf₀.convexBlockSubseq hfg)
    have hbd₀ : ∀ n, ‖g₀ n‖ ≤ M + ‖f₀‖ := fun n ↦ by
      have : g₀ n = g n - f₀ := by simp [g]
      rw [this]
      exact (norm_sub_le _ _).trans (add_le_add (hg_bd n) le_rfl)
    have hα0 : alpha 𝕜 g₀ = 0 :=
      (alpha_eq_zero_iff_tendsto_mackey hbd₀).mpr hg₀_lim
    have hca0 : caRhoStar 𝕜 g = 0 := by
      have hsub_eq : (fun n ↦ g n - f₀) = g₀ := by ext n x; simp [g]
      have hle := caRhoStar_le_two_mul_alpha_sub hg_bd f₀
      rw [hsub_eq, hα0, mul_zero] at hle
      exact le_antisymm hle (caRhoStar_nonneg g)
    exact ⟨g, hfg, (caRhoStar_eq_zero_iff_cauchySeq_mackey hg_bd).mp hca0⟩
  tfae_have 4 → 2 := by
    intro h4 f hfw
    obtain ⟨g, hfg, hg_cau⟩ := h4 f ⟨0, by simpa [isWeakStarNull_def] using hfw⟩
    obtain ⟨_, _, hg_bd⟩ := bounded_of_isWeakStarNull (hfw.convexBlockSubseq hfg)
    have hca0 : caRhoStar 𝕜 g = 0 :=
      (caRhoStar_eq_zero_iff_cauchySeq_mackey hg_bd).mpr hg_cau
    have hα0 : alpha 𝕜 g = 0 := by
      have hg_w : IsWeakStarTendsto 𝕜 g 0 := by
        simpa [isWeakStarNull_def] using hfw.convexBlockSubseq hfg
      have hle := alpha_sub_le_caRhoStar hg_w hg_bd
      simp only [sub_zero] at hle
      exact le_antisymm (hle.trans_eq hca0) (alpha_nonneg g)
    exact ⟨g, hfg, fun x hx ↦ tendsto_eval_zero_of_alpha_eq_zero hg_bd hα0 hx⟩
  tfae_finish

end PropertyKTheorem

section IntroFacts

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma tendsto_mul_zero_of_nonneg {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hb : ∃ C, ∀ n, b n ≤ C) (ha0 : ∀ n, 0 ≤ a n) (hb0 : ∀ n, 0 ≤ b n) :
    Tendsto (fun n ↦ a n * b n) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hb
  refine squeeze_zero (fun n ↦ mul_nonneg (ha0 n) (hb0 n))
    (fun n ↦ mul_le_mul_of_nonneg_left ((hC n).trans (le_max_left C 0)) (ha0 n)) ?_
  simpa using ha.mul_const (max C 0)

/-- Every Grothendieck space has property `(K)`. -/
theorem hasPropertyK_of_isGrothendieck (hG : NormedSpace.IsGrothendieck 𝕜 X) :
    HasPropertyK 𝕜 X := by
  rw [hasPropertyK_iff]
  intro f hfw
  have hweak : Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 X) (f n)) atTop
      (𝓝 (toWeakSpace 𝕜 (StrongDual 𝕜 X) 0)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    rw [NormedSpace.isGrothendieck_iff, NormedSpace.isMGrothendieck_iff_tendsto_zero] at hG
    intro Φ
    simpa only [map_zero] using hG f ((isWeakStarNull_iff_forall_eval 𝕜).mp hfw) Φ trivial
  obtain ⟨g, hfg, hg_norm⟩ :=
    exists_convexBlockSubseq_tendsto_of_tendsto_weak (𝕜 := 𝕜) hweak
  refine ⟨g, hfg, fun x hx ↦ ?_⟩
  have hx_bd : Bornology.IsBounded (Set.range x) := by
    rw [isWeakNull_def] at hx
    exact hx.isBounded_range_of_toWeakSpace
  obtain ⟨Mx, hMx⟩ := isBounded_iff_forall_norm_le.mp hx_bd
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (g n).le_opNorm (x n)) ?_
  have hg0 : Tendsto (fun n ↦ ‖g n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hg_norm.norm
  exact tendsto_mul_zero_of_nonneg hg0
    ⟨Mx, fun n ↦ hMx (x n) (mem_range_self n)⟩ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)

/-- Every reflexive space has property `(K)`. -/
theorem hasPropertyK_of_surjective_inclusionInDoubleDual
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)) :
    HasPropertyK 𝕜 X :=
  hasPropertyK_of_isGrothendieck
    (NormedSpace.isGrothendieck_of_surjective_inclusionInDoubleDual hrefl)

/-- Every Schur Banach space has property `(K)`. -/
theorem hasPropertyK_of_schur [CompleteSpace X]
    (hschur : ∀ x : ℕ → X, IsWeakNull 𝕜 x → Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 0)) :
    HasPropertyK 𝕜 X := by
  rw [hasPropertyK_iff]
  intro f hfw
  obtain ⟨M, _, hf_bd⟩ := bounded_of_isWeakStarNull hfw
  refine ⟨f, ConvexBlockSubseq.refl f, fun x hx ↦ ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ mul_comm ‖x n‖ ‖f n‖ ▸ (f n).le_opNorm (x n)) ?_
  exact tendsto_mul_zero_of_nonneg (hschur x hx) ⟨M, hf_bd⟩
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)

/-- The sequence space `c₀` fails property `(K)`. -/
theorem not_hasPropertyK_zeroAtInfty : ¬ HasPropertyK 𝕜 C₀(ℕ, 𝕜) := by
  intro hK
  rw [hasPropertyK_iff] at hK
  let f : ℕ → StrongDual 𝕜 C₀(ℕ, 𝕜) := ZeroAtInftyContinuousMap.evalCLM 𝕜
  have hfw : IsWeakStarNull 𝕜 f := by
    rw [isWeakStarNull_iff_forall_eval]
    intro x
    simpa [f, ZeroAtInftyContinuousMap.evalCLM_apply, Nat.cofinite_eq_atTop] using
      x.tendsto_cofinite
  obtain ⟨g, hfg, hg⟩ := hK f hfw
  rw [convexBlockSubseq_iff] at hfg
  rcases hfg with ⟨k, w, _, hk_strict, _, hw1, hg_eq⟩
  let x : ℕ → C₀(ℕ, 𝕜) := fun n ↦
    ∑ i ∈ Finset.Ico (k n) (k (n + 1)), ZeroAtInftyContinuousMap.single i (1 : 𝕜)
  have hx_weak : IsWeakNull 𝕜 x := by
    rw [isWeakNull_iff_forall_eval]
    intro Λ
    let a : lp (fun _ : ℕ ↦ 𝕜) 1 := (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).symm Λ
    have ha_sum : Summable (fun i : ℕ ↦ ‖a i‖) := by
      have hs := ZeroAtInftyContinuousMap.summable_norm_apply_single_one (𝕜 := 𝕜) Λ
      simpa [a, ZeroAtInftyContinuousMap.dualEquiv_symm_apply] using hs
    have hΛ_eval (n : ℕ) : Λ (x n) = ∑ i ∈ Finset.Ico (k n) (k (n + 1)), a i := by
      simp only [x, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (ZeroAtInftyContinuousMap.dualEquiv_symm_apply (𝕜 := 𝕜) (ι := ℕ) Λ i).symm
    have hcau : CauchySeq (fun N : ℕ ↦ ∑ i ∈ Finset.range N, ‖a i‖) :=
      ha_sum.hasSum.tendsto_sum_nat.cauchySeq
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hcau ε hε
    refine ⟨M, fun n hn ↦ ?_⟩
    rw [dist_zero_right, hΛ_eval n]
    have hkn : k n ≤ k (n + 1) := (hk_strict (Nat.lt_succ_self n)).le
    have hsum_split : (∑ i ∈ Finset.Ico (k n) (k (n + 1)), ‖a i‖) =
        (∑ i ∈ Finset.range (k (n + 1)), ‖a i‖) - ∑ i ∈ Finset.range (k n), ‖a i‖ := by
      have hc := Finset.sum_Ico_consecutive (fun i ↦ ‖a i‖) (Nat.zero_le (k n)) hkn
      rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range] at hc
      exact eq_sub_of_add_eq' hc
    have hdist : ‖(∑ i ∈ Finset.Ico (k n) (k (n + 1)), a i)‖ ≤
        ∑ i ∈ Finset.Ico (k n) (k (n + 1)), ‖a i‖ := norm_sum_le _ _
    have hlt := hM (k (n + 1)) (hn.trans ((hk_strict.id_le n).trans hkn))
      (k n) (hn.trans (hk_strict.id_le n))
    rw [Real.dist_eq, ← hsum_split, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      at hlt
    exact hdist.trans_lt hlt
  have hgx_one (n : ℕ) : g n (x n) = 1 := by
    rw [hg_eq n, sum_apply]
    have hterm : ∀ i ∈ Finset.Ico (k n) (k (n + 1)),
        ((w n i : 𝕜) • f i) (x n) = (w n i : 𝕜) := fun i hi ↦ by
      rw [smul_apply, smul_eq_mul]
      have hfi : f i (x n) = 1 := by
        simp only [f, x, map_sum, ZeroAtInftyContinuousMap.evalCLM_apply,
          ZeroAtInftyContinuousMap.single_apply]
        have hite : (∑ j ∈ Finset.Ico (k n) (k (n + 1)), if i = j then (1 : 𝕜) else 0) = 1 := by
          simp [hi]
        exact hite
      rw [hfi, mul_one]
    rw [Finset.sum_congr rfl hterm, ← map_sum, hw1 n, map_one]
  have hlim : Tendsto (fun n ↦ g n (x n)) atTop (𝓝 0) := hg x hx_weak
  simp_rw [hgx_one] at hlim
  exact one_ne_zero (tendsto_const_nhds_iff.mp hlim)

end IntroFacts

end Papers.arxiv_2102_00857
